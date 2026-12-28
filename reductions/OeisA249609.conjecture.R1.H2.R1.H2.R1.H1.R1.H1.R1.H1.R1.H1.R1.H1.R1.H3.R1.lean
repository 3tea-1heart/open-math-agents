import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 3240*q + 209 on 53 classes mod 198450.
   Unconditionally proves 289/583 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (147 finite column-23 checks) and H2 (147 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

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
private def orb2 : Orbit := (10082827755, 5081730536, [
  (119,4776899068,1), (1080,1284301901,0), (7560,8748213356,0), (7679,6610140478,0), (8640,4950784721,1), (15120,2331868421,1), 
  (15239,8443381888,1), (16200,8617267541,1), (22680,5998351241,1), (22799,193795543,1), (23760,2200922606,0), (30240,9664834061,1), 
  (30359,2027036953,0), (31320,5867405426,0), (37800,3248489126,0), (37919,3860278363,0), (38880,9533888246,0), (45360,6914971946,1), 
  (45479,5693519773,1), (46440,3117543311,1), (52920,498627011,0), (53039,7526761183,0), (54000,6784026131,1), (60480,4165109831,0), 
  (60599,9360002593,0), (61560,367681196,1), (68040,7831592651,0), (68159,1110416248,1), (69120,4034164016,0), (75600,1415247716,1), 
  (75719,2943657658,0), (76680,7700646836,1), (83160,5081730536,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 151344178756, [
  (65639,154875423203,0), (121320,113450869456,0), (127620,91226619331,0), (204239,149932860578,1), (445439,220654463453,0), (461520,350486495206,1), 
  (462420,244658378581,0), (487739,188816657453,0), (724500,110559396256,1), (728939,259538260328,0), (771120,233528971831,0), (978120,324529400581,0), 
  (1086239,151142578703,0), (1369739,190026375578,1), (1393679,16061996528,1), (1519679,272867872778,0), (1766639,28891921328,0), (1879020,20751897706,1), 
  (2142000,140111081881,0), (2220120,151959406831,1), (2389320,17019053206,0), (2395620,354081086206,1), (2503739,345561563078,1), (2729520,254054678956,1), 
  (2826839,331706587328,1), (2992500,14127580006,1), (3184139,223310905703,1), (3220679,146884370903,0), (3296520,50303583331,1), (3467639,262194702578,1), 
  (3563939,289089945953,0), (3570239,337858868078,0), (3580920,22243060456,1), (3813120,24346488706,1), (3960839,127955491703,0), (4204739,219578061203,1), 
  (4354679,302419558403,1), (4410000,43679265631,1), (4456620,166648841206,0), (4601639,58443606953,1), (4663620,257649269956,1), (4740239,53501044328,0), 
  (4981439,124222647203,0), (4997520,157622862706,1), (4998420,51794746081,0), (5023620,322184028706,0), (5023739,92384841203,1), (5224320,76122424456,0), 
  (5260500,276982046881,0), (5338620,288830371831,1), (5564520,313158050206,0), (5622239,54710762453,1), (5646179,240032666528,1), (5661839,1971989828,0), 
  (6019139,252862591328,0), (6081120,287200955581,0), (6157739,247920028703,1), (6405239,8124270578,1), (6415920,81346431706,0), (6441239,286803825578,0), 
  (6678000,306533732506,1), (6682439,357525428453,0), (6724620,70217024956,0), (7039739,249129746828,0), (7347179,114049164653,1), (7362839,235274771078,1), 
  (7575239,83052729953,0), (7606620,192398555581,1), (7720139,126879089453,0), (7756679,50452554653,1), (7832520,216726233956,1), (7858739,121936526828,0), 
  (8095500,336085418131,1), (8142120,99768710581,0), (8173620,347933743081,1), (8349120,190769139331,1), (8457239,84262448078,1), (8683920,344200898581,0), 
  (8788500,47135603131,0), (8890679,205987742153,1), (8946000,210101916256,1), (9276239,316355511203,0), (9523739,76559753078,1), (9534420,218217396706,1), 
  (9559620,129320396206,0), (9766620,220320824956,0), (9914339,225942659828,1), (10100520,120294417706,1), (10101420,14466301081,1), (10206000,76687288756,0), 
  (10363500,239653601881,0), (10693739,151488212453,0), (10838639,195314571953,0), (10934939,222209815328,0), (10951920,247769082331,0), (10977120,158872081831,1), 
  (10977239,190372009328,0), (11218439,261093612203,0), (11599679,338019834653,1), (11615339,99959157953,0), (11802420,121785580456,1), (12009179,274423224653,1), 
  (12028320,146113258831,0), (12111239,345907196828,0), (12256139,30447273203,0), (12369420,277320767956,1), (12474000,339541755631,0), (12631500,143221785631,1), 
  (12635939,96226313453,0), (12678120,266191361206,1), (12878820,20129756956,1), (12885120,357191789956,0), (12993239,347116914953,1), (13032839,294378142328,0), 
  (13245120,62440265581,1), (13276739,26714428703,1), (13426679,109555925903,1), (13528739,181039898078,1), (13560120,29086608706,0), (13769939,251761500953,1), 
  (13786020,53414287081,0), (13812239,219923694953,1), (14053439,290645297828,0), (14095620,295743046831,0), (14302620,27457192456,0), (14636520,286717068331,0), 
  (14637420,180888951706,1), (14742000,243109939381,0), (14899500,46789969381,0), (14977620,58638294331,1), (15091139,59998958828,1), (15127679,342858707153,1), 
  (15193739,135663124328,1), (15374639,98882755703,1), (15470939,125777999078,1), (15477239,174546921203,1), (15487920,54905449831,0), (15513120,325294732456,0), 
  (15592500,117126437506,0), (15713820,79233128206,1), (15720120,57008878081,0), (15867839,323929827953,1), (16054020,316268753956,1), (16054920,210440637331,1), 
  (16135679,241588018403,1), (16151339,3527341703,0), (16363620,199311230581,1), (16395120,88189979956,0), (16508639,254417943203,1), (16888439,320196983453,0), 
  (16894739,9679622453,0), (16930739,288359177453,1), (17131320,108784813831,0), (17171939,359080780328,0), (17245620,321492761206,0), (17471520,345820439581,1), 
  (17529239,250685098703,1), (17553179,76720719653,1), (17568839,197946326078,1), (17926139,89550644453,0), (17981820,342087595081,0), (17988120,319863344956,0), 
  (18312239,204098606828,0), (18348239,123491878703,0), (18427500,176229808756,1), (18589439,194213481578,1), (18832320,216104093206,1), (18838620,193879843081,0), 
  (18970679,271139704028,0), (19198620,258414601831,0), (19254179,310023500903,0), (19380179,207543094028,1), (19399320,12352997581,0), (19513620,225060944956,1), 
  (19627139,322853425703,1), (19765739,317910863078,1), (20002500,9461524381,0), (20006939,29346182828,1), (20013239,78115104953,0), (20249820,245655778831,0), 
  (20364239,280236784328,0), (20590020,123405121456,1), (20687339,266381808578,0), (20797679,42675795278,0), (20853000,242764305631,0), (20931120,254612630581,0), 
  (21147239,233650292453,1), (21183239,153043564328,0), (21430739,272534089328,1), (21466620,161982785581,0), (21673620,252983214331,1), (21821339,62630712953,0), 
  (22007520,152956807081,1), (22104839,101514509828,0), (22113000,109349678131,0), (22270500,272315991256,1), (22317120,35999283706,1), (22462139,352405111328,1), 
  (22517820,149223962581,1), (22600739,347462548703,0), (22745639,32002625078,1), (22858020,26973305206,0), (22858920,280431471706,1), (22884120,191534471206,0), 
  (22884239,27060062453,0), (23121000,146332489381,1), (23199120,158180814331,1), (23425020,182508492706,0), (23734620,65550969331,0), (23935320,178775648206,1), 
  (24018239,182595249953,0), (24259439,253316852828,0), (24265739,302085774953,1), (24381000,12917861881,0), (24616620,187732499956,0), (24785820,52792146331,1), 
  (24924179,9840589028,1), (24939839,131066195453,1), (25126920,183999655456,1), (25207679,48724385903,1), (25223339,169949992328,0), (25231500,246220643131,1), 
  (25359120,186103083706,1), (25467120,61748998081,1), (25580639,61554310703,0), (25683239,137218476203,0), (25693020,86076676456,1), (25956000,205435860631,0), 
  (25960439,127333350953,0), (26203320,82343831956,1), (26209620,60119581831,1), (26317739,18937669328,1), (26357339,325485179828,0), (26543520,319379457706,0), 
  (26649000,275772328756,0), (26751179,140662963403,1), (26884620,91300683706,1), (26998139,255973295078,1), (27100739,331637460578,0), (27377939,321752335328,0), 
  (27384239,11234974328,1), (27420120,357957121831,1), (27499500,149788826881,0), (27961920,243103026706,0), (28042679,78276071528,1), (28066500,305324014381,1), 
  (28168679,335081947778,1), (28302120,120852369331,1), (28554239,86163433703,1), (28699139,129989793203,1), (28837620,28222524331,0), (28837739,125047230578,1), 
  (29074500,342306825631,0), (29378520,19196545831,1), (29436239,87373151828,0), (29662920,350422306081,1), (29688120,261525305581,0), (29767500,53357010631,1), 
  (29869679,209098445903,0), (30212939,351304020953,1), (30219239,40786659953,1), (30229020,252499327081,1), (30229920,146671210456,0), (30255239,319466214953,0), 
  (30496439,30901534703,0), (30745620,226542232456,0), (30893339,229053363578,0), (31080420,20687708581,0), (31137239,320675933078,0), (31161179,146711554028,0), 
  (31176839,267937160453,0), (31185000,82908696256,1), (31306320,45015386956,1), (31312620,22791136831,1), (31389239,115715119328,1), (31420620,257723334331,0), 
  (31672739,154598916203,0), (31909500,42123913756,1), (31913939,225320519078,0), (31920239,274089441203,1), (31956120,165093489331,1), (31987620,53972238706,0), 
  (32156820,278318168206,1), (32163120,256093918081,1), (32310839,64186064828,1), (32554739,155808634328,0), (32578679,341130538403,1), (32602500,112460381881,1), 
  (32760000,275426695006,1), (32951639,353960463203,0), (32988179,277533928403,1), (33064020,311602698331,0), (33090239,349017900578,0), (33235139,33557976953,0), 
  (33331439,60453220328,0), (33348420,283542175456,1), (33580620,285645603706,1), (33728339,258605049203,1), (33914520,185619196456,1), (33972239,350227618703,1), 
  (34405679,112666629653,0), (34431120,159662101831,1), (34507739,184150601828,0), (34652639,227976961328,1), (34755239,303641126828,0), (34765920,313093861081,1), 
  (34870500,16028565631,0), (35429339,132621547328,1), (35595000,334530066256,1), (35616420,187110359206,1), (35641620,98213358706,0), (35721000,249331346881,1), 
  (35786639,24225865703,0), (35823179,307085614028,0), (35842320,211438037581,1), (36172739,138773828078,1), (36182520,89187380206,1), (36445500,208546564381,1), 
  (36449939,128888702828,0), (36523620,220394889331,1), (36692820,85454535706,1), (36699120,63230285581,1), (36846839,327040531703,1), (37033920,216662044831,0), 
  (37059120,127765044331,1), (37138500,278883032506,1), (37259820,240989723206,0), (37374120,94411387456,0), (37487639,257528646953,0), (37524179,181102112153,1), 
  (37583939,284423890328,0), (37863000,238098250006,1), (37867439,323307687203,0), (37909620,1781542456,0), (38110320,115006221331,0), (38116620,92781971206,1), 
  (38532179,79831423403,1), (38547839,201057029828,0), (38658179,336637299653,1), (38713500,112114748131,1), (39007739,168325513703,0), (39017520,148290751456,1), 
  (39284939,158440388453,1), (39291239,207209310578,0), (39527820,144557906956,0), (39681839,356592217328,1), (39868920,275765416081,1), (39949679,274250407778,0), 
  (40075679,171770000903,0), (40177620,264636009331,1), (40359179,210653797778,0), (40378320,18574405081,0), (40606139,325964129453,0), (40719420,149781914206,1), 
  (40744620,60884913706,1), (40824000,212002901881,1), (40985939,32456886578,1), (41285520,51858935206,0), (41343239,283347488078,0), (41367179,109383109028,0), 
  (41382839,230608715453,1), (41569920,23798412331,1), (41674500,86019400006,1), (41740139,122213033828,0), (41795820,48126090706,1), (42023639,161096830703,0), 
  (42126239,236760996203,1), (42136920,179333599831,1), (42646320,281428871956,0), (42652620,259204621831,0), (42760739,118480189328,0), (42800339,65741416703,1), 
  (43068179,342685890278,0), (43083839,104625213578,0), (43092000,115571085631,0), (43194179,240205483403,0), (43213320,77677776331,1), (43441139,355515815078,1), 
  (43477679,279089280278,1), (43543739,71893697453,1), (43553520,314713402081,0), (43863120,197755878706,0), (44178239,312899173703,0), (44404020,188729900206,0), 
  (44461739,351782970578,0), (44961239,266312681828,1), (44971020,344265087706,0), (44997239,185705953703,1), (45142139,229532313203,1), (45360000,19139269381,1), 
  (45481320,340532243206,0), (45487620,318307993081,0), (45635339,95293102328,0), (45821520,218281585831,1), (45822420,112453469206,1), (45879239,186915671828,1), 
  (45927000,174674456881,0), (46162620,349489094956,0), (46276139,25781217578,0), (46331820,214548741331,0), (46672920,345756250456,0), (46698120,256859249956,0), 
  (46777500,48690955006,0), (47013120,223505593081,1), (47296739,22048373078,0), (47336339,328595883578,0), (47523420,219772748581,1), (47755620,221876176831,0), 
  (48073439,285979242203,1), (48089520,121849769581,1), (48195000,78242640631,0), (48356939,324863039078,1), (48430620,253057278706,1), (48599820,118116925081,1), 
  (48714239,216467357453,1), (48738179,42502978403,1), (48940920,249324434206,0), (48966120,160427433706,0), (49037339,202612381703,0), (49173120,251427862456,1), 
  (49394639,94216700078,0), (49431179,17790165278,0), (49490939,121111943453,0), (49497239,169880865578,1), (49848120,282608964331,0), (50023620,125444360581,0), 
  (50131739,51600058703,1), (50358420,278876119831,1), (50415239,90483855578,1), (50439179,275805759653,0), (50620500,144777137506,1), (50698620,156625462456,1), 
  (50812139,288635684453,0), (50914739,5013566828,1), (50924520,180953140831,1), (51191939,354414724703,0), (51198239,43897363703,1), (51313500,215113605631,0), 
  (51441120,154996046206,0), (51775020,54969638956,0), (51775920,308427805456,1), (51832739,284902839953,1), (51872339,232164067328,1), (51982679,8458054028,0), 
  (52084620,297298398706,1), (52229639,123768385703,1), (52291620,29012544331,1), (52513139,162652182578,0), (52609439,189547425953,1), (52615739,238316348078,0), 
  (52626420,182444303581,1), (52852320,206771981956,0), (52892939,228431222828,1), (53192520,84521324581,0), (53274179,305357445278,1), (53289839,67296768578,1), 
  (53455500,203880508756,0), (53476920,56460801706,1), (53557679,344241242153,0), (53647139,318187370078,0), (53930639,357071166953,0), (54033239,73449049328,0), 
  (54043020,317824105831,1), (54043920,211995989206,0), (54384120,89745331831,1), (54553320,314091261331,1), (54707339,261715752953,0), (54894420,86012487331,1), 
  (54919620,356401769956,1), (54951239,353338322453,0), (54999000,148233475006,0), (55101179,76893536528,1), (55126620,88115915581,1), (55203239,148377508703,1), 
  (55348139,192203868203,0), (55384679,115777333403,1), (55444439,219099111578,0), (55450739,267868033703,0), (55486739,187261305578,1), (55734239,306751830578,1), 
  (55770120,230418268081,0), (55970820,343642946956,0), (56124839,96848454203,0), (56392679,14506644653,0), (56652120,352599798706,0), (56765639,27336569453,0), 
  (56802179,310196317778,1), (56868239,103000734953,1), (56904239,22394006828,1), (57049139,66220366328,1), (57151739,141884531828,1), (57162420,348866954206,0), 
  (57187620,259969953706,1), (57267000,51801658756,1), (57388320,13908349456,0), (57394620,350970382456,1), (57542339,291267438578,0), (57728520,250943975206,0), 
  (57810179,208925629028,1), (57825839,330151235453,0), (57834000,207336846256,0), (57991500,11016876256,0), (58069620,22865201206,0), (58219679,145329019028,0), 
  (58245120,224986880581,1), (58321739,216812991203,0), (58466639,260639350703,0), (58562939,287534594078,0), (58569239,336303516203,1), (58579020,124960473331,1), 
  (58579920,19132356706,0), (58605120,289521639331,1), (58605239,255696788078,1), (58684500,81353344381,0), (58805820,43460035081,0), (58846439,326418390953,1), 
  (59203739,218022709328,0), (59227679,44058330278,1), (59455620,163538137456,0), (59511179,82942127153,0), (59535000,314656125631,1), (59600639,56888255078,0), 
  (59637179,339748003403,0), (59656320,276762816331,0), (59662620,254538566206,0), (59739239,51945692453,1), (59884139,95772051953,1), (59980439,122667295328,0), 
  (59986739,171436217453,1), (59997420,48684042331,0), (60022739,90829489328,0), (60259500,273871343131,1), (60306120,37554635581,0), (60506820,150779314456,1), 
  (60513120,128555064331,1), (60645179,238477314653,1), (60847920,281986823581,0), (60904739,92039207453,0), (60952500,344207811256,1), (61054679,174880704653,1), 
  (61301639,290191036328,0), (61338179,213764501528,0), (61414020,184063844581,1), (61681439,355970076578,1), (61687739,45452715578,0), (61723620,67106321206,1), 
  (61755120,315271353706,0), (61930620,158106749956,1), (62078339,194835622328,0), (62265420,311538509206,0), (62322239,286458191828,1), (62361839,233719419203,1), 
  (62472179,10013405903,1), (62605620,189287851831,0), (62831520,213615530206,0), (63002639,164207534453,0), (63098939,191102777828,0), (63341820,209882685706,1), 
  (63763679,306912797153,1), (63779339,68852120453,1), (63787500,44024899381,0), (63889679,204432390278,1), (64173179,243316187153,0), (64192320,83899183831,0), 
  (64275239,314800159328,1), (64522739,75004401203,1), (64532520,320934809581,0), (64533420,215106692956,1), (64558739,353683956203,0), (64759320,239434371331,1), 
  (64795500,81007710631,1), (64799939,65119275953,1), (64873620,92856035581,0), (65099520,117183713956,1), (65181179,142045498403,0), (65383920,89123191081,1), 
  (65409120,226190581,0), (65488500,151344178756,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 228870692668, [
  (180180,178152396193,1), (249480,131007952693,0), (264780,111267327943,0), (322679,77456104034,1), (775080,319373408818,1), (889679,113229197159,0), 
  (1071000,284172092668,0), (1099980,238327232068,0), (1173179,310758885284,1), (1200899,205520321084,0), (1383480,274100325193,1), (1383599,165150299084,0), 
  (1540980,134291473318,1), (1597680,357017861818,1), (1609499,329390519459,1), (1667099,3393704084,0), (1682280,290132793568,0), (1767899,241293414209,1), 
  (1824599,352656608459,1), (1892999,167633924459,0), (2053980,233241478318,0), (2108099,190900013459,0), (2119799,253800418334,0), (2176499,5877329459,0), 
  (2205000,67978182043,1), (2403299,92043823334,1), (2448180,105050858068,1), (2459999,203407017584,0), (2517480,57906414568,0), (2618399,115309912334,1), 
  (2653679,144681868409,1), (2686799,289573511459,0), (2731680,140823951193,1), (2816280,73938882943,1), (2958480,313156938943,1), (2970299,127816916459,0), 
  (3026999,239180110709,1), (3043080,246271870693,0), (3228599,355693247834,0), (3253799,325346604584,1), (3339000,211070554543,1), (3471480,52820660818,0), 
  (3795599,32180057834,0), (3950280,217031255443,0), (4071179,54471459659,1), (4079099,229709745959,0), (4354679,252001147784,0), (4362599,67953150959,1), 
  (4473000,354162927043,1), (4605480,195913033318,1), (4999680,67722413068,0), (5084280,837344818,0), (5103000,154213802668,0), (5226480,240055400818,1), 
  (5594580,208943425693,1), (5739480,339005405818,1), (5919480,127897248943,1), (6133680,210814785568,0), (6202980,163670342068,1), (6203099,289578449084,1), 
  (6218280,143929717318,1), (6237000,297306175168,0), (6360480,23861490193,0), (6445080,316262705068,0), (6559679,111673845284,1), (6728580,352035798193,1), 
  (6843179,309203533409,1), (6873480,122811495193,0), (7053599,163594947209,1), (7371000,81112264543,1), (7410179,344976626534,1), (7494480,166953862693,0), 
  (7494599,351101256584,1), (7551180,30393968068,1), (7562999,166078572584,1), (7721399,77981467334,1), (7778099,189344661584,1), (7846499,4321977584,1), 
  (7862580,135841887568,1), (8004899,275511155459,0), (8061599,27588066584,1), (8129999,201851665709,1), (8290980,301676960818,1), (8401680,137713247443,1), 
  (8413499,40095070709,1), (8470980,90568803943,1), (8685180,173486340568,0), (8696999,237624758834,0), (8890679,178899609659,0), (8911980,345819328318,0), 
  (9182099,192381300959,0), (9424980,85483050193,0), (9457679,214672702784,1), (9604980,233661176443,1), (9749099,228154394084,0), (9903780,249693644818,0), 
  (10024679,250445795909,0), (10032599,66397799084,1), (10308179,88689200909,1), (10316099,263927487209,0), (10426500,27539033293,0), (10558980,228575422693,0), 
  (10738980,17467265818,0), (10953180,100384802443,0), (11056500,186876192043,0), (11560500,170631405793,1), (11692980,12381512068,1), (12087180,243477174943,1), 
  (12156599,126266502209,1), (12171780,176592106693,1), (12190500,329968564543,1), (12455280,212365199818,1), (12796679,145891586534,0), (12824399,40653022334,0), 
  (12881099,152016216584,1), (12978000,349496871418,0), (13007099,283000334,1), (13080179,343421274659,0), (13107899,238182710459,0), (13290480,339425103943,0), 
  (13290599,197812688459,1), (13324500,113774653918,1), (13363679,181664679659,0), (13447980,199616252068,0), (13448099,187789309709,0), (13574099,36056093459,1), 
  (13589280,355457572318,1), (13674899,273955803584,0), (13816080,168504276943,0), (13958399,112199208584,1), (13960980,298566257068,1), (14026799,286462807709,0), 
  (14083499,38539718834,1), (14241899,309728896709,1), (14310299,124706212709,1), (14355180,170375636818,1), (14366999,236069406959,1), (14525399,147972301709,0), 
  (14638680,206148729943,1), (14650499,74312811959,1), (14723280,139263661693,0), (14844179,15587662784,1), (14933999,271842500084,1), (14950080,311596649443,1), 
  (15160799,358008993959,0), (15217499,110085905084,0), (15378480,118145439568,0), (15411179,51360755909,1), (15592500,40673115793,0), (16261679,284663537159,0), 
  (16269599,100615540334,1), (16380000,60201422668,0), (16512480,261237812068,1), (16692480,50129655193,1), (16906680,133047191818,1), (16991280,66162123568,1), 
  (17218080,238495111318,1), (17646480,45043901443,0), (17797500,239066888293,1), (17860500,326857860793,1), (18109980,228995120818,1), (18125280,209254496068,0), 
  (18267480,89186268943,0), (18352080,22301200693,1), (18393599,160484243459,1), (18635580,58074293818,1), (18677099,358013931584,0), (18750179,341865922784,0), 
  (18777899,236627358584,0), (18931500,22872977668,0), (18960599,196257336584,0), (19061399,74870763584,1), (19118099,186233957834,1), (19174680,59945653693,1), 
  (19243980,12801210193,1), (19244099,34500741584,1), (19458180,95718746818,1), (19469999,198740961959,0), (19684980,268051734568,1), (19696799,284907455834,1), 
  (19753499,36984366959,0), (19769580,201166666318,1), (19911899,308173544834,0), (19914480,331228646443,0), (19968599,60250455959,1), (19980299,123150860834,1), 
  (20263799,320680548959,0), (20308680,203038026193,1), (20412000,289529415793,1), (20514179,14032310909,0), (20547299,158923953959,1), (20592180,238811119318,0), 
  (20797679,211561999034,1), (20805599,27514002209,1), (20830799,356453642084,0), (20887499,108530553209,0), (21089099,225043690334,1), (21114299,194697047084,0), 
  (21170999,306060241334,0), (21331980,150807828943,0), (21364679,247335092159,1), (21372599,63287095334,1), (21546000,73335505168,0), (21648179,85578497159,1), 
  (21656099,260816783459,1), (21726180,22617208693,0), (21810780,315018423568,1), (21939599,99060188459,0), (21952980,194950196443,0), (22037580,128065128193,1), 
  (22465980,293900201443,1), (22645980,82792044568,0), (22680000,216427877668,0), (22963500,252200970793,1), (23086980,338042568943,0), (23228280,134597606068,0), 
  (23455080,306930593818,1), (24063480,261657510193,0), (24063599,158928891584,0), (24078780,241916885443,1), (24097500,36007060168,1), (24347099,356458579709,1), 
  (24913980,9690506443,0), (25014899,270845099834,1), (25423499,35429015084,0), (25496280,61496067943,0), (25581899,306618192959,1), (25638480,300714123943,1), 
  (25922099,256224792209,0), (25990499,71202108209,0), (26151480,40377845818,0), (26500799,354898290209,0), (26557499,106975201334,1), (26630280,204588440443,1), 
  (26759099,223488338459,1), (26840999,304504889459,1), (27034679,245779740284,1), (27042599,61731743459,1), (27067799,31385100209,0), (27124499,142748294459,1), 
  (27465480,331648344568,0), (27499500,105997894543,1), (27601679,281552833409,0), (27609599,97504836584,1), (27764280,347680812943,1), (28633500,249090267043,1), 
  (28917000,284863360168,1), (29125080,303819890068,1), (29181780,167259995443,0), (29408580,339592983193,0), (29553480,110368680193,0), (29733480,258546806443,0), 
  (29767500,32896356418,1), (29947680,341464343068,1), (30016980,294319899568,0), (30017099,354903227834,0), (30090179,338755219034,0), (30174480,154511047693,0), 
  (30684899,269289747959,0), (30687480,253461052693,1), (30741599,21366659084,0), (30867480,42352895818,0), (30940679,212771717159,0), (30968399,107533152959,1), 
  (31025099,218896347209,1), (31081680,125270432443,1), (31251899,305062841084,0), (31308480,297603420193,1), (31320299,120040157084,0), (31434599,264692819084,1), 
  (31591980,333376513318,1), (31592099,254669440334,1), (31603799,317569845209,0), (31660499,69646756334,0), (31821480,37267142068,0), (32159099,290442533459,1), 
  (32215680,268362804943,1), (32227499,105419849459,1), (32284980,221218361443,0), (32385899,17322744209,0), (32421179,46694700284,0), (32454299,191586343334,1), 
  (32510999,302949537584,0), (32583780,237250829818,0), (32810580,50297534443,1), (32988179,82467793409,1), (32996099,257706079709,1), (33021299,227359436459,0), 
  (33106500,15096218293,0), (33271679,279997481534,0), (33279599,95949484709,1), (33555179,118240886534,1), (33563099,293479172834,1), (33838679,315770574659,1), 
  (33944580,193389906943,1), (34122179,154013979659,1), (34130099,329252265959,1), (34240500,158188590793,1), (34552980,148116823318,0), (34767180,231034359943,0), 
  (34993980,44081064568,1), (35135280,199922384818,1), (35374500,301280963293,1), (35686980,291209195818,0), (35985780,307241664193,1), (36043679,175443272159,0), 
  (36127980,187173437068,1), (36212580,120288368818,0), (36269280,343014757318,1), (36537599,227364374084,1), (36792000,120860145793,0), (36894179,49459770284,0), 
  (36921899,303507489209,0), (37104480,110788378318,1), (37104599,263137467209,1), (37138500,244424211418,1), (37261980,330265809568,0), (37273799,316014493334,1), 
  (37318680,193705914943,1), (37488899,339280582334,0), (37545599,91357493459,0), (37557299,154257898334,0), (37630080,299153834443,1), (37840799,351787586459,0), 
  (37926000,263952518293,0), (38055899,15767392334,0), (38058480,105702624568,1), (38112599,127130586584,1), (38124299,190030991459,0), (38169180,301025194318,0), 
  (38180999,301394185709,1), (38238480,253880750818,0), (38339399,213297080459,0), (38374679,242669036534,1), (38407799,28274396459,1), (38537280,269913219193,1), 
  (38949599,94394132834,0), (38974799,64047489584,1), (39060000,47758607668,0), (39192480,248794997068,1), (39233099,291923820959,0), (39372480,37686840193,1), 
  (39508679,314215222784,0), (39586680,120604376818,0), (39671280,53719308568,1), (39813480,292937364568,0), (39898080,226052296318,0), (40075679,349988315909,1), 
  (40083599,165940319084,1), (40194000,190850980168,0), (40540500,314415045793,1), (40720680,263696749318,1), (40947480,76743453943,1), (41032080,9858385693,0), 
  (41315580,45631478818,0), (41713679,173887920284,1), (41854680,47502838693,1), (41923980,358395193,0), (41924099,28279334084,0), (41958000,133994228293,0), 
  (42166080,152950758193,0), (42207599,225809022209,1), (42222780,16390863568,0), (42280679,209661013409,1), (42449580,188723851318,0), (42491099,64052427209,1), 
  (42564179,47904418409,0), (42591899,301952137334,0), (42594480,318785831443,0), (42648599,54029048459,0), (42745500,153522535168,1), (42774599,261582115334,0), 
  (42847679,245434106534,1), (42988680,190595211193,0), (43058099,99825520334,1), (43158899,337725230459,0), (43215480,3641915818,1), (43227299,152702546459,0), 
  (43341599,297355208459,1), (43442399,175968635459,1), (43498980,39415008943,0), (43499099,287331829709,1), (43510799,350232234584,1), (43567499,102309145709,0), 
  (43583580,331816223818,1), (43625099,135598613459,0), (43728480,102591920818,1), (43850999,299838833834,0), (43879500,296614907668,0), (44066099,323104922834,0), 
  (44077799,26719044584,0), (44134499,138082238834,0), (44292899,49985133584,0), (44406180,10174393693,0), (44417999,335611926959,0), (44490780,302575608568,0), 
  (44611679,276886777784,1), (44619599,92838780959,0), (44644799,62492137709,0), (44701499,173855331959,0), (44717580,115622313193,0), (44895179,115130182784,0), 
  (44984999,12098736959,0), (45186599,128611874084,1), (45325980,70349229568,0), (45360000,203985062668,0), (45470099,326141562209,0), (45540180,153266766193,0), 
  (45624780,86381697943,0), (45745679,348432964034,0), (45766980,325599753943,1), (46279980,65263475818,1), (46459980,213441602068,0), (46494000,347077435168,0), 
  (46674180,296359138693,0), (46758780,229474070443,1), (46777500,23564245168,0), (46985580,42520775068,1), (47281500,7319458918,1), (47413980,208355848318,1), 
  (47593980,356533974568,0), (47628000,130883524543,1), (47877480,33020784568,1), (47892780,13280159818,1), (47950679,208105661534,1), (48176280,49053252943,0), 
  (48403080,221386240693,0), (48444599,260026763459,1), (48545399,138640190459,1), (48547980,351448220818,1), (48602099,250003384709,0), (48699000,186184924543,0), 
  (48728099,98270168459,1), (48801179,82122159659,0), (48885599,88246789709,1), (48942180,223257600568,0), (49011599,295799856584,1), (49045500,309748990168,0), 
  (49084679,279651847784,0), (49169099,285776477834,1), (49180799,348676882709,0), (49295099,134043261584,0), (49310280,192145625443,0), (49395899,12656688584,1), 
  (49520999,298283481959,1), (49578599,331572949709,1), (49679399,210186376709,0), (49736099,321549570959,0), (49962899,48429781709,1), (50019599,159792975959,0), 
  (50179500,93555079543,1), (50246399,245959469834,0), (50281679,275331425909,1), (50359680,42836783068,0), (50573099,288813117209,0), (50586480,215169770818,0), 
  (50671080,148284702568,1), (50848679,311104519034,0), (50856599,127056522209,0), (50967000,113083386418,1), (51099480,314119775818,0), (51313500,236647452043,0), 
  (51415679,346877612159,1), (51493680,185929155568,1), (51707099,1073020334,1), (51720480,358262143318,0), (51990599,198602708459,1), (52101000,256175758918,0), 
  (52627680,329021528068,1), (52854480,142068232693,1), (52939080,75183164443,1), (52995780,297909552943,1), (53367480,241018237693,0), (53547480,29910080818,1), 
  (53581500,163545913918,1), (53831099,60941723459,1), (53846280,45942549193,1), (53904179,44793714659,1), (54114599,258471411584,0), (54187679,242323402784,1), 
  (54356580,254048630068,1), (54398099,96714816584,0), (54498899,334614526709,1), (54555599,86691437834,1), (54782399,172857931709,1), (54895680,255919989943,0), 
  (54964980,208775546443,0), (55038179,116339900909,1), (55065899,11101336709,0), (55179180,291693083068,0), (55190999,296728130084,0), (55263780,224808014818,1), 
  (55349399,208631024834,1), (55532099,168261002834,0), (55632899,46874429834,1), (55635480,167916699568,0), (55916399,244404117959,1), (55973099,355767312209,0), 
  (55984799,59381433959,1), (56041499,170744628209,0), (56098980,351867918943,1), (56133000,126217468918,1), (56199899,82647522959,1), (56268299,256911122084,0), 
  (56397780,8614104193,1), (56539980,247832160193,0), (56624580,180947091943,0), (56835299,292684215209,0), (57052980,346782165193,0), (57093599,161274263459,1), 
  (57232980,135674008318,0), (57369179,183565665284,0), (57377099,358803951584,1), (57758580,324039464443,0), (57944099,35290761584,0), (58054500,288838148293,0), 
  (58366980,278766380818,0), (58401000,53115930793,0), (58581180,2397634318,1), (58665780,294798849193,1), (58807980,174730622068,1), (58949280,330571942318,1), 
  (59176080,143618646943,1), (59320980,273680627068,0), (59472000,108417330793,1), (59574179,43238362784,1), (59715180,145490006818,1), (59784599,256916059709,0), 
  (59857679,240768050909,1), (59941980,317822994568,0), (60068099,95159464709,0), (60141179,79011455909,0), (60310080,286711019443,1), (60634980,205664842693,0), 
  (60708179,114784549034,0), (60792599,120909179084,0), (60918599,328462245959,1), (61019399,207075672959,0), (61076099,318438867209,1), (61087799,22052988959,0), 
  (61132680,324355472443,1), (61144499,133416183209,1), (61302899,45319077959,0), (61359480,137402177068,0), (61359599,156682272209,1), (61427999,330945871334,0), 
  (61444080,70517108818,1), (61485599,4949055959,0), (61586399,242848766084,0), (61588980,200579088943,1), (61654799,57826082084,0), (61711499,169189276334,0), 
  (61740000,35315792668,1), (61869899,81092171084,0), (61872480,236352182068,1), (61926599,192455365334,1), (61938299,255355770209,0), (61983180,72388468693,1), 
  (62086500,158879858293,0), (62188679,307993815284,1), (62266680,108161561818,0), (62505299,291128863334,1), (62578080,213609481318,1), (62763599,159718911584,1), 
  (62788799,129372268334,1), (62874000,178408165168,1), (63006480,20158271443,1), (63220500,301972230793,0), (63330599,195492004709,1), (63606179,217783406534,0), 
  (63712080,356701853818,1), (64320480,311428770193,0), (64534680,35060023693,1), (64638000,121551413293,1), (65129580,176281036318,1), (65142000,105306627043,1), 
  (65274480,306343016443,1), (65488500,228870692668,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1058696914275, 1002784838399, [
  (16200,38368910924,1), (22680,287820688499,0), (38880,382101675299,1), (45360,631553452874,1), (61560,725834439674,0), (68040,975286217249,0), 
  (68159,348807999712,0), (84240,10870289774,1), (90720,260322067349,1), (106920,354603054149,1), (113400,604054831724,1), (129600,698335818524,0), 
  (136080,947787596099,0), (136199,335058689137,0), (152280,1042068582899,0), (158760,232823446199,0), (174960,327104432999,1), (181440,576556210574,1), 
  (197640,670837197374,1), (204120,920288974949,0), (220320,1014569961749,0), (226800,205324825049,1), (226919,1022524217887,1), (243000,299605811849,1), 
  (249480,549057589424,1), (272160,892790353799,1), (288360,987071340599,1), (294840,177826203899,0), (294959,1008774907312,1), (311040,272107190699,1), 
  (317520,521558968274,1), (340200,865291732649,0), (356400,959572719449,0), (362880,150327582749,0), (379080,244608569549,0), (385560,494060347124,0), 
  (385679,637543521787,0), (401760,588341333924,0), (408240,837793111499,0), (424440,932074098299,0), (430920,122828961599,0), (447120,217109948399,0), 
  (453600,466561725974,0), (453719,623794211212,0), (469800,560842712774,1), (476280,810294490349,0), (492480,904575477149,1), (498960,95330340449,0), 
  (515160,189611327249,1), (521640,439063104824,1), (537840,533344091624,1), (544439,252562825687,0), (560520,877076855999,0), (567000,67831719299,1), 
  (583200,162112706099,0), (589680,411564483674,0), (605880,505845470474,1), (612360,755297248049,0), (612479,238813515112,1), (628560,849578234849,0), 
  (635040,40333098149,0), (651240,134614084949,0), (657720,384065862524,0), (673920,478346849324,0), (680400,727798626899,0), (696600,822079613699,0), 
  (703199,926279043862,0), (719280,107115463799,0), (725760,356567241374,1), (741960,450848228174,0), (748440,700300005749,0), (764640,794580992549,0), 
  (771120,1044032770124,0), (771239,912529733287,1), (787320,79616842649,0), (793800,329068620224,0), (810000,423349607024,0), (816480,672801384599,0), 
  (832680,767082371399,0), (839160,1016534148974,0), (855360,52118221499,1), (861840,301569999074,1), (861959,541298347762,0), (878040,395850985874,1), 
  (884520,645302763449,1), (900720,739583750249,1), (907200,989035527824,0), (923400,24619600349,0), (929880,274071377924,1), (929999,527549037187,0), 
  (946080,368352364724,1), (952560,617804142299,0), (968760,712085129099,1), (975240,961536906674,0), (991440,1055817893474,0), (997920,246572756774,0), 
  (1014120,340853743574,0), (1020600,590305521149,1), (1020719,156317651662,1), (1036800,684586507949,0), (1043280,934038285524,1), (1059480,1028319272324,1), 
  (1082160,313355122424,0), (1088640,562806899999,1), (1088759,142568341087,1), (1104840,657087886799,0), (1111320,906539664374,1), (1127520,1000820651174,1), 
  (1134000,191575514474,1), (1156680,535308278849,0), (1172880,629589265649,0), (1179360,879041043224,1), (1179479,830033869837,0), (1195560,973322030024,1), 
  (1202040,164076893324,0), (1218240,258357880124,0), (1224720,507809657699,1), (1240920,602090644499,0), (1247400,851542422074,1), (1247519,816284559262,0), 
  (1263600,945823408874,1), (1270080,136578272174,0), (1286280,230859258974,0), (1292760,480311036549,0), (1308960,574592023349,1), (1315440,824043800924,1), 
  (1331640,918324787724,0), (1338120,109079651024,0), (1338239,445053173737,0), (1354320,203360637824,1), (1360800,452812415399,1), (1377000,547093402199,0), 
  (1383480,796545179774,0), (1399680,890826166574,1), (1406160,81581029874,1), (1406279,431303863162,0), (1422360,175862016674,0), (1428840,425313794249,0), 
  (1445040,519594781049,0), (1451520,769046558624,1), (1467720,863327545424,1), (1474200,54082408724,0), (1490400,148363395524,0), (1496880,397815173099,1), 
  (1496999,60072477637,0), (1513080,492096159899,0), (1519560,741547937474,0), (1535760,835828924274,0), (1542240,26583787574,0), (1558440,120864774374,0), 
  (1564920,370316551949,1), (1565039,46323167062,0), (1581120,464597538749,1), (1603800,808330303124,1), (1610280,1057782080699,1), (1632960,342817930799,0), 
  (1649160,437098917599,1), (1655640,686550695174,1), (1655759,733788695812,1), (1671840,780831681974,1), (1678320,1030283459549,0), (1701000,315319309649,0), 
  (1717200,409600296449,0), (1723799,720039385237,0), (1739880,753333060824,1), (1746360,1002784838399,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 33611377024, [
  (826319,493356961787,1), (1069200,388498236274,1), (1803179,915141727112,1), (2211419,61813474412,0), (2551500,145596712024,0), (3402000,182925157024,1), 
  (3620700,500483571274,1), (3742200,197856535024,1), (3742319,95409074912,0), (4471200,537812016274,1), (4762919,117806141912,0), (5929319,605342296787,1), 
  (5953500,294910492024,0), (6172200,612468906274,0), (6293700,309841870024,0), (6293819,151401742412,0), (6906179,1027127062112,0), (7314419,173798809412,1), 
  (7460219,638937897287,1), (7654500,369567382024,1), (8505000,406895827024,1), (8723700,724454241274,0), (8845319,207394409912,0), (9457679,5260880237,0), 
  (9695700,459155650024,0), (9865919,229791476912,0), (10011719,694930564787,1), (10206000,481552717024,1), (11056500,518881162024,0), (11275200,836439576274,0), 
  (11396700,533812540024,1), (11396819,263387077412,0), (11542619,728526165287,1), (12009179,61253547737,0), (12125700,873768021274,1), (12247200,571140985024,1), 
  (12563219,750923232287,1), (13826700,948424911274,0), (13948200,645797875024,1), (13948319,319379744912,0), (14094119,784518832787,1), (14677200,985753356274,1), 
  (16378200,1060410246274,1), (16499819,375372412412,1), (16645619,840511500287,0), (17112179,173238882737,0), (17228700,19879841899,1), (17350200,795111655024,0), 
  (18686819,885305634287,1), (18929700,94536731899,1), (19051200,869768545024,0), (19051319,431365079912,0), (19901700,907096990024,0), (21238319,941298301787,0), 
  (21481200,206522066899,0), (21602700,981753880024,1), (21602819,487357747412,1), (22215179,285224217737,1), (22623419,509754814412,1), (22963500,1041479392024,1), 
  (23814000,948987649,0), (24032700,318507401899,1), (24154319,543350414912,1), (25320719,1030886569787,1), (25515000,75605877649,1), (26705700,127865700649,0), 
  (26705819,599343082412,0), (26851619,1064482170287,1), (27318179,397209552737,0), (27434700,467821181899,0), (27556200,165194145649,1), (28066500,187591212649,1), 
  (28892819,31417454912,1), (28917000,224919657649,0), (29135700,542478071899,0), (29257319,655335749912,1), (29986200,579806516899,1), (30277919,677732816912,0), 
  (30423719,65013055412,1), (31444319,87410122412,1), (31687200,654463406899,1), (31808700,351836370649,1), (33169500,411561882649,0), (34238700,766448741899,1), 
  (34360319,767321084912,0), (34506119,154601323412,1), (34972679,565187555237,1), (35380919,789718151912,0), (36547319,199395457412,0), (36790200,878434076899,0), 
  (36911819,823313752412,1), (37057619,210593990912,1), (37524179,621180222737,0), (37762200,613135485649,0), (38078219,232991057912,1), (38272500,635532552649,1), 
  (39098819,255388124912,1), (39341700,990419411899,1), (39463319,879306419912,0), (39609119,266586658412,1), (40075679,677172890237,0), (40483919,901703486912,0), 
  (40629719,288983725412,0), (41650319,311380792412,0), (41893200,24545897524,1), (42014700,799777710649,0), (42160619,322579325912,1), (42627179,733165557737,1), 
  (43181219,344976392912,0), (44444700,136531232524,0), (44566200,911763045649,0), (44566319,991291754912,0), (44712119,378571993412,0), (45295200,173859677524,1), 
  (45586919,1013688821912,0), (46753319,423366127412,0), (46777500,1008817002649,0), (46996200,248516567524,1), (47117819,1047284422412,0), (47263619,434564660912,1), 
  (47730179,845150892737,1), (47968200,1061076825649,1), (48138419,1069681489412,0), (49304819,479358794912,0), (49669200,57874866274,1), (49669319,25418240537,0), 
  (50281679,901143560237,0), (50689919,47815307537,1), (50835719,512954395412,1), (51030000,117600378274,1), (52099200,472487237524,0), (52220700,169860201274,0), 
  (52949700,509815682524,1), (53071200,207188646274,1), (53241419,103807975037,0), (53387219,568947062912,1), (54772200,281845536274,1), (54772319,137403575537,0), 
  (55938719,624939730412,0), (56133000,341571048274,1), (56959319,647336797412,0), (57202200,696457907524,1), (57323700,393830871274,0), (57469619,658535330912,0), 
  (57936179,1069121562737,1), (58052700,733786352524,1), (58174200,431159316274,0), (58344419,215793310037,1), (58490219,680932397912,1), (59510819,703329464912,0), 
  (59535000,490884828274,1), (59753700,808443242524,1), (59875200,505816206274,1), (59875319,249388910537,0), (60021119,714527998412,0), (60725700,543144651274,1), 
  (60895919,271785977537,1), (61041719,736925065412,0), (61236000,565541718274,0), (62305200,920428577524,0), (62426700,617801541274,1), (63039179,103248048362,1), 
  (63277200,655129986274,1), (63447419,327778645037,0), (63787500,677527053274,1), (64638000,714855498274,0), (64978319,361374245537,1), (65124119,826513333412,0), 
  (65590679,159240715862,1), (65707200,1069742357524,0), (65828700,767115321274,0), (66339000,789512388274,1), (67408200,66540398149,1), (67529700,841772211274,0), 
  (68142179,215233383362,1), (68696219,904903067912,0), (68890500,901497723274,0), (69959700,178525733149,0), (70081200,953757546274,1), (70081319,473359580537,1), 
  (70227119,938498668412,1), (70693679,271226050862,0), (70810200,215854178149,0), (71247719,960895735412,0), (72511200,290511068149,1), (72632700,1065742881274,0), 
  (72778619,994491335912,1), (73245179,327218718362,0), (73361700,327839513149,1), (74819819,1039285469912,0), (75062700,402496403149,1), (75184200,99869366899,0), 
  (75184319,585344915537,1), (75913200,439824848149,0), (76204919,607741982537,1), (76350719,1072881070412,1), (77371319,17419288037,0), (77735700,211854701899,1), 
  (77735819,641337583037,1), (77881619,28617821537,1), (78348179,439204053362,1), (78586200,249183146899,0), (78756419,663734650037,0), (79096500,271580213899,0), 
  (79947000,308908658899,0), (80165700,626467073149,1), (80287200,323840036899,0), (80287319,697330250537,1), (80899679,495196720862,1), (81137700,361168481899,1), 
  (81307919,719727317537,0), (82717200,738452408149,1), (82984619,140603156537,0), (83451179,551189388362,1), (83567700,775780853149,0), (83859419,775719985037,1), 
  (84005219,163000223537,0), (84199500,495550883899,1), (85025819,185397290537,0), (85268700,850437743149,1), (85390200,547810706899,1), (85390319,809315585537,1), 
  (86002679,607182055862,0), (86240700,585139151899,1), (86410919,831712652537,0), (87577319,241389958037,1), (87820200,962423078149,0), (87941700,659796041899,0), 
  (87941819,865308253037,0), (88670700,999751523149,0), (88792200,697124486899,1), (89108219,274985558537,1), (89302500,719521553899,1), (90153000,756849998899,1), 
  (90371700,1074408413149,0), (90493200,771781376899,0), (90493319,921300920537,0), (91105679,719167390862,1), (91343700,809109821899,1), (91513919,943697987537,0), 
  (91659719,330978226037,0), (92680319,353375293037,1), (92704500,868835333899,0), (93044700,883766711899,0), (93044819,977293588037,0), (93190619,364573826537,0), 
  (94211219,386970893537,0), (95231819,409367960537,0), (95474700,220520233774,0), (95596200,995752046899,0), (95742119,420566494037,0), (96208679,831152725862,1), 
  (96446700,1033080491899,1), (96616919,1055683322537,0), (97807500,14947154524,1), (98147700,29878532524,0), (98293619,476559161537,1), (98876700,369834013774,0), 
  (99168419,33817140662,0), (99314219,498956228537,0), (100359000,126932489524,1), (100577700,444490903774,1), (100699319,67412741162,1), (101428200,481819348774,0), 
  (101719919,89809808162,1), (101865719,554948896037,1), (102060000,201589379524,0), (102910500,238917824524,1), (103129200,556476238774,1), (103250700,253849202524,1), 
  (103396619,588544496537,0), (103979700,593804683774,0), (104101200,291177647524,0), (104417219,610941563537,0), (105437819,633338630537,1), (105680700,668461573774,0), 
  (106531200,705790018774,0), (106652700,403162982524,1), (106822919,201795143162,0), (106968719,666934231037,1), (107163000,425560049524,1), (107989319,689331298037,1), 
  (108232200,780446908774,1), (108353700,477819872524,0), (108499619,700529831537,1), (108966179,33257213987,0), (109714500,537545384524,0), (110565000,574873829524,1), 
  (110783700,892432243774,0), (110905200,589805207524,1), (110905319,291383411162,0), (111051119,756522499037,1), (111517679,89249881487,1), (111634200,929760688774,1), 
  (111755700,627133652524,1), (111925919,313780478162,1), (112266000,649530719524,1), (113092319,801316633037,1), (113335200,1004417578774,0), (113456700,701790542524,1), 
  (114069179,145242548987,0), (114477419,369773145662,0), (115668000,798844499524,1), (115886700,38544064399,0), (116008200,813775877524,1), (116008319,403368746162,1), 
  (116154119,868507834037,1), (116620679,201235216487,0), (116737200,75872509399,1), (116858700,851104322524,1), (118219500,910829834524,1), (118559700,925761212524,0), 
  (119288700,187857844399,0), (119410200,963089657524,1), (119726219,946897568537,0), (119920500,985486724524,1), (120746819,969294635537,1), (120771000,1022815169524,0), 
  (120989700,262514734399,0), (121111200,1037746547524,1), (121111319,515354081162,1), (121723679,313220551487,1), (121961700,1075074992524,0), (123541200,374500069399,1), 
  (123662700,71873033149,0), (123662819,571346748662,1), (124275179,369213218987,0), (125023500,131598545149,1), (126092700,486485404399,1), (126214200,183858368149,1), 
  (126214319,627339416162,1), (126360119,14619654662,1), (126826679,425205886487,1), (126943200,523813849399,1), (127064700,221186813149,1), (128401319,59413788662,0), 
  (128644200,598470739399,0), (128765700,295843703149,1), (128765819,683332083662,0), (129494700,635799184399,1), (129616200,333172148149,1), (129786419,705729150662,0), 
  (130126500,355569215149,1), (131317200,407829038149,0), (131317319,739324751162,1), (133528500,504882995149,0), (133868700,519814373149,0), (133868819,795317418662,0), 
  (134014619,182597657162,1), (134719200,557142818149,1), (136420319,851310086162,0), (137032679,649176556487,0), (137586719,260987391662,0), (138607319,283384458662,1), 
  (138850200,1046412079399,0), (138971700,743785043149,0), (138971819,907302753662,1), (139584179,705169223987,1), (139700700,5881675024,0), (139822200,781113488149,1), 
  (140138219,316980059162,0), (140332500,803510555149,1), (141158819,339377126162,1), (141401700,80538565024,1), (141523200,855770378149,1), (141523319,963295421162,0), 
  (141669119,350575659662,0), (142252200,117867010024,1), (142373700,893098823149,1), (142543919,985692488162,0), (142689719,372972726662,0), (143710319,395369793662,1), 
  (143734500,952824335149,1), (144074819,1019288088662,0), (144220619,406568327162,0), (144687179,817154558987,0), (144803700,229852345024,0), (144925200,1005084158149,0), 
  (145095419,1041685155662,0), (145241219,428965394162,0), (145435500,1027481225149,0), (146261819,451362461162,0), (146286000,1064809670149,0), (146504700,304509235024,0), 
  (146626200,1882198774,1), (146626319,1075280756162,0), (146772119,462560994662,0), (147238679,873147226487,1), (147476700,39210643774,0), (147646919,19818973787,1), 
  (147987000,61607710774,0), (149056200,416494570024,1), (149177819,53414574287,0), (149790179,929139893987,1), (150198419,75811641287,1), (150344219,540950729162,1), 
  (151607700,528479905024,1), (151729200,225852868774,0), (151729319,109407241787,0), (151875119,574546329662,0), (152341679,985132561487,0), (152749919,131804308787,0), 
  (152895719,596943396662,0), (153916319,619340463662,0), (153940500,322906825774,1), (154280700,337838203774,1), (154426619,630538997162,0), (154893179,1041125228987,1), 
  (155009700,677793685024,1), (155131200,375166648774,1), (155447219,652936064162,1), (155641500,397563715774,0), (156710700,752450575024,1), (156832319,221392576787,1), 
  (156978119,686531664662,1), (157561200,789779020024,1), (159019319,731325798662,0), (159262200,864435910024,0), (159383700,561808873774,1), (159383819,277385244287,0), 
  (160112700,901764355024,1), (160234200,599137318774,0), (160404419,299782311287,0), (161570819,787318466162,1), (161813700,976421245024,1), (161935319,333377911787,0), 
  (162955919,355774978787,0), (163296000,733519720774,0), (164122319,843311133662,1), (164146500,770848165774,1), (164365200,10547730649,0), (164486700,785779543774,1), 
  (164486819,389370579287,1), (165099179,187237049612,0), (165215700,47876175649,0), (165337200,823107988774,1), (165507419,411767646287,0), (166673819,899303801162,1), 
  (166698000,882833500774,0), (166916700,122533065649,1), (167038200,897764878774,1), (167038319,445363246787,0), (167650679,243229717112,0), (167888700,935093323774,1), 
  (168204719,932899401662,0), (169468200,234518400649,0), (169589819,501355914287,1), (169735619,966495002162,1), (170202179,299222384612,0), (170610419,523752981287,1), 
  (172019700,346503735649,0), (172141319,557348581787,0), (172287119,1022487669662,1), (172753679,355215052112,0), (173161919,579745648787,0), (173307719,1044884736662,0), 
  (173502000,103602211399,1), (174352500,140930656399,0), (174571200,458489070649,0), (174692700,155862034399,0), (174692819,613341249287,1), (174838619,621487787,0), 
  (175305179,411207719612,1), (175421700,495817515649,0), (175713419,635738316287,1), (175859219,23018554787,1), (176053500,215587546399,1), (177122700,570474405649,1), 
  (177244200,267847369399,0), (177390119,56614155287,1), (177973200,607802850649,1), (178264919,691730983787,1), (178605000,327572881399,0), (179431319,101408289287,1), 
  (179674200,682459740649,1), (179795700,379832704399,0), (179941619,112606822787,1), (180408179,523193054612,1), (180524700,719788185649,0), (180816419,747723651287,1), 
  (180962219,135003889787,1), (182007000,476886661399,1), (182225700,794445075649,0), (182347200,491818039399,1), (182347319,781319251787,0), (182493119,168599490287,1), 
  (182959679,579185722112,1), (183076200,831773520649,1), (184534319,213393624287,0), (184898700,603803374399,1), (184898819,837311919287,1), (185044619,224592157787,0), 
  (185749200,641131819399,0), (185919419,859708986287,0), (186065219,246989224787,1), (187328700,1018415745649,1), (187450200,715788709399,0), (188300700,753117154399,0), 
  (188616719,302981892287,0), (188811000,775514221399,0), (189637319,325378959287,0), (189880200,52542231274,0), (190001700,827774044399,1), (190147619,336577492787,0), 
  (190614179,747163724612,1), (190730700,89870676274,0), (191022419,971694321287,0), (192213000,924828001399,0), (192431700,164527566274,1), (192553200,939759379399,0), 
  (193165679,803156392112,0), (193573919,1027686988787,0), (193719719,414967227287,1), (195104819,1061282589287,0), (195955200,11214310024,1), (196465500,33611377024,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 3210344967376, [
  (108659,956404144238,0), (351659,1017729446738,1), (2603459,1586010583238,0), (2846340,982272299401,0), (3113759,1714793718488,0), (4944359,2176777663988,1), 
  (5454659,2305560799238,1), (5772179,1738977218213,0), (10047359,231032468363,1), (10314659,298490301113,1), (13319759,1056879875363,1), (13959540,2280057903901,0), 
  (14129640,2365913327401,0), (20253359,2806695173363,1), (20480159,2863932122363,0), (20706840,296362122526,1), (24278940,2099326016026,0), (26433540,1031110348276,0), 
  (31820040,1594147727026,1), (31990140,1680003150526,0), (32421179,1997165629463,1), (33221459,2845845601988,0), (35721000,1838524613626,1), (35789159,260273083613,1), 
  (38381159,914409643613,1), (38567340,2844028493776,0), (40892159,1548104436113,1), (43727159,2263566298613,0), (44294040,345200171401,0), (45643500,2535322253626,0), 
  (45995159,2835935788613,1), (46278540,2424705628276,0), (46489259,2960630570363,0), (47730179,2627083138838,0), (48319859,189037967738,1), (48830159,317821102988,0), 
  (49680540,908237550151,0), (49850640,994092973651,0), (52833179,681337943213,0), (53581500,1152614436751,0), (53690159,1544327152988,0), (54250679,1039068874463,0), 
  (56427840,2158118316901,1), (57936179,1969169295713,0), (58525859,2764700672738,1), (58793159,2832158505488,0), (59036159,2893483807988,1), (59353679,2326900226963,1), 
  (59999940,727505662276,1), (61798259,356971531613,0), (62154540,2892866542651,1), (63504000,1849412076751,0), (63896159,886413309863,1), (66901259,1644802884113,0), 
  (67711140,308182796776,0), (68731859,2106786829613,1), (73834859,161041633988,1), (74288340,1472208140026,0), (76596959,858105905738,0), (77107259,986889040988,1), 
  (77860440,41595485401,0), (79164659,1506109935488,1), (80015040,2206956365776,0), (81364500,1163501899876,1), (84267659,2793941287988,1), (85401540,2769993744526,0), 
  (86802959,200192062613,1), (87420179,2942819569463,0), (89370659,848196092363,0), (91962659,1502332652363,0), (92148840,786297963151,0), (92205659,1563657954863,0), 
  (92523179,997074373838,0), (94473659,2136027444863,1), (95720940,2589261856651,1), (96208679,1927174795088,0), (97065659,2790164004863,1), (97308659,2851489307363,0), 
  (97875540,1521046188901,1), (99225000,477591723001,1), (100070759,314977030988,0), (102411659,905744111738,1), (103262040,2084083567651,0), (103432140,2169938991151,1), 
  (104679659,1478113601738,1), (105173759,1602808383488,0), (106414679,1269260951963,1), (110276759,2890639735988,0), (112374659,186504966113,0), (113581440,1903351679776,1), 
  (115379759,944894540363,0), (115736040,835136012026,1), (117085500,3025258094251,1), (117210359,1406878485863,1), (117477659,1474336318613,0), (117720540,2914641468901,1), 
  (121122540,1398173390776,0), (121292640,1484028814276,1), (122313359,2694709838363,1), (125585759,286980697238,1), (127416359,748964642738,1), (127643159,806201591738,1), 
  (127869840,2648054157526,1), (130178459,1446028914488,1), (131441940,1217441502901,1), (132746159,2094032944238,1), (133596540,149225835151,0), (134481179,1885180294463,0), 
  (135581040,2228731292026,1), (137849159,148287748613,1), (139153140,798118637401,1), (140384459,788115071363,0), (140684159,863749611113,1), (145730340,1962143980651,0), 
  (150379859,77052632738,1), (150647159,144510465488,1), (151457040,2696892206401,0), (152806500,1653437740501,1), (153158159,778205257988,0), (153441540,1542821115151,1), 
  (156310679,927083539463,0), (157013640,112208460526,0), (158755259,2190731392238,1), (160585859,2652715337738,0), (160744500,270729923626,0), (160853159,2720173170488,0), 
  (161413679,2214914891963,1), (163347959,116203061363,0), (163590840,1276233803776,1), (165688859,706970142113,0), (166199159,835753277363,1), (166516679,269169696338,0), 
  (167162940,3079197697276,1), (168961259,1532817549113,0), (169317540,2010982029526,1), (170667000,967527563626,1), (170791859,1994801494613,1), (171059159,2062259327363,1), 
  (171302040,856910938276,0), (174064259,2820648901613,0), (174704040,2574019408276,0), (174874140,2659874831776,0), (175894859,49056298988,1), (178605000,2818396294876,0), 
  (178656959,746120570738,0), (181451340,590323626901,1), (186327659,2681955952988,0), (188062679,2473103303213,1), (188527500,281617386751,0), (189162540,171000761401,1), 
  (192564540,1888109231401,1), (193165679,527358107588,1), (193965959,1376038080113,1), (196465500,2132486118001,1), (198268679,1815189460088,1), (199125659,2678178669863,1), 
  (199368659,2739503972363,0), (199686179,2172920391338,0), (201636659,78296914238,1), (202883940,1707377343526,0), (204228659,732433474238,0), (204789179,227175195713,1), 
  (205038540,639161675776,0), (206388000,2829283758001,0), (207023040,2718667132651,0), (207233759,1490823048488,0), (208474679,1157275616963,0), (209064359,1952806993988,0), 
  (210425040,1202199054526,0), (212336759,2778654400988,1), (214167359,7061798363,1), (214326000,1446575941126,1), (214434659,74519631113,0), (217172340,2452079821276,1), 
  (218680679,499361773838,0), (219270359,1294893150863,0), (219780659,1423676286113,0), (220098179,857092705088,1), (220744440,1021467166651,0), (222032459,1991957422613,0), 
  (222542759,2120740557863,0), (222899040,3186828047026,1), (224640659,2650182336113,0), (224883540,2032756955776,1), (228455640,602144301151,1), (229476359,636979307738,0), 
  (232186500,760665764251,0), (232238459,1334043579488,0), (234806159,1982047609238,0), (235032840,1766169644401,1), (237341459,2621874931988,1), (237851759,2750658067238,0), 
  (238604940,335556989776,0), (240759540,2500917870151,0), (241644179,3061026311963,1), (242109000,1457463404251,0), (242444459,676129736363,1), (242744040,1346846778901,1), 
  (246316140,3149810672401,0), (246747179,1115281116338,1), (247547459,1963961088863,1), (247847159,2039595628613,1), (250047000,74755587376,0), (250115159,2611965118613,0), 
  (252707159,32525130488,0), (256465440,2883223361026,0), (257542859,1252898650238,0), (257810159,1320356482988,1), (258053159,1381681785488,1), (258620040,1815007693276,0), 
  (259969500,771553227376,1), (260321159,1954051275488,1), (262056179,1745198625713,1), (262645859,2540730002738,0), (262913159,2608187835488,0), (263156159,2669513137988,1), 
  (264006540,2378045072026,1), (264176640,2463900495526,0), (265424159,8306079863,1), (267159179,3033029978213,0), (267907500,2622421958626,0), (268016159,662442639863,1), 
  (268576679,157184361338,1), (270510959,1292049078863,0), (270753840,394349290651,1), (271021259,1420832214113,0), (272262179,1087284782588,0), (272851859,1882816159613,0), 
  (276124259,2708663566613,1), (276480540,1129097516401,1), (277830000,85643050501,1), (277954859,3170647512113,1), (278222159,4528796738,0), (278465040,3208602973276,0), 
  (280716959,634135235738,1), (281867040,1692134895151,0), (282037140,1777990318651,1), (285768000,1936511781751,0), (285819959,1921966588238,0), (286330259,2050749723488,0), 
  (288160859,2512733668988,0), (288614340,2942015661901,0), (291433259,105004527863,0), (292186440,1511403007276,1), (293490659,624225422363,1), (296025959,1264052745113,1), 
  (296325540,2522692796401,0), (298593659,1912056774863,0), (299727540,1006224718276,1), (299897640,1092080141776,1), (301428659,2627518637363,1), (303628500,1250601604876,1), 
  (303696659,3199888127363,1), (305431679,2991035477588,1), (306474840,2256105485026,1), (306849179,115189860713,1), (310046940,825492830401,0), (311124359,1840821658988,0), 
  (311391659,1908279491738,0), (311952179,1403021213213,0), (312201540,2990853710776,0), (313551000,1947399244876,1), (314396759,2666669065988,1), (316227359,3128653011488,1), 
  (316494659,3196110844238,1), (316737659,23859598613,1), (317055179,2690852565713,0), (320740679,387376438838,0), (321840659,1311690951113,1), (322158179,745107370088,1), 
  (324335340,1570195308151,1), (326433359,2470739168363,0), (326943659,2599522303613,1), (327907440,139582653526,0), (331536359,524993972738,1), (334298459,1222058244488,1), 
  (335448540,2867980912651,0), (335618640,2953836336151,0), (339401459,2509889596988,0), (339911759,2638672732238,0), (341742359,3100656677738,1), (341969159,3157893626738,1), 
  (342195840,884285131276,1), (344504459,564144401363,0), (345767940,2687249024776,0), (347922540,1619033357026,0), (348807179,1003295781338,0), (349272000,575578891126,0), 
  (349607459,1851975753863,0), (349907040,464962265776,1), (353309040,2182070735776,0), (353479140,2267926159276,0), (354710459,3139807106363,0), (355010159,3215441646113,0), 
  (357210000,2426447622376,1), (359013179,345381938213,1), (360430679,703112869463,0), (363628440,2001338847901,1), (364116179,1633213290713,0), (364705859,2428744667738,0), 
  (365216159,2557527802988,1), (365783040,933123180151,1), (367484159,3129897292988,0), (369219179,2921044643213,0), (369808859,482999472113,1), (371169540,1496160558901,1), 
  (371339640,1582015982401,0), (374911859,1770830824613,0), (375070500,1740537445501,1), (375739679,1333030378838,1), (377916840,2746041325651,1), (378184259,2596678231613,1), 
  (379425179,2263130800088,0), (381488940,1315428671026,0), (382776959,522149900738,0), (383643540,247213003276,1), (384993000,2437335085501,0), (385628040,2326718460151,0), 
  (387879959,1809981253238,0), (388390259,1938764388488,1), (389030040,810250382026,0), (389200140,896105805526,0), (392931000,1054627268626,1), (392982959,3097812605738,0), 
  (393493259,3226595740988,1), (395777340,2060131148776,1), (398596259,1280850545363,1), (399349440,629518494151,1), (401504040,2794879374526,1), (402853500,1751424908626,0), 
  (403188959,2439898762613,1), (403488540,1640808283276,1), (406890540,124340205151,0), (407060640,210195628651,1), (408291959,494153566988,1), (413637840,1374220971901,1), 
  (413694659,1857619459238,1), (415962659,2429988949238,0), (417209940,3177184865401,0), (417697679,2221136299463,1), (420714000,1065514731751,0), (421349040,954898106401,0), 
  (422800679,275391103838,0), (423657659,1138380313613,1), (423900659,1199705616113,1), (424751040,2672006576401,1), (424921140,2757861999901,0), (426168659,1772075106113,0), 
  (426662759,1896769887863,1), (428652000,2916383463001,1), (428760659,2426211666113,1), (429003659,2487536968613,1), (431255459,3055818105113,1), (431498340,688310795026,0), 
  (433006679,2851053808838,1), (433596359,413008637738,0), (433863659,480466470488,0), (436868759,1238856044738,0), (437225040,1423059020776,1), (438574500,379604554876,1), 
  (439209540,268987929526,0), (441461459,2397904261988,0), (442611540,1986096399526,1), (442781640,2071951823026,1), (446512500,2230473286126,0), (446564459,452159066363,0), 
  (447074759,580942201613,0), (448905359,1042926147113,0), (449132159,1100163096113,0), (449358840,2400618151,0), (451667459,1739990418863,0), (452930940,1805364511651,1), 
  (455970179,2179141798838,1), (456435000,2927270926126,0), (457070040,2816654300776,1), (459338159,442249252988,0), (461073179,233396603213,0), (464373000,1544563109251,1), 
  (464441159,1730080605488,0), (466176179,1521227955713,1), (467219340,2550066989401,1), (467276159,2445542467988,1), (467593679,1878958886963,1), (469544159,3017911957988,1), 
  (470791440,1119454334776,1), (472136159,438471969863,0), (472696679,3166790239463,1), (474295500,2241360749251,1), (474930540,2130744123901,1), (475141259,1196861544113,0), 
  (476971859,1658845489613,1), (477482159,1787628624863,1), (477799679,1221045043838,1), (478332540,614276045776,0), (478502640,700131469276,1), (480244259,2484692896613,0), 
  (482074859,2946676842113,1), (482233500,858652932376,1), (482342159,3014134674863,0), (482585159,3075459977363,0), (482902679,2508876396338,1), (484836959,410164565738,0), 
  (485079840,1864156812526,1), (485347259,538947700988,0), (487177859,1000931646488,0), (487688159,1129714781738,0), (488651940,433544157901,0), (489939959,1697995918238,1), 
  (490450259,1826779053488,0), (490806540,2598905038276,0), (492548159,2356220831738,1), (495553259,3114610405988,1), (496193040,3161942417026,1), (496363140,14221292401,1), 
  (497383859,343017803363,0), (500145959,1040082075113,0), (502713659,1688086104863,1), (505248959,2327913427613,0), (507816659,2975917457363,1), (508667040,1912994861401,0), 
  (510651540,758923770151,0), (514053540,2476032240151,0), (517954500,2720409126751,1), (520800840,492336458776,0), (521175179,2466881895713,1), (523125659,372258418613,1), 
  (524860679,163405768838,0), (525450359,958937145863,1), (525717659,1026394978613,0), (526527540,1227084684526,1), (527877000,183630218626,1), (528512040,73013593276,0), 
  (528722759,1784784552863,0), (529963679,1451237121338,0), (530820659,2314226331113,0), (531381179,1808968052588,0), (531914040,1790122063276,0), (532084140,1875977486776,0), 
  (533331659,2947921123613,0), (533825759,3072615905363,0), (535066679,2739068473838,0), (535815000,2034498949876,1), (535923659,368481135488,0), (536166659,429806437988,0), 
  (536484179,3096799405088,0), (538661340,3040002830026,1), (538928759,1126870709738,0), (540759359,1588854655238,1), (541026659,1656312487988,0), (542233440,1609390175401,0), 
  (543521459,2285918926988,1), (544388040,541174507651,1), (545862359,2876686007738,0), (546372540,2620679964526,0), (548624459,340173731363,0), (549774540,1104211886401,0), 
  (549944640,1190067309901,0), (553675500,1348588773001,0), (556068359,2218772164613,0), (556295159,2276009113613,1), (556521840,2354092653151,1), (560093940,923479998526,0), 
  (562248540,3088840878901,0), (563133179,121411268213,0), (564233040,1934769787651,0), (566501159,1618095270488,0), (567635040,418301709526,1), (569036459,2257922593238,1), 
  (569336159,2333557132988,0), (569653679,1766973551963,0), (576707159,960181427363,1), (577954440,237569821651,0), (579031859,1546860154613,0), (579299159,1614317987363,1), 
  (579859679,1109059708838,1), (580109040,2402930702026,0), (581458500,1359476236126,0), (581810159,2248012779863,0), (582093540,1248859610776,1), (584134859,2834691507113,1), 
  (584402159,2902149339863,0), (584962679,2396891061338,0), (585495540,2965968080776,1), (585665640,3051823504276,1), (587407259,426962365988,0), (589396500,3210344967376,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 725666222374, [
  (691859,1539486750887,1), (1655759,277474239512,0), (1898640,2860595532349,0), (3640259,3195314357012,1), (4354679,624131065412,0), (7001640,2622626695474,1), 
  (7836059,1696266219887,1), (8788500,854760427999,1), (8799959,434253708512,0), (10206000,249728548624,1), (12292679,2594761891037,1), (13891500,616791591124,0), 
  (17207640,2146689021724,0), (18552359,1931435423387,1), (20536740,5102805724,1), (21500759,353686481387,0), (24619140,1108158355474,0), (25696559,2088214892387,0), 
  (25939440,2170641440599,1), (26660459,826202381012,0), (30618000,2531429749249,0), (31042440,1932672603724,0), (34825140,632220681724,1), (36145440,1694703766849,1), 
  (36412859,2323384095887,0), (37376759,1061371584512,1), (37660140,2655733471099,0), (39361259,745635153887,0), (40075679,1408028410412,0), (40948740,2286804006349,1), 
  (41248440,1456734929974,1), (43557059,2480163564887,1), (44520959,1218151053512,0), (45031140,156283007974,1), (46051740,2048835169474,0), (46351440,1218766093099,1), 
  (46732259,34839347012,0), (48013679,145082687912,1), (50134140,3151890719224,0), (50377140,2216679856099,1), (51154740,1810866332599,0), (53581500,3077358257374,1), 
  (55237259,1453320257012,1), (57221759,1137583826387,0), (57267000,210844751749,0), (57936179,1799977082912,0), (58684500,2839389420499,1), (61417559,2872112237387,0), 
  (63175140,1465889286724,0), (64592759,426788019512,1), (65686140,1502773345474,0), (65874179,537031360412,0), (70335540,423670214599,0), (70789140,1264804508599,0), 
  (72133859,3107281440887,1), (72576000,2730514789249,1), (73097759,1845268929512,0), (75082259,1529532498887,1), (75796679,2191925755412,1), (78200640,226273842349,1), 
  (79221240,2118826003849,1), (80241959,2002048398512,0), (80541540,3181309088974,1), (82453259,818736692012,0), (83734679,928980032912,0), (84199500,1649545236124,0), 
  (84324240,1880857166974,0), (84623940,1050788090599,0), (85644540,2943340252099,1), (86138640,2011817794849,0), (88406640,2983912716724,0), (89427240,1642888330099,0), 
  (89994359,265653565262,1), (90747540,2705371415224,1), (90958259,2237217602012,0), (92942759,1921481171387,1), (93509640,2745943879849,0), (93657179,2583874427912,0), 
  (94530240,1404919493224,1), (95850540,2467402578349,0), (96344640,1535880121099,0), (98102459,2393997071012,0), (98612640,2507975042974,0), (100313759,1210685364512,1), 
  (100953540,2229433741474,1), (101595179,1320928705412,1), (103958640,1334795342974,0), (107163000,2195473744249,1), (108818759,2629166274512,1), (109061640,1096826506099,1), 
  (110803259,2313429843887,0), (110848500,2562536786749,1), (111517679,2975823100412,0), (111653640,821973610474,0), (112266000,1957504907374,1), (114164640,858857669224,0), 
  (114999059,814381706762,0), (115951500,2324567949874,0), (116756640,584004773599,1), (117369000,1719536070499,1), (118174259,1602634037012,1), (119455679,1712877377912,1), 
  (122472000,1481567233624,0), (123917040,2775362249599,0), (124370640,382919995474,1), (125715359,1049550910262,0), (126157500,1848630276124,1), (126679259,3021114947012,1), 
  (127575000,1243598396749,0), (127999440,644841251224,1), (128663759,2705378516387,0), (129020040,2537393412724,1), (132859559,1206330379262,1), (133823459,3177894416012,1), 
  (134123040,2299424575849,1), (136885140,2339997040474,0), (137316179,2104826050412,1), (137781000,767660722999,0), (138205440,168903577474,0), (139226040,2061455738974,1), 
  (143008740,761003816974,0), (143308440,3164511288724,1), (143575859,1441499582762,1), (144329040,1823486902099,1), (144539759,179487071387,1), (146524259,3097327188887,1), 
  (148411440,2926542451849,0), (150720059,1598279051762,0), (151683959,336266540387,0), (153214740,285066143224,0), (153514440,2688573614974,1), (157540140,452910829849,1), 
  (161436359,1833448255262,1), (162400259,571435743887,1), (164430000,1680652273624,1), (165235140,3173665645474,1), (165847500,1075620394249,0), (167746140,3210549704224,1), 
  (168580559,1990227724262,0), (170338140,2935696808599,1), (171755759,2778480054512,0), (172849140,2972580867349,1), (173037179,2888723395412,0), (177498540,1893477736474,1), 
  (177952140,2734612030474,1), (179296859,2225396927762,0), (179739000,966745762999,1), (180260759,963384416387,0), (181281240,593025814474,0), (185363640,1696081364224,1), 
  (186384240,355056977599,1), (186441059,2382176396762,0), (186683940,2758564449349,1), (187404959,1120163885387,1), (187704540,1417540062724,0), (189616259,3170428727012,0), 
  (190897679,47095519787,1), (191362500,3119352757999,0), (191487240,117088140724,1), (191786940,2520595612474,0), (193301640,248048768599,0), (196590240,3112695851974,1), 
  (197157359,2617345600262,0), (198121259,1355333088887,0), (200820179,1701989914787,1), (201693240,2874727015099,0), (201992940,2044657938724,1), (203013540,703633552099,1), 
  (204301559,2774125069262,0), (206796240,2636758178224,1), (207476759,328800851387,1), (208116540,465664715224,0), (208758179,439044192287,1), (210878640,506237179849,0), 
  (211899240,2398789341349,1), (213713640,2529749969224,0), (215981759,1747281761387,0), (217966259,1431545330762,1), (218011500,798767760499,1), (218680679,2093938587287,1), 
  (218816640,2291781132349,1), (221327640,2328665191099,1), (223125959,1904061230387,1), (223919640,2053812295474,1), (224532000,3189343592374,1), (225337259,720749523887,1), 
  (226618679,830992864787,0), (228217500,322830086749,1), (231080040,1011593223349,0), (231533640,1852727517349,1), (232878359,167666397137,1), (233320500,84861249874,0), 
  (233842259,2139230433887,1), (234738000,2713405918624,0), (235826759,1823494003262,1), (236183040,773624386474,0), (236541179,2485887259787,0), (238423500,3080468961124,0), 
  (240022559,324445866137,0), (240986459,2296009902887,0), (243197759,1112698196387,0), (244048140,576228014224,1), (245068740,2468780175724,1), (246389040,297686712724,1), 
  (250471440,1400742262474,1), (250738859,559615069637,1), (251492040,59717875849,1), (255574440,1162773425599,0), (257089140,2123803129849,0), (257883059,716394538637,1), 
  (258846959,2687958575387,0), (259357140,3095898051724,0), (260377740,1754873665099,0), (260677440,924804588724,0), (261058259,1504646868887,1), (261698040,2817356750224,1), 
  (262192140,1885834292974,1), (265480740,1516904828224,1), (267295140,1647865456099,1), (268599359,951563742137,1), (269563259,2923127778887,1), (272262179,36208056662,0), 
  (272398140,1409896619224,1), (274909140,1446780677974,0), (275743559,1108343211137,0), (278113500,2307459079249,0), (278918759,1896595541387,0), (280200179,2006838882287,0), 
  (283640940,1470733096849,0), (284661540,129708710224,1), (285115140,970843004224,0), (286459859,1343512414637,1), (288444240,2062833336349,0), (288743940,1232764259974,1), 
  (289408259,2999340020762,1), (290122679,428156729162,0), (290218140,732874167349,0), (292526640,3165888886099,0), (293547240,1824864499474,1), (293604059,1500291883637,1), 
  (293846940,994795423099,0), (294567959,238279372262,0), (294867540,2887347584599,1), (296779259,2288544213887,1), (297629640,2927920049224,1), (298650240,1586895662599,0), 
  (300464640,1717856290474,1), (303753240,1348926825724,0), (304052940,518857749349,1), (304320359,1735461087137,1), (305284259,473448575762,0), (305567640,1479887453599,0), 
  (307268759,157712145137,1), (307835640,2451982375474,1), (310670640,1241918616724,0), (311464559,1892240556137,0), (312938640,2214013538599,0), (314258940,42920075599,0), 
  (315773640,1003949779849,1), (315921179,2790736227287,1), (318041640,1976044701724,1), (318284640,1040833838599,0), (319062240,635020315099,1), (320071500,2506544119249,1), 
  (320876640,765980942974,1), (322180859,2127409759637,1), (323144759,865397248262,1), (325129259,549660817637,1), (325843679,1212054074162,1), (328490640,564896164849,0), 
  (330288959,1022176717262,0), (331695000,1425574566124,0), (332500259,3072441558887,1), (333593640,326927327974,0), (333781679,3182684899787,1), (335380500,1792637608624,1), 
  (336798000,1187605729249,1), (338243040,2481400745224,1), (340041359,2519358432137,1), (340483500,1554668771749,0), (341005259,1257345920762,0), (342025740,1180948823224,1), 
  (342989759,941609490137,1), (343704179,1604002746662,1), (347004000,711668055499,0), (347128740,942979986349,0), (347185559,2676137901137,1), (348149459,1414125389762,0), 
  (348449040,2005463071474,0), (352107000,473699218624,1), (352231740,705011149474,0), (352531440,3108518621224,1), (353552040,1767494234599,0), (357334740,467042312599,0), 
  (358865759,1649294593262,0), (359149140,598002940474,1), (360850259,1333558162637,0), (361417140,1570097862349,1), (364252140,360034103599,0), (366009959,1806074062262,1), 
  (367540740,3224681186974,0), (367840440,2394612110599,1), (368221259,622762355762,1), (369355140,122065266724,1), (369502679,733005696662,1), (371623140,1094160188599,0), 
  (372643740,2986712350099,1), (375762359,69679229012,1), (376969140,3154557036724,1), (378710759,1725506835137,1), (379425179,2387900091662,1), (382072140,2916588199849,0), 
  (382906559,226458698012,1), (383859000,1148721932374,0), (384664140,2641735304224,1), (385276500,543690052999,1), (386081759,1014711028262,0), (387175140,2678619362974,1), 
  (387363179,1124954369162,0), (390803940,2940540618724,0), (391824540,1599516232099,0), (392278140,2440650526099,1), (393622859,461627901512,1), (394586759,2433191938262,1), 
  (395482500,67752379249,1), (395607240,299064310099,1), (395906940,2702571781849,0), (396571259,2117455507637,1), (396927540,1361547395224,1), (397285679,2779848764162,0), 
  (397381140,2202681689224,1), (399689640,1402119859849,1), (401730959,2589971407262,0), (402030540,1123578558349,1), (403942259,1406659700762,1), (405223679,1516903041662,1), 
  (405688500,2825391253624,1), (407133540,885609721474,1), (407627640,3187663812349,1), (409895640,926182186099,1), (410916240,2818734347599,1), (411483359,853576574012,1), 
  (412236540,647640884599,0), (412730640,2949694975474,0), (414431759,2509404180137,0), (415146179,3171797436662,0), (416019240,2580765510724,1), (416318940,1750696434349,1), 
  (417339540,409672047724,0), (417833640,2711726138599,0), (418627559,1010356043012,0), (419591459,2981920079762,1), (421421940,1512727597474,0), (421802759,1798608373262,1), 
  (422936640,2473757301724,1), (425204640,212275675474,1), (425447640,2510641360474,0), (426225240,2104827836974,1), (427234500,742775092999,0), (428039640,2235788464849,1), 
  (428652000,137743213624,0), (430550640,2272672523599,0), (432337500,504806256124,0), (433006679,330169561037,1), (433142640,1997819627974,1), (437451959,140292204137,1), 
  (438245640,1759850791099,1), (440944679,2300800386662,1), (443961000,2657413251124,1), (445859640,1558766012974,0), (447204359,1637473919012,0), (447646500,3024476293624,1), 
  (450152759,59724977012,1), (450962640,1320797176099,0), (454167000,2181475577374,1), (454348559,1794253388012,0), (455312459,532240876637,0), (457523759,2582505718262,0), 
  (458374140,282266509849,0), (459394740,2174818671349,1), (463477140,44297672974,0), (464497740,1936849834474,0), (465064859,2029422591512,1), (468013259,451673649512,1), 
  (468580140,3039905384224,1), (468727679,1114066906037,1), (469900440,868811921224,0), (472209059,2186202060512,0), (473172959,924189549137,1), (475384259,2974454390762,0), 
  (476024040,2523395245849,1), (476518140,1591872788599,0), (479029140,1628756847349,0), (480816000,3094467127999,0), (482925359,2421371264012,1), (483889259,1159358752637,0), 
  (485873759,843622322012,1), (485919000,2856498291124,0), (486588179,1506015578537,1), (487336500,2251466411749,0), (490069559,2578150733012,1), (491022000,2618529454249,0), 
  (491033459,1316138221637,0), (491827140,877966277974,0), (493244759,132826515137,0), (497966940,1176771592474,1), (498987540,3069323753974,1), (500785859,2813319936512,1), 
  (501749759,1551307425137,0), (502645500,1537559901124,0), (502770240,1768871831974,0), (503069940,938802755599,0), (504448679,1897964251037,0), (506852640,2871927381724,0), 
  (507748500,1299591064249,0), (507873240,1530902995099,0), (507930059,2970099405512,1), (508172940,700833918724,0), (508893959,1708086894137,0), (511105259,524775187637,1), 
  (512386679,635018528537,1), (513275940,462865081849,1), (514296540,2355417243349,1), (517058640,2395989707974,0), (518079240,1054965321349,0), (518378940,224896244974,0), 
  (518646359,3205268609012,1), (519399540,2117448406474,1), (521594759,1627519667012,0), (522309179,2289912923537,1), (524996640,947957112349,1), (526754459,2100035566637,1), 
  (528285240,579027647599,1), (528965759,916723860137,0), (535202640,472019438599,0), (535815000,1607550735499,1), (536506859,363640733387,1), (537470759,2335204770137,1), 
  (539455259,2019468339512,0), (539500500,1974613777999,1), (540918000,1369581898624,0), (542816640,270934660474,1), (543651059,520420202387,0), (544603500,1736644941124,0), 
  (544614959,2491984239137,0), (546826259,1308672532637,0), (547919640,32965823599,1), (548107679,1418915873537,1), (549706500,1498676104249,0), (551124000,893644224874,0), 
  (551548440,294887079349,1), (556351740,886987318849,1), (556651440,56918242474,0), (557315759,2411417012012,1), (557672040,1949470403974,1), (558030179,3073810268537,0), 
  (558125640,2790604697974,1), (559912500,1022738430499,0), (561330000,417706551124,0), (561511559,912368874887,1), (561754440,3052525953724,1), (562475459,2883932911637,1), 
  (564686759,1700621205137,1), (565537140,1752074031724,0), (565968179,1810864546037,1), (566857440,2814557116849,1), (567878040,1473532730224,0), (570640140,1514105194849,0), 
  (571660740,173080808224,1), (571960440,2576588279974,1), (572227859,1147538078387,1), (573191759,3119102115137,0), (573475140,304041436099,1), (575176259,2803365684512,0), 
  (577063440,2338619443099,0), (578084040,997595056474,1), (578578140,66072599224,1), (579372059,1304317547387,1), (580335959,42305036012,1), (581866740,2930719682599,0), 
  (582547259,2092569877637,1), (583187040,759626219599,1), (583828679,2202813218537,1), (586192140,3098564369224,1), (587979000,1330698101749,1), (589396500,725666222374,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 12519869564599, [
  (172260,11218845865624,0), (661500,6952746753349,1), (763679,1033150256837,0), (952679,5575814633087,0), (1614179,7462974908087,1), (2653679,4423298893712,0), 
  (4252500,6757290867724,0), (4914000,1190168056474,1), (5205060,11071339256374,1), (5275260,4303751429374,0), (5507460,1320112521124,1), (5880060,12825628042624,0), 
  (6528179,13474928355587,0), (7338179,8922635610587,1), (7378679,5892587964962,0), (7656660,1076707359124,0), (7756679,965751675587,1), (8094179,13081128073712,1), 
  (8188679,1340295219962,1), (8229060,11644227196999,1), (8229179,12322412616212,1), (8505000,994712170849,1), (8607179,7395576326837,0), (9039179,7770119871212,1), 
  (9079679,4740072225587,1), (9527760,12553337774374,0), (9759960,9569698866124,1), (9795179,11928612334337,0), (9889679,187779480587,0), (9930179,11169896876837,1), 
  (10740179,6617604131837,0), (10780679,3587556486212,0), (11058660,10478809443499,1), (11496179,10776096594962,1), (11631179,10017381137462,0), (11909160,9326293704124,1), 
  (12346679,3193756204337,1), (12481679,2435040746837,0), (13197179,9623580855587,1), (13332060,4729132760749,1), (13710060,13558346904499,1), (14047679,2041240464962,0), 
  (14269500,2524659965224,0), (14385060,1300470648874,1), (14560560,12405831165124,0), (15235560,147954909499,1), (16072679,4672673644337,1), (16161660,3563715007249,0), 
  (16599179,7318549376837,1), (16734060,119069803249,1), (16923179,11102498295587,0), (17112179,1632997629962,0), (17860500,2329204079599,1), (18813060,6643252468249,1), 
  (18813179,480481890587,0), (18883260,13887829683124,0), (19115460,10904190774874,1), (19474679,2367642165587,0), (19663679,6910306541837,0), (20414160,11813301352249,1), 
  (20514179,13340131193087,1), (21364679,5757790802462,0), (22215179,12187615453712,0), (22774500,5011667613349,0), (23065560,880673771374,1), (23135760,8125250986249,0), 
  (23538179,1949770961837,1), (24218460,3989096338624,0), (24388679,8379595613087,1), (24666660,6050722655374,0), (25198679,3827302868087,1), (25239179,797255222462,0), 
  (25515000,5968727467099,0), (25517160,4898206915999,0), (25617179,9882583974962,1), (26049179,10257127519337,1), (26805179,403454940587,0), (26940179,13656904524962,1), 
  (27388260,2362672289374,1), (27750179,9104611779962,1), (27790679,6074564134337,0), (27877500,12108738218974,0), (28168560,7977744376999,1), (28238760,1210156549999,0), 
  (28470960,12238682683624,0), (28506179,13263104243087,0), (28641179,12504388785587,0), (29356679,5680763852462,1), (29491679,4922048394962,0), (29869679,14007377147462,0), 
  (30207179,12110588503712,0), (31057679,4528248113087,0), (31192560,8550632317624,0), (31570560,3367681419499,0), (31640760,10612258634374,1), (31872960,7628619726124,0), 
  (31908179,10958072764337,1), (32130000,6346159522099,0), (32245560,5121970205749,0), (32723460,6476103986749,1), (32758679,3375732373712,0), (33082679,7159681292462,0), 
  (33171660,8537730303499,0), (33609179,9805557024962,1), (33933179,13589505943712,1), (34459679,2223216634337,0), (34783679,6007165553087,1), (34972679,10549829929337,0), 
  (36484679,4854649813712,0), (36673560,10464752025124,0), (36743760,3697164198124,0), (37348560,12219040811374,0), (38274660,1622635867249,0), (38374679,8244798450587,0), 
  (39123000,1540640678974,0), (39697679,12019119000587,0), (40075679,7092282711212,1), (40635000,8833167170224,1), (40926060,4702173328249,0), (40996260,11946750543124,1), 
  (41228460,8963111634874,1), (41398679,10866603261212,0), (41601060,6456462114499,1), (42527160,9872222212249,0), (43377660,8719706472874,1), (43909679,5161794776837,1), 
  (43950179,2131747131212,1), (44760179,11591619428087,0), (45178560,12951759673249,1), (45178679,3634735493087,0), (45480960,3200532937999,1), (45610679,4009279037462,0), 
  (45651179,979231391837,1), (45738000,1918072733974,1), (46099260,5031656106874,1), (46366679,8167771500587,0), (46779660,4109643515374,1), (46879679,2482219753712,0), 
  (47311679,2856763298087,0), (48202560,13524647613874,0), (48202679,6256540303712,0), (48478500,2875132587724,0), (49990500,10167659078974,0), (50106060,8943469762624,0), 
  (50281560,6036665236999,1), (50351760,13281242451874,1), (50583960,10297603543624,1), (50619179,12292564673087,0), (50956560,7790954023249,0), (51032160,12359229860374,1), 
  (51793679,8494173201212,1), (52320179,11140048933712,1), (53305560,6609553177624,0), (53494679,7341657461837,0), (53683679,11884321838087,0), (54345179,13771482113087,1), 
  (54358560,3180891065749,0), (54534060,274086540124,0), (54534179,4301981447462,0), (54836460,4535024846749,0), (56983500,5362140235849,1), (57085679,9579290359337,0), 
  (57558060,846974480749,1), (57834000,4209624496474,0), (58408679,13353610909337,0), (58495500,12654666727099,0), (59346000,11502150987724,0), (59637060,7371157145749,0), 
  (59939460,11632095452374,1), (60960179,4618754779337,0), (61236000,13611726580849,1), (61238160,12541206029749,0), (61338179,13704083531837,1), (61770179,66462034337,0), 
  (62188679,6121743141212,1), (62526179,4224954497462,1), (62620679,6496286685587,0), (63039060,2761094188249,0), (63039179,12551567792462,1), (63376679,10654779148712,0), 
  (63511679,9896063691212,0), (63598500,5739572290849,0), (63889679,4969227401837,1), (63959760,8853155663749,0), (64227179,3072438758087,1), (64362179,2313723300587,1), 
  (64740179,11399052053087,0), (65077679,9502263409337,0), (65172179,11773595597462,0), (65490660,6778627332874,0), (65590679,3816711662462,0), (65928179,1919923018712,1), 
  (66441179,10246536313712,1), (66778679,8349747669962,0), (67291560,11010680533249,0), (67361760,4243092706249,1), (67593960,1259453797999,0), (67966560,12764969319499,0), 
  (68142060,9858164793874,1), (68444460,106938058624,1), (68479679,7197231930587,1), (68817060,11612453580124,0), (68892660,2168564375374,0), (69743160,1016048635999,1), 
  (70180679,6044716191212,1), (70315560,11583568473874,1), (70504679,9828665109962,1), (70591500,934053447724,1), (70693679,359164444337,1), (71355179,2246324719337,1), 
  (71442000,13793702750224,0), (72219060,7002390622624,1), (72394679,13218813746837,1), (72696960,8356524403624,0), (73056179,1093808979962,0), (73069560,5849874883249,0), 
  (74095679,12066298007462,0), (74844000,9183639792724,0), (75418560,4668474037624,0), (76949460,2593945706749,0), (77206500,1311485502724,0), (77322060,87296186374,1), 
  (77497560,11192656702624,1), (78780179,2553469682462,0), (78820679,13535587078712,0), (79096500,3421061095849,0), (79098660,2350540544749,0), (79671179,5953246688087,1), 
  (80386679,13141786796837,0), (80481179,1400953943087,0), (80899679,7456235049962,1), (80969760,13827170959999,0), (81201960,10843532051749,1), (81331679,7830778594337,1), 
  (81372179,4800730948712,1), (81459000,9561071847724,1), (81574560,8336882531374,1), (81750060,5430078005749,0), (81750179,13886059701212,1), (82222679,11230555599962,1), 
  (82600679,6303719310587,1), (82938179,4406930666837,1), (83073179,3648215209337,0), (83451179,12733543961837,1), (83788679,10836755318087,0), (83923560,7155481685749,1), 
  (83923679,10078039860587,0), (84199500,10518131701474,0), (84301679,5151203571212,0), (84639179,3254414927462,1), (85152060,820015048249,1), (85222260,8064592263124,0), 
  (85454460,5080953354874,1), (85489679,9684239578712,1), (86002560,13679664350749,1), (86340179,2101899188087,1), (86753160,5990063932249,0), (88041179,949383448712,0), 
  (88452000,4755553004599,0), (89215679,11163157018712,1), (89302500,3603037265224,1), (89474760,2302013566249,0), (90066179,3580816628087,1), (90557460,12178023960499,0), 
  (90916679,10010641279337,1), (90930060,9671374440124,1), (91856160,13087134537874,1), (91956179,6970965264962,1), (93279060,8489973594499,1), (93279179,10745285814962,1), 
  (93555000,11852623610224,1), (94129679,3162945424337,0), (94216500,6285500798974,1), (94507560,2154506956999,1), (94577760,9399084171874,1), (95182560,3908795743249,1), 
  (95358060,1001991217624,1), (95660460,5262929524249,0), (95830679,2010429684962,0), (96640679,11470301981837,1), (96681179,8440254336212,1), (97059179,3513418046837,1), 
  (97396679,1616629403087,1), (97491179,3887961591212,0), (97531679,857913945587,0), (97807500,6090044913349,0), (97909679,9943242698087,0), (98469000,522922102099,1), 
  (98760060,10404093301999,1), (98760179,2360902307462,0), (99912960,13512515869249,0), (99948179,6893938314962,1), (100042679,9165270503087,1), (100083179,6135222857462,0), 
  (100798679,13323762966212,1), (100893179,1582930112462,0), (101649179,5741422575587,0), (102060000,327466216474,1), (102162179,55870828712,1), (103082760,11886091819999,1), 
  (103350179,4588906836212,0), (103687560,6395803391374,0), (103933260,10733576080624,0), (104538060,5243287651999,0), (105051179,3436391096837,0), (105464160,8659047749749,0), 
  (106414679,4180664001212,0), (107076179,6067824276212,1), (107163000,7424536822099,1), (107335260,6123513123124,0), (107824500,1857414010849,0), (108417960,1987358475499,0), 
  (109716660,2896469052874,1), (110667179,8305457173712,0), (112077000,10107000355849,0), (112438260,13220583728749,0), (113043060,7730295300124,1), (113218560,4823490774499,0), 
  (113520960,9084429081124,0), (113691179,10927261984337,1), (113969160,11146055397874,1), (114817500,11064060209599,0), (114819660,9993539658499,1), (114919679,12430250346212,1), 
  (115257179,10533461702462,0), (115392060,6548894454499,1), (115392179,9774746244962,1), (115668000,9911544470224,1), (115770179,4847909955587,0), (116107679,2951121311837,0), 
  (116202179,5222453499962,0), (116958179,9380945963087,1), (117052679,11652278151212,1), (117093179,8622230505587,1), (117295560,1967716603249,0), (117471060,13073077119499,1), 
  (118321679,10125218867462,1), (118659179,8228430223712,0), (118753679,10499762411837,0), (119920500,4148965773349,0), (120022679,8972703128087,1), (120873060,8463014161999,0), 
  (121432500,11441492264599,0), (121548060,10217302948249,0), (121793760,542910595624,0), (122398560,9064787208874,1), (124173000,12398552118349,0), (124275179,13097496300587,0), 
  (124747560,7883386363249,1), (125800560,4454724251374,1), (125976060,1547919725749,0), (126046260,8792496940624,0), (126278460,5808858032374,0), (128527679,3210124431212,1), 
  (129000179,554620329962,0), (129378179,9639949082462,1), (130298760,3029918243749,0), (130788000,12775984173349,0), (131381460,12905928637999,0), (131551679,5831929241837,1), 
  (132402179,12261753893087,1), (132680160,13815039215374,0), (133117679,5438128959962,0), (133212179,7709461148087,0), (133252560,10370394011374,1), (133252679,4679413502462,1), 
  (133968179,11867953611212,0), (134103179,11109238153712,1), (134551260,11279504588749,1), (134783460,8295865680499,1), (134818679,4285613220587,0), (134913179,6556945408712,1), 
  (135040500,7013405476474,1), (135156060,5789216160124,0), (135669179,10715437871837,1), (136182179,5029886124962,0), (136932660,8052460518499,0), (137032679,11459710776212,0), 
  (137370179,9562922132462,0), (137505060,4607815314499,0), (137505179,8804206674962,0), (138355560,3455299575124,0), (138733560,12284513718874,0), (138803760,5516925891874,0), 
  (139071179,8410406393087,0), (139408560,26637463249,1), (139584060,11131997979499,1), (139654260,4364410152499,1), (139921679,828066002462,0), (141096179,11041839572462,0), 
  (141622679,13687715304962,1), (141757560,12857401659499,1), (142033500,2207886633349,1), (142608060,11704885920124,1), (142986179,419823167462,0), (143056260,13766512236874,0), 
  (143545500,9500413124599,1), (143647679,2306983442462,0), (143661060,8276223808249,1), (143836560,5369419282624,0), (144138960,9630357589249,0), (144511560,7123708068874,0), 
  (144687179,13279472469962,1), (145437660,10539468166624,1), (146388179,12126956730587,0), (146860560,5942307223249,0), (146860679,9471452629337,0), (147238679,4544616339962,1), 
  (147711179,1889112238712,1), (148561679,8318936889962,0), (148648500,2585318688349,1), (148764060,1361129371999,0), (149241960,2715263152999,0), (150262679,7166421150587,0), 
  (150540660,3624373730374,1), (150640679,2239584861212,0), (150978179,342796217462,0), (151072679,2614128405587,0), (151113179,13596245801837,0), (151389000,3542378542099,1), 
  (151828679,6772620868712,0), (152050500,11987420772724,0), (152341560,7856426930749,1), (152643960,12117365237374,1), (152679179,13202445519962,1), (152773679,1461612666212,0), 
  (152814179,12443730062462,0), (153016560,9610715716999,0), (153192179,7516893773087,1), (153494460,10964849497999,0), (153529679,5620105129337,1), (153624179,7891437317462,0), 
  (154380179,12049929780587,1), (154474679,309096926837,0), (154515179,11291214323087,0), (155365679,3708873932462,0), (156081179,10897414041212,0), (156216060,7276799131999,0), 
  (156664260,9338425448749,0), (156896460,6354786540499,0), (156931679,3315073650587,1), (157444560,941332494499,0), (157746960,5202270801124,1), (158632679,2162557911212,1), 
  (158956679,5946506829962,1), (159045660,6111381378499,0), (159483179,8592382562462,1), (159618060,2666736174499,0), (160846679,9336655466837,1), (160916760,3575846751874,1), 
  (161406000,13321912681474,0), (161508179,11223815741837,1), (161767260,2423331012499,0), (161999460,13451857146124,0), (162547679,8184139727462,0), (163298160,348802681624,0), 
  (164146500,266807493349,0), (164721060,9763806780124,0), (164721179,4376119886837,0), (164997000,13126456795849,0), (165099179,13461448639337,0), (166019760,10672917357499,1), 
  (166624560,5182628928874,0), (167102460,6536762709874,0), (167550660,8598389026624,1), (168123179,2071088408087,0), (168399000,8516393838349,1), (168501179,11156417160587,1), 
  (168933179,11530960704962,0), (168973560,4001228083249,0), (168973679,8500913059337,0), (169249500,7363878098974,1), (169824179,918572668712,1), (170202060,11677926487624,1), 
  (170272260,4910338660624,0), (170504460,1926699752374,0), (170539679,8107112777462,1), (170634179,10378444965587,0), (170674679,7348397319962,1), (170761500,644239548349,1), 
  (171052560,10525410748249,0), (171052679,2421561030587,0), (171122760,3757822921249,1), (171354960,774184012999,1), (171390179,524772386837,0), (171484679,2796104574962,0), 
  (171803160,2835810329749,0), (171903179,8851385681837,0), (172240679,6954597038087,1), (172335179,9225929226212,0), (172753679,1269045291212,1), (173091179,13384421689337,0), 
  (173226060,12250814428249,0), (173226179,12625706231837,0), (173941679,5802081298712,0), (174076560,11098298688874,0), (174454560,5915347790749,1), (174756960,10176286097374,1), 
  (174792179,12231905949962,0), (175129560,7669636576999,0), (175375260,12007409266249,0), (175607460,9023770357999,0), (175642679,4649565559337,1), (175966679,8433514478087,1), 
  (175980060,6517120837624,0), (176493179,11079390210587,0), (176906160,9932880935374,0), (177343679,3497049819962,0), (177478560,6488235731374,1), (177667679,7280998738712,1), 
  (177856679,11823663114962,1), (178329060,5335719991999,0), (178518179,13710823389962,1), (178707179,4241322724337,1), (178777260,7397346308749,0), (179368679,6128482999337,1), 
  (179627760,6244830569374,1), (179859960,3261191661124,0), (180408179,3088806984962,1), (181158660,4170302238499,0), (181258679,9518631636212,1), (182581560,13585306336999,0), 
  (182857500,2935791310849,0), (183432179,5710611795587,1), (183810060,7249839699499,1), (184112460,11510778006124,0), (184282679,12140436446837,1), (184485060,9004128485749,1), 
  (185133179,4558096056212,1), (185411160,12419888583499,0), (185983679,10987920707462,0), (186259500,12337893395224,0), (186699179,4164295774337,1), (186834179,3405580316837,1), 
  (187110000,11185377655849,1), (187212179,12490909069337,0), (187549679,10594120425587,0), (188062679,4908568678712,0), (188132760,8731838217499,0), (188364960,5748199309249,1), 
  (188535179,2253064577462,1), (188622000,4465739105224,1), (188737560,3241549788874,1), (188913060,334745263249,1), (188913179,11338393329962,1), (189215460,4595683569874,1), 
  (189385679,8682889228712,1), (189663660,6657309886624,1), (189763679,3756052939337,0), (190195679,4130596483712,1), (190236179,1100548838087,0), (190514160,5504794147249,1), 
  (190951679,8289088946837,1), (191086679,7530373489337,0), (191802179,706748556212,0), (191937060,907633203874,1), (192385260,2969259520624,1), (192617460,13997785654249,0), 
  (192874500,12715325450224,1), (193165560,8584331608249,1), (193467960,12845269914874,1), (193840560,10338620394499,1), (193916160,894731189749,0), (194677679,9768006386837,0), 
  (194766660,13754380492249,1), (196189560,9157219548874,0), (196465500,12519869564599,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 8711365079903, [
  (170100,8250358784153,1), (580619,2931681824314,0), (642600,6969785740403,1), (845219,11914564733314,0), (850500,6406333601153,1), (993600,6018502907903,0), 
  (1020600,5945327305403,0), (1020719,7006022344564,1), (1844100,3713471429153,1), (1871100,3640295826653,1), (1938600,3457356820403,0), (2789100,1152325341653,1), 
  (3812519,12564287056564,0), (3982619,12333783908689,1), (4214819,7348407137314,1), (4395600,10810542034778,1), (4833119,11181268169314,0), (5016179,5328336860089,1), 
  (5764500,7100538988028,1), (7465500,2490476030528,1), (7756679,6285396713839,1), (8297219,1816331588314,0), (8467319,1585828440439,1), (8607179,5132880974464,0), 
  (8915519,5649192620314,0), (9085619,5418689472439,0), (9355500,11380348897403,1), (9998100,9638769557903,1), (10200719,13249056642064,1), (10376100,8614311122903,1), 
  (11199600,6382455246653,1), (11699100,5028706600403,1), (12009179,522818016964,0), (12050100,4077423767903,0), (12549719,10065917933314,1), (12859679,13382467319464,1), 
  (12900600,1772392289153,0), (13338119,13668275817439,1), (13400219,8913402193939,1), (13570319,8682899046064,0), (13751100,13479525852278,1), (13778219,3730451295814,1), 
  (14371679,6662828768839,0), (14453219,7486477945189,0), (14628719,2577935556439,0), (16802219,4303339236439,0), (17420519,8136200268439,1), (17590619,7905697120564,0), 
  (17652719,3150823497064,1), (17860500,2342199151778,1), (18030600,1881192856028,0), (18271019,6983684529064,1), (18441119,6753181381189,0), (18503100,600619812278,0), 
  (18705719,1723899248314,1), (18711000,37167673028,1), (18854100,13661502021653,1), (18881219,10827521901439,0), (18948600,13405387412903,0), (19353600,12307753375403,1), 
  (19556219,571383508939,1), (19704600,11356470542903,1), (20412000,9439269757403,1), (20555100,9051439064153,0), (20649600,8795324455403,1), (21224819,12322422433564,0), 
  (21673019,2373621571564,0), (21905219,11400409842064,1), (22075319,11169906694189,1), (23625000,731373059903,1), (23808719,8820969853939,0), (25307100,10184698066028,1), 
  (26095619,10392704768689,0), (26157600,7879666587278,0), (26327819,5407327997314,0), (26467679,8954380531339,0), (26776019,9470692177189,1), (27216000,5011182969278,1), 
  (27359100,4623352276028,1), (27386100,4550176673528,1), (27386219,13314529549564,1), (27858600,3269603629778,0), (28061219,3058391157064,1), (28066500,2706151490528,1), 
  (28209600,2318320797278,1), (28236600,2245145194778,0), (28709100,964572151028,0), (29154600,13769339751653,0), (29869679,4344317573839,1), (29910600,11720422881653,1), 
  (30580319,13656914342314,0), (30720179,3191801834464,0), (31198619,3477610332439,0), (31260719,12734901750814,0), (32232179,10484328325714,1), (32489219,6399435113314,0), 
  (32980500,3400356877403,0), (34662600,12853681883528,1), (34662719,8124838793314,0), (34832819,7894335645439,0), (35040600,11829223448528,1), (35451119,11727196677439,0), 
  (35513100,10548650404778,1), (36131519,10805184085939,1), (36301619,10574680938064,0), (36363600,8243618926028,0), (36484679,4721749628839,1), (36714600,7292336093528,1), 
  (36809100,7036221484778,1), (37214100,5938587447278,0), (37592100,4914129012278,0), (37659600,4731190006028,0), (38415600,2682273136028,1), (38510100,2426158527278,1), 
  (39085319,2131756948564,0), (39266100,377241657278,1), (39703619,5964617980564,0), (39765719,1209744357064,0), (40075679,4526293743214,0), (40384019,5042605389064,0), 
  (40737179,12971335973839,1), (41669219,12642469410814,1), (43167600,3815532137903,1), (43956119,202039283689,0), (44018100,1510500659153,1), (44018219,9459330702064,1), 
  (44188319,9228827554189,0), (44328179,12775880088214,1), (44636519,13292191734064,1), (44989679,7208757276964,1), (45219600,12266351389778,0), (45246600,12193175787278,1), 
  (45246719,3123864064564,0), (45719100,10912602743528,0), (46097100,9888144308528,0), (46097219,1971348325189,0), (46164600,9705205302278,0), (46777500,8044119125528,0), 
  (47015100,7400173823528,0), (47420100,6302539786028,1), (47771100,5351256953528,0), (48270719,3696752005189,0), (48580679,7013301391339,0), (48621600,3046225474778,1), 
  (48889019,7529613037189,1), (49121219,2544236265814,0), (49291319,2313733117939,0), (49472100,741193996028,0), (49499219,11373450409564,1), (50174219,1117312017064,0), 
  (51024719,13976961319564,0), (51691500,8738324512403,0), (52523100,6484515955403,1), (52523219,11946338350189,1), (53141519,1767034340314,0), (53373600,4179484476653,1), 
  (53373719,10793822610814,1), (53543819,10563319462939,1), (53581500,3616032337403,0), (53992019,614518600939,1), (54162119,384015453064,1), (54345179,8543249185714,0), 
  (54575100,923170165403,0), (54602100,849994562903,0), (54669600,667055556653,0), (55452600,12557128126028,1), (55520100,12374189119778,1), (55925100,11276555082278,0), 
  (56133000,10713102943028,0), (56276100,10325272249778,0), (57126600,8020240771028,0), (57394019,10016620685314,0), (57626219,5031243913939,0), (57936179,8347793300089,0), 
  (58414619,8633601798064,0), (58854719,12707942318314,1), (59346000,2005206245528,0), (59529719,2451803925814,0), (60196500,13712339808653,1), (61816619,4023538840564,0), 
  (62048819,13050327111064,0), (62256600,8129041337903,1), (62667119,2871023101189,0), (62729100,6848468294153,1), (62850179,11030256833839,0), (63579600,4543436815403,1), 
  (63782219,10701390270814,0), (63930600,3592153982903,1), (63957719,5792847882064,0), (64025100,3336039374153,1), (64430100,2238405336653,1), (64781100,1287122504153,1), 
  (65590679,11987316687589,0), (65631600,12994256067278,1), (66981719,6365735822689,0), (67151819,6135232674814,1), (67851000,6979221541778,1), (67953179,4115162397589,1), 
  (68210219,30269185189,1), (68885219,3786295834564,0), (69552000,2369158584278,0), (70383600,115350027278,1), (70761600,13103056634153,0), (71002019,5588533897189,1), 
  (71234100,11822483590403,1), (71234219,603157125814,0), (71442000,11259031451153,1), (72022619,4205515009939,1), (72084600,9517452111653,1), (72205679,12364748742589,0), 
  (72292500,8953999972403,1), (72462600,8492993676653,1), (72530100,8310054670403,1), (72935100,7212420632903,1), (73143000,6648968493653,0), (73313100,6187962197903,1), 
  (73380600,6005023191653,1), (75254519,13838120242189,0), (75837600,13358208406028,1), (76105019,12685604502814,0), (76715219,2517276833314,0), (77390219,6273303482689,0), 
  (79198679,7559229899464,0), (79677119,7845038397439,0), (79739100,2784333844778,0), (79739219,3090164773939,1), (79909319,2859661626064,0), (80357519,6923025805939,1), 
  (80710679,839591348839,1), (80797500,13928015268653,0), (80940600,13540184575403,0), (81440100,12186435929153,1), (81648000,11622983789903,0), (81791100,11235153096653,1), 
  (82736100,8674007009153,0), (83586600,6368975530403,0), (84342600,4320058660403,1), (84610019,1160447109064,1), (84780119,929943961189,0), (84842219,10187235379564,0), 
  (85012319,9956732231689,0), (85193100,2015027181653,0), (85220219,5004284481439,1), (85460519,7931369689,0), (85711500,610055613653,1), (85813679,7936661954464,0), 
  (85895219,8760311130814,0), (86070719,3851768742064,1), (86562000,12317189176778,0), (86745719,7607795391439,0), (88244100,7758349141028,0), (88244219,5577172422064,1), 
  (88414319,5346669274189,1), (88554179,8893721808214,0), (89094600,5453317662278,0), (89472600,4428859227278,1), (89713019,8257517714689,1), (89945100,3148286183528,0), 
  (90066179,2174083257589,1), (90323219,12101355087064,0), (90390600,1940888742278,1), (90795600,843254704778,1), (91173600,13830961311653,1), (91241100,13648022305403,1), 
  (91646100,12550388267903,1), (91854000,11986936128653,0), (91997100,11599105435403,0), (92091600,11342990826653,1), (93115019,3647454757189,1), (93698100,6989042477903,0), 
  (93965519,2494939017814,0), (94575719,6338776390189,0), (95067000,3279039431153,0), (95917500,974007952403,1), (96749100,12732364437278,1), (97059179,11380729456339,1), 
  (97599600,10427332958528,0), (97769819,6681161182939,0), (97909679,10228213716964,0), (97977600,9402874523528,0), (98388119,10514022214939,1), (98450100,8122301479778,1), 
  (98571179,4661090905714,0), (98658000,7558849340528,0), (98801100,7171018647278,0), (98828100,7097843044778,1), (99300600,5817270001028,1), (99421679,3508575166339,0), 
  (99678600,4792811566028,0), (99678719,13435846995814,0), (99746100,4609872559778,0), (100502100,2560955689778,1), (101001600,1207207043528,1), (101311679,5618150759464,0), 
  (101352600,255924211028,1), (101447100,14011974644153,1), (102470519,4981946665939,1), (102640619,4751443518064,1), (102702719,14008734936439,1), (102872819,13778231788564,1), 
  (103053600,9658026295403,0), (103080719,8825784038314,0), (103674179,11758161511339,1), (103755719,12581810687689,0), (104422500,5948023248653,1), (105273000,3642991769903,0), 
  (106274819,9168168831064,0), (106723019,13231533010939,0), (106893119,13001029863064,1), (106955100,13096316776028,1), (107125319,8015653091689,1), (107743619,11848514123689,1), 
  (107805600,10791285297278,0), (108013500,10227833158028,1), (108183600,9766826862278,1), (108183719,1910689602064,0), (108251100,9583887856028,0), (108858719,5666716251439,0), 
  (108864000,7922801679278,0), (109007100,7534970986028,0), (109101600,7278856377278,0), (109714500,5617770200528,0), (109857600,5229939507278,1), (109952100,4973824898528,0), 
  (110527319,3405590134189,0), (110667179,6952642668214,0), (110708100,2924908028528,1), (110975519,7468954314064,0), (111377819,2253074394814,1), (111517679,5800126928839,0), 
  (111558600,619876549778,0), (112436219,10160275947064,0), (113111219,13916302596439,0), (114609600,6363198509153,0), (114919679,1190063971339,0), (115630319,10502660739814,0), 
  (116078519,553859877814,1), (116661600,801852719153,1), (116688600,728677116653,0), (116688719,4397697250189,1), (117161100,13460269114778,1), (117282179,7330074723214,1), 
  (117369000,12896816975528,1), (118011600,11155237636028,1), (118219500,10591785496778,1), (118362600,10203954803528,1), (118457100,9947840194778,0), (119172179,9439650316339,1), 
  (119712719,4970585190814,1), (120331019,8803446222814,1), (120733319,3587566303564,1), (121432500,1883888799278,1), (121534679,1567496026339,1), (121616219,2391145202689,1), 
  (121791719,11494767855814,1), (122283000,13591022362403,0), (122466719,1238629463314,1), (123133500,11285990883653,1), (124135319,12989668387939,1), (124275179,2524555880089,1), 
  (124343100,8007723891653,0), (124815719,12067655796439,0), (124985819,11837152648564,1), (125023500,6163698708653,0), (125193600,5702692412903,0), (125604119,1657848638689,0), 
  (125666100,4422119369153,0), (125868719,10640731547689,1), (126044219,5732189158939,0), (126724500,1553635751153,0), (126867600,1165805057903,0), (126894600,1092629455403,1), 
  (127575000,13260769314278,0), (127718100,12872938621028,0), (127812600,12616824012278,1), (128387819,7227089691064,1), (128527679,10774142225089,0), (128568600,10567907142278,1), 
  (129068219,6305077099564,1), (129238319,6074573951689,1), (129378179,9621626485714,0), (129686519,10137938131564,1), (129856619,9907434983689,0), (130788000,4552872616778,1), 
  (131147219,12829259764564,0), (132470100,14006197622903,0), (133490819,311995254814,1), (133630679,3859047788839,0), (133698600,10676707709153,1), (133939019,4375359434689,1), 
  (134292179,12304090019464,0), (134379000,8832682526153,0), (134522100,8444851832903,0), (134549219,8219196807064,1), (135229500,6527651047403,1), (135372600,6139820354153,1), 
  (135467100,5883705745403,0), (135872100,4786071707903,1), (136080000,4222619568653,1), (136223100,3834788875403,1), (136317600,3578674266653,1), (137073600,1529757396653,0), 
  (137168100,1273642787903,0), (137743319,8561581599814,0), (137883179,12108634133839,1), (137924100,13236890959778,0), (138191519,12624945779689,0), (138361619,12394442631814,0), 
  (138544679,6541511322589,1), (138774600,10931859481028,0), (138801719,2456618110189,0), (139042019,11472430040314,0), (139293000,9526887913028,1), (139476719,6212644759564,0), 
  (139652219,1304102370814,0), (140327219,5060129020189,0), (141825600,2663016398528,0), (141825719,3029506050814,0), (141995819,2799002902939,1), (142135679,6346055436964,1), 
  (142444019,6862367082814,0), (142676100,357984919778,1), (142846319,1646487163564,1), (143054100,13345691526653,0), (143464619,5479348195564,0), (143729219,450066062689,0), 
  (143734500,11501666343653,1), (143904600,11040660047903,0), (143972100,10857721041653,0), (144377100,9760087004153,1), (144579719,13309715365189,0), (144728100,8808804171653,0), 
  (145578600,6503772692903,0), (145673100,6247658084153,0), (146248319,11048589247939,1), (146429100,4198741214153,0), (146928719,10126576656439,0), (147098819,9896073508564,1), 
  (147238679,13443126042589,0), (147279600,1893709735403,0), (147547019,13959437688439,1), (147900179,7876003231339,0), (148648500,12195871730528,0), (148832219,7547136668314,0), 
  (149007719,2638594279564,1), (149499000,9890840251778,0), (150330600,7637031694778,1), (151799519,8196858991564,0), (151969619,7966355843689,0), (152031600,3026968737278,1), 
  (152152679,2113424534464,0), (152382600,2075685904778,1), (153084719,1784557971439,1), (153233100,13782819467903,0), (153260219,10888180624564,0), (154083600,11477787989153,0), 
  (154893179,3070484388214,1), (155028600,8916641901653,0), (155433719,12613584304564,1), (155603819,12383081156689,1), (155743679,1917968648839,0), (156222119,2203777146814,0), 
  (156635100,4562693552903,0), (156662219,6278117667064,0), (156902519,1281764555314,1), (157512719,5125601927689,1), (158854500,12559824069278,1), (159856319,6620502459814,1), 
  (159996179,10167554993839,1), (160474619,10453363491814,1), (160536600,8000984033528,1), (160914600,6976525598528,0), (161155019,9531350900314,0), (161387100,5695952554778,0), 
  (161508179,3447916443214,1), (161595000,5132500415528,0), (162237600,3390921076028,1), (162440219,3119049880189,0), (162445500,2827468936778,0), (162588600,2439638243528,0), 
  (162615600,2366462641028,1), (162683100,2183523634778,0), (163088100,1085889597278,0), (163439100,134606764778,1), (163533600,13890657197903,0), (164248679,4404976296964,0), 
  (164289600,11841740327903,0), (164727119,4690784794939,1), (164789219,13948076213314,1), (165140100,9536708849153,0), (166017719,7612609575814,1), (166692719,11368636225189,0), 
  (166868219,6460093836439,1), (168210000,1216642844903,1), (169041600,12974999329778,0), (169211819,7954994368564,1), (169419600,11950540894778,0), (169830119,11787855400564,0), 
  (169892100,10669967851028,0), (170243100,9718685018528,1), (170270100,9645509416028,1), (170270219,1850030878939,0), (170742600,8364936372278,1), (170863679,4782408351964,0), 
  (171120600,7340477937278,1), (172443600,3754873414778,0), (172794600,2803590582278,0), (173645100,498559103528,1), (174082619,6025276703689,1), (174314819,1039899932314,0), 
  (174763019,5103264112189,0), (175116179,13031994696964,0), (175197719,13855643873314,0), (175864500,8495689619903,1), (176048219,12703128133939,1), (177924600,2912391149153,0), 
  (178165019,493201154689,0), (178335119,262698006814,1), (178397100,1631818105403,1), (178567319,9289486277314,1), (178775100,607359670403,0), (179247600,13338951668528,1), 
  (180449100,10082637357278,1), (180543600,9826522748528,1), (180948600,8728888711028,0), (181156500,8165436571778,0), (181969319,4679423319814,1), (182109179,8226475853839,0), 
  (182150100,5472574399778,1), (182587619,8512284351814,0), (182819819,3526907580439,1), (183000600,3167542921028,1), (183438119,7359768612439,0), (183621179,1506837303214,1), 
  (184369500,13469704916153,1), (184553219,1177970740189,0), (184728719,10281593393314,0), (185220000,11164673437403,0), (186051600,8910864880403,0), (186840119,2749705654939,0), 
  (186902100,6605833401653,1), (186902219,12006997073314,1), (187280100,5581374966653,0), (187690619,1597189915564,0), (188603100,1995770444153,1), (188724179,8603907908839,1), 
  (188805719,9427557085189,0), (188954100,1044487611653,1), (188981219,4519014696439,0), (189661500,13139451868028,1), (189804600,12751621174778,0), (190304100,11397872528528,0), 
  (190655100,10446589696028,0), (191324819,6013915228564,1), (191464679,9560967762589,0), (191505600,8141558217278,1), (191773019,10077279408439,0), (192126179,3993844951339,0), 
  (192383219,13921116780814,0), (193058219,3664978388314,0), (193908719,2512462648939,1), (194575500,13833657254903,1), (195577319,251336531689,1), (196025519,4314700711564,1), 
  (196257600,9274817219153,0), (196257719,13341488982064,1), (196465500,8711365079903,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 23196570887722, [
  (1633079,17668159554161,1), (2823779,23867481057536,0), (5885579,14586696419411,1), (8947379,5305911781286,0), (12009179,21247024218536,1), (15070979,11966239580411,0), 
  (17520300,12265868980597,1), (18472979,4456689657536,0), (22113000,9645412141597,0), (24596579,11117017456661,0), (27556200,7473829853722,0), (27658379,1836232818536,1), 
  (28849079,8035554321911,1), (29087100,23414942290972,1), (30618000,14134157652847,0), (30720179,17777345255786,0), (44158079,12075425282036,1), (47219879,2794640643911,1), 
  (49669200,19144568182972,0), (51200100,9863783544847,0), (52731000,582998906722,0), (54261900,16524111343972,0), (56643300,7692201256972,1), (59807279,17886530957411,0), 
  (60997979,24085852460786,0), (61236000,5071744417972,1), (62766900,21012856855222,1), (62869079,8605746319286,1), (64297800,11732072217097,0), (65930879,24546858756536,1), 
  (73245179,12184610983661,1), (79368779,18844938782786,1), (80287200,10082154948097,0), (83349000,16742482747222,0), (84879900,7461698109097,0), (85832579,2054604221786,1), 
  (87261300,23851685097472,0), (87941700,14122025908222,1), (95017979,24656044458161,0), (96208679,5633468886161,1), (98079779,15375259820036,1), (102332279,12293796685286,1), 
  (108455879,18954124484411,1), (111517679,9673339846286,0), (112436100,16960854150472,0), (113967000,7680069512347,0), (119410200,5508487224472,0), (120941100,21449599661722,1), 
  (124105079,24765230159786,1), (125533800,18829142822722,1), (127064700,9548358184597,0), (128357579,21683767025036,0), (128595600,267573546472,1), (131419379,12402982386911,1), 
  (140604779,9782525547911,0), (146115900,14558768714722,0), (147646800,5277984076597,1), (150130379,8933303424161,1), (151559100,12387186426847,0), (152239500,2657527237597,1), 
  (153192179,24874415861411,0), (154620900,19047514225972,1), (156151800,9766729587847,1), (157682700,485944949722,0), (160506479,12512168088536,1), (160744500,7146272748847,0), 
  (162377579,22253959022411,1), (166630079,19172495887661,1), (175815479,16552039048661,1), (178264800,21437467917097,0), (179795700,12156683278972,1), (181326600,2875898640847,0), 
  (182857500,18817011078097,1), (183708000,19265885629222,1), (185238900,9985100991097,1), (186769800,704316352972,1), (189593579,12621353790161,0), (195717179,19281681589286,0), 
  (201840779,720112313036,0), (211366379,25092787264661,1), (214428179,15812002626536,0), (215856900,922687756222,0), (217489979,6531217988411,1), (221742479,3449754853661,1), 
  (223613579,13191545787536,0), (224804279,19390867290911,1), (230927879,829298014661,1), (233989679,16770410451911,0), (242562600,9972969246472,1), (245624400,16633297045597,1), 
  (246577079,6640403690036,0), (247155300,7352512407472,0), (252598500,5180930119597,1), (255660300,11841257918722,1), (255762479,4019946851036,0), (266138579,7598811515411,1), 
  (278725979,22690701828911,1), (279304200,14231211609847,0), (280154700,14680086160972,1), (280835100,4950426971722,0), (281685600,5399301522847,1), (283216500,21340413960097,0), 
  (284849579,4129132552661,1), (286278300,2778844683847,1), (287911379,20070244989911,1), (289340100,9439172482972,0), (292163879,16988781855161,1), (298287479,23649109654286,0), 
  (309922200,5168798374972,0), (310874879,13519102892411,1), (311453100,21109910812222,1), (312984000,11829126174097,0), (315365400,2997216087097,1), (318189179,1156855119536,0), 
  (319958100,376759248097,1), (320060279,10898646053411,0), (333498179,5196726079661,1), (343602000,2766712939222,0), (346085579,20288616393161,0), (349045200,595130651347,1), 
  (349147379,11007831755036,0), (350338079,17207153258411,1), (350576100,16536243088597,1), (353637900,23196570887722,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (25221897075375, 14398144415887, [
  (544439,21893403572156,1), (942959,22527027262856,1), (1079039,3058003488656,1), (1151820,19906303096912,1), (1531019,6852466586081,1), (2167679,23859092822681,0), 
  (2410560,4428623304337,1), (2682720,10625518458787,0), (3606239,12612618934031,0), (3941460,20369735741587,0), (4004759,13246242624731,1), (5229479,14578308184556,1), 
  (6668039,3331834295906,0), (7066559,3965457986606,1), (7202639,9718331287781,0), (7654619,13512794385206,0), (8291279,5297523546431,1), (9729839,19272946733156,1), 
  (10371240,21745475582062,0), (11353079,21238635983681,1), (11941020,2540577219412,0), (12791639,9992162095031,1), (13433040,3183906305812,1), (13471920,18481689656662,0), 
  (13778219,20173122184331,0), (14414879,11957851345556,1), (14963940,19125018743062,0), (15002820,9200905018537,1), (15853439,711377456906,0), (16494840,9844234104937,1), 
  (16840019,10892337546206,0), (18915239,16652489894156,1), (22963500,1295860220887,1), (24188339,18884730905156,0), (24494400,17236972658137,1), (26025300,7956188020012,0), 
  (27177120,13464346701037,0), (28708020,4183562062912,1), (30030059,22636212964481,1), (30481920,2237283603787,0), (31769820,10843889862037,1), (32693339,12721804635656,1), 
  (33028560,20588107144837,1), (33091859,13355428326356,0), (33227939,19108301627531,1), (33543720,8897611402912,1), (34559460,11307322506712,1), (34831620,17504217661162,1), 
  (36289739,9827516989406,0), (37378379,5406709248056,1), (37621260,17967650305837,1), (39152160,8686865667712,1), (39215459,20015756125481,1), (39351539,546732351281,0), 
  (39803519,4341195448706,0), (40440179,21347821685306,0), (41878739,10101347796656,1), (42865319,20282307885956,0), (43501979,12067037047181,1), (44051040,19343390146312,1), 
  (44089920,9419276421787,0), (44940539,820563158531,1), (45475139,7207060150406,0), (45581940,10062605508187,1), (46563779,2786252409056,0), (47151839,12333588807656,0), 
  (48002339,16761675595781,0), (49625579,18727364846306,1), (50213520,22739932020037,1), (50213639,3052804169531,1), (51705540,23383261106437,0), (52687379,9446580208181,1), 
  (53275439,18993916606781,0), (56507220,21017224283287,1), (56643300,24115671860512,1), (58038120,11736439645162,0), (58174200,14834887222387,0), (59399039,432347330531,1), 
  (59705100,5554102584262,0), (60856920,11062261265287,1), (62387820,1781476627162,1), (62630820,9115982806162,0), (62766900,12214430383387,0), (62767019,23011950426581,1), 
  (65177460,2244909271837,1), (65240759,4183829389856,1), (65376839,9936702691031,0), (65692620,15776310605287,1), (68239260,8905237070962,0), (68890619,4450381150331,1), 
  (69770160,24846349508212,0), (70965839,10210533498281,0), (71301060,15565564870087,1), (71364359,10844157188981,1), (71500439,16597030490156,1), (71952419,20391493587581,1), 
  (72589079,12176222748806,0), (74027639,929748860156,0), (74562239,7316245852031,1), (74707920,356863186912,1), (75650879,2895438110681,0), (76238939,12442774509281,1), 
  (77089439,16870861297406,1), (77624039,23257358289281,1), (78712679,18836550547931,0), (79300620,22958303423287,0), (79300739,3161989871156,0), (80151239,7590076659281,1), 
  (80792640,23601632509687,1), (80831520,13677518785162,0), (81137819,17771036748581,1), (81774479,9555765909806,1), (82362420,4396734147037,1), (83213039,23531189096531,1), 
  (83854440,5040063233437,0), (84836279,274981271681,0), (85142459,6913471930481,0), (85424339,9822317670281,1), (87261300,15053258625637,1), (88656120,2674026410287,1), 
  (88792200,5772473987512,0), (91266059,13573799729606,1), (91547939,16482645469406,0), (91854000,12432801786637,1), (93248820,53569571287,0), (93384900,3152017148512,1), 
  (94264560,2463280675087,1), (94327859,4293015091481,1), (94536720,8660175829537,0), (94779720,15994682008537,1), (94915919,13840351490081,1), (95795460,18404393112337,1), 
  (96067620,24601288266787,0), (96310620,6713897370412,1), (96446700,9812344947637,0), (97326360,9123608474212,1), (97525739,765103754531,1), (97598520,15320503628662,0), 
  (97977719,4559566851956,0), (98857260,25064720911462,0), (100052939,10319719199906,0), (100388160,15783936273337,0), (100451459,10953342890606,0), (100587539,16706216191781,1), 
  (101676179,12285408450431,1), (103114739,1038934561781,1), (103513259,1672558252481,0), (104101319,11219894651081,0), (106176539,16980046999031,1), (106817940,17159676113812,0), 
  (107163119,1939110012956,0), (108387720,23176674826537,0), (109238339,7699262360906,0), (109772939,14085759352781,1), (110224919,17880222450206,0), (111410640,14539219274812,0), 
  (111449520,4615105550287,0), (112980420,20556217987537,1), (113286719,8599437812081,1), (116003340,11918762435812,1), (117291359,22963770069356,0), (117573239,650718733781,1), 
  (120353159,13682985431231,1), (120635039,16591831171031,1), (120805020,9552725612662,1), (122335920,271940974537,0), (123866820,16213053411787,1), (125154720,24819659670037,1), 
  (125533800,10030716350887,1), (126685620,15538875031912,0), (127064700,749931712762,0), (127064819,4668752553581,0), (127944360,61195239337,0), (128216520,6258090393787,0), 
  (128459520,13592596572787,0), (128595600,16691044150012,0), (129140039,10428904901531,1), (129475260,16002307676587,1), (129538559,11062528592231,1), (129674639,16815401893406,0), 
  (129747420,22199202831037,0), (130763279,12394594152056,1), (132201839,1148120263406,1), (132537060,22662635475712,1), (133825079,3113809513931,1), (135263639,17089232700656,1), 
  (135662159,17722856391356,1), (135798239,23475729692531,0), (136250219,2048295714581,1), (138860039,14194945054406,0), (138966840,24038375316187,1), (139312019,17989408151831,0), 
  (141921839,4914160416281,1), (142028640,5476806039937,1), (142373819,8708623513706,0), (143559540,21417918477187,1), (145129320,2213020114537,1), (145435619,24649735950956,1), 
  (146072279,16434465112181,1), (146621340,2856349200937,1), (147510839,5187991223531,0), (149134079,7153680474056,0), (149722139,16701016872656,0), (152953920,16431424815037,0), 
  (153090000,19529872392262,0), (154620900,10249087754137,1), (155563859,20452498931981,1), (155772720,15757246435162,1), (155845739,23361344671781,1), (156151800,968303116012,1), 
  (157546620,13810967976037,1), (158562360,16220679079837,0), (158625659,11171714293856,0), (158761739,16924587595031,1), (159213600,7628630915137,1), (159213719,20719050692456,1), 
  (160093260,6939894441712,0), (160365420,13136789596162,0), (160608420,20471295775162,0), (161288939,1257305965031,0), (161624160,22881006878962,0), (161687459,1890929655731,1), 
  (161896320,3856004958037,0), (162139320,11190511137037,0), (162275519,11438266054331,0), (162912179,3222995215556,1), (163155060,13600222240837,0), (163427220,19797117395287,1), 
  (164350739,17198418402281,1), (164749259,17832042092981,0), (164885339,23584915394156,0), (166216860,20260550039962,1), (167811059,8551257454856,1), (167947139,14304130756031,0), 
  (171460919,8817809215331,1), (172097579,602538376556,0), (172646640,21636289880437,1), (174177540,12355505242312,1), (174216420,2431391517787,0), (175708440,3074720604187,0), 
  (175747320,18372503955037,0), (178770240,9735048403312,0), (178809120,25032831754162,1), (178809239,16810202574281,1), (180301140,454263765187,0), (181589159,4620572196356,0), 
  (181871039,7529417936156,0), (183708000,10467459157387,0), (184650959,20561684633606,0), (184932839,23470530373406,0), (185102820,23310124017412,1), (185238900,1186674519262,0), 
  (187712759,11280899995481,1), (188300700,7847002318387,1), (189452520,13355160999412,1), (189831600,23788114755637,0), (190711260,23099378282212,1), (190774559,2000115357356,0), 
  (191362619,11547451755956,1), (192242160,13818593644087,0), (192514320,20015488798537,0), (192757320,2128097902162,1), (192893400,5226545479387,0), (193437839,17307604103906,0), 
  (193836359,17941227794606,1), (194424419,2266667117831,1), (195061079,19273293354431,1), (195303960,20478921443212,1), (195576120,1453919522287,1), (196499639,8026819465781,0), 
  (197486219,18207779555081,1), (199896660,17858464604212,1), (199959959,24601555593731,0), (200548019,8926994916956,1), (201184679,711724078181,0), (203264640,12573876645562,0), 
  (203303520,2649762921037,1), (203609819,24868107354206,1), (204795540,3293092007437,0), (204834539,978275838656,0), (205685039,5406362626781,1), (206219639,11792859618656,0), 
  (206671619,15587322716081,1), (207308279,7372051877306,0), (207857340,9953419806562,0), (209388240,672635168437,0), (209733419,6306538077956,0), (210370079,23313164314556,1), 
  (210958020,6689633881162,1), (211808639,12066690425906,0), (213431879,14032379676431,1), (214019939,23579716075031,0), (217251720,4966926144412,0), (220070520,4292747764537,0), 
  (220143539,5018146798781,1), (220313520,11627253943537,1), (220449600,14725701520762,1), (221601420,20233860201787,0), (221844420,2346469305412,1), (222860160,4756180409212,1), 
  (223059539,23803286797406,0), (223132320,10953075563662,1), (223375320,18287581742662,1), (224663220,1672290925537,1), (225042300,12105244681762,1), (225586739,8136005167406,1), 
  (226121339,14522502159281,0), (226573319,18316965256706,1), (227209979,10101694417931,0), (227725020,8332618724662,0), (230271779,820909779806,1), (230514660,8796051369337,1), 
  (232696919,24977293055831,0), (233333579,16762022217056,1), (235306739,11902045320281,0), (235413540,19452575847937,0), (235452420,9528462123412,0), (236983439,17028573977531,1), 
  (238368539,2621260682156,1), (238514220,16188789922537,0), (240045120,6908005284412,1), (240895739,12175876127531,1), (243107039,23688901776656,1), (244598940,14211662169937,0), 
  (245886959,11499271398731,0), (248005800,24224857562137,1), (248948759,2218486760606,1), (249400620,11845625346787,0), (252462420,18505953145912,0), (252598500,21604400723137,1), 
  (254129400,12323616085012,1), (255072359,8878814559731,0), (255208439,14631687860906,1), (255524220,25166280945037,1), (256539960,2354094973462,1), (257055120,15885496306912,0), 
  (257191200,18983943884137,1), (258270239,5350903222781,0), (259601760,9014422772587,1), (261195959,15539142358856,1), (261332039,21292015660031,1), (261784019,25086478757456,0), 
  (262420679,16871207918681,0), (262663560,15674750571712,1), (264393839,12011231021906,1), (264845819,15805694119331,0), (267455639,2730446383781,0), (267601320,16407161325787,0), 
  (267907619,6524909481206,0), (268544279,23531535717806,0), (269132339,7856975041031,1), (269982839,12285061829156,0), (270663120,23067489124912,1), (270969419,22466021918456,0), 
  (271606079,14250751079681,0), (272194139,23798087478281,0), (273044639,3004277191031,0), (273686040,14430033573187,1), (275255939,14517302840156,0), (276747840,21090361372312,0), 
  (281379539,21177630639281,1), (281685600,21822772126387,0), (283080420,9443539911037,0), (284159459,8988000261356,1), (284441339,11896846001156,0), (284611320,162755272912,1), 
  (284747400,3261202850137,1), (285899220,8769361531162,0), (286142220,16103867710162,1), (287157960,18513578813962,1), (287221259,24929112698606,0), (287673120,6823083072037,0), 
  (287809200,9921530649262,1), (287809319,9254552021831,1), (288688860,9232794175837,1), (288961020,15429689330287,0), (289340100,640746011137,1), (290219760,25173906613087,0), 
  (290734920,13483410871162,0), (290871119,25195664459081,1), (291507779,16980393620306,1), (292022820,22090017129412,0), (293480939,12120416723531,1), (293932919,15914879820956,0), 
  (294569579,7699608982181,1), (296008139,21675032168906,1), (296406659,22308655859606,0), (296542739,2839632085406,0), (297631379,23640721419431,1), (300693179,14359936781306,0), 
  (301242240,23929189614562,1), (301281120,14005075890037,0), (302131739,3113462892656,1), (302666339,9499959884531,0), (304304040,5367620338312,0), (304342920,20665403689162,0), 
  (304343039,14626488541781,0), (305834940,21308732775562,1), (305873820,11384619051037,0), (306180119,4013638343831,0), (306816779,21020264580431,0), (307365840,12027948137437,1), 
  (307404720,2103834412912,1), (308896740,2747163499312,1), (310184759,18377970601106,0), (312303600,12760358891512,0), (313528439,12006031702781,0), (315229320,16322239113412,0), 
  (315365400,19420686690637,0), (316896300,10139902052512,1), (318048120,15648060733537,0), (318427200,859117414387,0), (319306860,170380940962,0), (319506239,21510387063281,1), 
  (319579020,6367276095412,0), (319822020,13701782274412,0), (319958100,16800229851637,1), (321109920,22308388532662,1), (322033439,5843105433281,0), (322568039,12229602425156,0), 
  (323020019,16024065522581,0), (323899560,22771821177337,1), (324171720,3746819256412,0), (325430460,13491036539212,1), (328492260,20151364338337,1), (328691639,18889930224281,0), 
  (329143619,22684393321706,1), (331218839,3222648594281,0), (331899120,4942662655162,1), (332842079,5188337844806,1), (333430139,14735674243406,0), (334922040,21527104178812,0), 
  (336452940,12246319540687,0), (337983840,2965534902562,0), (338022720,18263318253412,1), (338329019,20063936482706,1), (339514740,18906647339812,1), (339553620,8982533615287,1), 
  (341045640,9625862701687,1), (344452500,19639058093887,1), (345395459,25147484101856,0), (345983400,10358273455762,0), (347378220,23200938315787,0), (348457259,15866699463731,1), 
  (348666120,6585647498662,0), (348739139,18775545203531,1), (348909120,13920153677662,1), (349045200,17018601254887,0), (350197020,22526759935912,1), (350440020,4639369039537,0), 
  (350576100,7737816616762,1), (351519059,6585914825606,0), (352986660,22990192580587,0), (353637900,14398144415887,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (42036495125625, 22661606722133, [
  (272160,37792318618433,1), (563760,23977727703308,0), (2021879,6240946851829,0), (2143260,36724725091433,1), (4305960,21842540649308,1), (5953500,38372216011508,0), 
  (6395879,7722752802454,1), (6906179,11398671423829,1), (7654500,6829679986508,0), (7926660,21960391882808,1), (8218260,8145800967683,0), (8947379,26102345909329,0), 
  (9797760,20892798355808,0), (11960460,6010613913683,1), (14050260,26109448544558,1), (14779379,14065922134954,1), (15581160,6128465147183,1), (19614960,32215182303683,0), 
  (19663679,19223646706954,0), (22433879,27168206329954,1), (22963500,17202321640883,1), (23527260,18518442622058,0), (25106760,31265440010183,1), (27269460,16383255568058,0), 
  (28800360,38438767296308,1), (29359260,36482090198933,0), (29359379,4993110261829,1), (29869679,8669028883204,1), (30088379,40270490524954,1), (30890160,16501106801558,0), 
  (31910879,23372703368704,1), (32639879,16613588506204,1), (36571500,17081004194633,1), (37013879,18095394456829,1), (37742879,11336279594329,0), (38836260,28891084276433,0), 
  (39565379,36474987563704,1), (40294379,29715872701204,0), (42627179,16494004166329,1), (44109360,6774913825058,1), (44668379,31197678651829,1), (46199160,26873748455933,0), 
  (46490760,13059157540808,0), (47948879,781661770579,1), (50232960,10923970486808,0), (50281679,29596288361329,0), (52322760,31022805117683,0), (52322879,2263467721204,1), 
  (52833179,5939386342579,0), (54145260,39263725930808,1), (57887460,37128538876808,0), (59418360,17147555479433,1), (59535000,11621719113383,1), (59977260,15190878382058,0), 
  (59977379,15365751916204,1), (60706379,8606637053704,0), (61508160,37246390110308,0), (61799760,23431799195183,1), (63257879,26986230160579,1), (63379260,36178796583308,1), 
  (65541960,21296612141183,0), (65590679,13764361625704,0), (67631879,28468036111204,0), (68360879,21708921248704,1), (69162660,21414463374683,1), (71033760,20346869847683,0), 
  (73196460,5464685405558,1), (73245179,26866645820704,1), (75796679,3209743801954,1), (76015379,34811205443704,1), (76545000,32488319868383,0), (76817160,5582536639058,0), 
  (77108760,33804440849558,0), (77837879,17913418287454,0), (78566879,11154303424954,0), (82381860,11688270398183,0), (82940879,12636109375579,1), (83451179,16312027996954,0), 
  (83669879,5876994513079,0), (84199500,16656393132758,1), (84471660,31787105029058,0), (86221379,24256587619954,0), (90595260,35936161690808,1), (90595379,25738393570579,0), 
  (91105679,29414312191954,0), (91324379,18979278708079,1), (92126160,15955178293433,0), (92417760,2140587378308,0), (93146879,2081491551829,1), (93875879,37358871814954,0), 
  (93997260,14887584766433,1), (96159960,5400324308,0), (96208679,24137003280079,1), (97690860,22060912052558,0), (97807500,16535075686508,1), (98249879,38840677765579,0), 
  (98978879,32081562903079,0), (99780660,123251557808,1), (100072260,28345155768308,0), (100801379,15183775746829,1), (101530379,8424660884329,1), (103814460,26209968714308,1), 
  (103863179,37239287475079,1), (105345360,6228985316933,1), (105904260,4272308219558,1), (105904379,9906466834954,1), (106633379,3147351972454,0), (107163000,11197108051508,0), 
  (107726760,12513229032683,0), (113558760,30476876609558,1), (113558879,23008751029954,0), (114069179,26684669651329,1), (114287879,16249636167454,0), (116839379,34629229274329,0), 
  (116960760,9428299685183,1), (119172179,21407360739454,1), (121213260,14644949873933,0), (121213379,36111035224954,0), (121942379,29351920362454,1), (122744160,36700461602183,1), 
  (124615260,35632868075183,0), (126777960,20750683633058,1), (128425500,37280358995258,0), (128867879,7176824294329,0), (129378179,10852742915704,1), (129596879,417709431829,0), 
  (130126500,5737822970258,0), (131419379,25556417401204,1), (132148379,18797302538704,1), (132269760,19800941339558,1), (134432460,4918756897433,1), (135963360,26974268625683,0), 
  (136522260,25017591528308,0), (137251379,13519993626829,0), (138344760,33258512341433,1), (139802879,31899586733704,0), (139924260,3969014603933,0), (142086960,31123325287433,0), 
  (142135679,18677718198829,1), (143617860,11142341890058,1), (143734500,5616505524008,0), (144176760,9185664792683,0), (144905879,26622277821829,0), (145435500,16110464624633,0), 
  (146728379,9724490665579,1), (147578760,30173582993933,0), (149741460,15291398551808,1), (149790179,31780002393829,0), (151389000,31821073914008,0), (151831379,4447181753704,1), 
  (152341679,8123100375079,1), (152560379,39724562016829,0), (153653760,1594658870183,0), (155111879,16067659998079,1), (155233260,14341656258308,0), (158926860,21514983544433,1), 
  (159043500,15989147178383,1), (159485879,17549465948704,0), (161016660,41613818175308,0), (161308260,27799227260183,0), (162037379,35929059055579,0), (162887760,40546224648308,1), 
  (165099179,15948075658204,1), (167140379,30651750143704,1), (167869379,23892635281204,0), (168399000,10651179543383,1), (168671160,25781891439683,1), (169691879,6994848124954,0), 
  (170542260,24714297912683,0), (172704960,9832113470558,1), (174235860,31887625198808,0), (174794760,29930948101433,0), (174794879,1717539213079,0), (175523879,36994919476204,1), 
  (176325660,9949964704058,0), (178196760,8882371177058,1), (180408179,116148922579,0), (182007000,10529862097133,1), (182449379,14819823408079,0), (184271760,22339942178933,1), 
  (185000879,33199416514954,0), (185729879,26440301652454,1), (188013960,20204755124933,0), (188062679,13218433117579,0), (189544860,223771727558,1), (190103760,40303589755808,0), 
  (190103879,27922107603079,1), (190832879,21162992740579,1), (191634660,20322606358433,0), (193505760,19255012831433,1), (195668460,4372828389308,1), (195717179,26320717312579,1), 
  (197199360,26428340117558,0), (197316000,20902503751508,0), (197758260,24471663020183,1), (197758379,41024391798079,1), (198268679,2663815293829,1), (199289160,4490679622808,1), 
  (200309879,17367489779329,0), (201038879,10608374916829,0), (201160260,3423086095808,1), (203371679,39423001507579,0), (205412760,8639736284558,1), (205923179,15766099488829,1), 
  (206141879,5331066004954,0), (207235260,16880657097683,1), (207964379,30469773974329,0), (210977460,14745470043683,1), (212508360,36800981771933,1), (213067260,34844304674558,1), 
  (213067379,25192465062454,1), (213796379,18433350199954,1), (214326000,41769104506508,0), (216347879,36812943306829,0), (218680679,23591074771954,0), (220721879,38294749257454,1), 
  (221232179,41970667878829,1), (221450879,31535634394954,1), (222252660,41067889667183,0), (222544260,27253298752058,1), (224002379,7878732376204,1), (226286460,25118111698058,0), 
  (227817360,5137128300683,0), (228376379,9360538326829,0), (229105379,2601423464329,1), (229635000,10105251035258,1), (231778260,24168369404558,1), (233940960,9286184962433,1), 
  (235471860,31341696690683,1), (237289500,36309819425258,0), (237561660,9404036195933,1), (239432760,8336442668933,0), (243685379,35565106716829,1), (244414379,28805991854329,1), 
  (244944000,20477892689633,0), (245507760,21794013670808,1), (246236879,11908204698079,0), (246965879,5149089835579,1), (247087260,34541011058933,1), (249249960,19658826616808,1), 
  (250780860,41714338345058,1), (250897500,36188501979008,1), (251339879,6630895786204,0), (251850179,10306814407579,0), (252068879,41908276049329,0), (252598500,4645965954008,1), 
  (252870660,19776677850308,0), (253891379,25010488893079,1), (254620379,18251374030579,0), (258552000,20356575243383,1), (258994260,23925734512058,0), (258994379,19733179981204,1), 
  (259504679,23409098602579,1), (260525160,3944751114683,1), (260816760,32166655325183,1), (264607679,18131789690704,1), (266089860,10050484873808,1), (266206500,4524648507758,0), 
  (266648879,32835464176204,0), (267377879,26076349313704,1), (267907500,15018607608383,1), (269929379,2419447294954,1), (270050760,29081725977683,1), (272213460,14199541535558,0), 
  (273744360,36255053263808,0), (274303260,34298376166433,0), (274303379,3901253245579,1), (275032379,39178633508704,0), (275834160,14317392769058,1), (277583879,15521731489954,1), 
  (279867960,40404109925558,0), (281957879,17003537440579,0), (282686879,10244422578079,1), (283216500,25391249262758,1), (283488660,40521961159058,1), (284509379,35383130547454,1), 
  (287522460,24572183189933,1), (287571179,15402147150079,1), (289053360,4591199792558,1), (289612379,30105821635579,1), (290871000,9559322527133,1), (291434760,10875443508308,0), 
  (296707860,30795768182558,0), (297266760,28839091085183,1), (297266879,1171610704954,0), (297777179,4847529326329,0), (297995879,36448990968079,0), (298797660,8858107687808,0), 
  (299818379,19551203811829,1), (300547379,12792088949329,0), (300668760,7790514160808,0), (302831460,34944824844308,0), (302880179,41606715540079,1), (304362360,14963841446933,0), 
  (304479000,9438005080883,0), (304921260,13007164349558,1), (304921379,14273894899954,0), (305431679,17949813521329,1), (305650379,7514780037454,1), (306452160,35062676077808,0), 
  (308323260,33995082550808,1), (312016860,41168409836933,1), (312133500,35642573470883,0), (312575879,27376179094954,0), (313086179,31052097716329,1), (313304879,20617064232454,0), 
  (313834500,4100037445883,1), (315127379,3719277076204,0), (315856379,38996657339329,0), (315977760,18163155815183,1), (318140460,3280971373058,1), (320959379,33719348427454,1), 
  (322781879,16821561271204,1), (325843679,38877072999454,1), (327325860,9504556365683,1), (327884760,7547879268308,0), (329143500,14472679100258,1), (329415660,29603390996558,1), 
  (331165379,23164730603704,1), (335539260,33752447658308,0), (335539379,24646536554329,0), (336268379,17887421691829,0), (336798000,40677247490258,0), (337070160,13771464260933,1), 
  (338941260,12703870733933,1), (342634860,19877198020058,1), (342751500,14351361654008,0), (343922879,30989705886829,1), (344724660,39976032650933,0), (345016260,26161441735808,1), 
  (346474379,7332803868079,0), (348807179,36147430458829,0), (350289360,4045271284433,0), (350848379,8814609818704,1), (353399879,27194202925579,1), (354128879,20435088063079,1), 
  (356412960,8194327946183,1), (356461679,7213219528204,1), (358060500,24724003308383,1), (358502879,21916894013704,1), (359231879,15157779151204,0), (359761500,35217962409008,0), 
  (360033660,8312179179683,1), (361783379,33537372258079,0), (364067460,34398896336183,0), (365715000,8892076572758,0), (366667679,38695096830079,0), (367416000,19386035673383,1), 
  (367688160,34516747569683,0), (367979760,20702156654558,1), (369559260,33449154042683,1), (371721960,18566969600558,1), (373252860,40622481328808,0), (373811879,6084967278079,1), 
  (374540879,41362347541204,1), (375634260,4870229918933,0), (376363379,24464560384954,1), (377213760,17617227307058,1), (379376460,2735042864933,0), (381466379,19187251473079,1), 
  (381976679,22863170094454,0), (382195379,12428136610579,0), (382725000,29758677327758,0), (383288760,31074798308933,0), (384017879,37566844579954,0), (384746879,30807729717454,1), 
  (389120879,32289535668079,1), (389849879,25530420805579,1), (390379500,13926750592133,1), (391672379,8632633649329,0), (392522760,27989868961433,1), (394685460,13107684519308,0), 
  (397504379,38632705000579,1), (398597760,41447439963308,0), (402339960,39312252909308,0), (403870860,19331269511933,1), (404429760,17374592414558,0), (404940179,20133527553829,0), 
  (405158879,9698494069954,1), (405960660,39430104142808,0), (407831760,38362510615808,1), (410043179,14856218641954,0), (411642000,40010001535883,0), (412084379,29559893127454,0), 
  (412594679,33235811748829,1), (412813379,22800778264954,0), (413343000,8467465510883,1), (413906760,9783586492058,1), (419738760,27747234068933,1), (419738879,625682196829,1), 
  (420249179,4301600818204,0), (421269660,7766250671558,1), (422290379,19005275303704,0), (425303460,33852967828058,0), (425352179,41060787031954,0), (427393379,13727966391829,1), 
  (428122379,6968851529329,1), (428924160,33970819061558,0), (429215760,20156228146433,1), (432957960,18021041092433,0), (433006679,12126576101329,1), (434605500,34550716454633,0), 
  (435047879,26830250586829,0), (435558179,30506169208204,1), (436578660,18138892325933,1), (438328379,38450728831204,0), (438449760,17071298798933,0), (440661179,25228860296329,1), 
  (442143360,24244626085058,0), (442702379,39932534781829,1), (443431379,33173419919329,0), (443961000,29212748819633,1), (444233160,2306965590308,0), (445253879,16275632763079,0), 
  (446104260,1239372063308,0), (449914500,2886862983383,0), (451085879,4239208988704,0), (451887660,28511533980308,0), (452179260,14696943065183,0), (452908379,29377916958079,0), 
  (455921460,12561756011183,0), (455970179,9396933560704,0), (458011379,24100608046204,0), (458740379,17341493183704,0), (459270000,39585390474008,0), (459542160,12679607244683,0), 
  (459833760,40901511455183,1), (460562879,443706027454,0), (465106860,18785341003808,0), (465665760,16828663906433,0), (465665879,37202892241204,1), (466176179,40878810862579,0), 
  (466394879,30443777378704,1), (467196660,38884175634683,0), (468946379,6786875359954,0), (471279179,35601501950704,0), (472761360,2953414268183,0), (472878000,39464073027758,0), 
  (473320260,996737170808,0), (474049379,1509566448079,0), (475142760,9237657983933,1), (480532500,23632146292133,0), (480974879,21370965505579,1), (481703879,14611850643079,1), 
  (482233500,34126105392758,1), (482797260,35442226373933,0), (484255379,32991443749954,0), (484376760,6152728636433,0), (486539460,33307039319933,0), (488070360,13326055922558,0), 
  (488187000,7800219556508,1), (488629260,11369378825183,0), (488629379,34473249700579,0), (489358379,27714134838079,1), (491180879,10816347681829,0), (492031260,32357297026433,0), 
  (494242679,32871859410079,0), (495724860,39530624312558,1), (496283879,5539038769954,1), (497814660,17592963817808,1), (498835379,23918631876829,0), (501897179,3937648479454,0), 
  (503379360,23698697576933,1), (504448679,22317241586329,0), (504667379,11882208102454,1), (505197000,28666820311508,1), (505469160,1761037082183,1), (505760760,29982941292683,0), 
  (507218879,30261801209329,0), (507340260,693443555183,1), (511033860,7866770841308,1), (511150500,2340934475258,0), (511592760,5910093743933,1), (512321879,24984492297454,1), 
  (513415260,14151014557058,0), (514144379,8086705141204,0), (517206179,30142216869454,1), (518688360,34071339231308,1), (519247379,2809396229329,1), (519976379,38086776492454,0), 
  (520506000,39039461965883,1), (520778160,12133678736558,0), (521798879,21188989336204,0), (522527879,14429874473704,0), (522649260,11066085209558,1), (526342860,18239412495683,1), 
  (526901760,16282735398308,1), (526901879,15911680424329,0), (527412179,19587599045704,1), (527630879,9152565561829,1), (528160500,23207535230258,1), (528724260,24523656211433,0), 
  (529453379,34291273531204,1), (530303760,37270653599558,1), (532466460,22388469157433,1), (534114000,38918144519633,0), (534556260,450808662683,1), (534556379,29013964619329,1), 
  (535285379,22254849756829,0), (536087160,22506320390933,0), (537107879,5357062600579,0), (540169679,27412574328829,0), (542210760,26655377052683,1), (542210879,79753688704,0), 
  (542939879,35357133951829,1), (544033260,34896297865808,0), (544762379,18459346795579,1), (545491379,11700231933079,0), (545612760,5606800128308,1), (549865379,13182037883704,0), 
  (550594379,6422923021204,1), (551124000,17748250149008,0), (551396160,32878962045308,0), (552416879,31561630990579,1), (555429960,16929184076183,0), (556960860,38984695804433,1), 
  (557077500,33458859438383,0), (557519879,26284322078704,1), (558030179,29960240700079,1), (558248879,19525207216204,1), (559050660,17047035309683,1), (560071379,2627420059954,1), 
  (560921760,15979441782683,1), (563133179,24682931788204,1), (564732000,17626932702758,0), (565903379,32627491411204,1), (566433000,28120891803383,0), (567725879,15729704254954,1), 
  (568454879,8970589392454,1), (570738960,27301825730558,1), (572269860,7320842333183,0), (573557879,3693280480579,0), (574651260,13605086048933,0), (575380379,28831988449954,1), 
  (576109379,22072873587454,0), (578393460,11469898994933,1), (578442179,8851005052579,0), (581212379,16795564675579,0), (581742000,38493533457758,1), (587578860,17693483987558,0), 
  (588648179,40332882354454,1), (588866879,29897848870579,0), (589396500,22661606722133,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (54970801318125, 35016606867916, [
  (5103000,54768020328541,1), (5148360,36131358663766,1), (7371000,2467758179791,0), (7821360,41242022731891,0), (10251479,4180502607233,1), (13426679,48194161036358,1), 
  (15309000,39300045931666,0), (17622479,33715079361608,0), (18027360,25774048335016,0), (18918479,44948719375358,1), (19485479,42992086716608,1), (24021479,27339025446608,1), 
  (25560479,6322222139108,0), (30663479,43683329528483,0), (33838679,32726186639483,0), (35766479,26073635599733,1), (39897479,27524112319733,0), (43137479,637411035983,1), 
  (45000479,9914418390983,0), (45696960,36366305674141,0), (56133000,32398949662291,0), (56178360,13762287997516,1), (56178479,10605661202858,1), (56745360,28172623119391,1), 
  (58446479,2779130567858,0), (61236000,52150363122916,0), (63549479,40140237957233,1), (63954360,38624365526266,0), (64845479,51373877970983,1), (65412479,49417245312233,1), 
  (66951360,12704648722516,1), (69057360,3404977668766,0), (70693679,15486666456983,1), (71487479,12747380734733,0), (75569760,44841018093391,1), (76590479,50108488124108,1), 
  (77335560,37889306230141,0), (79765679,39151345235108,0), (80154479,53515597502858,1), (80672760,9621630235891,1), (85257479,35905903574108,0), (85775760,29373043696516,1), 
  (96208679,37379799449483,1), (96726960,13997235007891,1), (97002479,34640513727233,1), (100566479,38047623105983,1), (104373479,9204289163483,0), (105669479,20437929177233,1), 
  (111517679,39521518981358,0), (112266000,29781292456666,0), (112311360,11144630791891,0), (112311479,36782233259108,0), (112878360,25554965913766,0), (117414360,30896044252516,0), 
  (117414479,19172539330358,1), (117981360,45306379374391,0), (119637000,52203245086666,1), (120087360,36006708320641,0), (120589679,8215396441358,1), (125190360,787320463141,1), 
  (126599760,22471947427141,0), (131184479,42331062169733,0), (131702760,42223360887766,0), (132723479,21314258862233,1), (136805760,7003973030266,1), (137032679,6443850655733,1), 
  (137826479,3704564933483,0), (138571560,52261167016,0), (141908760,26755386490891,0), (146493479,44472781701608,1), (150300479,15629447759108,1), (151596479,26863087772858,0), 
  (152859960,11379577802266,1), (157444679,45946677576983,0), (163908360,3185895247516,1), (165564000,10082760959791,0), (165609479,17771167290983,1), (166905479,29004807304733,0), 
  (168399000,27163635251041,1), (168444360,8526973586266,1), (170667000,29834174420416,0), (172575479,9438480717233,1), (173547360,28278387046891,0), (176220360,33389051115016,1), 
  (177856679,30478703180108,1), (178650479,27739417457858,1), (179395560,48121966215766,1), (181323360,53140464575641,0), (182732760,19854290221516,1), (183753479,10129723529108,0), 
  (186928679,54143381958233,0), (187835760,39605703682141,1), (189601560,32653991818891,1), (191124479,39664300283483,0), (192420479,50897940297233,1), (192938760,4386315824641,1), 
  (198268679,15010728783233,0), (199062479,12271443060983,0), (203889960,43981308454141,0), (208992960,8761920596641,1), (211536479,24196325886608,0), (214095960,28513334057266,0), 
  (214938360,35787625899391,1), (216594000,42684491611666,1), (217935479,17820271971608,0), (219429000,4794564584791,0), (219474360,41128704238141,0), (220041360,568238041891,1), 
  (222147360,46239368306266,1), (223783679,36903861775733,0), (225144360,20319651502516,0), (226800000,27216517214791,0), (227752679,23207433164483,0), (229635000,44297391506041,1), 
  (230425560,25752895549516,0), (231948479,8728351489733,0), (232353360,30771393909391,1), (233244479,19961991503483,1), (238347479,2352297574733,0), (238865760,17236633015891,1), 
  (239886479,36306295585358,1), (240631560,10284921152641,1), (244195679,21435887378858,1), (244989479,18696601656608,1), (245734560,30036334613266,0), (249071760,1768658619016,1), 
  (252360479,48231178410983,0), (253656479,4494017106608,0), (254223479,2537384447858,0), (254919960,21612237787891,1), (257463479,30621484482233,1), (258759479,41855124495983,0), 
  (264607679,5967912981983,0), (265968360,13418555233141,1), (270459000,37396295236666,1), (270504360,18759633571891,0), (270504479,40589734649108,1), (272727000,40066834406041,0), 
  (273679679,29632591760108,1), (274068479,43996844027858,0), (277875479,15153510085358,0), (279738479,24430517440358,0), (280665000,21928320839791,1), (280710360,3291659175016,1), 
  (281277360,17701994296891,0), (283383360,8402323243141,0), (285813479,42731454180983,0), (288486360,28153736703766,1), (290916479,25121760252233,0), (291661560,42886651804516,0), 
  (294480479,28528869630983,0), (294998760,14618975810266,1), (300101760,34370389270891,0), (300150479,8962543043483,0), (305431679,30002765506358,0), (305949960,54213968439766,1), 
  (311052960,18994580582266,0), (311328479,9653785855358,0), (314892479,13060895234108,1), (316155960,38745994042891,0), (319995479,50422002623483,1), (320562479,48465369964733,0), 
  (321534360,51361364223766,1), (323757000,17697763739791,1), (325098479,32812308694733,1), (326592000,34778638031041,1), (327204360,30552311488141,0), (329310360,21252640434391,1), 
  (331740360,35893389826891,0), (331740479,49156612776608,0), (334413360,41004053895016,0), (336798000,19310663634166,0), (337588560,766167677641,1), (339111479,23720388212858,0), 
  (339516360,5784666037516,1), (340407479,34954028226608,0), (340925760,27469293001516,0), (345510479,17344334297858,1), (346028760,47220706462141,0), (351131760,12001318604641,0), 
  (352152479,33688638379733,0), (355327679,22731495490733,1), (360430679,5121801561983,1), (360819479,19486053829733,0), (361386479,17529421170983,0), (366489479,54890528560358,0), 
  (371770679,20959949705108,0), (372564479,18220663982858,0), (373131360,43402628679391,1), (377667360,48743707018141,0), (377667479,610970054108,0), (380842679,44624628483233,1), 
  (382725000,32160980825416,0), (382770360,13524319160641,0), (384993000,34831519994791,0), (385443360,18634983228766,1), (386334479,41379186822233,1), (386901479,39422554163483,1), 
  (387828000,51912394286041,1), (387873360,33275732621266,1), (388440360,47686067743141,1), (392976479,2752689585983,1), (393721560,53119311790141,1), (402161760,44603049256516,0), 
  (403927560,37651337393266,0), (406746479,25911212425358,0), (407264760,9383661399016,1), (413112960,29227240567891,1), (417697679,27385108300733,1), (422055479,28052931957233,1), 
  (425862479,54180399332858,1), (427158479,10443238028483,1), (428697360,26374636351891,1), (429264360,40784971473766,0), (432261479,47804345417858,1), (433006679,29526827832608,1), 
  (436023000,12462449328541,0), (436473360,51236713880641,1), (438109679,11917133903858,1), (438858000,29543323619791,1), (441126000,32213862789166,0), (441576360,16017326023141,0), 
  (442078679,53191506610733,0), (444751560,30750241123891,0), (446274479,38712424935983,1), (448137479,47989432290983,0), (449854560,50501654584516,1), (452673479,32336371020983,1), 
  (459315479,48680675102858,1), (463397760,6766004193391,1), (464418479,31070981174108,1), (467982479,34478090552858,0), (468549479,32521457894108,0), (471789479,5634756610358,1), 
  (474348960,46360996822891,1), (479451960,11141608965391,0), (479727479,33212700705983,0), (480294360,18415900807516,0), (485397360,38167314268141,1), (487053000,45064179980416,0), 
  (488005679,4645863888233,0), (488394479,19010116155983,0), (489933360,43508392606891,0), (490500360,2947926410641,1), (492156000,9844792122916,0), (492201479,45137583531608,0), 
  (492606360,48619056675016,0), (494064479,54414590886608,1), (494991000,26925666414166,0), (497259000,29596205583541,1), (497709360,13399668817516,0), (499345679,20484012031358,1), 
  (500884560,28132583918266,1), (504221760,54835709242141,1), (505987560,47883997378891,1), (508806479,3542141759108,0), (509324760,19616321384641,1), (511090560,12664609521391,1), 
  (512613479,29669609134733,1), (513909479,40903249148483,0), (520275960,4240512696016,1), (520551479,2276751912233,1), (524860679,42377145023858,0), (528829679,28680716412608,1), 
  (534321479,25435274751608,1), (534888479,23478642092858,0), (535815000,20024570144791,0), (535860360,1387908480016,0), (536427360,15798243601891,1), (540918000,39775983605416,0), 
  (543186000,42446522774791,1), (545272679,26909170626983,1), (546021000,4556595747916,0), (546066479,24169884904733,1), (548289000,7227134917291,1), (548739360,46001399469391,1), 
  (549241679,13212742015733,1), (553842360,10782011611891,0), (557017560,25514926712641,1), (560354760,52218052036516,1), (562120560,45266340173266,1), (565457760,16998664179016,1), 
  (566478479,8701910507858,1), (569653679,52715568936983,0), (573849479,38236487262233,0), (576408960,1622855490391,0), (578952479,20626793333483,0), (580248479,31860433347233,0), 
  (580815479,29903800688483,1), (581511960,21374268951016,1), (586890479,48204737429108,1), (587457360,48399974253766,0), (591948000,17406912939166,0), (592560360,13180586396266,0), 
  (595557479,34002152879108,0), (600660479,16392458950358,0), (602766360,52683413317516,1), (606508679,35476048754483,1), (608047560,3145856046391,1), (609975360,8164354406266,1), 
  (612405479,15127069103483,1), (613150560,22897269507016,1), (616487760,49600394830891,0), (619776479,44661645857858,1), (627714479,17268788635358,0), (632541960,53975999602891,1), 
  (632817479,54629896024733,0), (635992679,43672753135733,0), (636381479,3066204085358,1), (637644960,18756611745391,0), (641484479,40427311474733,1), (642051479,38470678815983,1), 
  (642978000,50008643591041,0), (643023360,31371981926266,0), (647332679,4540099960733,1), (648081000,14789255733541,1), (648126360,51123395386891,0), (648126479,1800814238483,1), 
  (650349000,17459794902916,1), (653229479,39161921627858,0), (653796360,30314342651266,1), (655452000,37211208363541,1), (655902360,21014671597516,0), (658287000,54292082654791,1), 
  (660600479,13725697064108,0), (661896479,24959337077858,0), (662414760,7479910704016,0), (667517760,27231324164641,1), (668538479,41303641159733,1), (669283560,20279612301391,1), 
  (672620760,46982737625266,1), (672847679,26433232953233,1), (673641479,23693947230983,0), (677723760,11763349767766,0), (681012479,53228523985358,0), (682308479,9491362680983,1), 
  (682875479,7534730022233,0), (683571960,31606928936641,0), (687411479,46852470070358,1), (693777960,16138954539766,0), (699111000,47390986385416,1), (699723360,43164659842516,1), 
  (701424479,37760549588483,1), (706482000,14842137697291,0), (706932360,53616402249391,1), (707823479,31384495673483,1), (708390479,29427863014733,0), (709929360,27696685445641,1), 
  (713671679,50468085477608,0), (714465479,47728799755358,0), (717138360,38148427852516,0), (720313560,52881342953266,0), (723132479,33526215205358,0), (723650760,24613666959016,1), 
  (725416560,17661955095766,1), (728235479,15916521276608,0), (728753760,44365080419641,1), (728802479,13959888617858,0), (734601960,9237858270391,1), (734877479,32260825358483,1), 
  (739186679,17390417151983,1), (747351479,44185708184108,1), (748647479,448546879733,1), (749214479,53462715539108,0), (750141000,25021915719166,1), (750186360,6385254054391,1), 
  (753750479,37809654269108,1), (754495679,19532136683858,1), (755289360,26136667515016,0), (755289479,16792850961608,1), (755856360,40547002636891,0), (757512000,47443868349166,0), 
  (757962360,31247331583141,1), (760347000,9553941322291,1), (760392360,45888080975641,0), (760392479,54153958350983,1), (760959360,5327614779391,1), (762615000,12224480491666,0), 
  (763567679,43196815461983,0), (766240560,10760858826391,1), (767763479,28717733787233,1), (768168360,15779357186266,1), (769059479,39951373800983,0), (769577760,37463984150266,0), 
  (771343560,30512272287016,0), (774680760,2244596292766,0), (775701479,1324876564733,0), (776446560,50263685747641,1), (780804479,38685983954108,0), (781549560,15044297890141,0), 
  (784886760,41747423214016,1), (785907479,21076290025358,0), (794574479,6873705475358,0), (795837960,26371614525391,0), (800940960,46123027986016,1), (806274000,22404258513541,1), 
  (806319360,3767596848766,1), (808542000,25074797682916,0), (808587479,52752586311608,1), (809494679,49621974057608,1), (811989360,37929345431266,1), (813690479,35142892382858,0), 
  (814986479,46376532396608,1), (816525360,43270423770016,0), (818748000,9606823286041,0), (821628479,7750035160358,0), (829906679,34153999660733,1), (830813760,54597740405266,1), 
  (832579560,47646028542016,0), (835398479,30908557999733,1), (835965479,28951925340983,1), (841246679,49992147803858,1), (841764960,39221931716641,0), (842040479,47252862081608,0), 
  (846349679,32382453875108,1), (846867960,4002543859141,1), (847143479,29643168152858,0), (850318679,18686025263858,1), (850707479,33050277531608,1), (855810479,15440583602858,0), 
  (856377479,13483950944108,1), (857073960,43505370780391,1), (857349360,36369327500641,1), (857916360,50779662622516,0), (862452360,1149939643141,0), (862452479,31784887684733,1), 
  (863019360,15560274765016,0), (865125360,6260603711266,0), (867510000,39538014768541,1), (867555479,14175193755983,0), (870228360,26012017171891,0), (870730679,3218050866983,0), 
  (872613000,4318626911041,0), (875331360,45763430632516,1), (876222479,54943410524108,0), (876740760,12477256278391,0), (876789479,52986777865358,0), (878506560,5525544415141,1), 
  (881325479,37333716595358,0), (883609560,25276957875766,0), (887173679,1446505081358,0), (888712560,45028371336391,0), (892049760,16760695342141,1), (895338479,28241796113483,0), 
  (896634479,39475436127233,0), (897201479,37518803468483,1), (900441479,10632102184733,0), (903000960,1384886653516,1), (907585679,40949332002608,0), (908103960,21136300114141,1), 
  (908379479,38210046280358,1), (914049360,48162005416891,1), (915705000,88069811041,0), (916657679,9643209462608,0), (919152360,12942617559391,1), (922149479,6397767801608,1), 
  (923643000,36920357562916,0), (924255360,32694031020016,0), (928791479,22742071883483,0), (929536560,38127275067016,0), (932873760,9859599072766,0), (937069679,49146036383858,1), 
  (939742560,22659300670141,1), (942561479,45900594722858,0), (943079760,49362425994016,0), (943128479,43943962064108,0), (948927960,14235203844766,1), (953512679,47374490598233,0), 
  (954306479,44635204875983,1), (957870479,48042314254733,1), (962973479,30432620325983,0), (963540479,28475987667233,0), (964236960,18518642908516,1), (966735000,32689800462916,0), 
  (968076479,12822926397233,1), (974718360,50885426550016,1), (974718479,29167230479108,0), (977391360,1025289300016,1), (979776000,34302700357291,0), (982089479,3731005915358,1), 
  (982494360,20776702760641,1), (983385479,14964645929108,1), (983903760,42461329724641,1), (983952479,13008013270358,1), (990027479,31308950010983,0), (995875560,20041643464516,0), 
  (998305679,2742113193233,0), (1000233479,51060363471608,0), (1002501479,43233832836608,1), (1005060960,11617546639141,1), (1007604479,25624138907858,0), (1008900479,36857778921608,0), 
  (1009467479,34901146262858,1), (1010163960,31368960099766,1), (1021212360,23175277545016,1), (1022868000,30072143257291,1), (1024209479,38999498453483,1), (1026315360,42926691005641,0), 
  (1029312479,21389804524733,1), (1029879479,19433171865983,1), (1031418360,7707303148141,1), (1033524360,53378433412516,0), (1035160679,40473394328858,0), (1035954479,37734108606608,1), 
  (1041802560,32891960655766,1), (1045139760,4624284661516,1), (1048428479,49658991432233,0), (1050291479,3965197469108,0), (1055572679,25005419931983,1), (1056090960,44219277291016,0), 
  (1064644679,48670098710108,1), (1065033479,8063549659733,0), (1066296960,28751302894141,1), (1068840479,34191017035358,0), (1070703479,43468024390358,0), (1071399960,48502716354766,0), 
  (1071630000,5032533421666,0), (1072242360,806206878766,0), (1073898000,7703072591041,1), (1075239479,27814963120358,1), (1075984679,9537445535108,1), (1076778479,6798159812858,0), 
  (1079451360,11257949285641,1), (1081087679,46898552924483,0), (1081881479,44159267202233,0), (1082448360,40309033800016,0), (1084554360,31009362746266,1), (1091066760,17474601852766,1), 
  (1092832560,10522889989516,1), (1095651479,12346988723483,1), (1097190479,46300986734108,0), (1097935560,30274303450141,1), (1102293479,28691292805358,1), (1103038560,50025716910766,1), 
  (1107396479,11081598876608,0), (1110571679,124455987608,1), (1110960479,14488708255358,1), (1111527479,12532075596608,0), (1127808360,38749015869391,0), (1127808479,50584425797858,0), 
  (1130031000,5085415385416,0), (1130983679,39627282908858,1), (1131372479,53991535176608,0), (1132866000,22166289676666,0), (1132911360,3529628011891,0), (1133478360,17939963133766,1), 
  (1135179479,25148201234108,1), (1137042479,34425208589108,1), (1138014360,23281041472516,0), (1143117479,52726145329733,0), (1147199760,14856944647141,1), (1148965560,7905232783891,0), 
  (1154068560,27656646244516,0), (1155591479,9680226837233,1), (1156887479,20913866850983,1), (1157405760,54359771568391,1), (1162735679,39997456655108,0), (1163253960,19232549419141,0), 
  (1163529479,37258170932858,0), (1168356960,38983962879766,1), (1168632479,19648477004108,1), (1171807679,8691334115108,0), (1172196479,23055586382858,1), (1173459960,3764575022266,0), 
  (1177866479,3489259795358,1), (1178562960,23515988482891,0), (1178793000,35016606867916,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 37609415422204, [
  (758160,77401884413479,1), (952679,29257622032952,1), (1195679,21891919939202,1), (1632960,56129736766729,0), (1701000,13891854680329,1), (1778760,79051801682479,0), 
  (2459160,53684323671604,1), (2653679,57099975947327,1), (2896679,49734273853577,0), (3139560,28316845660729,0), (3402000,69576562509079,0), (3479760,55334240940604,1), 
  (4354560,34062093293854,1), (4354679,5540061291077,1), (4597679,77576627767952,1), (5034960,8694615282979,0), (5861160,6249202187854,0), (6055560,10344532551979,0), 
  (6055679,33382415205452,0), (6541560,60283992747604,1), (6881760,7899119456854,1), (7562160,61933910016604,1), (7756679,61224769119827,1), (7999679,53859067026077,1), 
  (8505000,77826148854079,1), (9457560,42311679638854,0), (9457679,9664854463577,1), (9700679,2299152369827,1), (10206000,54108588112204,1), (10964160,14498788532854,1), 
  (11158679,37507208377952,0), (11401679,30141506284202,0), (11644560,68533579092604,1), (11838960,72628909456729,1), (11907000,30391027370329,1), (12859560,74278826725729,1), 
  (12859679,65349562292327,1), (13102679,57983860198577,1), (13345560,44816018350729,1), (13685760,71833413630604,0), (14366160,46465935619729,0), (14560560,50561265983854,0), 
  (14560679,13789647636077,0), (14803679,6423945542327,0), (16067160,22748374877854,1), (16261679,41632001550452,0), (16504679,34266299456702,1), (16941960,1476227231104,0), 
  (17087760,24398292146854,1), (17768160,78433082706604,0), (17962560,3126144500104,1), (17962679,69474355464827,1), (18205679,62108653371077,0), (18642960,57160935059854,1), 
  (18711000,14923052973454,1), (19469160,54715521964729,1), (19663560,58810852328854,1), (19906679,10548738714827,0), (20343960,33443374317979,0), (20489760,56365439233729,1), 
  (21364679,45756794722952,0), (21607679,38391092629202,1), (22113000,46890200060329,1), (23065560,11375730845104,0), (23065679,73599148637327,1), (23308679,66233446543577,1), 
  (23551560,61315191040729,1), (23745960,65410521404854,1), (24766560,67060438673854,1), (24766679,22039233981077,0), (25009679,14673531887327,0), (25446960,41692960662979,0), 
  (25515000,78857347147204,0), (26467560,43342877931979,0), (26467679,49881587895452,1), (26710679,42515885801702,1), (26953560,13880069556979,0), (27216000,55139786405329,1), 
  (27293760,40897464836854,1), (27974160,15529986825979,1), (28168560,19625317190104,0), (28168679,77723941809827,0), (28411679,70358239716077,0), (28848960,73660107749854,0), 
  (28994760,17179904094979,1), (29869560,75310025018854,0), (29869679,26164027153577,1), (30112679,18798325059827,1), (30355560,45847216643854,1), (30618000,7704664921579,1), 
  (31376160,47497133912854,0), (31570560,51592464276979,0), (31570679,54006381067952,1), (31813679,46640678974202,1), (32319000,63389372750329,1), (32396760,49147051181854,1), 
  (33077160,23779573170979,0), (33271560,27874903535104,0), (33271679,2446466411702,0), (33514679,74483032888577,0), (34020000,39671812008454,1), (34097760,25429490439979,0), 
  (34778160,62012429104,1), (34972560,4157342793229,1), (34972679,30288820326077,1), (35215679,22923118232327,1), (35458560,54096802988854,0), (35798760,1711929698104,1), 
  (36673560,59842050621979,1), (36673679,58131174240452,0), (37159560,30379242246979,1), (37353960,34474572611104,1), (37422000,71638959095329,1), (37499760,57396637526854,0), 
  (38180160,32029159515979,0), (38374560,36124489880104,1), (38374679,6571259584202,1), (38617679,78607826061077,0), (38860560,6661681505104,0), (39054960,10757011869229,0), 
  (39123000,47921398353454,1), (39200760,33679076784979,0), (39881160,8311598774104,0), (40075560,12406929138229,0), (40075679,34413613498577,0), (40318679,27047911404827,0), 
  (40755960,66441719697979,0), (40824000,24203837611579,0), (40901760,9961516043104,0), (41776560,68091636966979,0), (41776679,62255967412952,0), (42019679,54890265319202,1), 
  (42262560,38628828591979,1), (42456960,42724158956104,1), (42525000,486276869704,0), (43477679,10696052756702,1), (43720679,3330350662952,0), (44226000,56170984698454,1), 
  (44303760,41928663129979,1), (45178560,20656515483229,0), (45178679,38538406671077,0), (45421679,31172704577327,1), (45927000,32453423956579,1), (46879560,76341223311979,0), 
  (46879679,66380760585452,1), (47122679,59015058491702,1), (47559960,50973745301104,1), (47628000,8735863214704,1), (47705760,73895810216854,0), (48386160,48528332205979,0), 
  (48580560,52623662570104,0), (48580679,14820845929202,1), (48823679,7455143835452,0), (49066560,23160854195104,1), (49260960,27256184559229,1), (49329000,64420571043454,1), 
  (49406760,50178249474979,1), (50087160,24810771464104,1), (50281679,42663199843577,1), (50524679,35297497749827,1), (50767560,78845562023854,1), (51030000,40703010301579,0), 
  (51107760,26460688733104,1), (51788160,1093210722229,0), (51982679,70505553757952,0), (52225679,63139851664202,1), (52468560,55128001281979,0), (52662960,59223331646104,1), 
  (52731000,16985449559704,1), (53489160,56777918550979,1), (53683560,60873248915104,1), (53683679,18945639101702,1), (54363960,35505770904229,1), (55190160,33060357809104,1), 
  (55384560,37155688173229,0), (55384679,46787993016077,0), (55627679,39422290922327,0), (56064960,11788210162354,1), (56133000,48952596646579,0), (56891160,9342797067229,0), 
  (57085560,13438127431354,1), (57085679,74630346930452,0), (57328679,67264644836702,1), (57571560,63377587626979,0), (57765960,67472917991104,0), (58786560,69122835260104,0), 
  (58786679,23070432274202,0), (59029679,15704730180452,1), (59272560,39660026885104,0), (59535000,1517475162829,0), (60487679,50912786188577,0), (60730679,43547084094827,0), 
  (60973560,15942466143229,0), (61994160,17592383412229,0), (62188679,78755140102952,1), (62431679,71389438009202,0), (62674560,71627173971979,1), (62937000,33484622249704,1), 
  (63014760,19242300681229,1), (63889560,77372421605104,0), (63889679,27195225446702,1), (64132679,19829523352952,1), (64638000,9767061507829,0), (65590560,53654860863229,1), 
  (65833679,47671877267327,0), (66076560,24192052488229,1), (66416760,51209447768104,0), (67097160,25841969757229,1), (67291560,29937300121354,0), (67291679,3477664704827,1), 
  (67534679,75514231181702,1), (67971960,4569822110479,0), (68040000,41734208594704,1), (68117760,27491887026229,1), (68798160,2124409015354,0), (68992679,31320018619202,0), 
  (69235679,23954316525452,1), (69478560,56159199575104,1), (69672960,60254529939229,0), (69741000,18016647852829,0), (69818760,3774326284354,0), (70693560,61904447208229,1), 
  (70693679,59162372533577,1), (70936679,51796670439827,1), (71179560,32441638833229,1), (71373960,36536969197354,0), (71442000,73701355681579,1), (71519760,59459034113104,1), 
  (72394679,7602457877327,1), (72637679,236755783577,0), (73143000,49983794939704,0), (73220760,35741473371229,0), (74095560,14469325724479,0), (74095679,35444811791702,0), 
  (74338679,28079109697952,0), (74775960,68504116284229,1), (74844000,26266234197829,1), (75796560,70154033553229,0), (75796679,63287165706077,0), (76039679,55921463612327,0), 
  (76282560,40691225178229,1), (76545000,2548673455954,0), (76622760,67708620458104,1), (77497679,11727251049827,1), (77740679,4361548956077,1), (77983560,16973664436354,1), 
  (79004160,18623581705354,0), (79441679,32203902870452,1), (79878960,76753702629229,0), (80705160,74308289534104,1), (80899560,78403619898229,0), (80899679,67411958878577,1), 
  (81142679,60046256784827,0), (81648000,10798259800954,0), (81725760,75958206803104,0), (82600679,15852044222327,0), (82843679,8486342128577,1), (83086560,25223250781354,0), 
  (83280960,29318581145479,0), (83349000,66482967629704,0), (83426760,52240646061229,0), (84107160,26873168050354,0), (84301560,30968498414479,1), (84301679,43694398136702,0), 
  (84544679,36328696042952,0), (84787560,1505690039479,1), (85050000,42765406887829,1), (85808160,3155607308479,1), (86002560,7250937672604,0), (86002679,71536752051077,1), 
  (86245679,64171049957327,1), (86488560,57190397868229,1), (86682960,61285728232354,0), (86751000,19047846145954,0), (87509160,58840315137229,1), (87703679,19976837394827,0), 
  (87946679,12611135301077,1), (88189560,33472837126354,1), (88383960,37568167490479,1), (88452000,74732553974704,1), (88529760,60490232406229,1), (89404560,39218084759479,1), 
  (89404679,47819191309202,0), (89647679,40453489215452,1), (90230760,36772671664354,1), (91105560,15500524017604,0), (91105679,75661545223577,0), (91348679,68295843129827,0), 
  (91785960,69535314577354,1), (92612160,67089901482229,0), (92806679,24101630567327,0), (93049679,16735928473577,1), (93486960,45817753835479,1), (93555000,3579871749079,0), 
  (93632760,68739818751229,0), (94507560,47467671104479,1), (94507679,51943984481702,1), (94750679,44578282387952,1), (95187960,22100193093604,0), (95333760,45022258009354,1), 
  (96014160,19654779998479,0), (96208560,23750110362604,0), (96208679,384069825452,1), (96451679,72420636302327,1), (96957000,35547018835954,0), (97034760,21304697267479,0), 
  (97715160,75339487827229,0), (97909560,32549620729,0), (97909679,28226423739827,1), (98152679,20860721646077,1), (98589960,54067340180479,1), (98658000,11829458094079,1), 
  (98735760,76989405096229,1), (99610560,55717257449479,1), (99610679,56068777654202,0), (99853679,48703075560452,0), (100359000,67514165922829,1), (100436760,53271844354354,1), 
  (101117160,27904366343479,0), (101311560,31999696707604,0), (101311679,4508862997952,0), (101554679,76545429474827,1), (101991960,6632218696729,1), (102137760,29554283612479,1), 
  (103012679,32351216912327,1), (103255679,24985514818577,1), (103692960,62316926525479,1), (103761000,20079044439079,0), (104713560,63966843794479,1), (104713679,60193570826702,1), 
  (105199560,34504035419479,0), (106414560,40249283052604,0), (106657679,1267954076702,0), (106900560,10786474677604,0), (107094960,14881805041729,1), (107163000,52046191525954,0), 
  (107240760,37803869957479,0), (108115560,16531722310729,1), (108115679,36476010084827,0), (108358679,29110307991077,0), (108795960,70566512870479,0), (108864000,28328630784079,0), 
  (109816560,72216430139479,0), (109816679,64318363999202,0), (110059679,56952661905452,1), (110302560,42753621764479,0), (111323160,44403539033479,1), (111517560,48498869397604,1), 
  (111760679,5392747249202,1), (112197960,23131391386729,0), (112266000,60295777870954,1), (113218560,24781308655729,1), (113218679,40600803257327,0), (113461679,33235101163577,1), 
  (113704560,74720768851354,1), (113898960,78816099215479,0), (114725160,76370686120354,0), (114919560,1063747913854,0), (114919679,68443157171702,0), (115162679,61077455077952,1), 
  (115745760,78020603389354,0), (116620560,56748455742604,1), (116620679,16883242515452,0), (117106560,27285647367604,1), (117300960,31380977731729,1), (118127160,28935564636604,1), 
  (118321679,44725596429827,1), (118564679,37359894336077,1), (119001960,7663416989854,1), (119828160,5218003894729,1), (120022560,9313334258854,0), (120022679,72567950344202,0), 
  (120265679,65202248250452,1), (120702960,63348124818604,0), (120848760,6867921163729,1), (121723560,64998042087604,0), (121723679,21008035687952,0), (121966679,13642333594202,1), 
  (122209560,35535233712604,1), (122403960,39630564076729,1), (123424679,48850389602327,1), (123667679,41484687508577,1), (123910560,11817672970729,0), (124250760,38835068250604,1), 
  (125125560,17562920603854,1), (125125679,76692743516702,0), (125368679,69327041422952,1), (125611560,67502380799479,0), (125805960,71597711163604,0), (125874000,29359829077204,0), 
  (125951760,15117507508729,1), (126632160,69152298068479,1), (126826560,73247628432604,1), (126826679,25132828860452,0), (127069679,17767126766702,1), (127506960,47880150421729,1), 
  (127575000,5642268335329,1), (128527679,52975182774827,0), (128770679,45609480681077,0), (130034160,21717176584729,1), (130228560,25812506948854,0), (130228679,1415268118577,0), 
  (130471679,73451834595452,0), (130714560,75751967144479,1), (130908960,445028937979,1), (130977000,37609415422204,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 108717408033352, [
  (6906179,11363154219476,1), (10361639,37243285096076,1), (14152439,66167097388451,1), (14516820,19497438469627,1), (15002820,30147377144002,1), (19255320,28752226512127,0), 
  (19547039,5470245923201,0), (20786339,22201654867451,0), (22317120,7570200396877,0), (22851720,31896081476377,1), (22963500,75961697545852,1), (33325139,20865429852326,1), 
  (34564439,37596838796576,1), (37115939,49789242144701,0), (37626120,27769555197502,0), (37966320,123501152033377,0), (41222520,30913410161752,0), (42218820,122106001401502,1), 
  (43749839,5823799623701,0), (44226000,68985944386477,0), (45815220,125249856365752,1), (52833179,104716929108851,1), (53275320,17591021457127,1), (57527820,16195870825252,1), 
  (61236000,63405341858977,1), (65474039,98824020812576,1), (66713339,115555429756826,0), (69556439,42666174943451,1), (76238820,110944796346502,1), (79252139,114219204741701,1), 
  (80491439,4841128309076,1), (83042939,17033531657201,1), (84087720,112693500678877,1), (88554179,23191605228851,1), (91061820,120494212472752,1), (92519939,26288319699701,1), 
  (98862120,108566974400002,0), (102458520,111710829364252,0), (105462000,23673878212102,0), (107051220,79937790191377,1), (111517679,6813749985101,0), (114025320,87738501985252,0), 
  (114511320,98388440659627,0), (121825620,75811263912502,0), (122360220,100137144992002,0), (122472000,18093275684602,0), (125179139,81463494254201,0), (134481179,116545380118226,0), 
  (135603839,66421864025576,0), (137474820,65632730172127,0), (143734500,11117522525227,0), (145435500,111447050573977,1), (148142639,65085639010451,1), (149381939,81817047954701,0), 
  (151933439,94009451302826,1), (152783820,85832084972752,0), (157328039,33312599837576,0), (157444679,100167524874476,1), (160098120,63254908225627,0), (163694520,66398763189877,1), 
  (167650679,22827652890101,0), (171106139,48707783766701,0), (172345439,65439192710951,1), (175261320,42426435810877,1), (179999820,51681223853377,0), (180291539,16934744593826,0), 
  (180408179,83789669630726,0), (183061620,30499197738127,1), (183596220,54825078817627,1), (194069639,32329928522951,1), (198710820,20320663997752,1), (201967020,53842407503002,0), 
  (202963320,18925513365877,1), (203371679,67411814386976,0), (206559720,22069368330127,0), (207337439,70508528857826,1), (213533820,29870080124002,1), (213577679,116181427779476,1), 
  (217033139,15952073279201,0), (220823939,44875885571576,0), (221868720,42268723130752,0), (226335179,51033959143226,0), (227457839,910443050576,1), (227934000,59159231240227,1), 
  (241235820,6369157679002,1), (244832220,9513012643252,0), (249182039,93910664239451,1), (250421339,110642073183701,0), (251806320,17313724437127,0), (263203020,8530341328627,0), 
  (272145539,77532808995701,0), (273384839,94264217939951,1), (275255820,121317438000877,0), (279508320,119922287369002,1), (283216500,41022273025852,0), (286166520,101884116218002,0), 
  (289170000,13847165065852,0), (289714439,121851805217201,0), (295109039,61154953751951,0), (308887139,76550137681076,1), (310126439,93281546625326,0), (318072539,44777098508201,0), 
  (319311839,61508507452451,1), (320842620,86183905566877,0), (321489000,28465917338977,0), (322154939,114728738015951,0), (335641439,89096094729701,1), (336005820,65355433152127,1), 
  (336491820,76005371826502,1), (342275339,45130652208701,0), (343806120,53428195079377,1), (345118439,98350882772201,0), (347402520,56572050043627,1), (359115120,73627549880002,1), 
  (359455320,43249661339002,1), (363999539,12021388020701,0), (364116179,78876313057601,1), (365715000,114843939068977,1), (374278320,52799077465252,0), (374764320,63449016139627,1), 
  (377777639,27416571949826,0), (379016820,62053865507752,0), (379016939,44147980894076,1), (382613220,65197720472002,1), (382725000,109263336541477,1), (385675020,44015694356752,1), 
  (388678500,82088228581477,0), (391045439,65595172284701,1), (397285679,111268071206351,0), (400741139,11038716706076,0), (404531939,39962528998451,1), (405688500,76507626053977,1), 
  (408638520,11259983869252,1), (410043179,46120602570101,1), (411165839,122106571854326,0), (412550820,40242721778377,0), (420249179,94890215962601,1), (420351120,28315483705627,0), 
  (423704639,120770346839201,1), (426951000,69531872894602,1), (433006679,29742747326351,0), (434129339,105728716610576,1), (436000320,18136949965252,0), (436972439,32839461797201,1), 
  (440252820,16741799333377,1), (443212679,78512360718851,1), (443314620,121669258595002,0), (446668139,104392491595451,0), (446911020,124813113559252,1), (447907439,121123900539701,0), 
  (449914500,36776162407102,0), (455970179,13364892082601,1), (458623620,15759128018752,1), (458963820,111490724854627,1), (466176179,62134505475101,0), (466812720,113239429187002,0), 
  (480056339,72973006123076,0), (481587120,109112902908127,0), (485183520,112256757872377,1), (496385939,100560593400326,1), (501488820,97539218535877,1), (505197000,18639204192727,1), 
  (505862939,109815381442826,0), (516797939,71990334808451,0), (519859620,96556547221252,0), (520199820,66178658680252,1), (523456020,99700402185502,0), (524452320,64783508048377,0), 
  (524744039,23485886691326,0), (525983339,40217295635576,1), (526459500,11663451033352,0), (528048720,67927363012627,1), (528826439,93437526199076,1), (535066679,13000939743851,1), 
  (539761320,84982862849002,1), (542823120,63800836733752,0), (546419520,66944691698002,0), (547707539,7108031447576,1), (557986320,42972364319002,1), (558030179,122732569876976,1), 
  (562724820,52227152361502,0), (565276439,51427027669076,0), (566321220,55371007325752,1), (566433000,99436623395227,1), (569383020,34188981210502,0), (571910339,7461585148076,1), 
  (574753439,60681815711576,0), (588239939,35049172425326,0), (593634539,100461806336951,0), (594873839,117193215281201,0), (596258820,30416008632127,0), (600997320,39670796674627,0), 
  (604059120,18488770559377,0), (604593720,42814651638877,0), (607655520,21632625523627,1), (611203439,18671317181576,1), (619368120,38688125360002,1), (623960820,6915086187127,1), 
  (626920679,73599004145726,1), (630376139,99479135022326,1), (634166939,2293461937826,1), (639561539,67706095849451,1), (640800839,84437504793701,0), (642331620,5932414872502,0), 
  (642978000,74323912021477,0), (645928020,9076269836752,1), (648931500,47148804061477,1), (649884179,57221148901976,0), (654578939,99832688722826,0), (657494820,111213427834627,0), 
  (662641679,118183165642601,1), (663764339,68059649549951,1), (665295120,99286189761877,1), (666607439,121279880113451,0), (676303139,66723424534826,1), (677542439,83454833479076,1), 
  (680093939,95647236827201,1), (680944320,89107656021502,0), (685605179,101805310398851,1), (686727839,51681794306201,0), (687204000,34592448374602,1), (688905000,8812491046477,1), 
  (695767320,98657072147752,1), (695811179,24465438414476,1), (700505939,67076978235326,1), (703057439,79269381583451,1), (707164020,89873689039252,1), (708452039,18572530118201,1), 
  (710167500,1836737887102,1), (712534439,88524169625951,1), (719216820,76551300334627,0), (723469320,75156149702752,1), (732654839,18926083818701,0), (734039820,86100716460877,1), 
  (735497939,72146314382201,1), (741840120,74173478388127,0), (745193639,17589858803576,0), (748984439,46513671095951,1), (750029220,45544294179502,0), (754379039,111926305007576,0), 
  (755618339,2548228574951,0), (757003320,53345005973377,0), (757489320,63994944647752,0), (758461439,55768459138451,0), (764701679,101441358060101,0), (764803620,41417767900627,0), 
  (769396439,17943412504076,0), (771947939,30135815852201,1), (786712500,102833511890227,0), (788413500,77053554562102,1), (795275820,40788650286502,1), (795761820,51438588960877,0), 
  (800306039,79170594520076,1), (800422679,19916034180101,1), (801545339,95902003464326,0), (803076120,28861412213752,0), (803722500,97252909362727,1), (806672520,32005267178002,0), 
  (809676000,70077801402727,1), (810628679,68685647572601,0), (818725320,18682878473377,0), (822977820,17287727841502,0), (823269539,62792739276326,0), (823386179,3538178936351,1), 
  (824508839,79524148220576,1), (827351939,6634893407201,0), (837047639,78187923205451,1), (838286939,94919332149701,1), (840838439,107111735497826,1), (841688820,112036653362752,1), 
  (844945020,19448911491127,1), (846233039,46414884032576,0), (846349679,113269809069476,0), (847472339,63146292976826,1), (847948500,57521445715852,1), (849649500,31741488387727,0), 
  (856555679,35929937085101,1), (860011139,61810067961701,1), (861250439,78541476905951,1), (864312120,109658831416252,0), (870435839,46768437733076,0), (870912000,24765735228352,0), 
  (873278939,99988668296576,1), (879475320,88830359001502,0), (882974639,45432212717951,1), (887810220,101229002008252,1), (890872020,80046975893002,1), (892276679,80514098581976,1), 
  (893399339,30390582489326,0), (894784320,109029713802127,1), (896242439,83610813052826,0), (906181020,100246330693627,1), (909184500,12209379541477,1), (915123539,123390803678201,1), 
  (915240179,64136243338226,1), (917747820,76274003314627,1), (918233820,86923941989002,0), (919205939,67232957809076,0), (925548120,64346765241877,0), (926082720,88672646321377,1), 
  (926194500,6628777013977,0), (928901639,12676502230451,1), (938087039,107012948434451,1), (938203679,47758388094476,0), (940857120,84546120042502,1), (945449820,52773080869627,0), 
  (947457000,125762509231477,0), (948409679,96528001486976,1), (949046220,55916935833877,0), (955655939,25222459279076,1), (961050539,90635093190701,0), (961167179,31380532850726,1), 
  (963820620,51790409555002,0), (965132939,34477247321576,1), (967417020,54934264519252,0), (971373179,80150146243226,1), (974828639,106030277119826,1), (978619439,8844604035326,0), 
  (978983820,30961937140252,0), (984014039,74257237946951,1), (984130679,15002677606976,0), (985253339,90988646891201,1), (987430500,87426196216477,0), (990380520,22178554031752,0), 
  (1005689520,42377908832377,1), (1006685820,7461014695252,1), (1008216839,74610791647451,1), (1008693000,80450443057102,0), (1010282220,10604869659502,1), (1010394000,54670485728977,1), 
  (1011059939,1721536834076,1), (1017256320,18405581453377,1), (1021994820,27660369495877,0), (1024546439,102198378924701,1), (1025056620,6478343380627,1), (1025591220,30804224460127,0), 
  (1025703000,74869840529602,1), (1030057679,108356452496351,1), (1031180339,58232936403701,0), (1031656500,47694732569602,1), (1034023439,111453166967201,0), (1043719139,56896711388576,1), 
  (1047509939,85820523680951,1), (1048554720,124157999349502,0), (1051616520,102975973234252,1), (1052904539,25123672215701,1), (1055528820,5849225766502,0), (1056986939,95075311723451,0), 
  (1063227179,14638725268226,1), (1063329120,120031473070627,1), (1066682639,40518856144826,1), (1066925520,123175328034877,1), (1069929000,35138376882727,0), (1071518220,91402288862002,1), 
  (1075868039,8745816971951,1), (1078978320,109852939330252,1), (1079950439,78697456479701,0), (1086827220,111601643662627,0), (1089889020,90419617547377,0), (1090885439,40872409845326,0), 
  (1093436939,53064813193451,1), (1098831539,118477447105076,1), (1098948179,59222886765101,0), (1100070839,9099370672451,1), (1101601620,107475117383752,0), (1106194320,75702078210877,1), 
  (1109790720,78845933175127,1), (1109902500,122911549244602,0), (1116400439,36686957949701,0), (1121795039,102099591861326,0), (1123034339,118831000805576,1), (1131165000,115935796085227,0), 
  (1139363939,20309102705951,1), (1139728320,53890934481502,0), (1140214320,64540873155877,1), (1144466820,63145722524002,0), (1147528620,41963696408752,0), (1148063220,66289577488252,0), 
  (1148175000,110355193557727,1), (1151125020,45107551373002,1), (1162327439,3931247462201,0), (1162837620,62163051209377,0), (1166434020,65306906173627,0), (1167722039,69343881373826,1), 
  (1167838679,10089321033851,1), (1168961339,86075290318076,1), (1169437500,103379440398352,0), (1171026720,33533867000752,1), (1171138500,77599483070227,0), (1178000820,41334578794627,1), 
  (1181500139,84739065302951,0), (1182739320,50589366837127,0), (1182739439,101470474247201,0), (1185290939,113662877595326,1), (1189397520,32551195686127,0), (1190802179,119820951166976,0), 
  (1201450320,19228806981502,1), (1204463639,68361210059201,0), (1205702820,17833656349627,0), (1205702939,85092619003451,1), (1209299220,20977511313877,0), (1214888339,53319579830576,1), 
  (1216273320,28778223107752,1), (1217731439,106539810394076,1), (1224073620,16850985035002,0), (1227427139,51983354815451,0), (1232262720,114331286203252,0), (1236729179,87065240679476,1), 
  (1237851839,36941724586826,1), (1240694939,90161955150326,0), (1246935179,9725368695101,1), (1247037120,110204759924377,0), (1247683500,52486771696477,1), (1250390639,35605499571701,0), 
  (1250633520,113348614888627,1), (1254181439,64529311864076,0), (1259576039,3832460398826,0), (1259692679,70687385435726,1), (1262346120,4294629348127,1), (1262686320,100026226184002,0), 
  (1269898679,119456998828226,0), (1270535220,101774930516377,1), (1273354139,19227644327951,0), (1274593439,35959053272201,0), (1277509320,109575642310252,1), (1277995320,120225580984627,1), 
  (1282539539,113564090531951,0), (1285309620,97648404237502,0), (1286621939,57406244662826,1), (1288906020,100792259201752,0), (1291909500,12755308049602,0), (1296317639,2849789084201,1), 
  (1297556939,19581198028451,0), (1305503039,97186235288201,1), (1305619679,37931674948226,1), (1308807720,89218574829502,1), (1323071939,15395746132826,1), (1323582120,85092048550627,0), 
  (1327178520,88235903514877,0), (1329705839,97539788988701,0), (1331771220,56462864342002,0), (1331883000,100528480411477,1), (1332548939,24650534175326,0), (1338745320,64263576135877,1), 
  (1338789179,70323433096976,1), (1339231320,74913514810252,0), (1342244639,96203563973576,1), (1343483939,112934972917826,0), (1347192000,120727835212102,0), (1350142020,55480193027377,0), 
  (1351546679,5175964460726,0), (1352669339,81161933744951,1), (1353145500,93552727252102,1), (1355512439,8272678931576,1), (1362194820,42157804322752,1), (1366447439,96557117674076,0), 
  (1374393539,48052669556951,0), (1375632839,64784078501201,1), (1378475939,118004309064701,0), (1388171639,63447853486076,0), (1391962439,92371665778451,0), (1393007220,11150798167627,0), 
  (1397357039,31674814313201,1), (1399981320,18951509961502,1), (1401439439,101626453820951,1), (1404719820,28206298004002,1), (1407781620,7024271888752,0), (1408428000,75415769037727,0), 
  (1411135139,47069998242326,1), (1412374439,63801407186576,0), (1414925939,75993810534701,1), (1423090620,27223626689377,1), (1423430820,122955223525252,0), (1427683320,121560072893377,1), 
  (1430643179,4812012121976,1), (1431279720,124703927857627,1), (1431391500,42660058550227,0), (1434098639,30692142998576,1), (1438253820,6395154274627,1), (1438739820,17045092949002,1), 
  (1446054120,120577401578752,1), (1446700500,62859413350852,1), (1447366439,68870743333451,1), (1453606679,114543642255101,0), (1458301439,31045696699076,1), (1460852939,43238100047201,0), 
  (1461217320,99748929164002,1), (1461703320,110398867838377,1), (1465955820,109003717206502,0), (1466247539,108650733958826,0), (1466364179,49396173618851,0), (1469017620,87821691091252,1), 
  (1470329939,52492888089701,0), (1480025639,124045917887951,0), (1481264939,14667841455326,0), (1489211039,92272878715076,0), (1490450339,109004287659326,1), (1492515720,79391861683252,1), 
  (1499489820,87192573477127,1), (1499533679,81787931767601,1), (1499975820,97842512151502,1), (1502989139,107668062644201,0), (1506779939,10482389559701,1), (1507290120,75265335404377,1), 
  (1510886520,78409190368627,1), (1512174539,75895023471326,0), (1513413839,92626432415576,0), (1516256939,19737177602201,1), (1522453320,54436862989627,0), (1522497179,65410076523851,1), 
  (1522939320,65086801664002,0), (1529743439,120214019692826,1), (1530788220,66835505996377,0), (1530900000,110901122065852,1), (1539220439,3359322358451,1), (1552162500,103925368906477,0), 
  (1552706939,103836164449076,0), (1559340839,59870721928076,0), (1562183939,113090952491576,1), (1565464320,51135295345252,0), (1568424179,32654366036351,1), (1569172500,98344766378977,0), 
  (1571879639,58534496912951,0), (1573118939,75265905857201,1), (1582304339,43492866684326,1), (1584175320,19774735489627,0), (1590435000,91369013219602,0), (1592024220,21523439822002,1), 
  (1594843139,42156641669201,0), (1598998320,29324151615877,0), (1604028539,10383602496326,1), (1604145179,77238527533226,0), (1605267839,27115011440576,0), (1619045939,42510195369701,1), 
  (1621597439,54702598717826,1), (1621961820,122677926505252,0), (1630296720,8967084135127,1), (1633358520,113894543396752,1), (1642009439,26132340125951,1), (1645411320,100572154692127,1), 
  (1648667520,7984412820502,1), (1649663820,99177004060252,0), (1651194839,120468786329951,0), (1653372000,20276989717102,0), (1660234320,110121570818377,0), (1660720320,120771509492752,1), 
  (1664972820,119376358860877,1), (1664972939,9754484882201,1), (1668569220,122520213825127,1), (1668681000,40476344517727,0), (1671631020,101338187709877,0), (1672919039,87359522141951,0), 
  (1674158339,104090931086201,1), (1683197820,77365860330877,1), (1683241679,76874575194476,0), (1686697139,102754706071076,0), (1687936439,119486115015326,1), (1691644500,7720634030227,0), 
  (1694594520,68582477222377,1), (1695882539,70981666898201,1), (1695999179,11727106558226,1), (1706307120,85637977058752,1), (1714496220,57008792850127,1), (1718846039,54603811654451,1), 
  (1718962679,121458736691351,1), (1721956320,75459443318377,1), (1722928439,124555451162201,1), (1729805220,77208147650752,0), (1732624139,69998995583576,1), (1736414939,98922807875951,0), 
  (1741926179,105080881447601,0), (1743048839,54957365354951,1), (1744579620,73081621371877,1), (1755587639,53621140339826,0), (1756826939,70352549284076,0), (1759378439,82544952632201,0), 
  (1767543120,40325910884377,1), (1768189500,108717408033352,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 95582859408514, [
  (7552440,92773147353364,1), (9083459,39910485332957,0), (10206000,30435390772264,1), (11537759,64205170497707,1), (12009179,31413411397607,0), (16737840,109806116806864,1), 
  (22963500,12055797665389,1), (28037459,51478970386082,0), (33169500,73017814406014,0), (35691959,58576040991707,0), (41776679,115061790586982,1), (41888340,48350164749364,0), 
  (42252840,73046930593114,1), (43346459,65673111597332,1), (44294159,72557010118832,1), (51948659,79654080724457,0), (56711459,98082200809832,1), (60526559,109626422373707,0), 
  (65216340,115629354226864,0), (68890500,97220644932889,1), (79140240,75391823518489,1), (87815340,7405526639989,1), (88082759,9066391177082,0), (88179840,32102292483739,1), 
  (88325640,92424792971989,0), (93282959,117978261994832,0), (95737259,16163461782707,0), (99406440,10883871134614,0), (102103740,117974247152239,0), (103391759,23260532388332,1), 
  (108591959,6062917829207,0), (110667179,52825940660732,0), (112236959,3437261671082,1), (114817500,56276006823514,1), (118321679,59923011266357,0), (122369940,53466294768364,0), 
  (125976179,67020081871982,0), (128493659,24515301403832,1), (133256459,42943421489207,1), (136148159,31612372009457,0), (140910959,50040492094832,1), (143802659,38709442615082,0), 
  (144726059,61584713658707,1), (145333440,96048718402114,1), (148030740,77029609042864,0), (148565459,57137562700457,1), (154518840,113081687855614,1), (156705840,9043312164364,1), 
  (157216140,94062578496364,0), (164627759,80037097233332,1), (168296940,12521656658989,0), (169827959,62839482674207,1), (172282259,87134167838957,0), (177482340,29554626112489,0), 
  (180033840,76322501641864,1), (180179640,10535516753239,1), (180408179,61439479344482,1), (183708000,57913792347889,0), (188062679,68536549950107,0), (188781959,74407967727332,1), 
  (191260440,55104080292739,0), (193914000,118875809088514,1), (200445840,72137049746239,0), (204090959,88602108938582,1), (205038659,95486007460082,0), (206671500,100496215981639,1), 
  (212693159,102583078065707,0), (214223940,97686503926489,1), (216921240,78667394567239,1), (220347659,109680148671332,1), (223409340,114719473379989,1), (225596340,10681097688739,1), 
  (228925559,13543004943707,0), (232764959,9095853985457,1), (237187440,14159442183364,0), (239841000,77931170979139,1), (241172759,24898317912707,1), (248559840,53263521322489,1), 
  (248827259,31995388518332,0), (248924340,77960287166239,1), (249070140,12173302277614,1), (249298679,125313114795107,1), (252598500,59551577872264,1), (254027459,14797773959207,1), 
  (256481759,39092459123957,1), (261681959,21894844564832,1), (262848240,37722756457864,0), (264136259,46189529729582,0), (264607679,13397770629482,0), (269336340,73774835270614,1), 
  (269336459,28991915170457,0), (271411679,75754938001982,1), (271887840,120542710799989,1), (272033640,54755725911364,0), (272262179,20494841235107,1), (279066179,82852008607607,0), 
  (281583659,40347228139457,1), (283114440,99324289450864,1), (290161559,70319569788707,0), (294486840,12318883213114,0), (294851340,37015649056864,1), (296892659,54541369350707,0), 
  (297816059,77416640394332,1), (305470559,84513710999957,1), (308731500,79568956503514,1), (308775240,122887603725364,1), (309309959,80066560041707,0), (313125059,91610781605582,1), 
  (316964459,87163630647332,1), (317960640,13811087801989,0), (321489000,61189363396639,0), (331695000,122151380137264,0), (333026759,110063165180207,1), (340924140,56393511435739,1), 
  (348807179,91465547291357,1), (349526459,97336965068582,1), (354658500,38624318394139,1), (355611179,27713229286982,0), (357180959,104434035674207,0), (361190340,117995044428739,0), 
  (363265679,34810299892607,0), (363887640,98975935069489,1), (365783159,118415004801332,0), (373437659,125512075406957,0), (374361059,22277861073707,0), (378200459,17830710115457,1), 
  (381092159,6499660635707,1), (384153840,34467982685614,0), (385854959,24927780721082,1), (386340840,56539092371239,0), (386705340,81235858214989,0), (386851140,15448873326364,1), 
  (390379500,62827148921014,1), (393509459,32024851326707,1), (397931940,60017436865864,1), (400585500,123789165661639,0), (400629240,40998327506614,0), (409304340,99121516004989,1), 
  (409571759,54924385859582,0), (409668840,123818281848739,0), (420895440,102599860499614,0), (422426459,44823841906082,0), (424880759,69118527070832,0), (425352179,36326767970732,1), 
  (430080840,119632829953114,1), (432267840,15594454261864,1), (433006679,43423838576357,1), (436306500,21882510811639,0), (439810679,105781005948857,1), (442328159,63276225480707,1), 
  (446556240,53689397239,0), (447465179,112878076554482,1), (449982659,70373296086332,1), (453044340,36105768209989,0), (454745459,88801416171707,0), (455595840,82873643739364,0), 
  (458560559,100345637735582,1), (466822440,61655222390239,1), (470054459,102995557382957,1), (473869559,114539778946832,0), (476007840,78688191843739,0), (478194840,100759301529364,1), 
  (478559340,125456067373114,0), (489785940,104237646023989,1), (492439500,41899889442889,0), (492483240,85218536664739,0), (493771259,6882677144582,1), (494242679,100200403421357,0), 
  (498971459,115794547962332,0), (501522840,41929005629989,0), (501668640,102251506118239,0), (512749440,20710584280864,1), (517925459,1253547638582,0), (521934840,37743553734364,0), 
  (524121840,59814663419989,0), (524486340,84511429263739,1), (528160500,66102719969764,1), (534182159,22331587371332,1), (535105559,45206858414957,0), (541836659,29428657976957,1), 
  (542760059,52303929020582,0), (547085340,102397087053739,0), (547449840,984367520614,0), (547595640,61306868008864,0), (562661759,70756312595207,0), (570048840,18870025310614,0), 
  (570316259,77853383200832,1), (570413340,43566791154364,1), (570787679,45061624100732,1), (581639940,22348369805239,1), (584337240,3329260445989,0), (585625259,92047524412082,1), 
  (590825459,74849909852957,1), (592900679,121612932684482,0), (593012340,61452448944364,1), (593376840,86149214788114,0), (593522640,20362229899489,1), (597051000,67740505494139,1), 
  (603072659,86205222821957,1), (604603440,64930793438989,0), (607257000,2593036857889,0), (607300740,45911684079739,1), (608209679,9697588518857,0), (613788840,81963762892489,0), 
  (616340340,2622153044989,0), (616486140,62944653533239,1), (618381659,100399364033207,0), (619305059,123274635076832,0), (620014500,110322929127889,0), (623144459,118827484118582,0), 
  (626036159,107496434638832,1), (626959559,4262220305582,0), (630264240,88494107713489,1), (630798959,125924554724207,0), (636752340,124546186526239,1), (638939340,20507810834989,1), 
  (639303840,45204576678739,0), (639449640,105527077166989,1), (646861259,22714603880207,0), (650530440,23986155329614,1), (653227740,4967045970364,1), (659715959,12614059926707,1), 
  (665941500,69378291018514,0), (671015459,17085474374207,1), (673493940,66568578963364,0), (676147500,4230822382264,1), (676191240,47549469604114,0), (677100179,73571223969482,0), 
  (678669959,24182544979832,0), (684754679,80668294575107,1), (684866340,105672658102489,0), (687272159,38163514106957,0), (688905000,111960714652264,0), (694926659,45260584712582,1), 
  (695850059,68135855756207,0), (699154740,90131893237864,0), (702581159,52357655318207,1), (703504559,75232926361832,0), (705642840,74486673739,0), (707829840,22145596359364,1), 
  (708194340,46842362203114,1), (708340140,107164862691364,1), (711159059,82329996967457,0), (714998459,77882846009207,1), (719420940,25623940853989,1), (738715259,107879451147707,0), 
  (739186679,75087692047607,1), (742384440,68206364487739,0), (745081740,49187255128489,1), (746369759,114976521753332,0), (746841179,82184762653232,1), (747560459,88056180430457,1), 
  (751569840,85239333941239,0), (753645179,18432444648857,0), (753756840,107310443626864,0), (754267140,66220224581989,0), (757795500,113598500176639,1), (768001500,48451031540389,0), 
  (768045240,91769678762239,1), (772395059,12997076435582,1), (776234459,8549925477332,0), (777084840,48480147727489,1), (777230640,108802648215739,1), (779126159,123328361374457,1), 
  (780759000,30071438433514,1), (786780659,4315946603207,0), (788311440,27261726378364,1), (791543459,22744066688582,0), (795358559,34288288252457,1), (799197959,29841137294207,0), 
  (800048340,91062571361239,1), (812805959,28445986662332,0), (823157640,67858010106364,1), (826686000,115236285701014,0), (828114959,42640127873582,1), (831759959,40014471715457,0), 
  (834238440,112426573645864,1), (836935740,93407464286614,0), (845610840,25421167408114,1), (847068959,54208612926707,0), (856594559,91064853097457,0), (859855500,92671240698514,1), 
  (864249059,98161923703082,0), (868088459,93714772744832,1), (869084640,26913371996989,1), (871903559,105258994308707,0), (882819000,9144178955389,1), (891537840,110586014675614,0), 
  (891805259,123711377883332,0), (892048140,69495795630739,0), (895576500,116874071225389,0), (897005459,106513763324207,1), (899459759,4698963112082,1), (903128940,114064359170239,0), 
  (904659959,113610833929832,0), (907585679,105113759994482,0), (908304959,110985177771707,1), (914865840,51755718776239,1), (915959459,118082248377332,1), (918540000,33347009482264,1), 
  (922044179,48458512595732,1), (923613959,125179318982957,0), (926092440,30537297427114,0), (933139559,35926073776832,1), (935277840,47570266880614,1), (937464840,69641376566239,1), 
  (937975140,28551157521364,1), (940794059,43023144382457,1), (944633459,38575993424207,1), (951709500,10781964479764,0), (951753240,54100611701614,1), (958241340,90152690514364,1), 
  (960428340,112223800199989,0), (960792840,10811080666864,1), (964467000,118511856749764,1), (968350259,68572598562707,0), (972019440,115702144694614,0), (976476179,42877910068232,0), 
  (981204840,6625628771239,1), (983659259,82766739773957,0), (983756340,53393504300614,0), (984130679,49974980673857,1), (991785179,57072051279482,0), (992504459,62943469056707,0), 
  (994982940,32175082951489,0), (1006243679,416803880732,0), (1006865640,30188943045739,0), (1008761159,84021508789457,0), (1010394000,77567218640389,1), (1016415659,91118579395082,0), 
  (1017946440,74757506585239,0), (1020600000,12419750004139,1), (1021178459,109546699480457,1), (1024993559,121090921044332,0), (1027131840,91790476038739,1), (1028832959,116643770086082,1), 
  (1029318840,113861585724364,1), (1029829140,72771366679489,1), (1032648059,2078506273082,0), (1033357500,120149642274139,1), (1036487459,123740840691707,1), (1043607240,98320820859739,0), 
  (1044895259,13433819242082,1), (1052282340,30334523981239,1), (1052792640,115353790313239,0), (1053021179,113848616124482,1), (1056321000,36622580531014,1), (1060675679,120945686730107,0), 
  (1065404459,10430345894207,1), (1067858759,34725031058957,0), (1073058959,17527416499832,1), (1075610340,97613713458739,1), (1075756140,31826728570114,0), (1075984679,9030342564482,1), 
  (1076703959,14901760341707,0), (1079284500,79205004164764,0), (1085306159,28882729468832,0), (1089490500,14057535528514,1), (1096022340,93428261563114,1), (1097723459,54407920159832,0), 
  (1098209340,115499371248739,1), (1100615159,43076870680082,0), (1108269659,50173941285707,0), (1112454000,56639959162264,0), (1112497740,99958606384114,1), (1113032459,68602061371082,1), 
  (1121172840,31972309505614,0), (1121537340,56669075349364,0), (1125211500,38260366055389,0), (1129094759,91501595903957,0), (1132763940,35450654000239,1), (1135417500,99222382796014,1), 
  (1135461240,16431544640989,1), (1137220679,65806907409482,0), (1141949340,52483623453739,1), (1141949459,81401051950457,0), (1144403759,105695737115207,0), (1144646640,33464514094489,0), 
  (1144875179,72903978015107,1), (1149603959,88498122556082,0), (1151679179,9151660010732,0), (1153248959,85872466397957,0), (1160903459,92969537003582,1), (1164912840,95066047087489,0), 
  (1166988179,23345801221982,1), (1167464340,15724437239989,0), (1167610140,76046937728239,0), (1168557959,100066607609207,0), (1169505659,106950506130707,1), (1177160159,114047576736332,1), 
  (1178083559,10813362403082,1), (1181388240,101596391908489,1), (1185738059,17910433008707,0), (1190063340,33610095029989,1), (1190427840,58306860873739,1), (1193392559,25007503614332,1), 
  (1201654440,37088439524614,0), (1204308000,100860168320389,0), (1205639759,36362816583332,0), (1213765679,10668128088857,1), (1218494459,26262272629832,0), (1220948759,50556957794582,1), 
  (1221420179,17765198694482,0), (1224617940,79670863158364,1), (1227315240,60651753799114,1), (1228603259,57654028400207,0), (1229074679,24862269300107,1), (1229793959,30733687077332,1), 
  (1235878679,87219436672607,0), (1235990340,118774942297489,0), (1236354840,17362222764364,1), (1236500640,77684723252614,1), (1245102959,44927828288582,1), (1246050659,51811726810082,1), 
  (1247581440,122253286792114,1), (1250235000,59915530211014,0), (1250278740,103234177432864,1), (1253705159,58908797415707,1), (1254628559,81784068459332,0), (1258467959,77336917501082,1), 
  (1259464140,120267146886364,0), (1261359659,66005868021332,0), (1262992500,41535937104139,0), (1266122459,84433988106707,0), (1269937559,95978209670582,1), (1270544940,38726225048989,0), 
  (1273242240,19707115689739,0), (1281431459,98628129317957,1), (1281917340,77830304188114,0), (1282281840,102527070031864,1), (1282427640,36740085143239,0), (1293508440,81308648682739,1), 
  (1295039459,97232978686082,1), (1296205740,62289539323489,1), (1297493759,121527663850832,0), (1302693840,98341618136239,1), (1305148259,2515249079582,0), (1305245340,19000008288739,0), 
  (1305391140,79322508776989,0), (1310348459,111427119897332,1), (1313274179,102930045961982,0), (1313993459,108801463739207,1), (1316471940,123891072316489,1), (1319125500,61553315735389,0), 
  (1320078179,39177727957607,1), (1321647959,115898534344832,1), (1327732679,46274798563232,0), (1327844340,36885666078739,0), (1329302459,122995604950457,1), (1331883000,43173722628514,0), 
  (1337904659,10867088700707,0), (1338828059,33742359744332,1), (1342132740,21344901214114,0), (1348620840,57396980026864,1), (1350807840,79468089712489,0), (1357976459,43489349997332,0), 
  (1362398940,82946434207114,1), (1365096240,63927324847864,0), (1373771340,122050513346239,1), (1374281640,80960294301364,0), (1374510179,33597125430107,0), (1377810000,2229084519139,1), 
  (1386893459,56288340576707,0), (1390538459,53662684418582,0), (1394547959,63385411182332,0), (1397245140,123542717935114,1), (1398192959,60759755024207,1), (1404277679,117245504619482,1), 
  (1408325940,42001796097739,0), (1411023240,22982686738489,1), (1414449659,81837794756957,1), (1415373059,104713065800582,0), (1419212459,100265914842332,1), (1420062840,105802641080614,0), 
  (1420208640,40015656191989,0), (1423027559,111810136406207,0), (1426866959,107362985447957,1), (1429758659,96031935968207,1), (1442661840,123688298870614,1), (1443026340,22275579337489,0), 
  (1443172140,82598079825739,0), (1446700500,3866870043514,1), (1454252940,1057157988364,1), (1456906500,64828886784139,1), (1456950240,108147534005989,0), (1458238259,18347175815207,1), 
  (1463438459,1149561256082,1), (1465892759,25444246420832,0), (1466364179,118761972697607,1), (1471092959,8246631861707,0), (1473168179,55009654693232,1), (1474018679,125859043303232,1), 
  (1477216440,43639581622114,1), (1479870000,107411310417889,0), (1479913740,24620472262864,0), (1482392459,12718046309207,0), (1489099140,41653441716364,0), (1490046959,19815116914832,1), 
  (1498649159,33796086041957,1), (1499572559,56671357085582,0), (1500179940,86222005255864,0), (1503411959,52224206127332,0), (1506303659,40893156647582,1), (1511066459,59321276732957,1), 
  (1512062640,84235865350114,1), (1515591000,5504655567889,1), (1525797000,66466672308514,1), (1525840740,109785319530364,1), (1527128759,82220811265832,0), (1534880340,66495788495614,1), 
  (1538554500,48087079201639,0), (1542437759,96414952477082,0), (1542909179,63623193376982,0), (1547637959,79217337917957,0), (1550563679,70720263982607,1), (1555292340,62310336599989,0), 
  (1555292459,86314408523582,1), (1557367679,6967945978232,1), (1557989640,43291227240739,1), (1558218179,77817334588232,0), (1566591959,90785822971082,0), (1571767740,68840681420989,1), 
  (1578255840,104892760233739,1), (1579956959,123194912183582,1), (1580807340,25551150386239,1), (1590503159,118960933309457,0), (1591426559,15726718976207,1), (1592033940,4332729037114,1), 
  (1594731240,111423105054739,1), (1599081059,22823789581832,1), (1602920459,18376638623582,0), (1603406340,43436808176239,1), (1614997440,46915152670864,1), (1616528459,16981487991707,0), 
  (1617651000,110686881466639,0), (1618982759,41276173156457,0), (1626734340,110715997653739,1), (1626880140,44929012765114,1), (1631837459,31175629202957,0), (1640614500,27159819723514,0), 
  (1640658240,70478466945364,1), (1641567179,85035722640107,1), (1643136959,35647043650457,0), (1647146340,106530545758114,1), (1649221679,92132793245732,0), (1649697840,27188935910614,1), 
  (1650791459,42744114256082,1), (1651739159,49628012777582,1), (1660924440,5970514561489,1), (1664156459,75153203468582,1), (1667971559,86697425032457,0), (1670109840,23003484014989,1), 
  (1671810959,82250274074207,0), (1686585240,29533828835989,0), (1695260340,87657017334364,1), (1695999179,79455120112607,1), (1699299000,93945073884139,1), (1706851440,91135361828989,1), 
  (1710836759,331535047082,1), (1718962679,100746331929482,0), (1719681959,106617749706707,0), (1727336459,113714820312332,0), (1728284159,120598718833832,0), (1732512240,114698676103489,0), 
  (1733421179,44091084530732,1), (1736862059,24461575106207,0), (1739000340,24641269539364,1), (1741187340,46712379224989,1), (1741551840,71409145068739,0), (1744516559,31558645711832,0), 
  (1745226000,53000435774764,0), (1751247659,15780445273832,1), (1752778440,50190723719614,0), (1755432000,113962452515389,0), (1755475740,31171614360364,1), (1756010459,34208565359207,0), 
  (1764661140,48204583813864,0), (1768189500,95582859408514,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 96749338826942, [
  (2721719,23956948786171,0), (7654500,125137621249442,1), (11785500,82407883573817,0), (11907119,116655609465796,0), (13073519,2317382587921,1), (22215179,31519878385396,0), 
  (22258919,95016043267546,0), (36037019,44899806221671,0), (37057619,55199657408296,1), (38272500,112581265562567,1), (42403500,69851527886942,0), (42525000,72303873407567,1), 
  (42627179,111407416741021,0), (45222419,11488981524421,1), (50179500,100692155830067,0), (52731119,24211715423296,0), (57712500,518607355067,1), (59000519,87482229855421,0), 
  (61236000,71636627453192,1), (68890500,100024909875692,0), (71612219,25594734310546,1), (80797500,88135800143192,1), (81526500,102849873266942,0), (81964019,3955168112296,0), 
  (82984619,14255019298921,0), (94575719,68177157944296,0), (95985000,16350534090692,0), (96106500,18802879611317,0), (97807500,53135716900067,0), (103761119,34766333247046,1), 
  (104927519,46537591746046,0), (111415500,75579444456317,1), (111517679,113045202265396,0), (112144500,90293517580067,0), (114069179,75740087543521,0), (114112919,13126767048796,0), 
  (121621619,25849500947671,1), (126724619,77348756880796,1), (137032679,118322511177271,1), (140502719,27232519834921,1), (143734500,97355926058192,1), (144585119,68431924581421,0), 
  (150854519,5592953636671,1), (151875119,15892804823296,1), (157221000,117347308093817,1), (160039919,98291614316296,1), (163466219,69814943468671,0), (167548619,111014348215171,1), 
  (172530000,48014387561942,1), (172651500,50466733082567,0), (173818019,48175377270421,0), (176053500,119132407660067,0), (180408179,114682987789771,0), (183003419,14764552573171,0), 
  (183708000,21411204705692,0), (195615119,78986542405171,0), (199017000,78187769550692,0), (203148000,35458031875067,1), (203269500,37910377395692,0), (203371679,31155926046646,1), 
  (205923179,119960296701646,0), (206671500,106576051973192,0), (209393219,28870305359296,1), (210924000,66298659818192,0), (214326000,8854849018817,1), (218457000,92234596720067,0), 
  (220765619,17530590347671,1), (221980500,37243131441317,0), (226233000,123075224663192,1), (228930419,99929399840671,1), (229635000,65631413863817,0), (232356719,71452728993046,1), 
  (241420500,51289958610692,0), (241542000,53742304131317,0), (241542119,38041904295796,0), (242708519,49813162794796,0), (243243000,88075141420067,1), (243729119,60113013981421,1), 
  (244944000,122407978708817,0), (252598500,24686775754442,1), (256851000,110518868976317,0), (259402619,29125071996421,1), (260253000,53075058176942,1), (272038500,38733602923817,1), 
  (272160000,41185948444442,1), (272889000,55900021568192,1), (274813679,121598082226021,0), (274857419,58984761731296,0), (278283719,30508090883671,1), (287347500,95510167768817,1), 
  (289170000,6185865201317,1), (289656119,19168375872046,1), (297820919,101567185365046,0), (302656500,26177247236942,0), (302778000,28629592757567,0), (303507000,43343665881317,0), 
  (317965500,82953812081942,0), (318087000,85406157602567,1), (318816000,100120230726317,1), (321489000,27962346803192,1), (324210719,115672938151171,0), (328293119,30762857520796,0), 
  (333396000,16073237070692,1), (336798000,84738911648192,1), (343704179,123235867750396,1), (343747919,60622547255671,1), (348583500,70397456395067,0), (351256619,73345281154546,0), 
  (352107000,15405991116317,0), (357526019,10506310209796,0), (364014000,3516881383817,0), (364116179,77013920729146,1), (366667679,39708806007271,1), (374220119,115927704788296,0), 
  (375070500,100570838383817,0), (379201500,57841100708192,1), (381510119,63388585030171,0), (388678500,123014565940067,0), (389631179,82291229641021,1), (393101219,117310723675546,0), 
  (394510500,114617665553192,1), (402165000,16896462598817,0), (402286500,19348808119442,1), (403015500,34062881243192,1), (403987500,53681645408192,0), (404473619,105971008663921,1), 
  (405688500,88014482696942,1), (410043179,36069282619771,1), (412638419,62260332780046,0), (416064719,33783661932421,0), (417595500,76125372964442,0), (420997500,18681562165067,1), 
  (425250119,372837235171,0), (427437119,22443946920796,0), (432783000,4340106911942,0), (432904500,6792452432567,0), (433006679,78651706253521,1), (435601919,104842756413796,0), 
  (448213500,63569017277567,1), (448213619,42955260868921,1), (449380019,54726519367921,1), (455970179,121234129887271,1), (458521679,83929015165396,1), (458565419,21315694670671,0), 
  (461991719,118948509199921,0), (464251500,8950169869442,0), (466074119,34038428569546,1), (471177119,85537684502671,1), (473364119,107608794188296,1), (478710000,48560316070067,0), 
  (478831500,51012661590692,0), (481528919,63898118304421,1), (482233500,119678336168192,0), (484955219,35421447456796,1), (489037619,76620852203296,1), (494019000,105336880915067,1), 
  (494140500,107789226435692,0), (501897179,80289491777896,1), (504448679,42984377056021,1), (507918719,78003871090546,0), (512851500,107121980481317,1), (517104119,44593046393296,1), 
  (518270519,56364304892296,0), (519291119,66664156078921,0), (520506000,9400777526942,1), (524637000,92780525228192,1), (532413000,123621153171317,0), (534964619,35676214093921,1), 
  (539946000,23447604696317,1), (541234019,98946728526046,1), (542254619,109246579712671,0), (547824179,39344853668521,0), (550419419,65535903828796,1), (557928119,78258637727671,0), 
  (563031000,111064797484442,0), (563760000,125778870608192,1), (565218119,25719517969546,0), (573339179,44622162580396,0), (573382919,108118327462546,0), (578340000,41731876952567,0), 
  (579069000,56445950076317,0), (580891619,120841061361421,0), (585994619,46230831917671,1), (587161019,58002090416671,0), (588181619,68301941603296,0), (595350000,6731793709442,0), 
  (603855119,37313999618296,0), (608836500,26723175745067,1), (608958000,29175521265692,1), (609687000,43889594389442,0), (616714679,40982639192896,0), (622736219,38697018505546,0), 
  (624145500,83499740590067,0), (624267000,85952086110692,1), (624996000,100666159234442,1), (626818619,79896423252046,1), (631921619,5286193808296,0), (633088019,17057452307296,1), 
  (634108619,27357303493921,0), (639454500,14166820058192,0), (639678179,83565062826646,0), (640305000,31333238702567,1), (642273419,109756112986921,0), (649782119,122478846885796,0), 
  (650632500,113673122578817,0), (654763500,70943384903192,0), (654885119,47868617442046,0), (656051519,59639875941046,0), (658287000,15951919624442,0), (665236919,26229051243796,0), 
  (665941500,44340202046942,0), (670072500,1610464371317,0), (672745619,38951785142671,1), (673596000,72728484469442,0), (679015019,102222299574796,1), (680035619,112522150761421,1), 
  (685605179,42620424717271,1), (688200419,68811474877546,1), (691626719,40334804029921,0), (693157500,89227657159442,0), (695709119,81534208776421,1), (696559500,31783846360067,0), 
  (700690500,115163594061317,1), (701978519,18695237831671,1), (702999119,28995089018296,0), (710167500,54227573916317,0), (711120179,47897733629146,1), (711163919,111393898511296,0), 
  (714590219,82917227663671,1), (715999500,45830673529442,0), (718672619,124116632410171,0), (719523000,116948693627567,0), (723654000,74218955951942,0), (724504500,91385374596317,0), 
  (727177500,19227490673192,1), (734083679,90480157262896,1), (734832000,47615773095692,0), (737553719,125499651297421,0), (739084500,7338380940692,0), (739813500,22052454064442,1), 
  (747905519,103860085099171,0), (748926119,114159936285796,1), (754272000,61662600265067,0), (754495679,44258210241646,0), (755122500,78829018909442,0), (756094500,98447783074442,1), 
  (760517219,41972589554296,0), (769702500,120891510630692,0), (770431500,9496098377567,1), (770869019,20333023356046,0), (771403500,29114862542567,0), (780010679,49535519153521,1), 
  (780054419,113031684035671,1), (783480719,84555013188046,0), (784890000,49106244578192,1), (785011500,51558590098817,1), (785740500,66272663222567,1), (787563119,125754417934546,1), 
  (792666119,51144188490796,0), (800199000,105882809423192,1), (800320500,108335154943817,1), (803017919,29504622292546,1), (806444219,1027951444921,1), (811377000,79279626566942,1), 
  (815508000,36549888891317,1), (816796019,105497870623546,1), (819031500,107667908989442,1), (823386179,45895995766021,1), (825981419,72087045926296,0), (826686000,9946706035067,0), 
  (830817000,93326453736317,0), (838593119,10199550381421,0), (840780119,32270660067046,0), (841995000,66723270880067,1), (848944919,114669469560046,1), (849649500,95111553302567,0), 
  (852371219,86192798712421,0), (853902000,54834161147567,0), (856453619,1282718082046,1), (862723019,64553232514171,0), (864958500,25778632770692,1), (869313179,4951357656646,1), 
  (871864679,93755728311646,0), (872613000,54166915193192,1), (876744000,11437177517567,1), (879417119,43865141715796,1), (885686519,107135656147921,0), (886221000,76610642749442,0), 
  (886707119,117435507334546,0), (894828179,10228666568521,0), (894871919,73724831450671,0), (895576500,13222277083817,0), (898298219,45248160603046,0), (899707500,96602024785067,0), 
  (899829000,99054370305692,1), (901530000,7277722217567,1), (903231000,41610559506317,0), (915016500,27269104253192,0), (915138000,29721449773817,0), (917835419,116307255084421,1), 
  (930325500,84045669098192,0), (930447000,86498014618817,0), (931176000,101212087742567,0), (931613519,66191018038546,0), (932148000,120830851907567,1), (932634119,76490869225171,1), 
  (944225219,4303522493671,0), (945756000,17165094086942,0), (946485000,31879167210692,0), (955597619,119073292858921,0), (960943500,71489313411317,0), (961065000,73941658931942,0), 
  (961167179,49171566814771,1), (963762419,75362616975046,1), (964467000,16497848132567,0), (967188719,46885946127421,1), (976374000,4608738400067,0), (977540519,25246379929171,0), 
  (990152219,89468369761171,1), (991561500,58932957724442,0), (991683000,61385303245067,0), (994234619,4558289130796,0), (1000504019,67828803562921,0), (1006870500,115709522569442,1), 
  (1006992000,118161868090067,0), (1009645679,97031299360396,1), (1010394000,60718057290692,1), (1014646500,20440665135692,0), (1024488119,120711078383296,0), (1029955500,77217229980692,0), 
  (1030057679,50809352339146,1), (1032609179,13504237617271,0), (1032652919,77000402499421,1), (1033357500,19773419181317,1), (1040161619,89723136398296,0), (1045143000,5431963928192,1), 
  (1045264500,7884309448817,1), (1045264619,15112906954546,0), (1045993500,22598382572567,1), (1046431019,26884165453546,1), (1046965500,42217146737567,0), (1047451619,37184016640171,0), 
  (1048666500,76549984026317,0), (1053021179,93391775972896,1), (1055572679,56086661251021,1), (1061302500,79374947417567,1), (1062274500,98993711582567,1), (1063125119,6196074655171,0), 
  (1063975500,7217063494442,1), (1068228119,57695330588296,0), (1076611500,10042026885692,0), (1082006219,7579093542421,1), (1091191500,52104518606942,1), (1091920500,66818591730692,1), 
  (1092358019,112049012721046,0), (1092892500,86437355895692,1), (1093378619,122348863907671,0), (1098948179,52447137863521,0), (1104969719,50161517176171,1), (1106500500,108881083451942,0), 
  (1107229500,123595156575692,0), (1116342119,38821802164546,1), (1121911679,95029561497271,0), (1136997000,93872382244442,1), (1137118619,59333116112671,1), (1138285019,71104374611671,1), 
  (1148175000,67269199388192,0), (1150896719,9216879066796,0), (1152306000,24539461712567,1), (1152427500,26991807233192,1), (1154979119,50416283813296,0), (1155829500,95657481810692,1), 
  (1160082119,101915539746421,0), (1161248519,113686798245421,1), (1163484000,124045764233192,1), (1167615000,81316026557567,0), (1170433919,80275973548171,1), (1171138500,26324561278817,1), 
  (1175391000,112156654500692,0), (1178793000,54712843701317,0), (1185232619,40459587688921,0), (1186447500,83101126123817,1), (1190700000,42823733968817,1), (1190802179,96667347021646,0), 
  (1196823719,94381726334296,0), (1200906119,9471645703921,0), (1201756500,13768205591942,1), (1205887500,97147953293192,1), (1207710000,7823650725692,1), (1213765679,13140285278521,0), 
  (1216317179,101944655933521,0), (1217065500,70544770436942,0), (1221196500,27815032761317,0), (1228972619,103553325270796,1), (1231159619,125624434956421,1), (1237356000,101758016250692,0), 
  (1238328000,121376780415692,1), (1242750719,53437088224921,0), (1246833119,94636492971421,0), (1251814500,15258677074442,0), (1251936000,17711022595067,0), (1253102519,31797522026671,1), 
  (1259692679,98305132546021,0), (1262244179,61000017824146,0), (1262287919,124496182706296,1), (1265714219,96019511858671,0), (1267123500,72035241919442,0), (1267245000,74487587440067,1), 
  (1267974000,89201660563817,1), (1268946000,108820424728817,1), (1269796619,11109431228296,1), (1274899619,62608687161421,0), (1276066019,74379945660421,1), (1277086619,84679796847046,0), 
  (1282554000,5154666908192,1), (1283283000,19868740031942,0), (1285956000,73820341485692,0), (1297741500,59478886232567,0), (1308919500,32875703376317,1), (1313050500,116255451077567,0), 
  (1315723619,96274278495796,0), (1321993019,33435307551046,1), (1323013619,43735158737671,1), (1324228500,89652268221317,1), (1328583179,99942918070396,0), (1331134679,62637803348521,1), 
  (1331178419,24482853796,0), (1343668500,103699095390692,0), (1345977119,86317582371421,0), (1351444500,8430237956942,0), (1351546679,16415856327271,1), (1353145500,42763075245692,0), 
  (1354098179,105220226982271,1), (1354141919,42606906487546,1), (1354846500,77095912534442,0), (1357568219,14130235639921,0), (1358977500,34366174858817,1), (1361650619,55329640386421,0), 
  (1366632000,62754457281317,0), (1366753500,65206802801942,0), (1367482500,79920875925692,0), (1368940619,2790520628296,1), (1377061679,21693165239146,0), (1377810000,36151274425067,0), 
  (1380531719,56712659273671,1), (1382062500,121983367646942,1), (1383763500,30206719558817,1), (1384614119,97912064020171,1), (1385464500,64539556847567,1), (1390883519,35073093075421,1), 
  (1397473679,101580703594771,0), (1398100500,67364520238817,0), (1399072500,86983284403817,1), (1403495219,99295082907421,0), (1412559000,106974666439442,0), (1412680500,109427011960067,1), 
  (1412680619,65884258210171,0), (1422988679,106858012506646,0), (1423032419,44244692011921,1), (1426458719,15768021164296,1), (1427868000,37641745907567,0), (1427989500,40094091428192,1), 
  (1435644119,108466681843921,1), (1436810519,120237940342921,0), (1437831119,4428306152671,1), (1443177000,94418310752567,1), (1443400679,60636065485396,1), (1445995919,86827115645671,1), 
  (1449422219,58350444798046,1), (1458607619,24939620100796,0), (1466364179,103218489119146,1), (1472385719,100932868431796,1), (1473916500,84314300586317,1), (1477318500,26870489786942,0), 
  (1481571119,67522043734546,1), (1482737519,79293302233546,1), (1484973000,55258772209442,0), (1489225500,14981380054442,1), (1489327679,19691427376021,1), (1491922919,45882477536296,1), 
  (1495349219,17405806688671,1), (1499431619,58605211435171,0), (1512291179,62273851009771,0), (1514842679,24968736287896,0), (1514886419,88464901170046,0), (1519722000,126082164223817,0), 
  (1522395119,101187635068921,1), (1523245500,71090698945067,1), (1527376500,28360961269442,0), (1527498119,26577405625171,0), (1529199000,65146144078817,1), (1530900000,99478981367567,1), 
  (1537849919,4937839426921,0), (1538554500,1757778413192,1), (1541276219,102570653956171,1), (1542685500,85137526114442,0), (1542807000,87589871635067,1), (1546209000,30146060835692,0), 
  (1557994500,15804605582567,0), (1558218179,21329212900396,1), (1558845000,32971024226942,0), (1560813419,47520263060671,0), (1573303500,72581170427567,1), (1573425000,75033515948192,0), 
  (1574591519,123513511391671,0), (1575126000,109366353236942,0), (1588612500,3248249895692,1), (1588734000,5700595416317,1), (1589463000,20414668540067,0), (1598575619,50286300835171,1), 
  (1604772000,77191233385067,1), (1614249119,19298358850171,1), (1615099500,33421631884442,1), (1619230500,116801379585692,1), (1619352119,70797614783296,1), (1620518519,82568873282296,0), 
  (1622754000,61809914306942,0), (1629660179,111771369079771,1), (1634539500,47468459053817,0), (1634661000,49920804574442,1), (1638063000,118586479151942,0), (1642315619,113380038417046,0), 
  (1649848500,104245023898817,1), (1656093719,63263801371171,0), (1660176119,104463206117671,0), (1661026500,77641841042567,1), (1665157500,34912103366942,1), (1666445519,41624235172921,1), 
  (1672933500,65752731310067,1), (1674634500,100085568598817,1), (1675630919,8213410475671,1), (1679057219,105846225004921,1), (1680466500,91688668211942,0), (1683990000,36697202933192,0), 
  (1688121000,120076950634442,0), (1688242619,72435400307671,1), (1688971500,11133883901942,0), (1689943500,30752648066942,1), (1690429619,94506509993296,0), (1695999179,24604783949146,1), 
  (1698550679,113409154604146,1), (1703551500,53196375623192,0), (1704280500,67910448746942,0), (1705252500,87529212911942,1), (1706103119,63518568008296,0), (1706953500,121862050200692,0), 
  (1711206119,115017823941421,0), (1718739000,107520594947567,1), (1719589500,124687013591942,1), (1721557919,93378257743171,0), (1724984219,64901586895546,0), (1729066619,106100991642046,1), 
  (1734048000,38187674415692,0), (1734169500,40640019936317,0), (1734169619,31490762198296,0), (1734898500,55354093060067,1), (1735870500,74972857225067,0), (1736356619,53561871883921,0), 
  (1747947719,107484010529296,1), (1749357000,94964239260692,0), (1749478500,97416584781317,0), (1758299519,85844444331046,0), (1764666000,25631318728817,0), (1764787500,28083664249442,1), 
  (1764889679,26242569473521,1), (1767484919,52433619633796,0), (1768189500,96749338826942,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (238206805711875, 24086047110833, [
  (193439,210285283308454,1), (544439,78373742922829,1), (1025039,121304328370579,1), (1894439,212347679894704,0), (2045639,217824488607079,1), (2137320,30327579382808,1), 
  (2288520,120683465378183,1), (3024000,163756127035208,1), (3946320,167051378469683,0), (4354679,73465239047554,1), (4551120,52061311027433,0), (5571839,200925931181329,0), 
  (6030720,34475288072933,1), (6592439,59239285705954,0), (7829039,129553914715579,0), (9432720,42724874417933,1), (9654120,64435690544933,1), (10206000,48834806145833,0), 
  (10399439,222659662825954,0), (10642320,50951545245308,1), (11158679,81714825392554,0), (11529000,184380092897708,0), (12375839,209175517526329,1), (13608000,57084392490833,1), 
  (14076839,211237914112579,0), (14152320,191800137504683,0), (14182679,191250999640054,0), (14535720,55099253935433,1), (15745320,63325924762808,1), (17554320,200049723849683,0), 
  (18035039,141928294233079,0), (18159120,85059656407433,1), (18904439,232971645757204,0), (19055639,241648757704,1), (19255439,101060105371579,1), (19298520,161931397103183,1), 
  (20756639,2304045343954,1), (21364679,94089204910054,0), (21901320,237058284814058,0), (22581839,221549897043829,0), (22657320,212424103367183,1), (23262120,97434035924933,1), 
  (23602439,79863251568454,0), (24388679,203625379157554,1), (24401520,174305776620683,1), (25303439,81925648154704,1), (26540039,152240277164329,1), (26664120,105683622269933,1), 
  (27409439,5076822976579,1), (27760439,111372088302829,0), (28143720,88097599315433,1), (28241039,154302673750579,0), (29110439,7139219562829,0), (29353320,96324270142808,0), 
  (29869679,104401187841304,1), (30406320,19475444964683,0), (31162320,233048069229683,0), (31767120,118058001787433,1), (32107439,90175234499704,1), (32755320,104573856487808,0), 
  (32787839,233924276561329,1), (32893679,213937362088804,1), (33642000,238002404140208,1), (35721000,110706703733333,0), (35914439,15388805907829,0), (36265439,121684071234079,0), 
  (36648720,108721565177933,1), (36746039,164614656681829,0), (37766639,22928011206454,0), (40075679,116775567358804,1), (40824000,123081083250833,1), (42313439,102549614017204,1), 
  (44014320,52473790344683,0), (44770439,131996054165329,0), (45927000,135455462768333,0), (46271639,33239994137704,1), (46471439,134058450751579,1), (46514520,227928087863183,0), 
  (46879679,125025153703804,1), (48096839,14279040125704,0), (48580679,127087550290054,0), (49329000,143705049113333,1), (49797839,16341436711954,1), (49873320,40213988415308,1), 
  (49903679,234561327951304,1), (50256720,141719910557933,1), (51604679,236623724537554,0), (53275320,48463574760308,1), (53275439,142308037096579,1), (53756039,185238622544329,0), 
  (53880120,171680313029933,1), (54432000,156079428630833,0), (54625439,38075168356579,1), (54776639,43551977068954,1), (55359720,154094290075433,0), (55384679,135337136635054,1), 
  (55755000,53417909670833,0), (56477639,45614373655204,0), (57085679,137399533221304,1), (57622320,85472135724683,0), (58408679,6666505170679,0), (59971320,170570547247808,1), 
  (60109679,8728901756929,1), (60122520,22719627531308,1), (61780439,152620020027829,1), (62261039,195550605475579,0), (62725320,97846515242183,1), (63130439,48387151287829,1), 
  (63281639,53863960000204,0), (63481439,154682416614079,0), (63962039,197613002061829,1), (64982639,55926356586454,0), (65225520,35094007048808,1), (66883320,81461920140308,1), 
  (67488120,204678658409933,0), (67828439,133485562810954,1), (68040000,189077774010833,0), (68476320,191194513110308,0), (68614679,19040884688179,0), (68627520,43343593393808,0), 
  (69363000,86416255050833,0), (71230320,118470481104683,1), (71986320,93836299657808,1), (72591120,217053037927433,0), (73336439,60761530805329,1), (73487639,66238339517704,1), 
  (73579320,203568892627808,0), (74466000,98790634568333,1), (75312839,47277385505704,0), (75993120,225302624272433,1), (77119679,29352867619429,0), (77472720,207716601317933,0), 
  (79271039,216174571338079,0), (80491320,114460265520308,1), (80972039,218236967924329,0), (81096120,237677003789933,0), (81841439,71073513736579,0), (82084320,224192858490308,0), 
  (82235520,76341938773808,0), (82971000,119414600430833,0), (83693639,78612719035204,0), (84301679,170397878601304,0), (85594320,126834645037808,1), (85977720,228340567180433,1), 
  (87325679,41727247136929,1), (89477039,228548950855579,0), (90697439,187680761994079,1), (90740520,96965904636308,0), (91476000,140038566293333,1), (92198639,88924701966454,1), 
  (93343320,172092792347183,0), (94023839,69963747954454,0), (94099320,147458610900308,0), (94482720,10757727331058,1), (94704120,32468543458058,1), (95044439,166483908190954,0), 
  (95692320,18984398158433,1), (96579000,152412945810833,1), (96745439,168546304777204,0), (98106120,40718129803058,0), (98446320,184467171864683,0), (98658000,25117245403958,1), 
  (98851439,91697479599079,1), (99202439,197992744925329,0), (99585720,23132106848558,0), (100703639,99236684897704,0), (100795320,31358777675933,0), (100946520,121714663671308,1), 
  (101311679,191021844463804,1), (101848320,192716758209683,0), (103209120,53092509320558,1), (104197320,39608364020933,1), (104229839,82338127471954,1), (107163000,45741211266458,1), 
  (107356439,102009462530329,1), (109208639,109548667828954,0), (109451520,142338629533808,0), (111033839,90587713816954,0), (112266000,58115590783958,1), (112734839,92650110403204,1), 
  (113193720,56130452228558,0), (113755439,189170270639704,1), (115456320,225715103589683,1), (116212320,201080922142808,1), (116693039,23340490523704,0), (116817120,86090854700558,0), 
  (117562439,114383842047829,0), (117713639,119860650760204,1), (117956520,162962595396308,1), (119414639,121923047346454,0), (121239839,102962093334454,1), (121345679,82975178861929,1), 
  (121698720,76754418091058,0), (122260439,199482253570954,0), (122908320,84981088918433,0), (123059520,175336974913808,0), (123795000,218409636570833,1), (125198039,33652473454954,0), 
  (125322120,106714820563058,1), (126067439,124695824979079,1), (126218639,130172633691454,1), (126461520,183586561258808,1), (126826679,221957793257554,0), (128527679,224020189843804,0), 
  (129064320,20506643257808,1), (129744839,113274076265704,0), (129850679,93287161793179,0), (130425120,119089200080558,1), (131551679,95349558379429,1), (131564520,195960940776308,1), 
  (132466439,211856633088454,0), (133222439,1033870938454,0), (133703039,43964456386204,0), (134167320,32881022775308,0), (134379000,111737902026458,1), (134723639,140484616622704,1), 
  (134923439,3096267524704,0), (135306720,109752763471058,1), (135404039,46026852972454,1), (136516320,117979434298433,0), (138325320,16496427673433,1), (142672320,53504988637808,1), 
  (143077439,145319790841579,1), (143428439,13408250455954,1), (143811720,130376729333558,0), (144778439,147382187427829,0), (145537679,6437349994429,0), (145908000,33825142101458,1), 
  (146754839,133898042128204,0), (147435120,160337131805558,0), (148455839,135960438714454,0), (148561679,115973524241929,0), (149476439,232480598950954,1), (151933320,49494773053433,0), 
  (151933439,23720233387204,1), (153090000,157110626923958,0), (153283439,157694170359079,1), (153434639,163170979071454,1), (153634439,25782629973454,1), (155259839,144210025059454,0), 
  (156280320,86503334017808,1), (156960839,146272421645704,0), (157066679,126285507173179,0), (157419720,163375074713558,0), (157981439,4585776170329,0), (158629320,171601745540933,1), 
  (160438320,70118738915933,1), (160438439,34032216318454,0), (160919039,76962801766204,1), (161595000,177734592786458,0), (161939639,173482962002704,0), (162182520,32000412169433,0), 
  (162918000,75073073826458,1), (164248679,29123712443179,0), (165465839,156584404576954,0), (165541320,82493118433433,0), (166146120,205709856703058,0), (167272679,138659886690679,1), 
  (168021000,87447453343958,1), (170100000,198358558648958,0), (170293439,178318136221579,1), (170644439,46406595835954,1), (171027720,196373420093558,1), (171125039,89337181283704,0), 
  (171994439,180380532807829,0), (172145639,185857341520204,1), (172388520,56749171204433,0), (173290320,127751265742808,0), (173970839,166896387508204,0), (174046320,103117084295933,1), 
  (174651120,226333822565558,0), (175639320,212849677265933,0), (175671839,168958784094454,0), (175777679,148971869621929,0), (175790520,64998757549433,0), (176692439,27272138619079,1), 
  (177929039,97586767628704,0), (178393320,140125645260308,1), (179149320,115491463813433,1), (179149439,56718578767204,0), (179532720,216997385956058,0), (180499439,190692515739079,1), 
  (180742320,225224056783433,1), (180893520,77373137066933,1), (181629000,120445798723958,0), (182475839,177208370439454,1), (182551320,123741050158433,1), (182959679,51810074891929,1), 
  (184176839,179270767025704,0), (184635720,229371765473558,1), (186434039,107898750559954,0), (187654320,136115429675933,0), (188135039,109961147146204,0), (188811000,5524477834583,0), 
  (189155639,206481307382704,0), (189247320,7641216934058,0), (189398520,97997102929433,0), (189763679,60059661236929,0), (190856639,208543703968954,0), (190980839,187520353370704,0), 
  (191464679,62122057823179,1), (192001320,173123990640308,1), (192757320,148489809193433,0), (193140720,11788925624183,0), (194501520,110371482446933,0), (196159320,156739395538433,0), 
  (196159439,77342544629704,0), (196640039,120273130077454,1), (197509439,211316481601579,1), (197660639,216793290313954,0), (197903520,118621068791933,0), (198243720,24163305141683,1), 
  (201186839,199894732888204,0), (201262320,169113775055933,1), (201645720,32412891486683,0), (202855320,40639562314058,1), (203006520,130995448309433,0), (203908439,60270483999079,0), 
  (204664439,87654527560954,0), (205269120,62373293958683,1), (205609320,206122336020308,0), (205821000,46772409559583,0), (206014439,221628464532829,1), (207958320,53013941831558,0), 
  (208474679,82746023685679,1), (209691839,210206715819454,0), (209767320,189737740918433,0), (210372120,74747673476183,1), (210712439,68520070344079,0), (211360320,61263528176558,0), 
  (211392839,212269112405704,1), (212247000,194692075828958,0), (214870320,202112120435933,1), (215253720,65411236866683,0), (215475120,87122052993683,0), (216371639,1272847050829,0), 
  (216463320,73637907694058,0), (216614520,163993793689433,0), (216979679,93058006616929,1), (217350000,207066455346458,0), (219897839,222581095336954,1), (220356720,77785616384183,1), 
  (222155039,151209078871204,1), (222619320,9163462033433,0), (223375320,222736086298433,0), (223375439,110340890009704,0), (223758720,86035202729183,1), (224532000,92145134457083,1), 
  (224968320,94261873556558,1), (225119520,184617759551933,1), (227185679,105432386134429,0), (228478320,235110465815933,0), (230071320,106636253074058,0), (231880320,5153246449058,0), 
  (231880439,120652872940954,0), (232361039,163583458388704,0), (233037000,112769100319583,0), (233230439,16420004200954,1), (233581439,122715269527204,1), (233624520,205241725414433,0), 
  (233964720,110783961764183,1), (233989679,113681972479429,1), (235690679,115744369065679,1), (236907839,4998255487579,1), (236983320,17527625966558,1), (237366720,119033548109183,1), 
  (237928439,101518415724079,1), (238576320,127260218936558,0), (238714679,225280543313179,1), (238727520,217616104931933,1), (239629439,103580812310329,1), (240990120,148993950581183,0), 
  (241735439,26731987132204,0), (241886639,32208795844579,1), (242086439,133027252458454,1), (243436439,28794383718454,0), (243830520,229990484449433,1), (244732320,62785773275933,0), 
  (245488320,38151591829058,1), (246093120,161368330098683,0), (247113839,17372635005079,1), (247232520,33265082558,1), (247968000,43105926739583,0), (248134439,113892795241579,1), 
  (250591320,50525971346558,0), (251196120,173742709616183,0), (252092639,44583175362079,1), (252700679,136368334928179,1), (253071000,55480306257083,1), (253917839,25622221350079,0), 
  (253993320,58775557691558,1), (254598120,181992295961183,0), (255150000,166391411562083,0), (255724679,7697703463804,1), (256639439,124204778172829,0), (258340320,95784118655933,1), 
  (259479720,172655859351683,0), (259577039,196581803768704,1), (259701120,194366675478683,0), (260253000,178765791079583,1), (260446439,49418349580954,0), (260597639,54895158293329,0), 
  (260797439,155713614907204,1), (260840520,33031610462558,0), (261576000,76104272119583,0), (263655000,187015377424583,0), (264199320,83524316726558,0), (264229679,18009686395054,0), 
  (265144439,134516761104079,1), (265792320,193256909696558,0), (265943520,45405989980058,1), (268206120,214990641341183,0), (269302439,166025597838454,0), (269345520,53655576325058,0), 
  (269685720,197404618386683,0), (269710679,156992300790679,1), (270803639,67269537810829,0), (273309120,227365020858683,1), (273649439,144828744035329,0), (274297320,213880875559058,0), 
  (276106439,174275184183454,1), (276711120,235614607203683,1), (277263000,220013722804583,0), (277456439,70042315443454,0), (277607639,75519124155829,1), (278288039,219268166217454,0), 
  (279157439,72104712029704,1), (281814120,9782181009308,0), (282802320,234504841421558,1), (282834839,60682963316329,1), (282940679,40696048843804,0), (283689000,129726583362083,0), 
  (283855439,157203123552829,1), (285092039,227517752562454,1), (286312320,137146627969058,0), (286312439,186649563700954,1), (286917120,22156560526808,1), (290122679,181741059825679,0), 
  (292360439,167515106484079,0), (293597039,237829735493704,0), (294817439,196961546632204,0), (296167439,92728677892204,1), (296926679,189990646170679,0), (298143839,79244532592579,1), 
  (299164320,194779154795933,0), (299376000,35429228335208,1), (299844839,81306929178829,1), (299920320,170144973349058,1), (300303720,33444089779808,1), (301513320,41670760607183,0), 
  (302400000,175099308259583,1), (303322439,207273529563454,0), (305066520,140276232947558,1), (305406720,45818469297308,0), (305431679,200302629101929,0), (307132679,202365025688179,1), 
  (308349839,91618912110079,1), (308808720,54068055642308,0), (310018320,62294726469683,1), (310156679,73694394223804,0), (310169520,152650612465058,0), (310905000,195723274122083,1), 
  (311071439,190201468932829,1), (311827439,217585512494704,0), (312772320,227777500175933,0), (313177439,113352643754704,0), (313911720,66442435159808,1), (314009039,24371688816829,1), 
  (314878439,115415040340954,0), (315029639,120891849053329,0), (315272520,165024991982558,0), (316174320,236027086520933,1), (316854839,101930895041329,1), (317535120,96402837631808,0), 
  (317875439,198451055277829,0), (318087000,80801953232708,0), (319410000,216347239984583,0), (319576439,200513451864079,1), (321277320,10194660326558,1), (321489000,89051539577708,0), 
  (322514039,34683671748079,1), (322638120,108777217149308,1), (323626320,95293071849683,0), (323777520,185648957845058,0), (324142679,222988991550679,1), (325359839,112242877972579,1), 
  (325435320,232016870936558,0), (325843679,225051388136929,1), (327166679,94318360086304,1), (327519720,99440780539808,0), (329782320,30818626189058,0), (330538439,2065069231579,0), 
  (330921720,107690366884808,1), (331019039,44995654679329,1), (331888439,136039006203454,1), (332239439,4127465817829,1), (333018000,11138779652708,0), (334885320,43193005706558,1), 
  (335097000,122049884957708,0), (335565839,124617257490079,1), (335671679,104630343017554,1), (336586439,221137417726579,0), (337234320,128291417229683,1), (337372679,106692739603804,0), 
  (339648120,150025148874308,1), (340544639,151827797847079,1), (340744439,14439448749079,0), (343390320,63816971569058,0), (344070839,134929240421329,1), (344751120,162399528391808,1), 
  (345739320,148915383092183,0), (345890520,1064463375683,0), (346626000,44137125032708,0), (347548439,22689035094079,1), (348029039,65619620541829,1), (348153120,170649114736808,0), 
  (348705000,155048230337708,0), (349049639,162139780778329,1), (349632720,153063091782308,1), (349730039,67682017128079,1), (350599439,158725368652204,0), (352651320,59806755984683,1), 
  (353256120,183023494254308,1), (353808000,167422609855208,0), (354395520,21688429238183,0), (355297439,5616974463454,0), (356534039,75931603473079,0), (357210000,175672196200208,1), 
  (358137720,173687057644808,1), (358235039,77994000059329,0), (358359120,195397873771808,1), (359255639,174514160295829,0), (361080839,155553206283829,1), (361761120,203647460116808,0), 
  (362313000,188046575717708,1), (363240720,186061437162308,0), (366740039,88305982990579,0), (367609439,179349334514704,1), (367760639,184826143227079,0), (368739000,97759436275208,1), 
  (369461639,186888539813329,1), (369585839,165865189215079,1), (370069679,40466893667554,1), (372955320,214912073852183,0), (373093679,150003067915054,0), (373106520,67061154135683,0), 
  (375369120,236645805496808,1), (375921000,221044921097708,1), (376265639,195138126158329,1), (376848720,219059782542308,1), (376873679,48716480012554,1), (377244000,118383402137708,1), 
  (377966639,197200522744579,1), (379111320,150437628191558,1), (379791839,178239568732579,0), (380250720,227309368887308,1), (380472120,10813379302433,1), (381460320,235536039714683,1), 
  (381598679,160315050846304,1), (383269439,65999363405329,1), (383750039,108929948853079,0), (383874120,19062965647433,1), (384770639,205450109089579,1), (384970439,68061759991579,1), 
  (385451039,110992345439329,1), (386320439,202035696963454,0), (386471639,207512505675829,0), (387079679,61090859530054,0), (387616320,171061594054058,0), (388296839,188551551663829,1), 
  (389317439,46864906188454,1), (389529000,15836460765833,1), (389965320,17953199865308,0), (389997839,190613948250079,0), (390103679,170627033777554,1), (390852000,151381747517708,1), 
  (392255039,119241931784329,0), (392931000,24086047110833,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 2099390715181106, [
  (8300880,435366653531156,0), (9758880,941390387371781,0), (11216999,826804234761178,1), (38918880,342558807149906,1), (40376880,848582540990531,0), (45577199,1465528457522803,1), 
  (48580679,1965294290864578,0), (50825880,1259294089738031,1), (51943680,146542743031031,0), (57289799,1104078724378303,0), (69536880,249750960768656,0), (70994880,755774694609281,0), 
  (72452999,733996388379928,1), (81784080,641400072497531,1), (82561680,53734896649781,0), (88247999,1509752132893678,0), (96208679,940283187498328,1), (100154999,181568731348678,1), 
  (101612880,662966848228031,0), (103556999,414619545594928,0), (109816679,1872486444483328,1), (113179680,2104788301675406,0), (122472000,1728159329656106,1), (130772880,64135268006156,0), 
  (132230880,570159001846781,1), (133688999,641188541998678,0), (168049199,1279912764760303,1), (172753679,1896204005225203,1), (173638080,362976533353781,0), (177477480,1481119573993406,0), 
  (179761799,918463031615803,1), (200718000,1014570110813606,0), (226223399,1406131435838803,1), (231336000,921762264432356,1), (232288679,1686870751720828,1), (234874080,177360840591281,0), 
  (237935999,1044681702694303,1), (238713480,1295503881230906,0), (240997799,825655185234553,0), (256306799,1874383849342678,1), (265492080,84552994210031,0), (269331480,1202696034849656,0), 
  (271469999,1504301513344303,1), (272150399,264594925349428,1), (281578680,1594345146578531,0), (287264999,136196006451178,0), (287459399,1313323589457553,1), (292572000,736146571669856,0), 
  (295225679,1710588312462703,1), (299171880,1697553364316156,0), (299171999,951873856313053,1), (311078880,470427395497406,0), (312196680,1501537300197281,1), (341696880,377619549116156,1), 
  (342814680,1408729453816031,1), (351757199,1001489225616553,1), (352107000,1032100481796731,1), (356461679,1617780466081453,1), (360407880,1511937671553656,1), (360407999,859066009931803,1), 
  (367066199,2050217889724678,1), (378778799,1688768156580178,0), (391025880,1419129825172406,0), (393941999,1318685820581803,0), (402932880,192003856353656,1), (403273080,1810778936901281,0), 
  (409931399,1127707896695053,1), (412993199,908681379235303,1), (413343000,846484789034231,1), (421643999,766258163550553,1), (423101880,1832345712631781,1), (425045999,999308977796803,1), 
  (431305679,313314625278328,0), (433006679,429840032401453,1), (437730480,692252879752781,1), (443961000,753676942652981,1), (453719880,1739537866250531,0), (455177999,1225877974200553,1), 
  (464168880,6388163591156,0), (468348480,599445033371531,1), (470486999,130745386901803,0), (470972999,2001633718714303,0), (478933679,1432164773318953,1), (486281999,906501131415553,1), 
  (495127080,1532355397757531,1), (501250799,1503152463817678,1), (505197000,568061249890481,1), (516559799,408019876518928,1), (522207000,40087723810481,0), (525745080,1439547551376281,1), 
  (529584480,413829340609031,0), (531722999,37937540520553,0), (532403399,942092203932553,1), (547517999,813693285034303,0), (547712399,1990820868040678,0), (550774199,1771794350580928,0), 
  (552825000,2091141128836106,1), (556363080,1346739704995031,1), (572449680,712670605956656,0), (586981080,1253931858613781,0), (590820480,228213647846531,1), (592958999,2088990945546178,1), 
  (593639399,849284357551303,0), (612010199,1678986504199678,1), (614061000,1905525436073606,0), (615013679,34891086134578,1), (620660880,723070977313031,1), (620660999,1536563288514928,1), 
  (621438480,135405801465281,0), (632567880,1639806259901156,0), (642978000,150425941174856,1), (651278880,630263130931781,1), (652736880,1136286864772406,0), (654194999,1996183099164928,1), 
  (663185880,1546998413519906,1), (669989999,628077592271803,1), (673246199,1586178657818428,1), (673596000,57618094793606,1), (677950679,58608646876453,1), (683354880,1043479018391156,1), 
  (691558679,990811903861453,1), (693803880,1454190567138656,1), (700267799,129596337375178,0), (704214000,2108671499819231,1), (713972880,950671172009906,1), (715430999,1903375252783678,1), 
  (724762080,836296549898156,0), (731420399,1712397328896928,1), (743132999,1350947595752428,0), (744590880,857863325628656,0), (746534999,1583998409998678,1), (752794679,898004057480203,0), 
  (754495679,1014529464603328,0), (755039880,1268574874376156,1), (755380080,743488703516906,1), (759219480,1861631744156531,1), (761503799,36788490993928,0), (775208880,765055479247406,1), 
  (785998080,650680857135656,1), (791975999,715434819103678,0), (792461999,442461899509303,1), (792656399,1619589482515678,0), (816275880,1082959181613656,1), (822739799,2087841896019553,1), 
  (838048799,992709308720803,0), (843696000,1209466588214231,1), (851073480,1583208205012781,0), (853211999,622626972722428,0), (853892399,1526781636134428,0), (869006999,1398382717236178,1), 
  (869201399,431649048835678,1), (872263199,212622531375928,0), (875266679,712388364717703,0), (877852080,372257317991906,0), (883975799,1995034049638303,1), (893938680,1882049470360406,0), 
  (904932000,1023850895451731,1), (908470080,279449471610656,0), (914447999,529819126341178,1), (915128399,1433973789753178,0), (924556680,1789241623979156,1), (933499199,119814684994678,1), 
  (938203679,736105925459578,1), (942149880,1892449841716781,0), (942927480,1304784665869031,0), (960520799,807093615958303,0), (964467000,1319804805578606,1), (966168000,838235202689231,0), 
  (975683999,437011279959928,0), (985792680,1603625931216656,0), (991478999,1212767024473678,0), (994735199,27006838613428,0), (1003385880,1706834148954281,1), (1003385999,2028444874335553,0), 
  (1010044199,1075735502721553,1), (1013047679,1575501336063328,0), (1021756799,714285769577053,0), (1025703000,1134189112816106,1), (1035461880,2120050036413656,1), (1046251080,2005675414301906,0), 
  (1052909399,153225509691928,0), (1055971199,2078060243639053,1), (1071280199,982927656340303,1), (1076528880,294092487373031,1), (1076869080,1912867567920656,1), (1082992799,621477923195803,1), 
  (1096697880,1934434343651156,0), (1107146880,201284640991781,0), (1111326480,794341510772156,1), (1127315880,1841626497269906,0), (1132516199,890119809959053,0), (1134567000,327792047592356,0), 
  (1137220679,1506411050423953,0), (1137764880,108476794610531,1), (1141166999,747696594274303,0), (1159537799,1577398740922678,1), (1172562480,608725818009656,1), (1193752199,797311963577803,0), 
  (1195803000,142176354829856,1), (1196755679,1297077796919578,0), (1199341080,1541636182395656,0), (1202402999,654888747893053,0), (1203180480,515917971628406,1), (1215427680,907567083357281,1), 
  (1220773799,1484590894541428,0), (1226421000,49368508448606,1), (1236617399,2018663221955053,1), (1251926399,923530634656303,0), (1259692679,1320795357661453,0), (1263638999,562080901511803,0), 
  (1282009799,1391783048160178,1), (1295714880,1331183342173031,1), (1297172999,1021700712161803,1), (1306163880,1741894890920531,0), (1307281680,629143544213531,0), (1312967999,1797456456675553,0), 
  (1313162399,830722788275053,0), (1316574000,252514572194231,0), (1320928679,1227987511280203,0), (1324874880,732351761951156,0), (1331533199,1660424934923428,0), (1334536679,16329516858328,1), 
  (1336781880,1649087044539281,0), (1337899680,536335697832281,1), (1347192000,159706725812981,1), (1355492880,639543915569906,0), (1356950880,1145567649410531,0), (1358408999,928892865780553,0), 
  (1367399880,1556279198158031,1), (1368517680,443527851451031,1), (1374203999,1704648610294303,0), (1377460199,518888424434053,0), (1386110880,546736069188656,0), (1386110999,376465208749303,1), 
  (1398358080,938385180917531,1), (1416728880,453928222807406,1), (1428976080,845577334536281,1), (1434953999,1884813683507428,0), (1435439999,1611840763913053,0), (1435634399,645107095512553,1), 
  (1439046000,2025144438076106,1), (1443400679,1042371818517703,1), (1450748999,516708176614303,0), (1454005199,1474809242160928,0), (1457008679,1974575075502703,1), (1459594080,752769488155031,0), 
  (1462655999,1332386026476178,1), (1463433480,1870912528794656,1), (1465717799,1113359509016428,1), (1469664000,1932336591694856,0), (1481026799,18226921717678,0), (1486674000,1404363065614856,1), 
  (1494051480,1778104682413406,0), (1496870399,552299249131303,1), (1511984999,423900330233053,0), (1519945679,1998292636244578,1), (1523891999,1239578180094928,1), (1524669480,1685296836032156,1), 
  (1526953799,1020551662635178,1), (1536916680,2076945947761031,1), (1542262799,2069280326743303,0), (1557425999,1699197990744928,1), (1567534680,1984138101379781,1), (1573220999,331092483851803,1), 
  (1573415399,1508220066858178,0), (1576477199,1289193549398428,0), (1578528000,1125939526471106,0), (1579480679,1788959382740203,1), (1581181679,1905484789863328,0), (1594789679,693826795441453,1), 
  (1598152680,1891330254998531,1), (1603498799,1976472480362053,1), (1627652880,767412503917406,1), (1628770680,1798522408617281,0), (1634456999,238284637470553,0), (1637713199,1196385703017178,0), 
  (1638063000,1421893436597981,1), (1642417679,1812676943482078,0), (1653022199,101253115718428,1), (1656025679,601018949060203,0), (1658270880,674604657536156,1), (1664734799,1883664633980803,0), 
  (1678439880,171085262407406,0), (1695692999,145476791089303,1), (1695887399,1322604374095678,1), (1698949199,1103577856635928,1), (1699299000,1236277743835481,1), (1703653679,1719869097100828,0), 
  (1707599880,1716114933592406,1), (1718962679,624736509802078,1), (1719506880,488988964773656,1), (1720624680,1520098869473531,1), (1722908999,2009883305059303,0), (1723686480,1082045834554031,1), 
  (1725970799,1790856787599553,1), (1729917000,1143469897454231,0), (1739675880,2129330821051781,0), (1756442999,325641864302428,1), (1756928999,52668944708053,0), (1757123399,1229796527714428,1), 
  (1764889679,1627061250719578,0), (1770293880,2036522974670531,0), (1772237999,1101397608816178,1), (1775494199,2059498674362803,1), (1777545000,522688524992981,0), (1780198679,531928663420828,0), 
  (1780742880,303373272011156,1), (1781083080,1922148352558781,1), (1784922480,896430141791531,0), (1791153000,957854204691731,1), (1802515799,602916353919553,1), (1808163000,429880678611731,0), 
  (1815540480,803622295410281,0), (1817678999,232834017921178,0), (1833473999,1008589762434928,1), (1836730199,1966690827981553,1), (1838781000,337072832230481,0), (1841434679,439120817039578,1), 
  (1842319080,1736532659796281,1), (1845380999,1824267612296803,0), (1848442799,1605241094837053,1), (1858405680,1102463560757906,0), (1863751799,510108507538303,1), (1872937080,1643724813415031,1), 
  (1876776480,618006602647781,0), (1878914999,140026171539928,0), (1894709999,915781916053678,0), (1894904399,2092909499060053,1), (1897966199,1873882981600303,1), (1900017000,151457139467981,0), 
  (1906616999,1731459765915553,0), (1907394480,525198756266531,0), (1916278679,1278516227643328,1), (1919641680,916847867995406,0), (1928934000,540218895976106,0), (1937234880,1020056085733031,0), 
  (1938692880,1526079819573656,1), (1940150999,47218325158678,0), (1950259680,824040021614156,1), (1956140399,2000101652678803,0), (1967852880,927248239351781,1), (1969310880,1433271973192406,1), 
  (1979759880,1843983521939906,1), (1980877680,731232175232906,1), (1999928880,1340464126811156,0), (2001386999,2098271730184303,1), (2020438199,1688267288837803,1), (2020788000,261795356832356,0), 
  (2030546880,1247656280429906,0), (2035747199,593134701539053,1), (2038750679,1092900534880828,1), (2040451679,1209425942003953,0), (2041336080,1133281658318156,1), (2042113680,545616482470406,1), 
  (2044397999,450711485854303,1), (2071613880,1565559982796156,0), (2078612399,1814485959916303,0), (2096983199,500326855157803,0), (2099986679,1000092688499578,0), (2102231880,1472752136414906,0), 
  (2102572080,947665965555656,0), (2105633999,357903639473053,1), (2108695799,138877122013303,0), (2139848399,1721678113535053,1), (2158219199,407519008776553,0), (2160270000,1506451696634231,1), 
  (2163808080,762050272793156,0), (2200403999,724715603741803,1), (2210512680,35173327373531,0), (2216198999,1500471348255553,1), (2228105880,138381545111156,0), (2228883480,1694577620670281,1), 
  (2240012880,1055116827699281,0), (2246476799,1001990093358928,0), (2252124000,1228028157490481,1), (2258723880,45573698729906,1), (2260181880,551597432570531,1), (2277629399,440929833473803,1), 
  (2289341999,79480100329303,0), (2307712799,909182246977678,0), (2311659000,1523982067617356,1), (2321417880,365981739808031,1), (2322875999,539099910979303,0), (2331866880,776693288555531,0), 
  (2332207080,251607117696281,1), (2338670999,1314855655493053,1), (2338865399,348121987092553,1), (2342277000,1431174221236106,0), (2350577880,1911011410993031,1), (2350577999,2130533505354928,1), 
  (2357236199,1177824133740928,0), (2361940679,1794115374205828,1), (2365886999,1035400918056178,1), (2366664480,1276942311954656,1), (2368948799,816374400596428,1), (2372895000,1338366374854856,1), 
  (2381195880,1818203564611781,1), (2384111999,446292064598053,1), (2393443080,65991424933781,0), (2399906999,1222047809111803,0), (2400101399,255314140711303,0), (2403513000,1245558528473606,1), 
  (2407867679,652578863716453,1), (2415215999,126915221813053,0), (2421475679,1584782120701453,0), (2423720880,498269749411781,0), (2424061080,2117044829959406,1), (2427122999,942593071674928,1), 
  (2434131000,1152750682092356,0), (2451141000,624777156012356,1), (2454679080,2024236983578156,0), (2458518480,998518772810906,0), (2476451999,34107375431803,1), (2484412679,1608499681443328,0), 
  (2489136480,905710926429656,1), (2501383680,1297360038158531,1), (2506729799,1679487371942053,1), (2519754480,812903080048406,1), (2521892999,1309405035943678,0), (2537882399,1118427112056928,0), 
  (2542995000,346353616868606,1), (2549594880,1307760409514906,0), (2550372480,720095233667156,0), (2561501880,80634440696156,0), (2562619680,1111744345396031,1), (2567965799,1586679525560803,0), 
  (2571912000,735115373376731,0), (2593237680,1018936499014781,1), (2598923999,1992352934076178,1), (2617489199,1855321412324053,0), (2620492679,211225994258953,1), (2622737880,2038879999340531,1), 
  (2623855680,926128652633531,0), (2629201799,1493871679179553,0), (2642906880,1535360604211781,1), (2644364999,1123789343181178,1), (2653696080,1420985982100031,0), (2660354399,932811419294428,0), 
  (2672066880,936529023989906,1), (2683973880,1853264306578031,0), (2684314080,1328178135718781,0), (2687375999,1620090350258053,1), (2704142880,1349744911449281,1), (2705600999,1030981496799928,1), 
  (2714932080,1235370289337531,0), (2718771480,209652078570281,1), (2720909999,2079710160908053,1), (2721395999,1806737241313678,1), (2734760880,1256937065068031,0), (2742012000,1886963866797356,0), 
  (2745550080,1142562442956281,0), (2749389480,116844232189031,1), (2755620000,178268295089231,1), (2766982799,213123399118303,0), (2772630000,1794156020416106,1), (2776168080,1049754596575031,0), 
  (2782826399,747195726531928,1), (2797940999,618796807633678,1), (2798135399,1795924390640053,0), (2804200679,2076663706522078,0), (2805901679,49327862238328,1), (2810625480,2075089790833406,0), 
  (2822872680,322877651155406,0), (2837404080,864138903812531,1), (2841243480,1982281944452156,0), (2844062399,654387880150678,0), (2871083880,333278022511781,1), (2880745679,888723272842078,0), 
  (2884108680,137261958392906,1), (2889454799,27507706355803,1), (2901701880,240470176130531,1), (2903159880,746493909971156,1), (2913608880,1157205458718656,0), (2920607399,1610308697877553,1), 
  (2932319880,147662329749281,1), (2932319999,1248858964733053,1), (2938978199,296149593119053,0), (2944226880,1064397612337406,0), (2950690799,2078561111381428,0), (2954637000,1718878545017981,1), 
  (2965853999,1708478775383053,1), (2974844880,971589765956156,0), (2975962680,2002699670656031,0), (2981843399,1517500851496303,1), (2989609679,1914765574501453,0), (3005462880,878781919574906,0), 
  (3006580680,1909891824274781,1), (3008864999,60918531053053,1), (3024173880,2013100042012406,1), (3025631880,375262524446156,0), (3036080880,785974073193656,1), (3036421080,260887902334406,0), 
  (3040260480,1379030942974031,1), (3042398999,520538341703053,1), (3046491000,1440455005874231,1), (3050845679,1821957728120203,0), (3061450199,110533900356553,1), (3064453679,610299733698328,0), 
  (3066154679,726825140821453,1), (3066698880,693166226812406,0), (3067039080,168080055953156,1), (3070878480,1286223096592781,0), (3073162799,1892945418618928,0), (3077109000,1347647159492981,1), 
  (3097657080,75272209571906,1), (3104315399,1331885158733803,1), (3119429999,1203486239835553,1), (3122686199,17726053975303,0), (3125689679,517491887317078,1), (3127390679,634017294440203,1), 
  (3131336999,2019164089697428,0), (3132114480,1100607403830281,0), (3134398799,1800137572237678,1), (3155355000,634057940650481,1), (3162732480,1007799557449031,1), (3164870999,334922648940553,1), 
  (3165551399,1239077312352553,1), (3183922199,2068779459000928,1), (3202234679,1473412705043953,1), (3224648880,1915872774374906,0), (3236215680,1213832976415406,1), (3242096399,51136878672553,0), 
  (3245508000,837204004396106,0), (3255266880,1823064927993656,1), (3260467199,880839025320928,0), (3263470679,1380604858662703,0), (3266833680,1121025130034156,0), (3272179799,519389292176428,1), 
  (3276126000,744396158014856,0), (3284426880,1224233347771781,0), (3296333880,2140968630359906,0), (3296674080,1615882459500656,0), (3297451680,1028217283652906,0), (3303137999,925062700691803,1), 
  (3311098679,355593755296453,0), (3316502880,1637449235231156,0), (3318446999,1973791364799928,1), (3321703199,788031178939678,1), (3324706679,1287797012281453,0), (3328069680,935409437271656,1), 
  (3330353999,645607963254928,1), (3345662880,1038617655009281,0), (3347120880,1544641388849906,0), (3357569880,1955352937597406,1), (3357910080,1430266766738156,1), (3361749480,404548555970906,1), 
  (3363887999,1105227773904928,1), (3364373999,832254854310553,0), (3364568399,2009382437316928,1), (3367980000,465972618871106,1), (3372334679,262785908915203,1), (3377738880,1451833542468656,0), 
  (3379682999,1880983518418678,1), (3384990000,2081860344197981,1), (3387643679,1311514573023328,0), (3388187880,1862545091216156,0), (3388528080,1337458920356906,0), (3391589999,552800116873678,1), 
  (3394651799,333773599413928,1), (3409960799,1382502263522053,0), (3422985480,218932863208406,1), (3425123999,1012419927523678,0), (3425804399,1916574590935678,1), (3444175199,602415486177178,1), 
  (3447178679,1102181319518953,1), (3448879679,1218706726642078,1), (3449764080,1151843227594406,0), (3452825999,459992270492428,1), (3455887799,240965753032678,0), (3465850680,517774128556031,0), 
  (3476844000,1803436805054231,0), (3480382080,1059035381213156,0), (3484221480,33317170445906,0), (3502154999,1695367825656178,1), (3507462000,1710628958672981,0), (3514839480,2084370575471531,0), 
  (3527086680,332158435793531,1), (3536379000,2099390715181106,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (2143861251406875, 1, [
  (109981919,1084840037568788,0), (113286719,911480873090288,1), (137781119,1266006846266663,1), (139239119,1567853318068538,0), (142135679,1138468241372963,1), (146723519,544698371629913,0), 
  (169351679,341351960787338,0), (169857119,1475045471687288,0), (172753679,1045660394991713,0), (199969679,248544114406088,0), (201835919,806416498425038,0), (205140719,633057333946538,1), 
  (231093119,1289429778924788,0), (235758719,540249487565288,0), (236439119,252338924124788,0), (260253119,894775460741663,1), (261205679,62928421643588,1), (261711119,1196621932543538,1), 
  (264607679,767236855847963,1), (266376719,447441641184038,1), (267057119,159531077743538,0), (292329119,1103814086162288,0), (293689919,527992959281288,0), (296994719,354633794802788,1), 
  (297675119,66723231362288,1), (433006679,256793700751088,0), (434775719,2080859737494038,1), (437594519,1806885082414913,1), (459270119,291524459263538,0), (460728119,593370931065413,0), 
  (462088919,17549804184413,0), (465393719,1988051891112788,0), (466074119,1700141327672288,0), (489888119,198716612882288,0), (490840679,1510730825191088,1), (491346119,500563084684163,1), 
  (496011719,1895244044731538,0), (496692119,1607333481291038,0), (498830519,1621269389652413,1), (520506119,105908766501038,0), (521964119,407755238302913,0), (523324919,1975795362828788,1), 
  (527310119,1514525634909788,1), (529448519,1528461543271163,1), (552076679,1325115132428588,1), (552582119,314947391921663,0), (553942919,1882987516447538,0), (555478679,2029423566632963,0), 
  (560066519,1435653696889913,1), (583200119,222139545540413,1), (587865719,1616820505587788,1), (612360119,1971346478764163,0), (613312679,1139499439666088,1), (618483719,1524012659206538,0), 
  (756264719,1106377350490913,1), (759083519,832402695411788,1), (781711679,629056284569213,0), (785113679,1333364718773588,0), (786882719,1013569504109663,1), (787563119,725658940669163,1), 
  (814195919,1094120822206913,0), (818181119,632851094287913,1), (820319519,646787002649288,0), (842947679,443440591806713,1), (844813919,1001312975825663,0), (846349679,1147749026011088,0), 
  (872613119,1182479784523538,0), (873565679,350632745425463,0), (874071119,1484326256325413,0), (875431919,908505129444413,1), (876967679,1054941179629838,0), (879417119,447235401525413,0), 
  (904689119,1391518409944163,0), (909354719,642338118584663,1), (912173519,368363463505538,1), (933849119,996864091761038,0), (938203679,869325486867338,0), (940653119,261619708762913,0), 
  (942791519,275555617124288,0), (1074448919,305254127966288,0), (1075984679,451690178151713,0), (1103706119,788267408466038,0), (1106602679,358882331770463,1), (1108371719,39087117106538,0), 
  (1132866119,393613090282913,0), (1133818679,1705627302591713,1), (1134324119,695459562084788,1), (1135684919,119638435203788,0), (1137220679,266074485389213,0), (1138989719,2090140522132163,1), 
  (1139670119,1802229958691663,1), (1163484119,300805243901663,0), (1164942119,602651715703538,0), (1166302919,26830588822538,1), (1169607719,1997332675750913,0), (1172426519,1723358020671788,0), 
  (1194102119,207997397520413,1), (1195560119,509843869322288,0), (1203044519,1630550174290538,1), (1225672679,1427203763447963,0), (1226178119,417036022941038,0), (1227538919,1985076147466913,1), 
  (1231524119,1523806419547913,0), (1233662519,1537742327909288,1), (1255338119,22381704757913,1), (1258156919,1892268301085663,1), (1262142119,1430998573166663,1), (1264280519,1444934481528038,1), 
  (1397473679,1621069042555463,0), (1399923119,1013363264451038,1), (1402061519,1027299172812413,0), (1423737119,1655799801067913,1), (1424689679,823952761969838,0), (1455307679,731144915588588,0), 
  (1458709679,1435453349792963,0), (1463297519,841683480049913,1), (1484973119,1470184108305413,1), (1485925679,638337069207338,0), (1486431119,1772030580107288,0), (1491096719,1022850288747788,0), 
  (1491777119,734939725307288,0), (1515591119,1377376261924163,0), (1524533519,656067787287413,1), (1547161679,452721376444838,1), (1547667119,1586414887344788,1), (1552332719,837234595985288,0), 
  (1555151519,563259940906163,1), (1578285119,1493607040963538,1), (1579645919,917785914082538,1), (1582950719,744426749604038,0), (1583631119,456516186163538,1), (1585769519,470452094524913,1), 
  (1717426919,500150605366913,1), (1721412119,38880877447913,0), (1745226119,681317414064788,0), (1746684119,983163885866663,0), (1749580679,553778809171088,0), (1751349719,233983594507163,1), 
  (1754168519,2103870190834913,1), (1775844119,588509567683538,1), (1780198679,460970962789838,0), (1782648119,1997126436092288,0), (1784786519,2011062344453663,0), (1807414679,1807715933611088,1), 
  (1807920119,797548193104163,0), (1809280919,221727066223163,1), (1812585719,48367901744663,1), (1815404519,1918254498072413,1), (1839898919,128919219841913,1), (1843884119,1811510743329788,1), 
  (1870516919,36111373460663,1), (1872052679,182547423646088,0), (1873821719,2006613460389038,0), (1899268679,1529292394467338,1), (1901134919,2087164778486288,0), (1902670679,89739577264838,1), 
  (2042220719,1496170305292163,1), (2045039519,1222195650213038,1), (2066715119,1850696278468538,0), (2069533919,1576721623389413,0), (2071069679,1723157673574838,0), (2073519119,1115451895470413,1), 
  (2098285679,926041392989213,0), (2100151919,1483913777008163,1), (2103456719,1310554612529663,1), (2104137119,1022644049089163,0), (2127951119,1665080585706038,1), (2129409119,1966927057507913,0), 
  (2132305679,1537541980812338,1), (2134074719,1217746766148413,1), (2134755119,929836202707913,0), (2161387919,1298298084245663,0), (2162923679,1444734134431088,1), (2164692719,1124938919767163,0), 
  (2165373119,837028356326663,0), (2190139679,647617853845463,1), (2190645119,1781311364745413,0), (2192005919,1205490237864413,0), (2195991119,744220509945413,1), (2221263119,1688503518364163,0), 
  (2224159679,1259118441668588,0), (2226609119,651412663564163,1), (2361940679,841483132952963,0), (2363709719,521687918289038,0), (2366528519,247713263209913,0), (2389156679,44366852367338,1), 
  (2389662119,1178060363267288,1), (2391022919,602239236386288,1), (2394327719,428880071907788,1), (2397146519,154905416828663,0), (2419774679,2095420257392963,0), (2420280119,1085252516886038,1), 
  (2421640919,509431390005038,0), (2424945719,336072225526538,0), (2449440119,690598198702913,1), (2450898119,992444670504788,0), (2453794679,563059593809213,0), (2455563719,243264379145288,1), 
  (2456244119,2099215067111663,1), (2458382519,2113150975473038,1), (2480058119,597790352321663,1), (2481516119,899636824123538,1), (2482876919,323815697242538,0), (2486181719,150456532764038,1), 
  (2510676119,504982505940413,0), (2513494919,231007850861288,1), (2517480119,1913599374349163,1), (2541294119,412174659559163,0), (2547417719,2108702091408413,1), (2548098119,1820791527967913,1), 
  (2688017519,1417092127613663,1), (2711151119,203577976264163,1), (2712511919,1771618100790038,0), (2744665679,1825246304594213,0), (2746434719,1505451089930288,1), (2747115119,1217540526489788,0), 
  (2772387119,17962283501663,0), (2773747919,1586002408027538,0), (2775283679,1732438458212963,0), (2777052719,1412643243549038,1), (2779871519,1138668588469913,0), (2802499679,935322177627338,0), 
  (2805901679,1639630611831713,1), (2807670719,1319835397167788,0), (2810489519,1045860742088663,1), (2832165119,1674361370344163,1), (2834983919,1400386715265038,1), (2836519679,1546822765450463,0), 
  (2841107519,953052895707413,0), (2865601919,1307578868883788,1), (2867137679,1454014919069213,0), (3004918679,1036379610353588,1), (3006687719,716584395689663,0), (3007368119,428673832249163,0), 
  (3009506519,442609740610538,1), (3032134679,239263329767963,0), (3037986119,335865985867913,0), (3040124519,349801894229288,1), (3061800119,978302522484788,0), (3064618919,704327867405663,1), 
  (3067923719,530968702927163,1), (3070742519,256994047848038,0), (3092418119,885494676103538,1), (3093876119,1187341147905413,0), (3098541719,438160856545913,1), (3099222119,150250293105413,0), 
  (3101360519,164186201466788,0), (3123988679,2104701042031088,0), (3125854919,518712174643163,0), (3154606679,2011893195649838,1), (3155112119,1001725455142913,1), (3156472919,425904328261913,0), 
  (3159777719,252545163783413,0), (3160458119,2108495851749788,0), (3185730119,908917608761663,1), (3188626679,479532532066088,0), (3190395719,159737317402163,0), (3193214519,2029623913729913,0), 
  (3324871919,2059322424571913,0), (3328176719,1885963260093413,0), (3328857119,1598052696652913,0), (3330995519,1611988605014288,0), (3352671119,96627981862913,0), (3354129119,398474453664788,1), 
  (3355489919,1966514578190663,1), (3359475119,1505244850271663,0), (3383289119,3820135481663,1), (3384241679,1315834347790463,1), (3387643679,2020142781994838,1), (3390093119,1412437003890413,1), 
  (3392231519,1426372912251788,1), (3414859679,1223026501409213,0), (3416725919,1780898885428163,1), (3420030719,1607539720949663,1), (3422849519,1333565065870538,1), (3451329119,1226821311127913,0), 
  (3453467519,1240757219489288,0), (3475143119,1869257847744788,0), (3476095679,1037410808646713,0), (3476601119,27243068139788,1), (3477961919,1595283192665663,1), (3479497679,1741719242851088,1), 
  (3481266719,1421924028187163,0), (3505761119,1776450001363538,1), (3508579919,1502475346284413,1), (3510115679,1648911396469838,0), (3511884719,1329116181805913,0), (3512565119,1041205618365413,0), 
  (3514703519,1055141526726788,1), (3536379000,1,1)
])

private def orbList_0 : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11]
private lemma orbList_0_ok : ∀ o ∈ orbList_0, OrbitValid o :=
  checkOrbitsW_sound (by decide +kernel)

private def orbList_1 : List Orbit := [orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20, orb21]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o :=
  checkOrbitsW_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1)

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (orbList_1_ok)

private def list22_0 : List ℕ := [133644, 134190, 135060, 141750, 142200, 142620, 143640, 143850, 151200, 151494, 151650, 153090, 153300, 153960, 160650, 161100, 161520, 162750, 163410, 170394, 170550, 170970, 171444, 172860, 180000, 181440, 189000, 189294, 190890, 331620, 332094, 340650, 341544, 342090, 349650, 349944, 350100, 350520, 350994, 351540]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,0,159),(15,0,125),(6,0,101),(13,0,401),(16,0,141),(11,0,32),(3,0,349),(4,0,348),(7,0,355),(8,0,364),(17,0,147),(18,0,137),(9,0,117),(10,0,119),(14,0,216),(19,0,70),(20,0,74),(21,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,89,83),(15,84,223),(6,290,402),(13,405,272),(16,573,135),(12,0,111),(3,362,160),(4,27,393),(7,364,241),(8,326,200),(17,61,211),(18,328,469),(9,359,494),(10,123,241),(14,436,64),(19,516,574),(20,127,196),(21,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,24,120),(15,392,126),(6,98,217),(13,283,143),(16,541,102),(12,71,187),(3,466,298),(4,477,288),(7,105,468),(8,144,18),(17,427,559),(18,73,215),(9,74,205),(10,500,53),(14,510,159),(19,360,426),(20,416,477),(21,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,101,99),(15,204,2),(6,111,291),(13,503,384),(16,24,164),(12,438,123),(3,68,77),(4,268,276),(7,109,7),(8,17,396),(17,305,465),(18,554,133),(9,93,285),(10,106,299),(14,163,389),(19,56,159),(20,467,541),(21,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(5,42,14),(15,89,310),(6,340,1),(13,399,290),(16,89,230),(12,269,394),(3,168,187),(4,496,515),(7,249,138),(8,262,156),(17,394,547),(18,234,381),(9,149,339),(10,165,357),(14,4,233),(19,429,521),(20,2,81),(21,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,33,136),(15,96,322),(6,446,107),(13,375,268),(16,568,139),(12,51,199),(3,182,212),(4,157,196),(7,336,240),(8,327,220),(17,81,243),(18,311,459),(9,345,553),(10,484,104),(14,253,471),(19,458,553),(20,189,265),(21,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,61,145),(15,236,46),(6,330,4),(13,392,285),(16,165,322),(12,215,354),(3,137,198),(4,486,554),(7,292,186),(8,61,445),(17,75,237),(18,330,481),(9,430,89),(10,98,311),(14,89,318),(19,230,341),(20,135,205),(21,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,56,37),(15,238,52),(6,122,321),(13,381,276),(16,120,269),(12,336,29),(3,147,211),(4,304,379),(7,92,478),(8,344,235),(17,510,74),(18,367,512),(9,544,191),(10,543,189),(14,214,444),(19,247,359),(20,214,303),(21,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,71,159),(15,348,244),(6,153,414),(13,487,396),(16,192,360),(12,197,361),(3,404,113),(4,163,448),(7,32,444),(8,245,164),(17,319,490),(18,561,148),(9,153,414),(10,82,362),(14,397,55),(19,344,478),(20,471,558),(21,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,133,145),(15,274,172),(6,74,333),(13,33,489),(16,20,174),(11,73,116),(3,81,360),(4,49,312),(7,341,270),(8,45,448),(17,226,385),(18,389,541),(9,182,452),(10,19,303),(14,453,113),(19,477,44),(20,146,222),(21,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(5,15,74),(15,241,137),(6,377,116),(13,388,309),(16,251,429),(12,4,190),(3,505,226),(4,369,98),(7,169,89),(8,3,405),(17,410,562),(18,240,395),(9,216,486),(10,137,431),(14,247,484),(19,138,282),(20,5,92),(21,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,32,37),(15,374,291),(6,365,123),(13,380,304),(16,350,518),(12,412,151),(3,468,238),(4,357,130),(7,218,137),(8,291,211),(17,98,264),(18,337,495),(9,502,240),(10,74,380),(14,328,559),(19,505,83),(20,139,211),(21,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,28,99),(15,376,297),(6,163,442),(13,371,289),(16,297,471),(12,82,281),(3,481,249),(4,212,537),(7,18,426),(8,81,4),(17,525,107),(18,375,525),(9,45,337),(10,521,248),(14,452,116),(19,522,110),(20,223,315),(21,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(5,134,74),(15,275,196),(6,178,466),(13,257,174),(16,315,490),(12,30,222),(3,21,372),(4,245,32),(7,450,371),(8,115,32),(17,458,27),(18,84,250),(9,204,503),(10,454,183),(14,416,78),(19,350,494),(20,425,497),(21,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,43,52),(15,74,65),(6,192,16),(13,473,410),(16,376,548),(12,396,162),(3,186,157),(4,54,19),(7,454,392),(8,468,409),(17,335,514),(18,564,162),(9,219,13),(10,60,437),(14,51,307),(19,39,233),(20,475,568),(21,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,154,136),(15,379,373),(6,421,242),(13,374,319),(16,444,36),(12,218,426),(3,284,261),(4,251,244),(7,97,41),(8,224,171),(17,429,10),(18,245,414),(9,276,80),(10,112,492),(14,478,162),(19,420,19),(20,12,102),(21,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(5,146,90),(15,384,382),(6,7,349),(13,352,299),(16,344,523),(12,7,236),(3,299,295),(4,507,500),(7,190,134),(8,292,232),(17,114,283),(18,320,485),(9,462,292),(10,436,228),(14,150,403),(19,449,69),(20,197,285),(21,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,0,159),(15,109,125),(6,202,44),(13,358,308),(16,488,80),(12,299,57),(3,257,293),(4,94,117),(7,430,379),(8,304,253),(17,537,129),(18,380,545),(9,110,482),(10,501,316),(14,108,362),(19,234,436),(20,229,327),(21,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,106,136),(15,7,24),(6,220,64),(13,241,188),(16,505,91),(12,240,452),(3,365,406),(4,141,187),(7,372,324),(8,338,287),(17,470,53),(18,90,266),(9,267,97),(10,432,239),(14,73,336),(19,45,249),(20,428,508),(21,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,76,99),(15,148,239),(6,151,58),(13,6,519),(16,372,555),(11,57,119),(3,196,430),(4,389,65),(7,196,162),(8,12,465),(17,258,445),(18,397,6),(9,311,207),(10,538,442),(14,344,38),(19,462,131),(20,157,245),(21,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(5,125,29),(15,111,205),(6,464,354),(13,364,331),(16,42,214),(12,415,231),(3,56,305),(4,153,404),(7,19,481),(8,447,420),(17,448,33),(18,249,423),(9,335,230),(10,88,547),(14,146,411),(19,127,358),(20,19,114),(21,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(5,116,152),(15,122,217),(6,50,477),(13,337,312),(16,528,121),(12,221,17),(3,71,333),(4,385,82),(7,114,88),(8,24,1),(17,132,308),(18,324,502),(9,539,425),(10,406,297),(14,388,72),(19,165,402),(20,203,300),(21,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,54,67),(15,169,264),(6,159,69),(13,491,457),(16,132,312),(11,102,54),(3,235,504),(4,122,402),(7,187,155),(8,410,386),(17,58,247),(18,19,191),(9,259,159),(10,479,377),(14,374,66),(19,548,227),(20,23,119),(21,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(5,77,29),(15,150,265),(6,262,184),(13,229,205),(16,96,272),(12,432,253),(3,140,443),(4,17,324),(7,298,276),(8,74,48),(17,485,79),(18,94,280),(9,321,250),(10,400,309),(14,310,10),(19,338,561),(20,433,518),(21,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(5,97,90),(15,258,32),(6,506,489),(13,350,344),(16,210,410),(12,168,3),(3,392,344),(4,42,564),(7,437,429),(8,190,186),(17,459,60),(18,257,442),(9,386,364),(10,65,44),(14,382,82),(19,410,108),(20,25,126),(21,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,115,52),(15,396,191),(6,497,494),(13,343,340),(16,299,507),(12,121,421),(3,368,353),(4,33,10),(7,484,480),(8,480,479),(17,141,328),(18,353,532),(9,131,127),(10,3,563),(14,465,181),(19,208,486),(20,154,249),(21,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,126,67),(15,98,377),(6,320,374),(13,430,453),(16,326,534),(12,100,431),(3,75,269),(4,271,484),(7,234,251),(8,174,193),(17,384,2),(18,12,207),(9,392,459),(10,552,46),(14,200,488),(19,321,59),(20,489,18),(21,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,20,52),(15,25,309),(6,234,301),(13,525,541),(16,151,349),(11,45,8),(3,309,520),(4,159,356),(7,52,68),(8,458,483),(17,282,491),(18,410,35),(9,422,504),(10,494,558),(14,250,536),(19,451,207),(20,168,268),(21,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,87,113),(15,134,19),(6,15,88),(13,329,354),(16,492,103),(12,326,216),(3,144,389),(4,490,169),(7,414,428),(8,218,242),(17,158,357),(18,360,551),(9,197,281),(10,545,66),(14,126,430),(19,482,240),(20,158,259),(21,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(5,139,14),(15,102,192),(6,212,462),(13,92,538),(16,81,432),(12,52,72),(3,202,423),(4,164,403),(7,326,243),(8,451,371),(17,387,160),(18,407,179),(9,483,194),(10,551,244),(14,380,326),(19,347,190),(20,294,459),(21,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,76,99),(15,148,239),(6,328,58),(13,261,163),(16,257,41),(11,66,69),(3,363,37),(4,475,150),(7,398,313),(8,361,269),(17,315,95),(18,100,451),(9,211,461),(10,50,330),(14,365,315),(19,174,10),(20,111,290),(21,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,118,120),(15,246,9),(6,146,474),(13,109,32),(16,347,128),(12,8,63),(3,535,434),(4,387,297),(7,151,95),(8,132,64),(17,130,498),(18,339,117),(9,346,139),(10,213,561),(14,373,337),(19,573,469),(20,113,298),(21,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,48,159),(15,294,61),(6,362,175),(13,246,177),(16,449,219),(11,115,5),(3,139,80),(4,351,294),(7,323,268),(8,95,29),(17,329,115),(18,104,467),(9,271,62),(10,27,388),(14,21,557),(19,446,351),(20,118,306),(21,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,138,83),(15,380,165),(6,137,480),(13,98,27),(16,438,212),(12,417,25),(3,492,446),(4,374,326),(7,199,143),(8,416,366),(17,397,180),(18,430,219),(9,85,435),(10,153,520),(14,461,426),(19,392,289),(20,235,417),(21,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,149,99),(15,81,353),(6,490,357),(13,203,158),(16,466,247),(12,399,34),(3,207,371),(4,63,229),(7,432,400),(8,116,75),(17,54,440),(18,95,463),(9,349,225),(10,134,566),(14,190,170),(19,491,433),(20,1,195),(21,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,41,83),(15,11,283),(6,405,286),(13,295,253),(16,275,78),(11,118,28),(3,431,53),(4,516,118),(7,262,223),(8,398,368),(17,540,326),(18,491,290),(9,373,263),(10,70,512),(14,240,223),(19,63,559),(20,252,431),(21,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(5,91,14),(15,383,248),(6,189,73),(13,88,44),(16,530,314),(12,223,315),(3,302,478),(4,260,465),(7,83,46),(8,362,317),(17,146,521),(18,346,134),(9,402,293),(10,190,61),(14,28,11),(19,296,226),(20,120,314),(21,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,81,136),(15,391,257),(6,299,181),(13,61,20),(16,436,215),(12,10,105),(3,317,508),(4,514,140),(7,174,140),(8,418,383),(17,421,212),(18,418,210),(9,56,489),(10,507,382),(14,279,260),(19,334,266),(20,309,474),(21,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,20,52),(15,25,309),(6,412,301),(13,230,192),(16,46,418),(11,50,79),(3,471,117),(4,242,463),(7,252,213),(8,316,284),(17,347,144),(18,109,479),(9,328,217),(10,5,461),(14,270,252),(19,162,99),(20,124,318),(21,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,109,145),(15,112,398),(6,179,78),(13,81,41),(16,37,409),(12,169,278),(3,268,486),(4,254,495),(7,122,94),(8,159,129),(17,415,207),(18,440,238),(9,147,32),(10,125,15),(14,120,98),(19,91,25),(20,237,426),(21,0,90),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [351750, 359100, 359550, 359970, 360990, 361860, 368550, 369000, 371310, 378294, 378450, 378870, 380100, 380760, 387450, 388320, 389550, 390210, 530070, 531300, 538650, 539100, 539994, 540540, 541410, 548100, 549444, 550200, 550860, 557844, 558000, 558420, 559440, 560310, 567870, 569100, 577320, 577794, 578340, 586194]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,104,37),(15,116,402),(6,498,393),(13,66,31),(16,566,361),(12,303,393),(3,281,506),(4,103,315),(7,420,384),(8,431,397),(17,262,46),(18,477,279),(9,255,138),(10,1,466),(14,239,225),(19,114,50),(20,343,507),(21,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,119,159),(15,233,187),(6,8,491),(13,186,173),(16,65,448),(12,157,292),(3,554,405),(4,521,382),(7,361,345),(8,340,324),(17,71,463),(18,98,475),(9,406,360),(10,110,68),(14,425,417),(19,205,182),(20,4,202),(21,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(5,62,74),(15,119,71),(6,230,190),(13,73,59),(16,119,515),(12,418,95),(3,76,529),(4,158,43),(7,12,1),(8,96,84),(17,162,543),(18,351,149),(9,463,426),(10,167,122),(14,276,266),(19,558,538),(20,125,326),(21,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(5,53,29),(15,129,83),(6,337,307),(13,45,35),(16,33,414),(12,227,350),(3,88,557),(4,401,278),(7,103,91),(8,160,146),(17,439,238),(18,420,228),(9,120,86),(10,487,448),(14,505,499),(19,28,5),(20,313,484),(21,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,80,37),(15,259,234),(6,221,195),(13,65,55),(16,204,19),(12,367,55),(3,45,541),(4,155,76),(7,55,45),(8,382,377),(17,432,234),(18,446,254),(9,214,181),(10,103,75),(14,354,350),(19,380,364),(20,246,434),(21,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(5,15,74),(15,158,137),(6,38,19),(13,478,474),(16,177,564),(12,433,128),(3,161,100),(4,34,557),(7,285,279),(8,204,199),(17,202,4),(18,188,5),(9,456,441),(10,480,462),(14,448,445),(19,210,198),(20,521,152),(21,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,92,52),(15,371,14),(6,51,85),(13,172,187),(16,232,54),(12,353,70),(3,320,442),(4,411,539),(7,290,301),(8,77,89),(17,90,487),(18,103,490),(9,470,527),(10,87,126),(14,80,90),(19,479,502),(20,11,210),(21,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,33,136),(15,266,322),(6,272,317),(13,58,75),(16,296,112),(12,170,341),(3,408,566),(4,50,202),(7,422,435),(8,318,335),(17,175,561),(18,354,164),(9,543,24),(10,139,187),(14,502,508),(19,283,309),(20,130,338),(21,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,154,136),(15,301,373),(6,75,136),(13,463,490),(16,359,169),(12,194,364),(3,495,146),(4,492,132),(7,206,235),(8,428,443),(17,221,23),(18,193,18),(9,530,39),(10,456,518),(14,100,118),(19,484,515),(20,527,162),(21,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,124,99),(15,29,182),(6,6,127),(13,250,298),(16,229,61),(11,46,97),(3,332,171),(4,170,4),(7,30,73),(8,107,143),(17,3,409),(18,506,332),(9,8,151),(10,562,130),(14,378,400),(19,340,408),(20,267,460),(21,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(5,5,29),(15,404,146),(6,313,438),(13,43,90),(16,487,298),(12,368,137),(3,191,32),(4,509,337),(7,346,386),(8,54,101),(17,186,8),(18,361,177),(9,44,174),(10,114,247),(14,175,198),(19,544,49),(20,138,346),(21,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(5,163,152),(15,6,160),(6,418,33),(13,18,64),(16,388,200),(12,173,385),(3,208,62),(4,166,20),(7,446,485),(8,127,163),(17,466,281),(18,428,262),(9,252,367),(10,440,564),(14,409,439),(19,13,94),(20,325,506),(21,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,20,52),(15,140,309),(6,94,237),(13,23,74),(16,526,343),(12,443,229),(3,170,60),(4,314,222),(7,194,245),(8,136,178),(17,298,126),(18,492,322),(9,423,23),(10,505,81),(14,377,402),(19,385,452),(20,356,534),(21,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(5,125,29),(15,30,205),(6,110,260),(13,450,505),(16,538,362),(12,391,163),(3,273,183),(4,363,273),(7,133,180),(8,168,210),(17,236,50),(18,200,31),(9,33,192),(10,433,14),(14,340,363),(19,196,277),(20,533,172),(21,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,34,7),(15,251,75),(6,125,331),(13,142,216),(16,18,433),(12,317,102),(3,425,538),(4,179,261),(7,139,202),(8,39,108),(17,120,534),(18,111,515),(9,50,270),(10,32,252),(14,549,16),(19,465,571),(20,24,234),(21,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(5,137,44),(15,149,395),(6,459,144),(13,5,79),(16,563,398),(12,370,182),(3,555,98),(4,55,178),(7,370,433),(8,353,408),(17,481,304),(18,437,275),(9,310,533),(10,410,67),(14,68,105),(19,312,425),(20,332,517),(21,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,158,113),(15,286,136),(6,134,351),(13,13,89),(16,115,535),(12,204,1),(3,512,97),(4,218,359),(7,117,189),(8,367,429),(17,314,155),(18,498,335),(9,497,173),(10,481,149),(14,31,71),(19,84,212),(20,360,548),(21,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(5,97,90),(15,180,32),(6,152,380),(13,437,520),(16,133,552),(12,150,405),(3,48,221),(4,249,441),(7,61,128),(8,391,460),(17,249,77),(18,206,43),(9,103,338),(10,402,73),(14,566,41),(19,471,15),(20,540,182),(21,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,47,120),(15,255,304),(6,30,415),(13,345,306),(16,336,317),(12,272,202),(3,567,120),(4,64,199),(7,242,192),(8,320,279),(17,122,108),(18,507,493),(9,135,555),(10,31,465),(14,173,435),(19,493,141),(20,394,95),(21,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,69,23),(15,385,37),(6,224,99),(13,351,313),(16,480,461),(12,88,32),(3,533,118),(4,223,386),(7,476,439),(8,339,297),(17,546,531),(18,2,552),(9,318,193),(10,101,537),(14,134,399),(19,287,496),(20,424,131),(21,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,85,145),(15,86,229),(6,256,193),(13,452,431),(16,547,539),(12,403,365),(3,224,23),(4,72,450),(7,421,406),(8,238,221),(17,359,351),(18,189,183),(9,496,419),(10,209,146),(14,314,14),(19,378,46),(20,107,393),(21,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,27,59),(15,388,118),(6,488,424),(13,356,336),(16,35,28),(12,228,193),(3,322,133),(4,275,100),(7,66,53),(8,484,463),(17,455,449),(18,441,429),(9,562,490),(10,261,200),(14,168,446),(19,172,427),(20,212,494),(21,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,124,99),(15,29,182),(6,177,127),(13,481,462),(16,125,117),(11,51,43),(3,494,339),(4,246,97),(7,238,220),(8,441,430),(17,66,59),(18,209,201),(9,460,405),(10,78,24),(14,396,97),(19,24,301),(20,218,499),(21,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,46,23),(15,120,276),(6,476,427),(13,349,334),(16,114,110),(12,171,155),(3,296,149),(4,266,134),(7,111,99),(8,286,271),(17,135,127),(18,529,524),(9,291,243),(10,202,158),(14,254,522),(19,534,231),(20,353,40),(21,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,148,59),(15,17,183),(6,283,247),(13,223,212),(16,90,87),(12,242,230),(3,400,285),(4,156,36),(7,339,331),(8,112,97),(17,495,488),(18,294,287),(9,552,506),(10,6,533),(14,338,39),(19,382,68),(20,45,350),(21,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,56,37),(15,238,52),(6,300,321),(13,439,443),(16,145,150),(12,158,164),(3,573,64),(4,530,22),(7,342,352),(8,464,472),(17,375,380),(18,194,197),(9,566,15),(10,186,206),(14,539,274),(19,73,384),(20,112,408),(21,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,96,159),(15,179,8),(6,218,252),(13,466,477),(16,301,304),(11,104,108),(3,272,376),(4,149,243),(7,154,167),(8,185,197),(17,83,89),(18,214,217),(9,535,6),(10,56,92),(14,50,349),(19,322,38),(20,225,510),(21,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,13,145),(15,269,105),(6,310,345),(13,325,335),(16,243,248),(12,40,62),(3,74,200),(4,572,121),(7,329,338),(8,299,310),(17,569,576),(18,10,16),(9,442,488),(10,51,96),(14,24,325),(19,270,564),(20,432,150),(21,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,118,120),(15,164,9),(6,324,361),(13,209,225),(16,258,263),(12,434,2),(3,180,323),(4,44,191),(7,274,284),(8,334,351),(17,508,512),(18,298,304),(9,48,101),(10,548,26),(14,560,295),(19,78,398),(20,53,358),(21,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,89,83),(15,305,223),(6,255,352),(13,517,8),(16,140,155),(11,109,121),(3,9,348),(4,289,67),(7,93,121),(8,8,38),(17,287,301),(18,29,39),(9,98,210),(10,97,210),(14,271,562),(19,497,274),(20,366,73),(21,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(5,139,14),(15,272,192),(6,47,141),(13,330,366),(16,390,404),(12,174,234),(3,426,213),(4,56,407),(7,413,443),(8,442,481),(17,479,496),(18,452,465),(9,123,234),(10,217,333),(14,58,364),(19,157,495),(20,227,516),(21,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,130,136),(15,281,202),(6,142,257),(13,311,341),(16,286,302),(12,422,20),(3,440,240),(4,285,85),(7,16,50),(8,22,55),(17,171,181),(18,519,531),(9,316,431),(10,529,77),(14,302,29),(19,193,532),(20,412,128),(21,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,156,145),(15,405,344),(6,39,148),(13,324,360),(16,481,497),(12,124,189),(3,401,225),(4,51,444),(7,457,6),(8,248,288),(17,164,178),(18,542,559),(9,401,541),(10,156,278),(14,152,459),(19,523,313),(20,361,62),(21,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(5,91,14),(15,307,248),(6,355,495),(13,193,234),(16,450,463),(12,196,258),(3,524,361),(4,505,329),(7,193,239),(8,69,113),(17,522,536),(18,301,318),(9,113,254),(10,523,93),(14,235,537),(19,370,146),(20,55,365),(21,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(5,102,29),(15,12,28),(6,185,375),(13,292,355),(16,476,502),(12,178,275),(3,227,279),(4,182,230),(7,424,5),(8,249,308),(17,184,208),(18,523,550),(9,369,28),(10,508,145),(14,532,288),(19,467,295),(20,415,142),(21,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,124,99),(15,144,182),(6,389,67),(13,301,365),(16,29,55),(12,447,92),(3,190,277),(4,332,428),(7,182,248),(8,265,328),(17,19,41),(18,20,42),(9,9,231),(10,7,221),(14,498,259),(19,256,74),(20,440,171),(21,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(5,72,90),(15,157,271),(6,227,504),(13,277,368),(16,75,100),(12,375,50),(3,574,319),(4,66,384),(7,354,440),(8,475,73),(17,197,235),(18,527,566),(9,439,176),(10,490,204),(14,205,530),(19,181,34),(20,418,149),(21,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,11,7),(15,198,321),(6,343,93),(13,425,524),(16,250,288),(11,23,65),(3,165,487),(4,360,142),(7,423,21),(8,375,456),(17,133,168),(18,232,268),(9,161,449),(10,550,276),(14,199,524),(19,572,443),(20,241,535),(21,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,101,99),(15,289,2),(6,111,395),(13,300,384),(16,246,281),(12,75,225),(3,530,304),(4,394,172),(7,307,391),(8,213,300),(17,190,232),(18,554,21),(9,540,285),(10,106,419),(14,42,389),(19,510,390),(20,367,86),(21,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,4,99),(15,328,117),(6,373,201),(13,472,49),(16,97,137),(11,33,80),(3,457,459),(4,525,526),(7,360,470),(8,198,305),(17,332,381),(18,41,87),(9,288,102),(10,20,409),(14,405,183),(19,197,101),(20,375,106),(21,0,154),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [586770, 587244, 728994, 729540, 730410, 737394, 737550, 737970, 738990, 739860, 746844, 747000, 747420, 748440, 756000, 756450, 757344, 757890, 758100, 758760, 765450, 765900, 766320, 767340, 774900, 775770, 777000, 784350, 786240, 786450, 927444, 927990, 928200, 928860, 935844, 937650, 938310, 945000, 945870, 946890]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(5,45,152),(15,300,94),(6,269,100),(13,264,379),(16,239,285),(12,127,309),(3,342,357),(4,523,542),(7,283,390),(8,214,323),(17,218,260),(18,533,14),(9,515,325),(10,463,269),(14,442,215),(19,454,374),(20,423,160),(21,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,151,67),(15,342,145),(6,381,214),(13,412,537),(16,442,491),(11,82,122),(3,501,542),(4,247,281),(7,350,464),(8,118,222),(17,148,189),(18,237,282),(9,226,52),(10,526,348),(14,433,209),(19,294,203),(20,250,551),(21,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,61,145),(15,35,46),(6,473,487),(13,213,215),(16,205,408),(11,53,6),(3,521,562),(4,253,296),(7,221,227),(8,88,93),(17,369,560),(18,315,500),(9,53,63),(10,159,174),(14,517,521),(19,480,488),(20,335,133),(21,0,183),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,151,67),(15,127,145),(6,244,259),(13,57,63),(16,197,402),(12,176,31),(3,310,364),(4,277,333),(7,98,101),(8,411,419),(17,443,42),(18,64,263),(9,413,436),(10,275,300),(14,384,387),(19,422,430),(20,437,251),(21,0,184),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(5,84,105),(15,22,47),(6,55,79),(13,471,480),(16,167,370),(12,245,94),(3,414,497),(4,162,239),(7,328,335),(8,230,240),(17,213,406),(18,388,8),(9,125,152),(10,79,105),(14,467,470),(19,252,264),(20,156,525),(21,0,185),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,54,67),(15,169,264),(6,508,69),(13,258,286),(16,51,245),(11,60,30),(3,253,536),(4,419,123),(7,149,178),(8,394,421),(17,574,203),(18,118,326),(9,167,265),(10,197,288),(14,164,182),(19,97,145),(20,450,270),(21,0,186),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(5,103,164),(15,133,235),(6,294,372),(13,50,82),(16,290,508),(12,423,319),(3,112,386),(4,184,467),(7,467,10),(8,357,378),(17,182,388),(18,537,171),(9,202,296),(10,317,416),(14,523,538),(19,330,376),(20,337,140),(21,0,187),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,95,120),(15,139,245),(6,397,492),(13,24,56),(16,194,406),(12,232,112),(3,126,409),(4,418,143),(7,71,100),(8,412,437),(17,460,73),(18,45,253),(9,388,492),(10,64,160),(14,203,212),(19,366,417),(20,493,328),(21,0,188),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,122,129),(15,273,381),(6,284,379),(13,42,77),(16,382,8),(12,373,283),(3,84,399),(4,174,497),(7,20,56),(8,151,183),(17,457,70),(18,69,277),(9,484,35),(10,251,363),(14,35,52),(19,130,180),(20,441,261),(21,0,189),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(5,55,164),(15,170,292),(6,90,196),(13,458,499),(16,352,560),(12,437,340),(3,199,549),(4,52,399),(7,257,289),(8,455,7),(17,227,437),(18,393,24),(9,190,305),(10,57,175),(14,130,151),(19,525,3),(20,161,538),(21,0,190),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,26,129),(15,312,87),(6,29,188),(13,242,305),(16,221,445),(11,111,95),(3,26,575),(4,298,263),(7,80,127),(8,135,187),(17,9,230),(18,125,345),(9,236,398),(10,177,353),(14,398,432),(19,383,460),(20,455,280),(21,0,191),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,75,59),(15,278,58),(6,334,501),(13,36,101),(16,479,106),(12,181,99),(3,447,424),(4,68,46),(7,394,449),(8,90,141),(17,195,413),(18,543,185),(9,266,432),(10,291,478),(14,196,226),(19,20,125),(20,342,148),(21,0,192),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(5,66,14),(15,285,66),(6,440,86),(13,14,70),(16,378,12),(12,424,355),(3,463,449),(4,295,283),(7,4,54),(8,153,206),(17,475,104),(18,49,269),(9,453,88),(10,34,220),(14,438,464),(19,67,166),(20,502,340),(21,0,193),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,94,23),(15,4,216),(6,325,507),(13,30,96),(16,562,190),(12,126,58),(3,417,433),(4,58,80),(7,438,9),(8,380,432),(17,469,102),(18,74,293),(9,561,186),(10,225,438),(14,280,305),(19,412,500),(20,445,272),(21,0,194),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,104,37),(15,116,402),(6,143,393),(13,133,224),(16,6,225),(12,106,73),(3,130,359),(4,301,545),(7,184,266),(8,71,148),(17,128,349),(18,312,522),(9,269,529),(10,214,489),(14,2,45),(19,508,72),(20,220,37),(21,0,195),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,47,120),(15,10,304),(6,368,97),(13,22,114),(16,77,291),(12,376,345),(3,231,462),(4,524,205),(7,321,399),(8,312,390),(17,216,446),(18,549,199),(9,317,29),(10,264,536),(14,431,472),(19,316,442),(20,345,159),(21,0,196),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,144,159),(15,55,359),(6,72,327),(13,166,256),(16,162,396),(11,93,87),(3,403,102),(4,502,201),(7,0,76),(8,277,364),(17,423,57),(18,327,540),(9,248,519),(10,84,360),(14,79,133),(19,179,325),(20,348,163),(21,0,197),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,65,83),(15,147,43),(6,356,102),(13,17,111),(16,158,386),(12,330,313),(3,203,475),(4,519,227),(7,364,448),(8,121,200),(17,483,124),(18,81,307),(9,57,334),(10,205,496),(14,506,550),(19,115,255),(20,451,282),(21,0,198),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,61,145),(15,151,46),(6,156,420),(13,4,100),(16,109,334),(12,450,428),(3,209,489),(4,342,69),(7,163,253),(8,392,474),(17,321,553),(18,115,348),(9,158,429),(10,80,369),(14,53,101),(19,134,280),(20,531,370),(21,0,199),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,165,120),(15,41,360),(6,173,445),(13,429,526),(16,126,355),(12,395,371),(3,315,54),(4,396,135),(7,105,188),(8,423,18),(17,259,486),(18,400,51),(9,313,42),(10,9,298),(14,20,70),(19,512,90),(20,170,564),(21,0,200),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,76,99),(15,263,239),(6,186,514),(13,117,233),(16,181,424),(12,320,323),(3,465,396),(4,209,125),(7,109,209),(8,298,396),(17,145,376),(18,317,536),(9,326,122),(10,191,542),(14,243,301),(19,222,409),(20,226,51),(21,0,201),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(5,19,14),(15,154,132),(6,416,219),(13,11,129),(16,242,493),(12,129,144),(3,3,509),(4,412,341),(7,249,344),(8,51,156),(17,231,467),(18,556,216),(9,374,177),(10,235,29),(14,84,154),(19,6,200),(20,349,169),(21,0,202),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,10,136),(15,163,142),(6,2,332),(13,530,107),(16,156,391),(12,378,389),(3,18,544),(4,79,24),(7,336,447),(8,122,220),(17,505,157),(18,58,300),(9,26,371),(10,556,350),(14,330,393),(19,51,238),(20,512,357),(21,0,203),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,36,145),(15,293,287),(6,406,225),(13,1,124),(16,335,572),(12,77,90),(3,550,527),(4,408,376),(7,292,397),(8,347,445),(17,501,153),(18,85,319),(9,121,473),(10,184,554),(14,180,237),(19,399,570),(20,456,295),(21,0,204),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,48,159),(15,401,61),(6,228,112),(13,105,252),(16,366,31),(12,61,107),(3,248,429),(4,90,265),(7,32,157),(8,34,164),(17,161,401),(18,321,555),(9,380,272),(10,168,35),(14,476,540),(19,498,156),(20,233,60),(21,0,205),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(5,150,29),(15,306,378),(6,43,453),(13,515,119),(16,329,574),(12,132,185),(3,358,10),(4,533,181),(7,271,396),(8,348,471),(17,519,179),(18,66,314),(9,95,537),(10,532,421),(14,553,62),(19,342,549),(20,515,364),(21,0,206),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,4,99),(15,26,117),(6,239,138),(13,523,128),(16,473,131),(12,408,9),(3,325,8),(4,120,362),(7,18,147),(8,365,4),(17,352,17),(18,127,371),(9,289,175),(10,30,502),(14,526,27),(19,123,355),(20,544,386),(21,0,207),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,20,52),(15,140,309),(6,270,237),(13,83,267),(16,542,209),(12,277,351),(3,20,470),(4,544,431),(7,454,113),(8,261,409),(17,174,433),(18,325,4),(9,448,407),(10,140,99),(14,144,231),(19,214,475),(20,236,70),(21,0,208),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,149,99),(15,173,353),(6,490,472),(13,521,158),(16,111,371),(12,33,131),(3,89,30),(4,177,114),(7,142,300),(8,307,462),(17,528,199),(18,95,352),(9,253,225),(10,134,115),(14,69,170),(19,386,80),(20,464,321),(21,0,209),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,144,159),(15,175,359),(6,278,263),(13,509,145),(16,71,318),(12,165,264),(3,96,47),(4,2,528),(7,430,102),(8,99,253),(17,368,39),(18,132,386),(9,342,324),(10,10,559),(14,201,287),(19,407,105),(20,556,400),(21,0,210),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,138,83),(15,190,165),(6,281,434),(13,445,502),(16,482,295),(11,106,44),(3,312,247),(4,160,99),(7,125,175),(8,436,5),(17,111,520),(18,417,244),(9,261,408),(10,207,381),(14,313,49),(19,64,438),(20,427,352),(21,0,232),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,58,7),(15,279,256),(6,56,211),(13,318,367),(16,472,289),(12,377,159),(3,101,55),(4,188,138),(7,13,57),(8,282,333),(17,172,572),(18,167,1),(9,68,247),(10,334,510),(14,177,485),(19,562,381),(20,532,454),(21,0,233),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,54,67),(15,282,264),(6,360,9),(13,310,357),(16,426,238),(12,46,290),(3,110,67),(4,8,548),(7,302,348),(8,70,126),(17,13,428),(18,205,37),(9,168,341),(10,203,385),(14,292,25),(19,9,403),(20,52,537),(21,0,234),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(5,160,44),(15,174,166),(6,384,37),(13,185,245),(16,439,253),(12,439,233),(3,216,192),(4,61,40),(7,244,293),(8,104,152),(17,529,350),(18,489,323),(9,323,508),(10,131,312),(14,261,563),(19,414,219),(20,260,175),(21,0,235),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,131,7),(15,317,372),(6,318,24),(13,496,28),(16,307,146),(11,112,67),(3,49,217),(4,303,488),(7,64,132),(8,264,336),(17,310,152),(18,226,61),(9,358,58),(10,245,504),(14,519,284),(19,253,87),(20,554,468),(21,0,236),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,26,129),(15,13,87),(6,410,126),(13,291,370),(16,23,437),(12,262,67),(3,445,104),(4,474,126),(7,230,303),(8,296,373),(17,24,456),(18,211,48),(9,238,491),(10,182,455),(14,518,285),(19,306,147),(20,54,553),(21,0,237),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(5,132,105),(15,319,399),(6,425,149),(13,171,260),(16,38,457),(12,200,11),(3,564,233),(4,520,195),(7,160,246),(8,329,401),(17,541,377),(18,496,340),(9,377,104),(10,108,383),(14,490,256),(19,120,530),(20,263,183),(21,0,238),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,41,83),(15,124,283),(6,441,222),(13,389,498),(16,94,524),(12,110,407),(3,155,13),(4,307,185),(7,165,269),(8,202,295),(17,436,275),(18,408,259),(9,394,170),(10,287,49),(14,136,477),(19,396,276),(20,336,247),(21,0,239),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,143,120),(15,21,188),(6,249,45),(13,271,373),(16,69,494),(12,184,26),(3,262,150),(4,210,88),(7,403,11),(8,19,123),(17,206,43),(18,156,7),(9,111,433),(10,90,441),(14,227,555),(19,225,112),(20,30,522),(21,0,240),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,2,129),(15,155,330),(6,132,455),(13,288,390),(16,236,92),(12,331,192),(3,219,131),(4,527,447),(7,347,453),(8,246,352),(17,200,40),(18,175,26),(9,200,547),(10,277,69),(14,63,414),(19,547,447),(20,545,470),(21,0,241),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [947760, 954450, 954900, 956340, 956550, 957210, 964194, 964770, 973644, 973800, 974220, 975240, 975450, 983250, 984144, 984690, 985560, 1125420, 1126440, 1134000, 1134450, 1135344, 1136760, 1143744, 1143900, 1144794, 1153194, 1153770, 1154790, 1162800, 1164240, 1164450, 1171800, 1172094, 1172250, 1173144, 1173690, 1173900, 1181700, 1182120]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(5,103,164),(15,45,235),(6,468,274),(13,156,273),(16,206,66),(12,398,265),(3,335,267),(4,409,335),(7,90,191),(8,63,169),(17,554,402),(18,499,355),(9,446,256),(10,85,449),(14,157,497),(19,404,293),(20,271,191),(21,0,242),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,13,145),(15,269,105),(6,484,345),(13,377,510),(16,262,123),(12,321,203),(3,485,52),(4,215,321),(7,96,216),(8,424,57),(17,454,295),(18,415,272),(9,458,320),(10,262,118),(14,369,158),(19,100,14),(20,341,257),(21,0,243),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,123,59),(15,161,3),(6,183,54),(13,282,406),(16,332,187),(12,133,15),(3,22,163),(4,420,569),(7,236,351),(8,182,303),(17,532,383),(18,86,510),(9,528,372),(10,321,178),(14,222,565),(19,459,401),(20,435,368),(21,0,244),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,142,23),(15,299,159),(6,174,59),(13,275,403),(16,428,274),(12,79,427),(3,568,175),(4,415,18),(7,278,405),(8,469,114),(17,220,67),(18,180,40),(9,264,133),(10,255,127),(14,303,86),(19,271,206),(20,557,479),(21,0,245),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,138,83),(15,302,165),(6,493,366),(13,263,393),(16,375,226),(12,211,98),(3,577,188),(4,241,433),(7,79,204),(8,259,384),(17,55,504),(18,222,82),(9,351,239),(10,132,8),(14,427,211),(19,292,224),(20,65,574),(21,0,246),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,75,59),(15,194,58),(6,509,396),(13,140,287),(16,395,240),(12,156,39),(3,103,308),(4,284,499),(7,17,145),(8,293,417),(17,564,435),(18,503,366),(9,520,385),(10,62,509),(14,394,184),(19,104,31),(20,274,198),(21,0,247),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,46,23),(15,336,276),(6,439,388),(13,451,69),(16,259,129),(11,34,10),(3,502,337),(4,553,364),(7,330,475),(8,449,117),(17,358,228),(18,246,105),(9,2,510),(10,179,121),(14,81,462),(19,513,489),(20,571,498),(21,0,248),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(5,86,74),(15,313,253),(6,329,285),(13,240,397),(16,422,278),(12,136,56),(3,381,229),(4,547,388),(7,255,404),(8,470,133),(17,242,103),(18,166,36),(9,232,180),(10,37,557),(14,122,492),(19,218,188),(20,38,549),(21,0,249),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,18,83),(15,63,99),(6,482,511),(13,438,85),(16,453,316),(11,89,81),(3,278,373),(4,432,529),(7,262,425),(8,192,368),(17,372,254),(18,251,119),(9,64,105),(10,152,185),(14,322,139),(19,228,243),(20,575,509),(21,0,250),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(5,66,14),(15,33,66),(6,264,298),(13,255,435),(16,108,567),(12,80,45),(3,141,241),(4,200,287),(7,83,259),(8,145,317),(17,555,442),(18,96,539),(9,99,126),(10,268,304),(14,117,500),(19,450,466),(20,443,383),(21,0,251),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,57,136),(15,40,76),(6,364,407),(13,228,411),(16,21,478),(12,335,311),(3,156,265),(4,427,546),(7,174,349),(8,208,383),(17,256,125),(18,169,46),(9,300,330),(10,16,47),(14,355,178),(19,490,506),(20,42,563),(21,0,252),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,85,145),(15,178,229),(6,256,302),(13,247,431),(16,193,83),(12,35,5),(3,106,250),(4,192,313),(7,122,305),(8,433,129),(17,248,123),(18,189,72),(9,370,419),(10,209,253),(14,207,14),(19,257,286),(20,567,503),(21,0,253),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,80,37),(15,181,234),(6,53,91),(13,232,420),(16,154,32),(12,166,141),(3,115,264),(4,11,165),(7,420,106),(8,223,397),(17,93,550),(18,235,108),(9,474,536),(10,86,133),(14,321,141),(19,279,307),(20,79,16),(21,0,254),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(5,38,74),(15,184,316),(6,309,417),(13,236,447),(16,284,173),(12,294,301),(3,473,280),(4,83,455),(7,12,205),(8,374,84),(17,568,464),(18,99,558),(9,157,280),(10,236,368),(14,351,186),(19,167,223),(20,449,398),(21,0,255),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,135,113),(15,231,367),(6,5,121),(13,369,39),(16,389,264),(11,74,77),(3,90,476),(4,53,453),(7,172,373),(8,337,46),(17,198,82),(18,444,331),(9,73,209),(10,63,193),(14,7,415),(19,18,96),(20,453,403),(21,0,256),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,56,37),(15,323,52),(6,300,423),(13,231,443),(16,377,255),(12,248,259),(3,441,294),(4,74,483),(7,55,258),(8,175,377),(17,267,150),(18,194,89),(9,440,15),(10,186,325),(14,443,274),(19,531,23),(20,572,513),(21,0,257),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(5,157,74),(15,215,368),(6,105,241),(13,94,328),(16,345,228),(12,316,325),(3,570,419),(4,522,378),(7,285,3),(8,482,199),(17,29,509),(18,514,413),(9,150,295),(10,553,124),(14,516,356),(19,377,440),(20,292,232),(21,0,258),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(5,108,105),(15,295,230),(6,502,271),(13,536,97),(16,549,2),(12,425,116),(3,510,331),(4,308,146),(7,461,60),(8,406,14),(17,497,530),(18,255,291),(9,184,495),(10,192,511),(14,115,176),(19,397,541),(20,136,151),(21,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,135,113),(15,16,367),(6,385,164),(13,10,118),(16,153,186),(12,135,287),(3,458,313),(4,84,503),(7,414,14),(8,149,242),(17,493,526),(18,278,316),(9,278,38),(10,386,147),(14,528,13),(19,160,331),(20,66,88),(21,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,147,129),(15,130,152),(6,207,57),(13,110,243),(16,175,216),(12,113,295),(3,174,232),(4,317,390),(7,150,273),(8,332,438),(17,154,193),(18,504,547),(9,556,366),(10,367,195),(14,268,333),(19,268,463),(20,422,442),(21,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(5,88,44),(15,20,44),(6,435,282),(13,2,136),(16,234,283),(12,382,104),(3,266,341),(4,550,48),(7,291,411),(8,87,201),(17,240,280),(18,176,225),(9,46,434),(10,429,250),(14,109,185),(19,60,265),(20,520,547),(21,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,18,83),(15,63,99),(6,130,511),(13,144,278),(16,337,385),(11,94,17),(3,438,553),(4,518,45),(7,458,87),(8,47,165),(17,450,492),(18,517,565),(9,523,354),(10,230,76),(14,341,412),(19,499,142),(20,523,555),(21,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(5,40,44),(15,50,100),(6,235,103),(13,409,542),(16,292,346),(12,402,143),(3,352,483),(4,416,562),(7,75,197),(8,196,313),(17,278,320),(18,27,76),(9,36,444),(10,163,17),(14,286,353),(19,275,481),(20,369,391),(21,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,11,7),(15,198,321),(6,166,93),(13,194,347),(16,171,224),(11,98,39),(3,185,518),(4,101,434),(7,388,42),(8,363,11),(17,62,121),(18,341,391),(9,82,3),(10,273,198),(14,541,59),(19,121,369),(20,89,121),(21,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(5,60,105),(15,167,288),(6,479,404),(13,533,154),(16,425,483),(12,138,347),(3,41,380),(4,430,208),(7,217,357),(8,309,446),(17,255,302),(18,181,242),(9,112,31),(10,397,318),(14,345,437),(19,349,4),(20,524,562),(21,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,156,145),(15,213,344),(6,172,108),(13,127,293),(16,522,571),(11,26,88),(3,222,16),(4,406,204),(7,378,34),(8,272,413),(17,462,515),(18,521,13),(9,22,521),(10,211,143),(14,1,85),(19,215,456),(20,529,566),(21,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,151,67),(15,342,145),(6,205,214),(13,178,361),(16,353,421),(11,35,103),(3,532,559),(4,566,6),(7,317,482),(8,98,260),(17,76,149),(18,347,404),(9,143,154),(10,249,259),(14,217,308),(19,405,119),(20,97,132),(21,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,24,120),(15,318,126),(6,98,113),(13,495,143),(16,513,569),(12,140,390),(3,394,436),(4,563,28),(7,242,409),(8,119,279),(17,538,18),(18,271,333),(9,357,375),(10,116,129),(14,255,346),(19,86,387),(20,147,181),(21,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,50,129),(15,34,270),(6,510,11),(13,513,164),(16,104,170),(12,297,96),(3,354,421),(4,300,380),(7,185,356),(8,341,20),(17,533,16),(18,295,359),(9,454,479),(10,310,336),(14,92,202),(19,428,152),(20,85,123),(21,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,3,59),(15,39,354),(6,42,124),(13,506,182),(16,191,266),(12,81,383),(3,162,450),(4,211,510),(7,66,265),(8,274,463),(17,279,355),(18,190,273),(9,237,331),(10,347,453),(14,251,358),(19,337,93),(20,536,3),(21,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,22,23),(15,185,93),(6,31,128),(13,500,179),(16,280,364),(12,36,342),(3,127,461),(4,206,538),(7,111,308),(8,79,271),(17,549,38),(18,299,368),(9,526,78),(10,282,404),(14,331,451),(19,136,473),(20,90,137),(21,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,18,83),(15,186,99),(6,341,447),(13,485,168),(16,231,310),(12,167,13),(3,138,479),(4,29,366),(7,410,110),(8,360,58),(17,395,477),(18,334,411),(9,65,179),(10,164,272),(14,455,554),(19,153,492),(20,184,216),(21,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,32,37),(15,296,291),(6,365,23),(13,47,304),(16,306,400),(12,21,356),(3,398,385),(4,456,435),(7,342,72),(8,257,472),(17,215,292),(18,520,38),(9,246,409),(10,265,459),(14,54,191),(19,241,43),(20,439,476),(21,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,94,23),(15,220,216),(6,288,463),(13,149,385),(16,127,208),(11,19,110),(3,73,65),(4,311,306),(7,164,383),(8,56,275),(17,112,194),(18,356,433),(9,273,445),(10,201,391),(14,112,241),(19,389,192),(20,105,153),(21,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,143,120),(15,189,188),(6,77,248),(13,492,200),(16,374,465),(12,298,180),(3,496,491),(4,92,91),(7,483,208),(8,13,227),(17,288,382),(18,195,289),(9,302,469),(10,324,513),(14,481,30),(19,29,424),(20,543,13),(21,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,71,159),(15,237,244),(6,297,478),(13,80,332),(16,477,561),(11,75,40),(3,107,132),(4,62,89),(7,154,377),(8,459,197),(17,506,5),(18,534,53),(9,218,395),(10,138,335),(14,143,272),(19,476,298),(20,550,17),(21,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,161,83),(15,327,339),(6,66,254),(13,482,196),(16,467,553),(12,252,139),(3,464,507),(4,87,119),(7,38,264),(8,301,33),(17,558,65),(18,302,385),(9,27,228),(10,258,468),(14,556,124),(19,418,229),(20,98,144),(21,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,156,145),(15,329,344),(6,378,52),(13,470,181),(16,420,512),(12,363,270),(3,469,531),(4,487,531),(7,329,62),(8,94,310),(17,411,502),(18,343,421),(9,129,329),(10,135,340),(14,111,246),(19,435,248),(20,188,231),(21,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(5,114,14),(15,331,15),(6,114,363),(13,475,214),(16,554,76),(12,37,414),(3,274,545),(4,555,235),(7,413,156),(8,237,481),(17,306,408),(18,202,306),(9,350,71),(10,296,4),(14,148,289),(19,324,175),(20,552,26),(21,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,106,136),(15,337,24),(6,220,486),(13,449,188),(16,462,556),(12,300,226),(3,292,572),(4,217,491),(7,16,263),(8,302,55),(17,577,99),(18,285,377),(9,1,283),(10,41,328),(14,390,520),(19,361,216),(20,165,207),(21,0,23),(0,0,0)]
] = true := by decide +kernel

private def list22_4 : List ℕ := [1183140, 1183350, 1324890, 1325760, 1332744, 1333794, 1334340, 1334550, 1342770, 1344000, 1344660, 1351644, 1352220, 1352694, 1360800, 1361094, 1361250, 1361670, 1362144, 1362900, 1370700, 1372140, 1373010, 1379700, 1381044, 1381800, 1382460, 1522794, 1523550, 1524210, 1530900, 1531194, 1540644, 1541694, 1543110, 1549800, 1550094, 1550250, 1551690, 1551900]
private lemma col22_ok_4 : checkRows22 orbitTable list22_4 [
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,133,145),(15,54,172),(6,106,370),(13,467,211),(16,68,157),(12,440,374),(3,244,556),(4,541,259),(7,457,207),(8,41,288),(17,573,97),(18,308,398),(9,96,361),(10,232,527),(14,230,376),(19,124,542),(20,100,155),(21,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,128,37),(15,57,176),(6,422,167),(13,456,199),(16,16,107),(12,120,42),(3,251,569),(4,358,109),(7,261,15),(8,315,76),(17,430,524),(18,349,438),(9,195,468),(10,111,411),(14,348,491),(19,143,560),(20,194,239),(21,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,43,52),(15,168,65),(6,192,115),(13,269,410),(16,419,88),(12,337,400),(3,256,1),(4,558,280),(7,322,459),(8,15,154),(17,225,478),(18,379,47),(9,464,381),(10,447,351),(14,327,121),(19,320,273),(20,180,311),(21,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(5,146,90),(15,56,382),(6,7,456),(13,132,299),(16,383,57),(12,404,14),(3,369,142),(4,424,198),(7,61,201),(8,321,460),(17,575,250),(18,122,374),(9,172,106),(10,231,161),(14,413,210),(19,148,111),(20,463,6),(21,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,115,52),(15,203,191),(6,458,449),(13,442,78),(16,249,521),(11,100,1),(3,206,169),(4,106,71),(7,374,48),(8,485,157),(17,364,37),(18,432,113),(9,221,215),(10,352,342),(14,104,487),(19,552,545),(20,192,333),(21,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,94,23),(15,220,216),(6,467,463),(13,387,19),(16,25,273),(11,27,55),(3,243,236),(4,414,410),(7,365,39),(8,400,78),(17,177,441),(18,52,313),(9,164,162),(10,284,279),(14,135,509),(19,82,81),(20,57,193),(21,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,16,113),(15,311,315),(6,236,240),(13,254,423),(16,15,265),(12,83,195),(3,33,40),(4,436,449),(7,250,415),(8,239,403),(17,245,503),(18,383,63),(9,546,551),(10,417,423),(14,551,370),(19,11,12),(20,185,323),(21,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,11,7),(15,314,321),(6,36,40),(13,239,414),(16,546,217),(12,219,322),(3,39,57),(4,252,270),(7,51,212),(8,27,195),(17,80,341),(18,419,102),(9,83,90),(10,280,290),(14,103,489),(19,30,35),(20,273,404),(21,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(5,127,164),(15,324,403),(6,392,470),(13,222,417),(16,10,267),(12,142,284),(3,410,94),(4,571,233),(7,225,412),(8,241,427),(17,263,527),(18,364,54),(9,517,34),(10,194,271),(14,385,206),(19,529,567),(20,248,378),(21,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,151,67),(15,42,145),(6,71,154),(13,227,428),(16,143,416),(12,416,103),(3,382,92),(4,154,437),(7,463,159),(8,255,439),(17,101,366),(18,424,114),(9,145,241),(10,256,355),(14,342,174),(19,327,375),(20,281,413),(21,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(5,88,44),(15,347,44),(6,84,176),(13,104,322),(16,159,434),(12,358,44),(3,482,218),(4,207,504),(7,407,104),(8,289,478),(17,21,293),(18,135,402),(9,306,389),(10,188,281),(14,306,140),(19,139,185),(20,469,27),(21,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,58,7),(15,73,256),(6,21,169),(13,416,112),(16,39,308),(11,90,12),(3,318,245),(4,460,367),(7,231,436),(8,444,173),(17,398,96),(18,447,143),(9,343,513),(10,305,475),(14,3,418),(19,540,62),(20,199,351),(21,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,100,59),(15,49,240),(6,431,68),(13,208,433),(16,183,469),(12,339,59),(3,193,135),(4,457,392),(7,146,358),(8,466,191),(17,273,551),(18,369,70),(9,10,185),(10,171,337),(14,37,456),(19,244,336),(20,253,387),(21,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,36,145),(15,90,287),(6,28,182),(13,363,46),(16,379,82),(11,11,68),(3,356,314),(4,189,148),(7,221,427),(8,369,93),(17,209,489),(18,62,344),(9,298,455),(10,233,420),(14,26,449),(19,71,169),(20,69,209),(21,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,138,83),(15,302,165),(6,137,366),(13,320,27),(16,399,101),(12,24,244),(3,413,36),(4,466,73),(7,332,78),(8,385,134),(17,516,222),(18,50,338),(9,365,67),(10,344,22),(14,194,36),(19,122,245),(20,530,108),(21,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,31,67),(15,227,82),(6,61,293),(13,402,125),(16,207,510),(11,20,83),(3,91,287),(4,325,532),(7,149,387),(8,188,421),(17,416,118),(18,453,159),(9,397,107),(10,274,534),(14,245,91),(19,259,394),(20,206,359),(21,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(5,79,164),(15,193,53),(6,359,80),(13,220,469),(16,464,163),(12,302,49),(3,525,151),(4,102,291),(7,467,215),(8,142,378),(17,12,299),(18,303,9),(9,428,128),(10,401,83),(14,32,466),(19,483,33),(20,71,213),(21,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,70,120),(15,199,62),(6,475,187),(13,191,444),(16,367,79),(12,85,314),(3,543,178),(4,323,552),(7,71,312),(8,205,437),(17,285,570),(18,376,88),(9,79,332),(10,144,407),(14,281,132),(19,519,76),(20,258,401),(21,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,9,37),(15,242,110),(6,65,308),(13,348,62),(16,558,254),(11,76,2),(3,128,351),(4,70,286),(7,144,380),(8,109,346),(17,223,513),(18,68,358),(9,347,55),(10,215,486),(14,273,123),(19,357,485),(20,76,219),(21,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,94,23),(15,332,216),(6,147,399),(13,201,455),(16,511,201),(12,366,146),(3,493,176),(4,501,167),(7,316,65),(8,219,454),(17,131,424),(18,435,147),(9,274,538),(10,212,491),(14,244,94),(19,314,441),(20,291,429),(21,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,51,59),(15,334,298),(6,409,197),(13,206,484),(16,64,357),(12,38,307),(3,297,189),(4,567,459),(7,394,161),(8,370,141),(17,22,324),(18,309,25),(9,500,284),(10,375,150),(14,278,142),(19,195,373),(20,77,228),(21,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,69,23),(15,59,37),(6,398,203),(13,198,479),(16,147,452),(12,442,266),(3,263,201),(4,561,485),(7,438,214),(8,170,432),(17,294,15),(18,401,120),(9,233,21),(10,313,100),(14,357,229),(19,557,178),(20,201,363),(21,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,3,59),(15,366,354),(6,206,27),(13,52,362),(16,113,417),(12,60,327),(3,377,338),(4,426,383),(7,179,451),(8,476,256),(17,69,370),(18,150,450),(9,487,297),(10,113,488),(14,450,311),(19,411,577),(20,483,56),(21,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,80,37),(15,181,234),(6,221,91),(13,296,55),(16,168,485),(12,429,280),(3,547,116),(4,228,370),(7,184,469),(8,356,148),(17,544,272),(18,59,365),(9,509,355),(10,293,154),(14,83,535),(19,107,329),(20,542,129),(21,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,119,159),(15,113,187),(6,140,34),(13,323,93),(16,330,67),(11,59,13),(3,246,422),(4,417,31),(7,0,287),(8,66,364),(17,257,556),(18,80,384),(9,467,348),(10,169,33),(14,172,43),(19,348,551),(20,87,242),(21,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,36,145),(15,209,287),(6,231,119),(13,169,483),(16,270,3),(12,328,177),(3,46,252),(4,255,476),(7,163,460),(8,184,474),(17,163,473),(18,449,174),(9,383,282),(10,166,42),(14,145,18),(19,303,514),(20,307,448),(21,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(5,143,120),(15,97,188),(6,249,139),(13,40,373),(16,287,26),(12,276,117),(3,153,374),(4,302,540),(7,105,402),(8,216,18),(17,87,399),(18,156,464),(9,563,433),(10,90,540),(14,102,555),(19,113,343),(20,487,68),(21,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,31,67),(15,227,82),(6,233,293),(13,108,314),(16,105,565),(11,29,18),(3,258,444),(4,422,47),(7,350,44),(8,42,222),(17,482,354),(18,153,33),(9,309,356),(10,364,439),(14,267,368),(19,528,288),(20,167,392),(21,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,115,52),(15,320,191),(6,323,386),(13,494,161),(16,56,517),(12,224,201),(3,63,275),(4,262,494),(7,29,219),(8,161,345),(17,386,270),(18,513,399),(9,223,299),(10,361,445),(14,238,343),(19,487,239),(20,373,20),(21,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(5,53,29),(15,208,83),(6,337,411),(13,376,35),(16,72,531),(12,160,147),(3,167,393),(4,305,565),(7,462,153),(8,189,376),(17,311,192),(18,233,110),(9,362,447),(10,285,366),(14,208,309),(19,311,52),(20,570,221),(21,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,131,7),(15,18,372),(6,347,485),(13,54,297),(16,122,13),(12,69,78),(3,328,181),(4,124,556),(7,465,177),(8,60,267),(17,204,91),(18,139,30),(9,382,534),(10,474,39),(14,423,533),(19,569,371),(20,50,293),(21,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,25,159),(15,351,303),(6,268,401),(13,157,378),(16,527,411),(11,38,41),(3,571,416),(4,576,439),(7,288,8),(8,359,65),(17,105,565),(18,530,426),(9,411,5),(10,413,546),(14,474,15),(19,149,504),(20,305,519),(21,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,162,52),(15,78,131),(6,311,3),(13,141,391),(16,118,22),(11,92,105),(3,340,455),(4,468,9),(7,211,445),(8,92,319),(17,117,11),(18,538,443),(9,480,156),(10,384,43),(14,138,277),(19,432,258),(20,312,526),(21,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,142,23),(15,95,159),(6,316,17),(13,71,338),(16,468,363),(11,14,31),(3,375,540),(4,203,343),(7,203,434),(8,10,236),(17,511,407),(18,161,60),(9,420,114),(10,314,555),(14,166,298),(19,517,363),(20,178,414),(21,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(5,163,152),(15,80,160),(6,418,129),(13,353,64),(16,430,320),(12,109,179),(3,283,467),(4,96,282),(7,314,59),(8,155,388),(17,342,246),(18,243,141),(9,507,201),(10,234,498),(14,99,242),(19,297,135),(20,577,244),(21,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,73,129),(15,308,31),(6,432,199),(13,26,321),(16,489,393),(12,28,118),(3,432,255),(4,470,272),(7,318,82),(8,23,281),(17,239,142),(18,151,56),(9,522,279),(10,430,173),(14,317,469),(19,554,439),(20,59,320),(21,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,135,113),(15,231,367),(6,346,121),(13,123,404),(16,293,199),(11,21,49),(3,108,499),(4,339,168),(7,136,393),(8,314,86),(17,136,35),(18,544,458),(9,559,308),(10,356,107),(14,372,511),(19,140,575),(20,317,539),(21,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(5,17,44),(15,197,340),(6,133,429),(13,468,221),(16,545,459),(12,304,388),(3,548,367),(4,107,513),(7,456,222),(8,270,37),(17,313,229),(18,396,310),(9,12,333),(10,482,222),(14,171,312),(19,368,237),(20,179,419),(21,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,34,7),(15,335,75),(6,125,437),(13,460,216),(16,59,543),(12,254,346),(3,511,378),(4,104,543),(7,13,272),(8,72,333),(17,1,499),(18,497,406),(9,312,81),(10,422,181),(14,257,406),(19,171,40),(20,308,528),(21,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,31,67),(15,338,82),(6,444,229),(13,448,207),(16,5,503),(12,369,18),(3,519,388),(4,511,372),(7,302,69),(8,355,126),(17,438,336),(18,526,448),(9,400,183),(10,286,58),(14,371,514),(19,184,66),(20,384,46),(21,0,121),(0,0,0)]
] = true := by decide +kernel

private def list22_5 : List ℕ := [1559250, 1562010, 1568994, 1569150, 1570590, 1571460, 1578600, 1579020, 1580040, 1580250, 1580910, 1721790, 1722660, 1729350, 1730220, 1730694, 1731450, 1739094, 1739670, 1740690, 1740900, 1748250, 1748700, 1749594, 1750140, 1750350, 1758570, 1759044, 1759590, 1759800, 1767444, 1767600, 1768020, 1769250, 1777050, 1777944, 1778700, 1921110, 1928250, 1928670]
private lemma col22_ok_5 : checkRows22 orbitTable list22_5 [
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,46,23),(15,36,276),(6,476,326),(13,15,334),(16,85,575),(12,239,359),(3,215,300),(4,346,440),(7,247,28),(8,254,43),(17,253,169),(18,157,75),(9,20,410),(10,398,226),(14,545,149),(19,278,194),(20,63,331),(21,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(5,108,105),(15,370,230),(6,502,371),(13,326,97),(16,195,116),(12,64,207),(3,391,560),(4,443,23),(7,160,455),(8,124,401),(17,373,289),(18,255,170),(9,70,495),(10,192,48),(14,564,176),(19,284,213),(20,9,266),(21,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,78,67),(15,101,27),(6,430,358),(13,95,432),(16,84,1),(11,7,58),(3,228,15),(4,116,478),(7,477,297),(8,280,102),(17,165,92),(18,557,484),(9,118,47),(10,306,229),(14,275,454),(19,128,85),(20,330,565),(21,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(5,127,164),(15,67,403),(6,215,150),(13,441,249),(16,319,244),(12,255,420),(3,86,437),(4,461,238),(7,306,116),(8,231,50),(17,344,276),(18,409,342),(9,144,76),(10,434,354),(14,60,248),(19,353,323),(20,187,436),(21,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,147,129),(15,212,152),(6,207,157),(13,434,243),(16,412,339),(12,205,380),(3,59,448),(4,454,264),(7,347,168),(8,35,352),(17,28,548),(18,504,436),(9,424,366),(10,367,307),(14,153,333),(19,155,129),(20,319,559),(21,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(5,79,164),(15,103,53),(6,22,499),(13,315,113),(16,380,303),(12,279,441),(3,173,25),(4,309,180),(7,90,408),(8,349,169),(17,392,316),(18,260,184),(9,137,91),(10,170,117),(14,236,420),(19,546,527),(20,15,276),(21,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,100,59),(15,218,240),(6,258,275),(13,427,262),(16,509,443),(12,445,214),(3,420,480),(4,327,398),(7,236,70),(8,457,303),(17,361,297),(18,416,357),(9,212,224),(10,403,426),(14,300,493),(19,54,65),(20,190,444),(21,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(5,91,14),(15,228,248),(6,355,387),(13,400,234),(16,407,342),(12,257,6),(3,435,516),(4,575,75),(7,326,166),(8,36,371),(17,49,566),(18,486,427),(9,396,417),(10,148,172),(14,534,165),(19,95,109),(20,372,44),(21,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,117,23),(15,356,386),(6,250,279),(13,418,259),(16,9,533),(12,406,172),(3,395,490),(4,319,429),(7,278,115),(8,263,114),(17,44,563),(18,508,454),(9,498,531),(10,341,376),(14,391,5),(19,437,444),(20,324,569),(21,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,112,83),(15,358,394),(6,48,76),(13,407,248),(16,540,486),(12,74,306),(3,402,513),(4,161,256),(7,79,417),(8,49,384),(17,480,420),(18,546,487),(9,41,75),(10,216,243),(14,501,131),(19,448,464),(20,406,82),(21,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,51,59),(15,250,298),(6,62,95),(13,302,126),(16,559,506),(12,19,246),(3,515,66),(4,216,318),(7,17,353),(8,85,417),(17,405,343),(18,265,198),(9,203,242),(10,141,180),(14,473,95),(19,267,291),(20,22,286),(21,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,28,99),(15,48,297),(6,338,26),(13,219,459),(16,365,458),(12,305,198),(3,407,522),(4,330,452),(7,142,368),(8,233,462),(17,277,363),(18,15,101),(9,319,554),(10,539,196),(14,483,329),(19,48,173),(20,385,145),(21,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,130,136),(15,357,202),(6,142,353),(13,76,341),(16,325,427),(12,360,273),(3,534,87),(4,220,338),(7,372,112),(8,53,287),(17,45,143),(18,336,422),(9,16,258),(10,338,2),(14,558,419),(19,453,565),(20,99,430),(21,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,39,113),(15,171,70),(6,161,433),(13,316,34),(16,392,495),(12,289,209),(3,119,427),(4,13,328),(7,375,131),(8,414,177),(17,523,31),(18,248,350),(9,40,327),(10,522,240),(14,213,67),(19,170,318),(20,164,488),(21,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(5,141,152),(15,60,387),(6,496,251),(13,183,454),(16,358,460),(12,344,288),(3,234,5),(4,471,236),(7,114,367),(8,234,1),(17,290,396),(18,563,93),(9,303,37),(10,323,52),(14,299,161),(19,556,150),(20,446,208),(21,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,78,67),(15,101,27),(6,83,358),(13,342,68),(16,550,74),(11,15,117),(3,390,184),(4,213,570),(7,187,441),(8,137,386),(17,233,323),(18,267,363),(9,7,314),(10,392,128),(14,293,155),(19,406,543),(20,277,28),(21,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,162,52),(15,200,131),(6,171,461),(13,190,461),(16,501,14),(12,175,108),(3,197,4),(4,57,442),(7,359,119),(8,252,16),(17,140,244),(18,55,155),(9,481,244),(10,389,136),(14,269,127),(19,354,507),(20,473,243),(21,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,71,159),(15,237,244),(6,117,478),(13,383,151),(16,387,500),(11,22,16),(3,129,158),(4,350,373),(7,118,401),(8,440,228),(17,444,545),(18,77,178),(9,134,516),(10,443,246),(14,496,379),(19,576,209),(20,410,176),(21,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(5,111,44),(15,207,224),(6,14,367),(13,170,465),(16,537,70),(12,89,65),(3,6,43),(4,347,395),(7,43,320),(8,461,250),(17,307,425),(18,3,106),(9,352,188),(10,295,120),(14,529,410),(19,281,470),(20,452,217),(21,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,140,52),(15,341,363),(6,419,265),(13,189,488),(16,138,241),(12,256,235),(3,537,27),(4,108,183),(7,484,275),(8,203,479),(17,303,422),(18,22,130),(9,443,294),(10,495,329),(14,386,262),(19,32,242),(20,399,166),(21,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,135,113),(15,343,367),(6,210,63),(13,176,476),(16,93,196),(12,372,352),(3,546,42),(4,517,12),(7,286,74),(8,477,268),(17,156,268),(18,57,168),(9,560,376),(10,365,199),(14,495,381),(19,57,262),(20,478,255),(21,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,151,67),(15,42,145),(6,244,154),(13,284,63),(16,161,279),(12,241,247),(3,237,517),(4,353,77),(7,234,36),(8,381,193),(17,552,86),(18,261,373),(9,163,69),(10,477,379),(14,107,561),(19,151,395),(20,173,511),(21,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(5,93,152),(15,346,38),(6,471,382),(13,180,508),(16,223,348),(12,41,54),(3,336,58),(4,577,293),(7,363,173),(8,138,434),(17,48,173),(18,501,44),(9,222,132),(10,524,444),(14,527,421),(19,511,187),(20,283,43),(21,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,22,23),(15,390,93),(6,165,87),(13,317,103),(16,323,451),(11,120,3),(3,514,259),(4,559,290),(7,40,340),(8,103,399),(17,265,379),(18,276,390),(9,142,59),(10,343,254),(14,193,74),(19,393,55),(20,287,49),(21,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,110,113),(15,68,195),(6,460,390),(13,175,504),(16,313,440),(12,448,16),(3,306,69),(4,573,320),(7,414,228),(8,425,242),(17,317,451),(18,28,145),(9,518,427),(10,471,387),(14,40,504),(19,328,555),(20,407,177),(21,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,107,7),(15,69,201),(6,253,180),(13,162,493),(16,261,394),(12,125,149),(3,311,82),(4,405,171),(7,210,24),(8,217,28),(17,170,284),(18,65,182),(9,54,545),(10,339,260),(14,167,47),(19,345,2),(20,482,264),(21,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(5,55,164),(15,79,292),(6,90,92),(13,138,499),(16,309,447),(12,43,97),(3,121,123),(4,129,133),(7,381,226),(8,426,266),(17,338,476),(18,11,138),(9,475,477),(10,237,238),(14,440,339),(19,263,539),(20,462,240),(21,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,161,83),(15,128,339),(6,204,209),(13,307,116),(16,514,58),(11,62,78),(3,288,301),(4,438,458),(7,458,296),(8,325,165),(17,274,403),(18,281,403),(9,208,213),(10,319,326),(14,429,332),(19,92,388),(20,296,58),(21,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,82,7),(15,219,23),(6,503,512),(13,159,518),(16,504,49),(12,206,271),(3,78,105),(4,464,489),(7,334,171),(8,166,9),(17,331,471),(18,32,160),(9,11,25),(10,450,460),(14,282,188),(19,17,326),(20,411,186),(21,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,78,67),(15,222,27),(6,295,306),(13,146,507),(16,455,576),(12,329,386),(3,85,122),(4,279,310),(7,135,466),(8,435,283),(17,183,309),(18,71,196),(9,119,130),(10,315,332),(14,401,304),(19,41,346),(20,486,275),(21,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,155,7),(15,254,141),(6,243,322),(13,346,197),(16,340,484),(11,70,91),(3,19,270),(4,7,257),(7,388,256),(8,147,11),(17,484,32),(18,91,227),(9,315,390),(10,358,451),(14,57,542),(19,285,27),(20,421,200),(21,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(5,35,105),(15,225,106),(6,35,104),(13,153,535),(16,4,144),(12,449,87),(3,439,136),(4,340,39),(7,217,77),(8,105,446),(17,78,224),(18,509,78),(9,344,418),(10,485,560),(14,434,347),(19,503,261),(20,297,64),(21,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,27,59),(15,232,118),(6,131,213),(13,122,511),(16,498,53),(12,260,343),(3,454,166),(4,5,274),(7,311,170),(8,167,25),(17,353,500),(18,17,152),(9,557,77),(10,219,308),(14,93,12),(19,536,310),(20,465,254),(21,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,50,129),(15,362,270),(6,335,426),(13,130,522),(16,50,182),(12,76,183),(3,418,164),(4,175,479),(7,63,419),(8,181,44),(17,196,333),(18,79,213),(9,178,287),(10,289,394),(14,56,547),(19,333,89),(20,491,284),(21,0,179),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(5,8,164),(15,364,349),(6,70,226),(13,135,3),(16,179,331),(12,208,333),(3,223,179),(4,231,194),(7,141,25),(8,331,215),(17,100,252),(18,511,92),(9,399,14),(10,458,55),(14,88,19),(19,220,1),(20,302,78),(21,0,180),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,104,37),(15,5,402),(6,287,454),(13,274,148),(16,276,435),(11,47,84),(3,397,379),(4,214,190),(7,309,195),(8,290,180),(17,300,461),(18,292,431),(9,322,511),(10,266,457),(14,324,263),(19,75,455),(20,310,83),(21,0,181),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,22,23),(15,92,93),(6,369,32),(13,115,534),(16,218,373),(12,293,419),(3,204,205),(4,59,60),(7,476,369),(8,404,297),(17,217,360),(18,83,231),(9,251,416),(10,263,464),(14,297,234),(19,26,421),(20,500,299),(21,0,182),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(5,38,74),(15,91,316),(6,483,315),(13,333,86),(16,17,311),(12,115,387),(3,321,346),(4,110,145),(7,285,67),(8,407,199),(17,365,88),(18,439,163),(9,227,49),(10,393,208),(14,359,512),(19,36,520),(20,204,61),(21,0,211),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,57,136),(15,206,76),(6,194,89),(13,446,238),(16,136,454),(12,310,154),(3,12,239),(4,131,349),(7,422,233),(8,40,335),(17,337,64),(18,23,329),(9,304,189),(10,59,515),(14,428,17),(19,118,53),(20,377,238),(21,0,212),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(5,49,90),(15,214,88),(6,304,200),(13,421,218),(16,45,351),(12,91,401),(3,24,260),(4,354,37),(7,26,325),(8,110,395),(17,25,339),(18,97,405),(9,501,379),(10,374,257),(14,87,265),(19,154,98),(20,546,420),(21,0,213),(0,0,0)]
] = true := by decide +kernel

private def list22_6 : List ℕ := [1938594, 1939140, 1939350, 1947150, 1947570, 1948044, 1948590, 1949460, 1956444, 1957494, 1958040, 1958910, 1965600, 1966470, 1966944, 1968360, 1975920, 1976394, 2117670, 2118690, 2118900, 2119560, 2126250, 2126700, 2127120, 2128350, 2135700, 2135994, 2137044, 2137800, 2138460, 2145444, 2146020, 2147040, 2147910, 2156700, 2157360, 2164050, 2164344, 2164500]
private lemma col22_ok_6 : checkRows22 orbitTable list22_6 [
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,126,67),(15,397,377),(6,457,443),(13,21,382),(16,413,152),(11,123,96),(3,539,472),(4,568,512),(7,23,343),(8,226,59),(17,557,296),(18,372,112),(9,286,268),(10,427,405),(14,316,503),(19,260,254),(20,381,256),(21,0,214),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,48,159),(15,72,61),(6,228,216),(13,426,252),(16,405,142),(12,451,349),(3,324,290),(4,1,549),(7,395,232),(8,67,389),(17,36,362),(18,123,445),(9,100,87),(10,541,531),(14,179,360),(19,199,191),(20,492,374),(21,0,215),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,43,52),(15,74,65),(6,25,16),(13,415,237),(16,356,98),(12,130,22),(3,334,303),(4,413,375),(7,194,27),(8,350,178),(17,474,214),(18,165,482),(9,199,187),(10,424,415),(14,294,480),(19,221,217),(20,8,458),(21,0,216),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(5,1,90),(15,77,153),(6,277,336),(13,419,270),(16,499,235),(12,261,188),(3,125,316),(4,473,95),(7,277,126),(8,6,354),(17,367,119),(18,34,362),(9,412,478),(10,11,71),(14,323,515),(19,102,137),(20,382,262),(21,0,217),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(5,160,44),(15,85,166),(6,384,448),(13,394,245),(16,401,148),(12,47,430),(3,143,343),(4,144,331),(7,370,229),(8,68,408),(17,56,393),(18,107,434),(9,66,136),(10,327,390),(14,552,197),(19,144,176),(20,561,438),(21,0,218),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,98,129),(15,135,210),(6,500,46),(13,9,395),(16,11,338),(11,63,42),(3,307,523),(4,451,93),(7,442,299),(8,450,311),(17,571,322),(18,378,128),(9,340,403),(10,395,469),(14,544,187),(19,535,568),(20,388,269),(21,0,219),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,20,52),(15,226,309),(6,270,342),(13,413,267),(16,577,327),(12,210,148),(3,95,329),(4,469,128),(7,322,176),(8,294,154),(17,51,390),(18,131,460),(9,160,235),(10,519,23),(14,408,34),(19,474,509),(20,501,380),(21,0,220),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(5,121,90),(15,115,211),(6,81,158),(13,294,134),(16,551,294),(12,285,213),(3,210,456),(4,336,26),(7,61,416),(8,120,460),(17,417,167),(18,455,208),(9,404,499),(10,320,408),(14,494,128),(19,317,356),(20,215,96),(21,0,221),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,92,52),(15,260,14),(6,13,145),(13,53,464),(16,431,180),(11,71,61),(3,38,484),(4,25,480),(7,374,260),(8,276,157),(17,201,542),(18,186,518),(9,451,51),(10,446,18),(14,195,407),(19,158,232),(20,514,405),(21,0,222),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,69,23),(15,280,37),(6,20,162),(13,539,408),(16,184,532),(11,113,107),(3,79,563),(4,316,237),(7,365,254),(8,194,78),(17,7,348),(18,382,142),(9,393,4),(10,370,528),(14,220,441),(19,250,339),(20,396,278),(21,0,223),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,158,113),(15,365,136),(6,312,465),(13,398,280),(16,176,525),(12,409,384),(3,428,366),(4,344,267),(7,250,124),(8,30,403),(17,68,418),(18,136,472),(9,220,368),(10,499,91),(14,65,291),(19,186,269),(20,505,395),(21,0,224),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(5,93,152),(15,262,38),(6,118,280),(13,279,152),(16,149,496),(12,23,444),(3,558,500),(4,226,186),(7,472,362),(8,343,225),(17,434,187),(18,461,224),(9,465,92),(10,292,470),(14,160,383),(19,7,106),(20,224,104),(21,0,225),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,2,129),(15,64,330),(6,132,348),(13,497,390),(16,198,557),(12,392,397),(3,148,286),(4,35,173),(7,479,382),(8,212,125),(17,312,84),(18,370,140),(9,493,165),(10,483,142),(14,375,23),(19,302,419),(20,289,174),(21,0,226),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(5,103,164),(15,375,235),(6,468,168),(13,372,273),(16,172,529),(12,453,12),(3,254,412),(4,481,78),(7,225,123),(8,31,427),(17,94,452),(18,116,468),(9,196,421),(10,270,517),(14,463,119),(19,132,251),(20,573,457),(21,0,227),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,41,83),(15,11,283),(6,60,286),(13,527,422),(16,368,134),(11,48,52),(3,411,28),(4,221,397),(7,295,200),(8,415,330),(17,20,374),(18,387,158),(9,457,155),(10,345,21),(14,457,110),(19,524,79),(20,402,288),(21,0,228),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(5,64,44),(15,400,284),(6,160,403),(13,265,165),(16,324,99),(12,237,249),(3,327,552),(4,112,322),(7,407,315),(8,80,478),(17,453,219),(18,466,241),(9,548,245),(10,267,530),(14,395,48),(19,305,434),(20,230,117),(21,0,229),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(5,75,59),(15,108,58),(6,509,292),(13,359,287),(16,354,130),(12,212,267),(3,29,453),(4,355,225),(7,146,81),(8,258,191),(17,110,472),(18,121,480),(9,262,18),(10,242,13),(14,125,367),(19,415,563),(20,576,466),(21,0,230),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,13,145),(15,156,105),(6,96,408),(13,512,436),(16,544,321),(11,99,114),(3,195,70),(4,105,560),(7,221,148),(8,158,93),(17,34,400),(18,392,172),(9,532,307),(10,322,89),(14,114,361),(19,236,416),(20,409,301),(21,0,231),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,154,136),(15,221,373),(6,75,41),(13,147,490),(16,124,62),(12,93,291),(3,44,477),(4,361,240),(7,16,327),(8,229,55),(17,327,269),(18,193,129),(9,84,39),(10,456,412),(14,224,118),(19,16,299),(20,75,33),(21,0,259),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(5,13,145),(15,350,105),(6,484,450),(13,167,510),(16,305,233),(12,263,436),(3,576,460),(4,136,30),(7,457,281),(8,452,288),(17,325,266),(18,220,154),(9,169,141),(10,72,40),(14,61,531),(19,372,61),(20,14,560),(21,0,260),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,9,37),(15,352,110),(6,273,245),(13,155,501),(16,252,188),(12,379,114),(3,11,474),(4,534,446),(7,261,85),(8,247,76),(17,176,109),(18,264,187),(9,277,249),(10,516,493),(14,189,77),(19,391,77),(20,110,72),(21,0,261),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(5,114,14),(15,247,15),(6,289,266),(13,25,386),(16,271,202),(12,324,53),(3,111,35),(4,3,508),(7,193,22),(8,278,113),(17,106,30),(18,535,476),(9,415,391),(10,452,425),(14,156,46),(19,202,468),(20,322,279),(21,0,262),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,25,159),(15,51,303),(6,305,339),(13,266,84),(16,333,268),(12,243,446),(3,276,383),(4,377,498),(7,198,47),(8,150,2),(17,567,517),(18,456,394),(9,438,471),(10,54,94),(14,366,283),(19,472,211),(20,371,355),(21,0,263),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(5,134,74),(15,355,196),(6,10,49),(13,160,529),(16,403,341),(12,48,282),(3,370,488),(4,21,151),(7,333,183),(8,393,244),(17,72,14),(18,124,67),(9,505,550),(10,109,151),(14,218,129),(19,272,566),(20,472,447),(21,0,264),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(5,125,29),(15,361,205),(6,110,155),(13,131,505),(16,300,237),(12,312,68),(3,384,528),(4,248,400),(7,424,280),(8,453,308),(17,345,286),(18,200,144),(9,146,192),(10,433,473),(14,460,363),(19,315,37),(20,80,47),(21,0,265),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,149,99),(15,81,353),(6,314,357),(13,137,514),(16,446,381),(12,134,357),(3,350,526),(4,421,16),(7,182,31),(8,473,328),(17,188,134),(18,270,204),(9,336,378),(10,497,549),(14,424,335),(19,88,413),(20,115,84),(21,0,266),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,162,52),(15,200,131),(6,344,461),(13,251,106),(16,520,470),(12,435,250),(3,50,415),(4,258,81),(7,120,2),(8,379,251),(17,6,539),(18,462,412),(9,512,72),(10,28,157),(14,22,525),(19,183,526),(20,376,362),(21,0,267),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(5,56,37),(15,121,52),(6,261,376),(13,339,204),(16,328,277),(11,9,85),(3,289,99),(4,152,535),(7,431,310),(8,179,52),(17,494,447),(18,288,236),(9,542,109),(10,535,95),(14,76,6),(19,332,103),(20,32,7),(21,0,268),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,34,7),(15,138,75),(6,267,394),(13,281,139),(16,95,48),(11,64,4),(3,326,172),(4,462,292),(7,423,304),(8,100,456),(17,291,251),(18,474,425),(9,472,61),(10,476,36),(14,106,33),(19,423,204),(20,480,461),(21,0,269),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,119,159),(15,233,187),(6,350,491),(13,121,528),(16,43,570),(12,334,153),(3,124,565),(4,299,176),(7,107,471),(8,209,91),(17,205,159),(18,274,221),(9,387,549),(10,472,45),(14,75,8),(19,379,164),(20,122,94),(21,0,270),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(5,57,136),(15,123,76),(6,364,513),(13,540,411),(16,60,7),(12,286,86),(3,230,114),(4,345,232),(7,49,418),(8,243,128),(17,137,85),(18,548,505),(9,565,148),(10,396,544),(14,44,543),(19,189,537),(20,334,304),(21,0,271),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(5,28,99),(15,267,297),(6,303,505),(13,327,217),(16,516,475),(11,72,24),(3,61,145),(4,41,113),(7,360,267),(8,402,305),(17,507,468),(18,296,252),(9,43,260),(10,514,162),(14,319,264),(19,22,431),(20,34,21),(21,0,272),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(5,68,152),(15,243,277),(6,191,400),(13,102,532),(16,86,47),(12,268,101),(3,498,31),(4,38,137),(7,283,181),(8,422,323),(17,378,334),(18,212,173),(9,275,485),(10,378,25),(14,352,296),(19,304,126),(20,91,67),(21,0,273),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(5,96,159),(15,369,8),(6,82,296),(13,120,7),(16,256,220),(12,410,274),(3,451,17),(4,352,493),(7,237,130),(8,162,62),(17,371,330),(18,239,192),(9,353,30),(10,565,227),(14,204,147),(19,58,457),(20,29,10),(21,0,274),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(5,30,29),(15,268,326),(6,413,109),(13,531,424),(16,227,189),(12,27,332),(3,2,159),(4,234,391),(7,462,366),(8,467,376),(17,151,113),(18,553,516),(9,60,301),(10,371,38),(14,290,232),(19,461,308),(20,339,316),(21,0,275),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,63,113),(15,104,252),(6,436,208),(13,91,12),(16,397,369),(12,296,186),(3,242,72),(4,86,482),(7,452,376),(8,176,111),(17,241,210),(18,284,258),(9,525,290),(10,428,176),(14,546,507),(19,365,235),(20,134,116),(21,0,276),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(5,1,90),(15,1,153),(6,451,232),(13,516,440),(16,415,384),(12,238,122),(3,345,194),(4,127,551),(7,385,319),(8,207,139),(17,166,139),(18,560,528),(9,124,437),(10,346,102),(14,513,482),(19,177,47),(20,344,329),(21,0,277),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,78,67),(15,222,27),(6,469,306),(13,210,150),(16,474,456),(12,152,66),(3,503,551),(4,506,536),(7,389,337),(8,83,26),(17,47,26),(18,473,457),(9,140,524),(10,525,349),(14,169,137),(19,445,367),(20,389,379),(21,0,278),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(5,140,52),(15,143,363),(6,383,223),(13,303,244),(16,282,260),(11,56,36),(3,177,220),(4,371,425),(7,211,158),(8,372,319),(17,535,518),(18,305,283),(9,166,564),(10,467,283),(14,221,192),(19,8,501),(20,48,35),(21,0,279),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(5,21,152),(15,107,333),(6,170,12),(13,99,38),(16,536,519),(12,411,338),(3,34,83),(4,147,197),(7,37,474),(8,322,273),(17,138,116),(18,146,126),(9,198,19),(10,12,414),(14,9,548),(19,246,163),(20,490,481),(21,0,280),(0,0,0)]
] = true := by decide +kernel

private def list22_7 : List ℕ := [2164920, 2165394, 2165940, 2173500, 2174370, 2174844, 2175390, 2175600, 2176260]
private lemma col22_ok_7 : checkRows22 orbitTable list22_7 [
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(5,12,105),(15,114,345),(6,276,120),(13,67,16),(16,441,423),(12,217,145),(3,51,109),(4,365,445),(7,129,86),(8,387,342),(17,412,391),(18,223,203),(9,384,229),(10,331,155),(14,258,228),(19,290,201),(20,101,93),(21,0,281),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(5,117,23),(15,162,386),(6,391,238),(13,235,184),(16,52,34),(11,101,86),(3,214,291),(4,111,193),(7,203,152),(8,285,236),(17,340,318),(18,488,471),(9,115,514),(10,399,223),(14,249,219),(19,117,21),(20,495,485),(21,0,282),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(5,39,113),(15,249,70),(6,161,18),(13,87,34),(16,44,27),(12,362,308),(3,7,93),(4,139,224),(7,84,35),(8,130,82),(17,404,389),(18,248,229),(9,476,327),(10,522,359),(14,96,67),(19,42,533),(20,36,31),(21,0,283),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(5,50,129),(15,362,270),(6,510,426),(13,195,164),(16,73,63),(12,348,318),(3,282,14),(4,381,115),(7,318,294),(8,306,281),(17,63,52),(18,478,470),(9,206,116),(10,506,418),(14,404,392),(19,161,116),(20,397,390),(21,0,284),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(5,153,164),(15,261,177),(6,319,246),(13,51,29),(16,40,30),(12,413,381),(3,387,154),(4,250,15),(7,58,33),(8,131,106),(17,431,419),(18,230,218),(9,450,363),(10,301,218),(14,486,475),(19,550,518),(20,109,103),(21,0,285),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(5,89,83),(15,305,223),(6,428,352),(13,226,202),(16,222,211),(11,37,25),(3,561,330),(4,574,334),(7,125,108),(8,21,5),(17,356,346),(18,494,483),(9,171,108),(10,373,294),(14,479,468),(19,400,362),(20,504,496),(21,0,286),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(5,11,7),(15,389,321),(6,198,135),(13,72,48),(16,213,203),(12,119,84),(3,347,134),(4,14,368),(7,13,473),(8,358,333),(17,426,414),(18,256,247),(9,558,466),(10,503,435),(14,334,320),(19,335,300),(20,41,39),(21,0,287),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(5,6,67),(15,393,325),(6,515,452),(13,60,37),(16,166,160),(12,251,220),(3,355,152),(4,423,219),(7,302,282),(8,140,126),(17,271,261),(18,297,286),(9,94,17),(10,372,302),(14,458,447),(19,352,319),(20,143,141),(21,0,288),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(5,111,44),(15,290,224),(6,14,481),(13,486,465),(16,185,178),(12,191,161),(3,452,271),(4,472,269),(7,244,224),(8,172,152),(17,191,185),(18,3,562),(9,257,188),(10,295,224),(14,422,410),(19,168,133),(20,354,347),(21,0,289),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3 ++ (list22_4 ++ (list22_5 ++ (list22_6 ++ (list22_7)))))))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (forall_append (checkRows22_sound orbitTable_ok col22_ok_3) (forall_append (checkRows22_sound orbitTable_ok col22_ok_4) (forall_append (checkRows22_sound orbitTable_ok col22_ok_5) (forall_append (checkRows22_sound orbitTable_ok col22_ok_6) (checkRows22_sound orbitTable_ok col22_ok_7)))))))

set_option maxRecDepth 4096 in
private def list23 : List ℕ := [143094, 144510, 152070, 152544, 160944, 162540, 170100, 179844, 180420, 181650, 191100, 191760, 332640, 332850, 333510, 352410, 360444, 369420, 387744, 387900, 388794, 389340, 531090, 538944, 539520, 548394, 548970, 549990, 557550, 559650, 567000, 567294, 568344, 569760, 576450, 585900, 588660, 729750, 737100, 747894, 748650, 756870, 765744, 766794, 768210, 775194, 775350, 784644, 936894, 945450, 946344, 954744, 955794, 963900, 964350, 966000, 973350, 974694, 976110, 982800, 983670, 1125894, 1134294, 1134870, 1145340, 1145550, 1146210, 1153350, 1155660, 1162350, 1162644, 1163694, 1172670, 1174560, 1323870, 1324344, 1325100, 1332450, 1332900, 1333320, 1335210, 1341900, 1342194, 1343244, 1343790, 1351350, 1353450, 1363560, 1370544, 1371120, 1379994, 1380570, 1381590, 1522320, 1531350, 1531770, 1532244, 1532790, 1533000, 1550670, 1551144, 1559544, 1560594, 1568700, 1569570, 1570800, 1578150, 1721244, 1729644, 1729800, 1731240, 1738800, 1739250, 1741560, 1751010, 1757700, 1758150, 1767150, 1768494, 1769040, 1769910, 1776600, 1779360, 1919220, 1919694, 1920240, 1920450, 1927800, 1929144, 1929690, 1929900, 1930560, 1946700, 1956150, 1965894, 1966050, 1967700, 1975050, 1975500, 1977150, 2128140, 2136150, 2137590, 2145600, 2155470, 2155944, 2166810]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [133170, 134400, 142044, 161994, 171990, 172200, 179550, 180894, 182310, 189450, 189870, 190344, 340200, 340494, 341070, 342300, 342960, 359394, 361200, 368844, 369894, 370440, 370650, 378000, 379344, 379890, 530544, 531960, 540750, 548550, 558894, 567450, 568890, 576744, 576900, 578550, 579210, 586350, 587790, 588000, 728520, 738444, 739200, 746550, 749310, 756294, 767550, 776244, 776790, 777660, 784800, 785220, 785694, 787110, 926970, 935550, 936000, 936420, 937440, 945294, 947100, 955320, 965244, 965790, 966660, 983094, 984900, 1126650, 1127310, 1135890, 1136100, 1143450, 1144320, 1152900, 1154244, 1155000, 1163220, 1165110, 1181250, 1181544, 1182594, 1184010, 1342350, 1351800, 1353240, 1354110, 1362690, 1370250, 1371594, 1372350, 1380150, 1523340, 1533660, 1540350, 1540800, 1541220, 1542240, 1542450, 1552560, 1559700, 1560120, 1561140, 1561350, 1570044, 1578444, 1579494, 1720770, 1722000, 1732110, 1740144, 1748544, 1749120, 1757994, 1760460, 1776894, 1777470, 1778490, 1928094, 1937250, 1937544, 1937700, 1938120, 1940010, 1946994, 1948800, 1956600, 1957020, 1958250, 1967490, 1975344, 1976940, 1977810, 2118144, 2126544, 2127594, 2129010, 2136570, 2145150, 2146494, 2147250, 2154600, 2154894, 2155050, 2156490, 2166150, 2173794, 2173950]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([133170, 133644, 134190, 134400, 135060, 141750, 142044, 142200, 142620, 143094, 143640, 143850, 144510, 151200, 151494, 151650, 152070, 152544, 153090, 153300, 153960, 160650, 160944, 161100, 161520, 161994, 162540, 162750, 163410, 170100, 170394, 170550, 170970, 171444, 171990, 172200, 172860, 179550, 179844, 180000, 180420, 180894, 181440, 181650, 182310, 189000, 189294, 189450, 189870, 190344, 190890, 191100, 191760] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([133170, 133644, 134190, 134400, 135060, 141750, 142044, 142200, 142620, 143094, 143640, 143850, 144510, 151200, 151494, 151650, 152070, 152544, 153090, 153300, 153960, 160650, 160944, 161100, 161520, 161994, 162540, 162750, 163410, 170100, 170394, 170550, 170970, 171444, 171990, 172200, 172860, 179550, 179844, 180000, 180420, 180894, 181440, 181650, 182310, 189000, 189294, 189450, 189870, 190344, 190890, 191100, 191760] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([143094, 144510, 152070, 152544, 160944, 162540, 170100, 179844, 180420, 181650, 191100, 191760, 332640, 332850, 333510, 352410, 360444, 369420, 387744, 387900, 388794, 389340, 531090, 538944, 539520, 548394, 548970, 549990, 557550, 559650, 567000, 567294, 568344, 569760, 576450, 585900, 588660, 729750, 737100, 747894, 748650, 756870, 765744, 766794, 768210, 775194, 775350, 784644, 936894, 945450, 946344, 954744, 955794, 963900, 964350, 966000, 973350, 974694, 976110, 982800, 983670, 1125894, 1134294, 1134870, 1145340, 1145550, 1146210, 1153350, 1155660, 1162350, 1162644, 1163694, 1172670, 1174560, 1323870, 1324344, 1325100, 1332450, 1332900, 1333320, 1335210, 1341900, 1342194, 1343244, 1343790, 1351350, 1353450, 1363560, 1370544, 1371120, 1379994, 1380570, 1381590, 1522320, 1531350, 1531770, 1532244, 1532790, 1533000, 1550670, 1551144, 1559544, 1560594, 1568700, 1569570, 1570800, 1578150, 1721244, 1729644, 1729800, 1731240, 1738800, 1739250, 1741560, 1751010, 1757700, 1758150, 1767150, 1768494, 1769040, 1769910, 1776600, 1779360, 1919220, 1919694, 1920240, 1920450, 1927800, 1929144, 1929690, 1929900, 1930560, 1946700, 1956150, 1965894, 1966050, 1967700, 1975050, 1975500, 1977150, 2128140, 2136150, 2137590, 2145600, 2155470, 2155944, 2166810] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([133170, 134400, 142044, 161994, 171990, 172200, 179550, 180894, 182310, 189450, 189870, 190344, 340200, 340494, 341070, 342300, 342960, 359394, 361200, 368844, 369894, 370440, 370650, 378000, 379344, 379890, 530544, 531960, 540750, 548550, 558894, 567450, 568890, 576744, 576900, 578550, 579210, 586350, 587790, 588000, 728520, 738444, 739200, 746550, 749310, 756294, 767550, 776244, 776790, 777660, 784800, 785220, 785694, 787110, 926970, 935550, 936000, 936420, 937440, 945294, 947100, 955320, 965244, 965790, 966660, 983094, 984900, 1126650, 1127310, 1135890, 1136100, 1143450, 1144320, 1152900, 1154244, 1155000, 1163220, 1165110, 1181250, 1181544, 1182594, 1184010, 1342350, 1351800, 1353240, 1354110, 1362690, 1370250, 1371594, 1372350, 1380150, 1523340, 1533660, 1540350, 1540800, 1541220, 1542240, 1542450, 1552560, 1559700, 1560120, 1561140, 1561350, 1570044, 1578444, 1579494, 1720770, 1722000, 1732110, 1740144, 1748544, 1749120, 1757994, 1760460, 1776894, 1777470, 1778490, 1928094, 1937250, 1937544, 1937700, 1938120, 1940010, 1946994, 1948800, 1956600, 1957020, 1958250, 1967490, 1975344, 1976940, 1977810, 2118144, 2126544, 2127594, 2129010, 2136570, 2145150, 2146494, 2147250, 2154600, 2154894, 2155050, 2156490, 2166150, 2173794, 2173950] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h23 hrem q hq
  have hq' : q % 198450 ∈ ([133170, 133644, 134190, 134400, 135060, 141750, 142044, 142200, 142620, 143094, 143640, 143850, 144510, 151200, 151494, 151650, 152070, 152544, 153090, 153300, 153960, 160650, 160944, 161100, 161520, 161994, 162540, 162750, 163410, 170100, 170394, 170550, 170970, 171444, 171990, 172200, 172860, 179550, 179844, 180000, 180420, 180894, 181440, 181650, 182310, 189000, 189294, 189450, 189870, 190344, 190890, 191100, 191760] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
