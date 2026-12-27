import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 3240*q + 209 on 52 classes mod 198450.
   Unconditionally proves 284/572 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (133 finite column-23 checks) and H2 (155 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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
private def orb1 : Orbit := (3556553, 1807074, [
  (360,1160428,1), (720,513782,1), (1080,3423689,0), (1199,2945577,0), (1440,2777043,0), (1800,2130397,0), 
  (2160,1483751,0), (2520,837105,1), (2880,190459,0), (3240,3100366,0), (3600,2453720,1), (3960,1807074,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 9664834061, [
  (119,2027036953,1), (1080,5867405426,1), (7560,3248489126,1), (7679,3860278363,1), (8640,9533888246,1), (15120,6914971946,0), 
  (15239,5693519773,0), (16200,3117543311,0), (22680,498627011,1), (22799,7526761183,1), (23760,6784026131,0), (30240,4165109831,1), 
  (30359,9360002593,1), (31320,367681196,0), (37800,7831592651,1), (37919,1110416248,0), (38880,4034164016,1), (45360,1415247716,0), 
  (45479,2943657658,1), (46440,7700646836,0), (52920,5081730536,0), (53039,4776899068,1), (54000,1284301901,0), (60480,8748213356,0), 
  (60599,6610140478,0), (61560,4950784721,1), (68040,2331868421,1), (68159,8443381888,1), (69120,8617267541,1), (75600,5998351241,1), 
  (75719,193795543,1), (76680,2200922606,0), (83160,9664834061,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 58949364706, [
  (148680,324886884631,1), (417719,79635893453,0), (701219,118519690328,1), (718200,40388832331,1), (736200,79544198581,0), (761159,223234866278,0), 
  (1417500,88501050331,1), (1906380,232187912881,0), (2118719,312938674703,0), (2134800,175768634581,0), (2178659,58367567528,0), (2701800,331303822081,1), 
  (2915759,15750926153,1), (2931419,136976532578,0), (2986200,303243299206,0), (3199259,54634723028,1), (3439919,121176132578,0), (3536219,148071375953,0), 
  (3552300,205320320206,0), (3819719,186955172828,0), (4252500,147604421581,1), (4309319,24848006453,0), (4333259,210169910528,0), (4348919,331395516953,0), 
  (4421700,12664067956,0), (4573919,276711320078,0), (4616759,249053707403,0), (4684680,132023252131,0), (4953719,342490360328,1), (5254200,206811482956,1), 
  (5535180,6039750256,1), (5726819,219266990828,1), (5750759,45302611778,1), (5766419,166528218203,1), (5839200,42215753581,0), (6010319,258150787703,0), 
  (6102180,161574937756,1), (6274919,150727818203,0), (6431159,282338237528,0), (6442380,39324280381,0), (6654719,216506858453,0), (6671700,236363168581,0), 
  (6714659,321222034403,1), (7183919,1660919453,0), (7292880,272627061631,1), (7451759,278605393028,0), (7692419,345146802578,0), (7848659,117470938778,0), 
  (8088300,12456687706,0), (8089200,265914854206,0), (8107200,305070220456,1), (8132159,156354735653,0), (8370180,65143121506,1), (8655300,167991875206,0), 
  (8710380,302178747256,1), (8845319,287702473328,1), (8884919,234963700703,1), (8939700,139931352331,1), (8957700,179086718581,0), (9109919,180279503828,0), 
  (9393419,219163300703,0), (9489719,246058544078,1), (9505800,42008373331,1), (9524700,334621906081,0), (9639000,188043570331,0), (10127880,331730432881,0), 
  (10262819,122835174578,1), (10286759,308157078653,0), (10302419,70096401953,1), (10638180,327997588381,1), (10907219,81191245328,0), (10978380,205746931006,0), 
  (11056500,217595255956,1), (11190719,120075042203,1), (11207700,43499536081,1), (11704259,143289779903,1), (11773800,304862840206,0), (11774700,199034723581,0), 
  (11987759,182173576778,1), (12003419,303399183203,1), (12395880,235298616631,1), (12474000,247146941581,1), (13246380,109315114756,1), (13324500,121163439706,0), 
  (13405259,17306278028,0), (13420919,138531884453,1), (13645919,83847687578,1), (13802159,215458106903,0), (13813380,264850302256,1), (14025719,149626727828,0), 
  (14042700,102602907331,0), (14060700,141758273581,0), (14323680,261117457756,0), (14663880,138866800381,1), (14742000,150715125331,0), (14798819,26403358328,1), 
  (14822759,211725262403,1), (14838419,332950868828,0), (15106259,250609059278,0), (15174180,135133955881,0), (15443219,344045712203,0), (15459300,237982709581,0), 
  (15503159,89474605028,1), (15514380,12883298506,1), (15592500,24731623456,0), (16081380,168418486006,1), (16159500,180266810956,1), (16216319,220822342703,1), 
  (16240259,46857963653,0), (16255919,168083570078,0), (16310700,6171091081,1), (16480919,113399373203,0), (16523759,85741760528,1), (17161200,239473872331,1), 
  (17633819,55955043953,0), (17673419,3216271328,0), (17956919,42100068203,0), (18009180,194237327131,0), (18338159,119026290653,0), (18349380,71986669756,1), 
  (18578700,269025557956,1), (19090919,197635255703,1), (19144800,171102578956,1), (19599419,181834855703,1), (19755659,313445275028,0), (19766880,101538355381,0), 
  (19979219,247613895953,1), (19995300,45119077081,1), (20014200,337732609831,1), (20039159,352329071903,1), (20562300,200654264581,0), (20617380,334841136631,0), 
  (20695500,346689461581,0), (20776259,309712430528,0), (20791919,71651753828,1), (20846700,172593741706,1), (21016919,16967556953,0), (21059759,348596227403,0), 
  (21127680,331108292131,0), (21412800,74670762706,1), (21431700,7998012331,1), (21546000,220705959706,1), (21680219,121630394078,0), (22034880,5106539131,1), 
  (22113000,16954864081,0), (22209419,266070738203,1), (22264200,202145427331,0), (22282200,241300793581,0), (22434419,211386541328,0), (22477259,183728928653,0), 
  (22545180,1373694631,0), (22717919,250270338203,1), (22830300,104222448331,1), (22874159,22594474403,1), (23395680,234676475881,1), (23587319,153942212078,0), 
  (23611259,339264116153,0), (23680800,337525229581,1), (23894759,18861629903,1), (24135419,85403039453,1), (24291659,217013458778,0), (24381000,279809330956,1), 
  (24550200,144868977331,0), (25098300,7790632081,1), (25153380,141977504131,0), (25288319,27958710203,0), (25327919,334506220703,1), (25552919,279822023828,0), 
  (25709159,52146160028,0), (25720380,297512691631,0), (25967700,174420662956,1), (26230680,293779847131,0), (26745419,169638921953,1), (27366300,270645098956,1), 
  (27410159,285448941278,0), (27421380,45545687881,1), (27633719,219617562203,0), (28162919,4771623203,0), (28216800,144661597081,0), (28217700,38833480456,0), 
  (28235700,77988846706,1), (28387919,309373709453,1), (28406819,96394192703,1), (28430759,281716096778,1), (28498680,197348030881,0), (28671419,348257506328,0), 
  (28767719,15866466578,1), (28838880,75097373506,1), (28917000,86945698456,0), (29349180,71364529006,1), (29540819,251929380203,0), (29580419,199190607578,1), 
  (29634300,174213282706,1), (29635200,68385166081,0), (29863919,238074404453,1), (30088919,183390207578,1), (30468719,249169247828,0), (30485700,301687947331,0), 
  (30503700,340843313581,0), (30766680,100916214631,0), (31106880,337951840381,1), (31265759,311267782403,0), (31506419,18522908828,0), (31673880,134200744756,0), 
  (31886219,84301949078,0), (31903200,331239632956,1), (31921200,11108716081,0), (32524380,8217242881,1), (32659319,320364862703,0), (32698919,267626090078,0), 
  (32753700,205256131081,1), (33207419,251825690078,1), (33363659,24149826278,1), (33374880,241520024131,1), (33453000,253368349081,1), (33941880,37768928506,0), 
  (34116419,102758791328,0), (34171200,234807816706,0), (34189200,273963182956,0), (34341419,48074594453,0), (34360319,194381360828,1), (34792380,271071709756,0), 
  (34870500,282920034706,0), (35004719,152737431578,0), (35021700,108824314831,1), (35518259,175952169278,0), (35533919,297177775703,1), (35588700,264359502331,1), 
  (35606700,303514868581,1), (35721000,156936532831,1), (35777819,29514062078,0), (35801759,214835966153,0), (35817419,336061572578,1), (36138719,308272619078,0), 
  (36288000,312471720331,0), (36439200,138376000456,1), (36457200,177531366706,0), (36951419,132310476953,1), (37060380,174639893506,1), (37138500,186488218456,1), 
  (37195319,223933046453,1), (37219259,49968667403,1), (37234919,171194273828,0), (37627380,330175081006,0), (37839719,182289117203,1), (37856700,167927686081,1), 
  (37899659,287004293153,1), (38137680,326442236506,1), (38477880,204191579131,1), (38612819,59065747703,1), (38652419,6326975078,0), (38725200,81099550456,0), 
  (38877419,310929061328,1), (38920259,283271448653,0), (38988180,200458734631,1), (39160919,349812858203,0), (39273300,303307488331,1), (39317159,122136994403,0), 
  (39328380,78208077256,1), (39406500,90056402206,1), (39895380,233743264756,0), (40030319,253484732078,1), (40054259,79520353028,0), (40124700,71495869831,0), 
  (40142700,110651236081,1), (40313819,292368528953,0), (40578419,184945559453,0), (40824000,119608087831,1), (40975200,304798651081,0), (41256180,104026918381,0), 
  (41471759,273939337403,1), (41487419,35878660703,1), (41541300,206875672081,1), (41755259,312823134278,1), (42163380,137311448506,1), (42410700,14219419831,0), 
  (42865319,283036417703,0), (42958800,236427357706,1), (43092000,23176271581,1), (43188419,269181441953,1), (43580880,166863134131,0), (43810200,4615739206,0), 
  (43828200,43771105456,0), (44091180,163130289631,0), (44376300,265979043331,0), (44566319,157052915828,1), (44605919,104314143203,0), (44660700,237918520456,1), 
  (44678700,277073886706,0), (44830919,49629946328,0), (44873759,21972333653,0), (45210719,115408986578,0), (45245700,73322791081,0), (46007759,177507521153,1), 
  (46077300,14012039581,1), (46096200,306625572331,0), (46248419,244048930703,0), (46628219,309827970953,0), (46777500,315582424081,0), (46911719,348711767828,0), 
  (46928700,141486704206,0), (47495700,297021891706,0), (47513700,336177257956,1), (47724419,172749625703,0), (47949419,118065428828,1), (48346200,171038389831,0), 
  (48389159,288559645028,1), (48818819,21737302703,1), (49523159,84808549403,0), (49534380,3551187256,1), (49746719,18977170328,1), (49762800,306418192081,0), 
  (49781700,239745441706,0), (49806659,123692346278,1), (50044680,359104625881,0), (50543759,81075704903,0), (50632200,113761939831,1), (50827259,119959501778,0), 
  (50895180,233121124006,1), (51067919,186500911328,1), (51180300,335969877706,0), (51224159,318111330653,1), (51313500,122718791581,1), (51447719,252279951578,0), 
  (51802380,266405654131,0), (51880500,278253979081,1), (51937319,90172785203,0), (51976919,37434012578,1), (52030800,209986375831,1), (52049700,143313625456,0), 
  (52201919,342036098828,0), (52220819,129056582078,0), (52244759,314378486153,0), (52312680,262672809631,1), (52485419,21633612578,1), (52597800,6235280206,1), 
  (52641659,153244031903,1), (52652880,140422152256,1), (52731000,152270477206,0), (53354819,284591769578,0), (53449200,133709944831,1), (53581500,26286975331,0), 
  (53638319,323475566453,0), (53662259,149511187403,1), (53902919,216052596953,1), (54059159,347663016278,1), (54070380,169973837881,1), (54580680,166240993381,0), 
  (54811919,66985698203,1), (54920880,43990336006,0), (55700219,116964338453,1), (55735200,76433494831,1), (55760159,221679514403,1), (56416500,85390346581,1), 
  (56473319,353027252078,0), (56497259,179062873028,1), (56512919,300288479453,1), (56737919,245604282578,1), (56780759,217946669903,1), (57021419,284488079453,0), 
  (57117719,311383322828,1), (57152700,105985180456,0), (57177659,56812215653,1), (57188880,306844802881,0), (57401219,350267119703,0), (57930419,135421180703,1), 
  (58003200,339287961706,0), (58155419,80736983828,0), (58266180,99360862756,0), (58551300,202209616456,1), (58818719,185399820953,0), (58835700,174149093581,0), 
  (59116680,332663644006,1), (59347919,329840165078,1), (59401800,76226114581,0), (59402700,329684281081,0), (59420700,9553364206,1), (59952719,340935008453,0), 
  (60012659,86363901278,0), (60236219,20532522203,0), (60271200,242856145456,0), (60725819,217711638953,0), (60765419,164972866328,0), (60819300,105777800206,1), 
  (60952500,251812997206,0), (61009319,256595435828,0), (61033259,82631056778,1), (61048919,203856663203,1), (61273919,149172466328,1), (61430159,280782885653,0), 
  (61653719,214951506578,1), (61669800,339080581456,0), (61688700,272407831081,0), (61713659,319666682528,0), (61951680,32480732131,1), (62236800,135329485831,1), 
  (62539200,146424329206,0), (62734259,315933838028,0), (62802180,265783513381,0), (62974919,23188964453,1), (63071219,50084207828,1), (63087300,9345983956,1), 
  (63106200,301959516706,1), (63131159,154799383778,1), (63142380,143532856006,0), (63868259,112182742403,0), (64151759,151066539278,1), (64219680,295335199006,1), 
  (64392419,217607948828,0), (64488719,244503192203,0), (64504800,38897669581,1), (64559880,173084541631,1), (64789200,10837146706,0), (65070180,169351697131,0), 
  (65261819,121279822703,0), (65285759,306601726778,0), (65355300,272200450831,1), (65356200,166372334206,1), (65374200,205527700456,1), (65488500,58949364706,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 236011485943, [
  (199199,217748843159,1), (415800,312431108068,1), (919019,74623882334,0), (1202519,272153570459,1), (1275300,175658895568,0), (1486019,110396975459,1), 
  (1720019,290546223584,1), (1769519,307926663584,0), (2003519,128789628584,0), (2144700,237458210068,0), (2570519,164562721709,0), (2683800,239329569943,1), 
  (2695619,90903231959,0), (2705220,283549951918,1), (2979119,288432920084,1), (3137519,200335814834,1), (3278700,21264299443,1), (3543300,102557357443,0), 
  (3546119,324206013209,1), (3817800,23135659318,1), (3826800,138330450568,1), (3839220,67356041293,1), (4066020,239689029043,0), (4101300,58908752443,0), 
  (4412700,164356671943,1), (4508399,58480811159,1), (4735199,144647305034,0), (4819500,125581502818,1), (5018699,342176993159,0), (5075399,94253904284,1), 
  (5256720,246221506918,0), (5302199,180420398159,0), (5546700,307449044443,1), (5642399,130026997409,1), (5869199,216193491284,1), (5925899,327556685534,1), 
  (6094800,65228912443,0), (6152699,54436896284,0), (6237000,304446968443,0), (6293819,171924720584,0), (6305519,234825125459,0), (6390720,30027596293,0), 
  (6589019,73068530459,0), (6680700,91255133818,0), (6860819,207697813709,0), (6872519,270598218584,1), (6964200,127028226943,1), (7156019,108841623584,0), 
  (7371000,88253057818,0), (7439519,306371311709,1), (7524720,173119968793,1), (8082119,251104475084,0), (8365619,89347880084,1), (8807519,198780462959,1), 
  (8885520,129259045918,0), (9091019,37023867959,1), (9216119,322650661334,1), (9499619,160894066334,1), (9771300,55798048693,0), (9780300,170992839943,1), 
  (9783119,358423754459,1), (10054800,91571141818,1), (10303020,308124511543,0), (10366200,197019061318,1), (10745399,92698552409,1), (10773000,158243892193,1), 
  (11028899,290228240534,0), (11056500,194016985318,0), (11210220,278883896293,0), (11396819,134596275584,0), (11437020,91930600918,0), (11500200,340111433818,0), 
  (11595899,326001333659,1), (11879399,164244738659,1), (12048300,97891301818,0), (12162899,2488143659,0), (12190500,337109357818,0), (12259019,71513178584,0), 
  (12530819,206142461834,1), (12571020,235022973418,1), (12814319,44385866834,0), (12826019,107286271709,1), (13182300,240983674318,1), (13393019,143059364834,0), 
  (13456800,161561976193,1), (13627019,323208612959,1), (14316300,24789763693,1), (14458500,264007819693,0), (14477519,197225111084,1), (14590800,304654348693,1), 
  (14886119,321095309459,0), (15044519,232998204209,0), (15122520,197694528418,0), (15169619,159338714459,1), (15185700,86589078193,1), (15453119,356868402584,1), 
  (15724800,88460438068,0), (15736619,195111807584,1), (16256520,340786900918,1), (16319700,229681450693,1), (16642199,177309694409,1), (16698899,288672888659,1), 
  (16726500,190906281568,1), (16867800,346747601818,0), (16925699,15553099409,0), (16982399,126916293659,1), (17142300,267325903693,0), (17163720,311546285668,0), 
  (17350319,330570611834,0), (17453700,13487540068,1), (17776199,248855880659,0), (17860500,333998654068,0), (18059699,87099285659,0), (18116399,198462479909,0), 
  (18144000,10485464068,0), (18297720,95352375043,1), (18484319,42830514959,1), (18496019,105730919834,0), (18779519,303260607959,0), (19063019,141504012959,0), 
  (19135800,273646063693,1), (19431720,238444747543,0), (19580519,159896666084,1), (19658520,51491452168,1), (19721700,299672285068,0), (19864019,357426354209,1), 
  (20269800,57452153068,1), (20412000,296670209068,0), (20714519,231442852334,0), (20792520,194583824668,0), (20998019,69686257334,0), (21076020,230356917793,0), 
  (21403800,200544525568,1), (21546000,80476298443,1), (21678300,121122827443,0), (21687300,236317618693,1), (21699720,165343209418,0), (21926520,337676197168,1), 
  (22210020,14163007168,1), (22368899,287117536784,1), (22821300,20123708068,1), (23117220,344208675043,1), (23786399,196907128034,1), (23955300,163216080568,0), 
  (24154319,41275163084,1), (24166019,104175567959,0), (24229800,83794382443,0), (24251220,128014764418,1), (24478020,300347752168,0), (24721319,77048256209,0), 
  (24733019,139948661084,0), (25089300,306308453068,0), (25534019,355871002334,0), (25817519,194114407334,1), (25942619,120454917584,0), (26101019,32357812334,0), 
  (26365500,329332598443,0), (26509619,156228010709,1), (26793119,353757698834,0), (26951519,265660593584,0), (27029520,263019307168,0), (27076619,192001103834,0), 
  (27092700,151913856943,1), (27360119,30244508834,0), (27640800,268980008068,0), (27653220,198005598793,0), (27915300,189558309943,1), (27936720,233778691918,1), 
  (28605899,321335278034,1), (28774800,52786097443,0), (28832699,48215488784,0), (29049300,332650682443,1), (29070720,17584781293,0), (29116199,245745176909,1), 
  (29172899,357108371159,0), (29399699,83988581909,0), (29456399,195351776159,0), (29540819,201476406209,1), (29739899,33595181159,1), (29824319,39719811209,1), 
  (29908800,195878469943,0), (30107819,237249499334,1), (30183300,116456771818,0), (30204720,160677153793,1), (30391319,75492904334,0), (30403019,138393309209,1), 
  (30494700,221904691318,0), (30958319,111265997459,0), (31253519,12409807334,1), (31317300,259549144318,1), (31487519,192559055459,1), (31537019,209939495459,0), 
  (31565520,116816230918,0), (31628700,5710780693,1), (31771019,30802460459,1), (31896119,316429253834,0), (31912200,41483873818,0), (32054519,228332148584,1), 
  (32176800,122776931818,1), (32338019,66575553584,0), (32463119,352202346959,1), (32472720,87575615668,0), (32621519,264105241709,0), (32699520,259908603418,1), 
  (32746619,190445751959,1), (33453000,145801077193,0), (33585300,186447606193,0), (33833520,43714692793,1), (33890220,266441081293,0), (34275899,319779926159,1), 
  (34728300,85448486818,1), (34786199,244189825034,1), (34870500,324666542818,0), (35002800,6026788693,0), (35069699,82433230034,1), (35126399,193796424284,1), 
  (35314200,111474708193,1), (35636699,118206323159,1), (35693399,229569517409,1), (35862300,228540859318,0), (35920199,315736011284,0), (35976899,67812922409,1), 
  (36061319,73937552459,0), (36073019,136837957334,0), (36158220,193339543168,0), (36356519,334367645459,1), (36448200,254567080693,0), (36640019,172611050459,0), 
  (36731700,290340173818,1), (36923519,10854455459,0), (37207019,208384143584,0), (37270800,292211533693,1), (37490519,46627548584,0), (37519020,149478620293,0), 
  (37849619,153117306959,0), (37865700,74146263193,0), (38008019,65020201709,1), (38133119,350646995084,1), (38272500,35371094068,0), (38291519,262549889834,0), 
  (38700119,27133805084,0), (38936520,328344085918,1), (39406500,178463466568,1), (39560220,263330377543,1), (39822300,254883088693,1), (40133700,1044725068,0), 
  (40229399,156467979284,1), (40540500,321555839068,1), (40796399,192241072409,1), (40824000,357328932193,0), (41023199,278407566284,1), (41079899,30484477409,1), 
  (41204520,255242547793,1), (41363399,228014165534,0), (41447819,234138795584,1), (41590199,314180659409,1), (41815800,261203248693,1), (41873699,152424064409,0), 
  (42014819,269911888709,1), (42310019,171055698584,0), (42338520,39048637168,1), (42401700,287229470068,1), (42593519,9299103584,0), (42685200,323002563193,0), 
  (42877019,206828791709,1), (42949800,45009338068,0), (43092000,284227394068,1), (43394519,225221444834,1), (43444019,242601884834,0), (43472520,182141009668,1), 
  (43961519,260994537959,0), (44083800,188101710568,1), (44086619,187335048209,1), (44379720,152900394418,0), (44606520,325233382168,0), (44653619,223108141334,0), 
  (44812019,135011036084,0), (44890020,1720192168,0), (44937119,61351546334,0), (45492300,251772384943,0), (45513720,295992766918,0), (45740520,109039471543,1), 
  (45775800,287545478068,1), (46024020,144812564668,1), (46087200,33707114443,1), (46182899,352442315534,0), (46693199,276852214409,1), (46931220,115571949418,1), 
  (46976699,115095619409,1), (47117819,232583443709,0), (47158020,287904937168,1), (47769300,293865638068,0), (47827199,348398400659,0), (47883899,100475311784,0), 
  (47968319,106599941834,0), (48292020,71711026543,0), (48355200,319891859443,0), (48535319,142373034959,0), (48547019,205273439834,0), (48638700,355664952568,0), 
  (48818819,339902723084,0), (48830519,43516844834,0), (48903300,77671727443,0), (49177800,357536312443,1), (49756619,185779696334,1), (49772700,139471041943,0), 
  (49915019,97682591084,0), (50037300,220764099943,1), (50040119,24023101334,1), (50179500,100695872818,0), (50198519,295212279209,1), (50311800,141342401818,0), 
  (50323619,221552789459,1), (50333220,185562783793,1), (50560020,357895771543,0), (50607119,59796194459,1), (50765519,330985372334,1), (50843520,34382581543,0), 
  (50890619,257325882584,1), (50906700,282563414443,1), (51171300,4570189318,0), (51313500,243788245318,0), (51445800,284434774318,1), (51694020,141701860918,1), 
  (51729300,320207867443,0), (52040700,66369503818,0), (52136399,189130368659,0), (52419899,27373773659,0), (52447500,27594334693,0), (52703399,224903461784,1), 
  (52863300,104013956818,1), (52930199,311069955659,0), (52986899,63146866784,1), (53174700,209461876318,1), (53213699,149313360659,1), (53270399,260676554909,0), 
  (53354819,266801184959,0), (53553899,98919959909,0), (53638319,105044589959,1), (53722800,326528027443,1), (53837399,296449648034,1), (53997300,247106329318,1), 
  (54018720,291326711293,1), (54205319,140817683084,0), (54245520,104373415918,1), (54488819,338347371209,0), (54500519,41961492959,1), (54784019,239491181084,0), 
  (54856800,110334116818,0), (55131300,30912418693,0), (55351019,275264274209,1), (55379520,247465788418,0), (56133000,133358262193,0), (56265300,174004791193,1), 
  (56286720,218225173168,1), (56435519,329430020459,0), (56513520,31271877793,0), (56560619,255770530709,0), (56719019,167673425459,0), (56797020,67044970918,0), 
  (57124800,37232578693,1), (57127619,291543623834,1), (57411119,129787028834,0), (57420720,2031262543,0), (57647520,174364250293,0), (57704220,37804355668,0), 
  (57931020,210137343418,0), (57994200,99031893193,1), (58089899,25818421784,0), (58373399,223348109909,1), (58401000,60256724068,0), (58600199,309514603784,1), 
  (58684500,96029817193,1), (58940399,259121203034,0), (59065020,353229715918,1), (59128200,242124265693,0), (59450699,183531101909,1), (59535000,203349096568,0), 
  (59591819,301018926209,0), (59676300,359190416818,1), (59790899,133137701159,0), (59887019,202162736084,0), (59950800,279768718693,0), (59972220,323989100668,1), 
  (60158819,336792019334,0), (60442319,175035424334,1), (60545700,61703448193,0), (60725819,13278829334,1), (60737519,76179234209,1), (60810300,142996506193,0), 
  (60952500,22928279068,1), (61021019,273708922334,1), (61084800,63574808068,1), (61255019,94571887334,0), (61396200,169022727568,0), (61538519,292101575459,0), 
  (61944300,286088878693,1), (62105519,327874668584,1), (62218800,206667180568,1), (62389019,166118073584,1), (62750520,99707360293,1), (62797619,289988271959,1), 
  (63078300,69894968068,0), (63220500,309113024068,1), (63352800,349759553068,1), (63361800,105668061193,0), (63636300,26246363068,0), (63884520,242799732793,0), 
  (63947700,131694282568,1), (64043399,221792758034,0), (64270199,307959251909,1), (64326899,60036163034,0), (64495800,248760433693,0), (64553699,146202656909,1), 
  (64770300,169338735568,1), (64791720,213559117543,1), (64837199,343732345034,0), (64978319,101933886209,0), (65018520,26605822168,0), (65488500,236011485943,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 16595075806, [
  (244739,316231412228,0), (340200,253630701556,0), (641639,155096957978,0), (907200,49879605931,1), (925139,193980754853,1), (1945739,190247910353,1), 
  (2268000,279449542681,1), (2342639,29113456103,1), (2835000,75698447056,0), (3079739,345783097853,0), (3175200,312734072806,0), (3685500,309001228306,0), 
  (3760139,223532440478,1), (4025700,186750570931,0), (4497239,180915799103,1), (4780739,219799595978,1), (5103000,338552913931,0), (5443200,216302256556,0), 
  (5461139,97548938603,0), (6198239,54932297228,1), (6293700,90318754681,1), (6595139,253084126103,1), (6878639,291967922978,0), (7899239,288235078478,1), 
  (8221500,116137595806,1), (9713639,321519608603,0), (10546200,178973811556,0), (10734239,317786764103,0), (11056500,175240967056,0), (11131139,156652309853,0), 
  (11396700,52990309681,0), (11414639,195536106728,0), (12151739,152919465353,0), (12832139,30668807978,0), (13324500,78809150806,0), (13569239,347338449728,0), 
  (13664700,315844776556,1), (13852739,26935963478,0), (14175000,312111932056,1), (15082200,345396462181,0), (15592500,341663617681,0), (15667139,60220493603,1), 
  (15932700,219412960306,1), (16404239,17603852228,0), (16499700,15661864681,1), (16687739,56487649103,1), (17010000,11929020181,1), (17084639,254639477978,1), 
  (17350200,248964645931,1), (17860500,245231801431,1), (18767700,278516331556,0), (20695500,304335172681,0), (21886200,56101013431,0), (22453200,211636200931,0), 
  (22641239,154474817228,1), (23038139,352626646103,1), (23814000,81919854556,1), (24058739,348893801603,1), (24154200,318955480306,0), (24739139,226643144228,0), 
  (25231500,111471540181,1), (25476239,184026502853,1), (26893739,19159204103,1), (27499500,15039723931,1), (27839700,252075349681,1), (28917000,44591409556,0), 
  (28991639,91327531103,1), (30012239,87594686603,1), (30409139,285746515478,1), (31185000,307445876431,0), (31713239,320897467853,1), (32035500,181462374556,0), 
  (32110139,159763013603,0), (32847239,117146372228,1), (32942700,214746904681,1), (33130739,156030169103,1), (33527639,354181997978,1), (33793200,88763402806,1), 
  (34360200,244298590306,1), (34870500,240565745806,0), (35228639,228198496103,1), (35721000,114582243931,0), (36061200,351617869681,1), (36646139,63331197353,0), 
  (37383239,20714555978,1), (37666739,59598352853,0), (37989000,18150427681,0), (38063639,257750181728,0), (38800739,215133540353,1), (38896200,51434957806,0), 
  (39084239,254017337228,1), (39406500,47702113306,0), (40313700,80986643431,1), (40824000,77253798931,1), (41164200,314289424681,0), (41182139,326185664228,0), 
  (41919239,283569022853,1), (42014700,188305922806,1), (42316139,122434568603,0), (43092000,340108265806,1), (43432200,217857608431,0), (43620239,157585520978,1), 
  (44509500,10373668306,1), (44754239,313120708478,0), (45360000,243676449556,0), (45434639,190870051103,1), (45700200,121425792181,1), (46171739,148253409728,0), 
  (46455239,187137206603,0), (46777500,273228135181,1), (47117700,150977477806,1), (47872739,22269907853,0), (48553139,259305533603,1), (49385700,54545661556,1), 
  (49573739,255572689103,1), (49970639,94438234853,1), (50707739,51821593478,0), (50803200,84097347181,1), (51653700,317400128431,1), (52125239,246240577853,1), 
  (52220700,113649032806,0), (52408739,285124374728,0), (53071200,346951814056,0), (53581500,343218969556,0), (53826239,120257075978,1), (53921700,220968312181,1), 
  (54223139,318408904853,0), (54506639,357292701728,1), (54999000,13484372056,1), (55924139,192425402978,0), (56416500,43036057681,0), (56756700,280071683431,0), 
  (58078739,344227745978,1), (58174200,309623369056,0), (59024700,183639867181,0), (59042639,260860885478,1), (61480739,92260742228,0), (62370000,239010393931,1), 
  (62614739,247795929728,0), (62710200,116759736556,1), (63220500,113026892056,1), (63295139,125545272353,0), (64032239,82928630978,1), (64127700,146311422181,1), 
  (64315739,121812427853,0), (64712639,319964256728,0), (64978200,20327920306,1), (65488500,16595075806,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 56811578518, [
  (510300,264917659393,0), (1134000,199903951018,0), (1360800,12950655643,0), (1417500,235677044143,1), (2551500,19483133518,1), (3816839,27788204984,0), 
  (3912300,334908493768,1), (4043639,113954698859,1), (4100339,225317893109,1), (4327139,311484386984,0), (4383839,63561298109,1), (4667339,261090986234,0), 
  (4894139,347257480109,1), (5046300,118714583143,0), (5517839,135107484359,1), (6180300,261806955643,1), (6463800,297580048768,0), (7087500,232566340393,1), 
  (7314300,45613045018,1), (8505000,52145522893,1), (8731800,224478510643,0), (9865800,8284600018,1), (9997139,309929035109,0), (10280639,148172440109,0), 
  (10337339,259535634359,1), (10564139,345702128234,0), (10620839,97779039359,1), (10847639,183945533234,1), (11187839,133552132484,1), (11907000,122136357268,1), 
  (12417300,330242438143,0), (13267800,78275434393,1), (13551300,114048527518,1), (14458500,84807912268,0), (14685300,257140900018,0), (15592500,227900284768,0), 
  (15723839,60450594359,0), (15819300,40946989393,0), (16517639,182390181359,0), (16574339,293753375609,1), (17084639,218163274484,1), (17368139,56406679484,0), 
  (17424839,167769873734,1), (17860500,154798746643,0), (18370800,3618544393,1), (18994500,297891119143,1), (20412000,117470301643,0), (20638800,289803289393,0), 
  (21546000,260562674143,0), (21677339,256424930609,1), (21772800,73609378768,1), (22244339,292198023734,0), (22527839,130441428734,0), (22680000,44368763518,1), 
  (22754639,216607922609,0), (23094839,166214521859,1), (23321639,252381015734,1), (24040800,507840643,1), (24324300,36280933768,0), (25174800,143600213143,0), 
  (27499500,293225063518,1), (27630839,93112983734,0), (27857639,179279477609,0), (28424639,215052570734,0), (28481339,326415764984,0), (28764839,164659169984,1), 
  (28991639,250825663859,1), (29048339,2902574984,0), (29331839,200432263109,1), (29994300,33170230018,0), (30277800,68943323143,1), (31128300,176262602518,0), 
  (31185000,39702707893,0), (32545800,355128068143,1), (33679800,138934157518,0), (34094639,213497218859,1), (34434839,163103818109,1), (34587000,109693542268,0), 
  (34661639,249270311984,1), (34718339,1347223109,0), (34813800,282026530018,1), (35001839,198876911234,1), (35285339,37120316234,0), (35947800,65832619393,1), 
  (36855000,36592004143,1), (38272500,215457469768,1), (38499300,28504174393,1), (39406500,358549842268,0), (39537839,125775373109,0), (39633300,171596546893,1), 
  (40048139,50185271984,1), (40104839,161548466234,1), (40331639,247714960109,0), (40388339,359078154359,0), (40540500,142355931643,0), (40955339,35564964359,1), 
  (41674500,285448304143,1), (42184800,134268101893,1), (43092000,105027486643,0), (44452800,61166563768,1), (45360000,31925948518,0), (45491339,321749709359,0), 
  (45586800,204258936268,0), (46001639,246159608234,0), (46058339,357522802484,1), (46341839,195766207484,0), (46494000,175018321018,0), (46568639,281932701359,0), 
  (46852139,120176106359,0), (47854800,131157398143,0), (48762000,101916782893,0), (48988800,274249770643,0), (50179500,280782248518,1), (51444839,158437762484,0), 
  (51540300,236921325643,0), (51671639,244604256359,0), (51728339,355967450609,0), (52447500,207680710393,0), (52522139,118620754484,1), (52674300,20727415018,1), 
  (52805639,316150442609,0), (52862339,68227353734,0), (53089139,154393847609,1), (53145839,265757041859,1), (53808300,163819787518,1), (54091800,199592880643,1), 
  (54999000,170352265393,1), (55225800,342685253143,0), (56133000,313444637893,1), (57908639,278821997609,0), (57965339,30898908734,0), (58815839,264201689984,1), 
  (59042639,350368183859,1), (59535000,24149189143,0), (59761800,196482176893,1), (60952500,203014654768,1), (62313300,159153731893,0), (63351839,191100151859,1), 
  (63578639,277266645734,0), (63862139,115510050734,1), (63918839,226873244984,0), (64145639,313039738859,1), (64354500,273005489143,0), (64485839,262646338109,1), 
  (64712639,348812831984,1), (64996139,187056236984,1), (65052839,298419431234,0), (65488500,56811578518,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 782795869199, [
  (119,252562825687,0), (16200,877076855999,0), (22680,67831719299,1), (38880,162112706099,0), (45360,411564483674,0), (61560,505845470474,1), 
  (68040,755297248049,0), (68159,238813515112,1), (84240,849578234849,0), (90720,40333098149,0), (106920,134614084949,0), (113400,384065862524,0), 
  (129600,478346849324,0), (136080,727798626899,0), (152280,822079613699,0), (158760,12834476999,1), (158879,926279043862,0), (174960,107115463799,0), 
  (181440,356567241374,1), (197640,450848228174,0), (204120,700300005749,0), (220320,794580992549,0), (226800,1044032770124,0), (226919,912529733287,1), 
  (243000,79616842649,0), (249480,329068620224,0), (265680,423349607024,0), (272160,672801384599,0), (288360,767082371399,0), (294840,1016534148974,0), 
  (311040,52118221499,1), (317520,301569999074,1), (317639,541298347762,0), (333720,395850985874,1), (340200,645302763449,1), (356400,739583750249,1), 
  (362880,989035527824,0), (379080,24619600349,0), (385560,274071377924,1), (385679,527549037187,0), (401760,368352364724,1), (408240,617804142299,0), 
  (424440,712085129099,1), (430920,961536906674,0), (447120,1055817893474,0), (453600,246572756774,0), (469800,340853743574,0), (476399,156317651662,1), 
  (492480,684586507949,0), (498960,934038285524,1), (515160,1028319272324,1), (521640,219074135624,1), (537840,313355122424,0), (544320,562806899999,1), 
  (544439,142568341087,1), (560520,657087886799,0), (583200,1000820651174,1), (605880,285856501274,1), (612360,535308278849,0), (628560,629589265649,0), 
  (635040,879041043224,1), (635159,830033869837,0), (651240,973322030024,1), (657720,164076893324,0), (673920,258357880124,0), (680400,507809657699,1), 
  (696600,602090644499,0), (703080,851542422074,1), (703199,816284559262,0), (719280,945823408874,1), (725760,136578272174,0), (741960,230859258974,0), 
  (748440,480311036549,0), (764640,574592023349,1), (771120,824043800924,1), (787320,918324787724,0), (793800,109079651024,0), (793919,445053173737,0), 
  (810000,203360637824,1), (816480,452812415399,1), (832680,547093402199,0), (839160,796545179774,0), (855360,890826166574,1), (861840,81581029874,1), 
  (861959,431303863162,0), (878040,175862016674,0), (884520,425313794249,0), (900720,519594781049,0), (907200,769046558624,1), (923400,863327545424,1), 
  (929880,54082408724,0), (946080,148363395524,0), (952560,397815173099,1), (952679,60072477637,0), (968760,492096159899,0), (991440,835828924274,0), 
  (997920,26583787574,0), (1014120,120864774374,0), (1020600,370316551949,1), (1020719,46323167062,0), (1036800,464597538749,1), (1043280,714049316324,0), 
  (1059480,808330303124,1), (1065960,1057782080699,1), (1082160,93366153224,0), (1088640,342817930799,0), (1104840,437098917599,1), (1111320,686550695174,1), 
  (1111439,733788695812,1), (1127520,780831681974,1), (1134000,1030283459549,0), (1150200,65867532074,1), (1156680,315319309649,0), (1172880,409600296449,0), 
  (1179360,659052074024,0), (1179479,720039385237,0), (1195560,753333060824,1), (1202040,1002784838399,1), (1218240,38368910924,0), (1224720,287820688499,1), 
  (1240920,382101675299,0), (1247400,631553452874,0), (1263600,725834439674,1), (1270080,975286217249,1), (1270199,348807999712,1), (1286280,10870289774,0), 
  (1292760,260322067349,0), (1308960,354603054149,0), (1315440,604054831724,0), (1331640,698335818524,1), (1338120,947787596099,1), (1338239,335058689137,1), 
  (1354320,1042068582899,1), (1360800,232823446199,1), (1377000,327104432999,0), (1383480,576556210574,0), (1399680,670837197374,0), (1406160,920288974949,1), 
  (1422360,1014569961749,1), (1428840,205324825049,0), (1428959,1022524217887,0), (1445040,299605811849,0), (1451520,549057589424,0), (1467720,643338576224,0), 
  (1474200,892790353799,0), (1490400,987071340599,0), (1496880,177826203899,1), (1496999,1008774907312,0), (1513080,272107190699,0), (1519560,521558968274,0), 
  (1535760,615839955074,1), (1542240,865291732649,1), (1558440,959572719449,1), (1564920,150327582749,1), (1581120,244608569549,1), (1587600,494060347124,1), 
  (1587719,637543521787,1), (1603800,588341333924,1), (1610280,837793111499,1), (1626480,932074098299,1), (1649160,217109948399,1), (1655640,466561725974,1), 
  (1655759,623794211212,1), (1671840,560842712774,0), (1694520,904575477149,0), (1701000,95330340449,1), (1717200,189611327249,0), (1746360,782795869199,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 141863867524, [
  (520139,109620547187,0), (656219,543750362537,0), (1020719,89809808162,0), (1466100,873456950899,0), (2041319,112206875162,1), (2211300,238917824524,0), 
  (2430000,556476238774,0), (2551500,253849202524,0), (2697419,588544496537,1), (3071639,165613214687,1), (3207719,599743030037,1), (3572219,145802475662,1), 
  (4592819,168199542662,1), (4762800,350903159524,0), (4981500,668461573774,1), (5205179,1043924862362,0), (5759219,655735697537,1), (6569100,19568771524,0), 
  (7314300,462888494524,1), (7533000,780446908774,0), (7654500,477819872524,1), (8174639,277598549687,1), (9120600,131554106524,1), (9195239,299995616687,1), 
  (9865800,574873829524,0), (10206000,589805207524,0), (10308179,78051347987,0), (10351919,756522499037,0), (11226719,313780478162,0), (11328779,100448414987,1), 
  (11672100,243539441524,1), (12636000,1004417578774,1), (12757500,701790542524,0), (12903419,812515166537,1), (13277639,389583884687,1), (14223600,355524776524,1), 
  (14298239,411980951687,1), (14798819,392170212662,1), (14968800,798844499524,0), (15187500,38544064399,1), (15309000,813775877524,0), (15411179,190036682987,0), 
  (15829139,445576552187,1), (16329719,425765813162,0), (16431779,212433749987,0), (16775100,467510111524,0), (16849739,467973619187,0), (17350319,448162880162,0), 
  (17739000,150529399399,0), (17860500,925761212524,1), (17962679,246029350487,0), (18006419,924500501537,1), (19326600,579495446524,1), (19901819,504155547662,1), 
  (20071800,1022815169524,1), (20290500,262514734399,1), (20412000,1037746547524,0), (20514179,302022017987,0), (20932139,557561887187,0), (21068219,991691702537,0), 
  (21534779,324419084987,0), (21952739,579958954187,1), (22453319,560148215162,0), (22842000,374500069399,0), (23109419,1036485836537,1), (23483639,613554554687,0), 
  (24429600,803466116524,1), (25174800,168926990149,0), (25393500,486485404399,0), (25515000,183858368149,0), (25617179,414007352987,1), (26035139,669547222187,0), 
  (26637779,436404419987,0), (26981100,915451451524,1), (27055739,691944289187,0), (27556319,672133550162,0), (27726300,280912325149,1), (28066500,295843703149,0), 
  (28586639,725539889687,0), (28722719,81810855662,0), (29087219,705729150662,1), (29532600,1027436786524,0), (29607239,747936956687,1), (30277800,392897660149,1), 
  (30496500,710456074399,1), (30618000,407829038149,1), (30720179,525992687987,1), (31274219,137803523162,1), (32084100,61563272149,1), (32158739,803929624187,1), 
  (32829300,504882995149,1), (33271679,581985355487,1), (33315419,182597657162,0), (34190219,817714485662,1), (34635600,173548607149,0), (35210819,840111552662,0), 
  (35380800,616868330149,1), (35599500,934426744399,0), (35823179,637978022987,0), (35866919,238590324662,0), (36241139,893517892187,0), (37762319,896104220162,0), 
  (37932300,728853665149,1), (38272500,743785043149,1), (38374679,693970690487,0), (38418419,294582992162,1), (38792639,949510559687,0), (38928719,305781525662,0), 
  (39293219,929699820662,0), (39395279,716367757487,0), (40483800,840839000149,0), (40702500,80538565024,0), (40824000,855770378149,0), (40969919,350575659662,1), 
  (41480219,361774193162,0), (41844719,985692488162,1), (41946779,772360424987,1), (42290100,509504612149,1), (43035300,952824335149,0), (43254000,192523900024,1), 
  (43375500,967755713149,1), (43521419,406568327162,1), (43895639,1061495894687,0), (44031719,417766860662,1), (44396219,1041685155662,1), (44841600,621489947149,0), 
  (44916239,6034112312,1), (45416819,1064082222662,0), (45805500,304509235024,1), (45927000,1882198774,0), (47049779,884345759987,1), (47393100,733475282149,1), 
  (48357000,416494570024,0), (48478500,113867533774,0), (48624419,518553662162,1), (48998639,95622380312,0), (49601279,940338427487,1), (50519819,98208708287,1), 
  (50908500,528479905024,0), (51030000,225852868774,1), (51132179,973934027987,0), (51175919,574546329662,1), (52050719,131804308787,1), (52496100,957445952149,1), 
  (52570739,174012114812,1), (53071319,154201375787,1), (53460000,640465240024,1), (53727419,630538997162,1), (54101639,207607715312,1), (54237719,641737530662,1), 
  (54602219,187796976287,1), (55047600,1069431287149,1), (55792800,434892160774,0), (56011500,752450575024,0), (56653139,263600382812,1), (56789219,697730198162,0), 
  (57153719,243789643787,1), (57255779,30457580612,0), (57673739,285997449812,1), (58344300,546877495774,0), (58563000,864435910024,1), (58684500,561808873774,0), 
  (58830419,742524332162,1), (59705219,299782311287,1), (59807279,86450248112,0), (60225239,341990117312,1), (60725819,322179378287,0), (60895800,658862830774,1), 
  (61892219,809715533162,0), (62702100,327528442774,1), (62776739,397982784812,0), (63447300,770848165774,0), (63666000,10547730649,1), (63787500,785779543774,0), 
  (64443719,865708200662,0), (64910279,198435583112,1), (65253600,439513777774,1), (66217500,122533065649,0), (66995219,921700868162,1), (67461779,254428250612,1), 
  (68550300,994818835774,0), (68992679,288023851112,1), (69036419,966495002162,0), (70013279,310420918112,0), (70356600,663484447774,0), (70431239,565960787312,0), 
  (71101800,28945321399,0), (71320500,346503735649,1), (71442000,43876699399,1), (71587919,1022487669662,0), (71962139,599556387812,1), (72908100,775469782774,0), 
  (73653300,140930656399,1), (73872000,458489070649,1), (74095679,400009186112,0), (74139419,621487787,1), (74513639,655549055312,1), (74649719,11820021287,0), 
  (75014219,635738316287,0), (75116279,422406253112,0), (75459600,887455117774,1), (76204800,252915991399,0), (76423500,570474405649,0), (76545000,267847369399,1), 
  (76690919,56614155287,0), (77065139,711541722812,1), (77565719,691730983787,0), (78011100,999440452774,1), (78975000,682459740649,0), (79616639,767534390312,1), 
  (80117219,747723651287,0), (80219279,534391588112,1), (81307800,476886661399,0), (81526500,794445075649,1), (81750179,567987188612,1), (82304219,179798023787,1), 
  (82668719,803716318787,0), (83114100,145552273399,0), (83188739,845924124812,1), (83859300,588871996399,1), (84078000,906430410649,0), (84199500,603803374399,0), 
  (84301679,623979856112,1), (84345419,224592157787,1), (84719639,879519725312,1), (84855719,235790691287,0), (85665600,257537608399,0), (86410800,700857331399,1), 
  (86629500,1018415745649,0), (87271139,935512392812,1), (87873779,702369590612,0), (88792319,938098720787,0), (89181000,52542231274,1), (89302500,827774044399,0), 
  (89404679,735965191112,1), (89822639,991505060312,1), (90768600,481508278399,0), (91343819,994091388287,0), (91513800,924828001399,1), (91732500,164527566274,0), 
  (91956179,791957858612,0), (91999919,392570160287,0), (92374139,1047497727812,0), (92874719,1027686988787,1), (93394739,1069894794812,1), (94284000,276512901274,0), 
  (94405500,1051744714399,0), (94507679,847950526112,0), (94925639,25631545937,1), (95061719,459761361287,0), (95426219,5820806912,1), (95528279,870347593112,0), 
  (95871600,705478948399,0), (95946239,48028612937,1), (96616800,70939822024,1), (96957000,85871200024,0), (97102919,504555495287,1), (97477139,81624213437,1), 
  (97613219,515754028787,0), (98423100,817464283399,1), (99168300,182925157024,0), (99387000,500483571274,0), (99508500,197856535024,0), (99610679,959935861112,1), 
  (100164719,571746696287,1), (101049239,160013947937,0), (101719800,294910492024,1), (101938500,612468906274,1), (102060000,309841870024,1), (102162179,1015928528612,1), 
  (102205919,616540830287,0), (103526100,1041434953399,0), (104490000,724454241274,1), (104757419,672533497787,0), (105632219,229791476912,1), (105734279,16459413737,0), 
  (106077600,75561439024,1), (106152239,271999282937,1), (106652819,252188543912,0), (106822800,518881162024,1), (107041500,836439576274,1), (107163000,533812540024,0), 
  (107265179,50055014237,0), (107683139,305594883437,1), (107819219,739724698787,1), (108183719,285784144412,1), (108629100,187546774024,0), (109593000,948424911274,1), 
  (109714500,645797875024,0), (109816679,106047681737,0), (110234639,361587550937,1), (110370719,795717366287,0), (110735219,341776811912,1), (111255239,383984617937,0), 
  (111755819,364173878912,1), (111925800,742851832024,0), (112144500,1060410246274,0), (112266000,757783210024,1), (112786139,417580218437,0), (112922219,851710033787,0), 
  (113286719,397769479412,0), (113388779,184437416237,1), (113732100,411517444024,0), (114477300,854837167024,1), (114696000,94536731899,0), (114817500,869768545024,1), 
  (114919679,218033016737,1), (115838219,453762146912,0), (116283600,523502779024,0), (117028800,966822502024,0), (117369000,981753880024,0), (117471179,274025684237,1), 
  (118025219,963695368787,1), (118835100,635488114024,1), (119410319,532151881412,1), (119580300,948987649,1), (119920500,15880365649,1), (120022679,330018351737,0), 
  (120066419,1008489502787,1), (120440639,585558220937,1), (121386600,747473449024,1), (121461239,607955287937,0), (121961819,588144548912,0), (122131800,112934322649,1), 
  (122350500,430492736899,0), (122472000,127865700649,1), (123492719,621740149412,0), (123938100,859458784024,1), (124012739,663947955437,1), (124902000,542478071899,1), 
  (125023500,239851035649,1), (125169419,42615988412,0), (125679719,53814521912,1), (126489600,971444119024,0), (127453500,654463406899,0), (127575000,351836370649,0), 
  (127677179,497996354237,1), (128231219,109807189412,0), (129786300,448890327649,1), (130005000,766448741899,0), (130228679,553989021737,1), (130272419,154601323412,0), 
  (130646639,809528890937,0), (130782719,165799856912,1), (131147219,789718151912,1), (131249279,576386088737,1), (132337800,560875662649,1), (132556500,878434076899,1), 
  (132780179,609981689237,0), (133198139,865521558437,1), (134144100,229541274649,1), (135108000,990419411899,0), (135229500,687792375649,1), (135885719,277785191912,1), 
  (136352279,688371423737,1), (136695600,341526609649,1), (136770239,943911292937,0), (137270819,924100553912,0), (137659500,24545897524,0), (137781000,799777710649,1), 
  (137883179,721967024237,1), (139247100,453511944649,0), (139321739,999903960437,1), (139992300,896831667649,0), (140332500,911763045649,1), (140434679,777959691737,1), 
  (141455279,800356758737,0), (141798600,565497279649,0), (142373819,1036085888912,0), (142762500,248516567524,0), (142884000,1023748380649,1), (143904719,1069681489412,1), 
  (144350100,677482614649,1), (144925319,14219707037,1), (145095300,42943488274,1), (145537679,889945026737,1), (146091719,501755861912,0), (146558279,912342093737,1), 
  (147646800,154928823274,1), (147865500,472487237524,1), (147987000,169860201274,1), (148089179,945937694237,1), (148132919,546549995912,1), (148507139,123618714062,0), 
  (149109779,968334761237,1), (149453100,901453284649,1), (149527739,146015781062,1), (150028319,126205042037,0), (150198300,266914158274,0), (150417000,584472572524,0), 
  (150538500,281845536274,0), (150684419,602542663412,0), (151058639,179611381562,0), (151194719,613741196912,1), (151559219,159800642537,1), (152004600,1013438619649,0), 
  (152079239,202008448562,1), (152579819,182197709537,1), (153192179,1057923029237,1), (153235919,658535330912,1), (154110719,215793310037,0), (154556100,47565105274,0), 
  (154630739,258001116062,0), (155301300,490884828274,0), (155641500,505816206274,0), (155743679,36056847362,1), (156297719,725726531912,1), (157182239,313993783562,0), 
  (157852800,602870163274,1), (158071500,920428577524,1), (158193000,617801541274,0), (158713139,347589384062,0), (159659100,271535775274,1), (160404300,714855498274,1), 
  (160744500,729786876274,0), (161264639,403582051562,1), (161400719,837711866912,1), (161765219,383771312537,1), (162210600,383521110274,0), (163174500,66540398149,0), 
  (164316719,439763980037,0), (164762100,495506445274,1), (165507300,938826168274,1), (165726000,178525733149,1), (165949679,260027517362,0), (165993419,938498668412,0), 
  (166868219,495756647537,0), (167313600,607491780274,0), (167388239,537964453562,1), (168058800,1050811503274,1), (168277500,290511068149,0), (168501179,316020184862,0), 
  (168544919,994491335912,0), (169055219,1005689869412,0), (169419719,551749315037,1), (169865100,719477115274,0), (170440319,574146382037,0), (170829000,402496403149,0), 
  (170950500,99869366899,1), (171052679,372012852362,1), (171606719,1061682536912,1), (171971219,607741982537,0), (172073279,394409919362,0), (172416600,831462450274,0), 
  (173380500,514481738149,1), (173502000,211854701899,0), (173647919,28617821537,0), (174022139,683545389062,0), (174158219,39816355037,0), (174968100,943447785274,1), 
  (175543319,686131717037,0), (177176279,506395254362,1), (177519600,1055433120274,0), (177594239,761935123562,1), (178264800,420893993899,1), (178483500,738452408149,0), 
  (178605000,435825371899,0), (178707179,539990854862,1), (179261219,151801690037,1), (180071100,89559605899,0), (180646319,798117052037,0), (181035000,850437743149,0), 
  (181156500,547810706899,0), (181258679,595983522362,0), (181302419,196595824037,0), (181676639,851523391562,1), (181812719,207794357537,1), (182622600,201544940899,1), 
  (182697239,873920458562,1), (183367800,644864663899,1), (183708000,659796041899,1), (183810179,651976189862,0), (183853919,252588491537,1), (184228139,907516059062,1), 
  (184728719,887705320037,1), (184830779,674373256862,1), (185174100,313530275899,1), (185248739,929913126062,0), (185749319,910102387037,1), (185919300,756849998899,0), 
  (186138000,1074408413149,1), (186259500,771781376899,1), (186361679,707968857362,1), (186779639,963508726562,0), (187280219,943697987537,1), (187382279,730365924362,1), 
  (187725600,425515610899,1), (188300819,966095054537,0), (188470800,868835333899,1), (188689500,108534898774,0), (188811000,883766711899,1), (188956919,364573826537,1), 
  (189331139,1019501394062,0), (189467219,375772360037,1), (189933779,786358591862,0), (190277100,537500945899,1), (190852319,1022087722037,0), (191022300,980820668899,1), 
  (191362500,995752046899,1), (191882639,1075494061562,1), (192903239,20032279187,0), (193573800,14947154524,0), (193792500,332505568774,0), (193914000,29878532524,1), 
  (195036779,898343926862,1), (195380100,761471615899,1), (195454739,76024946687,1), (196465500,141863867524,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 935300672776, [
  (2357759,2542199439938,0), (2381400,2137276601776,0), (3402119,3021333732113,0), (6365520,2136198224476,0), (8505119,1075588536488,0), (8958600,67725396901,0), 
  (11777519,1901435943488,1), (12247319,2019998194988,1), (12564839,1453414613963,0), (13608119,2363419888988,0), (13721400,2471677254901,1), (16880519,3189267295988,0), 
  (17225460,360007121251,1), (17350319,74252999363,1), (17667839,2741245966463,0), (20241900,1451366424901,1), (20797560,2162971014751,0), (22770839,795500770838,0), 
  (26819100,2615391768151,0), (27556319,2649915704363,0), (27798120,19675392976,0), (27873839,2083332123338,0), (30934559,53325369563,1), (31581900,1785767078026,0), 
  (32466539,8803792463,1), (35085960,2907673492501,1), (35721000,2797056867151,0), (36037559,1341156722063,0), (37569539,1296635144963,0), (37762319,1992001861238,1), 
  (38079839,1425418280213,0), (38102400,765456248026,1), (38658060,1477060837876,0), (39844019,2517355285988,0), (40630259,2500204939313,1), (41140559,2628988074563,0), 
  (42865319,46256665613,0), (43182839,2713249632713,0), (44947019,571610090363,1), (45658620,2567341764226,0), (49442400,1099856901151,1), (50220119,1902369154613,0), 
  (51880619,2321425388363,0), (52878539,1926552654338,0), (52946460,2221763315626,1), (55153019,3147272795363,1), (55323119,3190200507113,0), (56518560,791150661001,1), 
  (59947020,78467693851,1), (60426119,1244455311488,1), (63519120,1881431587351,0), (65359019,2489358952238,0), (65529119,2532286663988,0), (66146339,2041337622713,1), 
  (71249339,95592427088,1), (71442000,1425236513401,0), (73823400,2627212442401,0), (74379060,105240484126,0), (76352339,1383423779588,1), (77807520,2626134065101,1), 
  (79413059,2586993573938,1), (80400600,557661237526,0), (80945039,2542471996838,1), (81137819,4262164988,0), (81379620,1195521410476,0), (85163400,2961613095526,0), 
  (89108759,1800296595563,1), (91151039,1884558153713,1), (91683900,1941302265526,0), (93425519,3105278294738,1), (94211759,3088127948063,0), (98261100,3105327608776,1), 
  (98528519,1159533099113,1), (99314759,1142382752438,0), (99825059,1271165887688,1), (100359119,1621517044613,0), (103023900,2275702918651,0), (103631519,2447364451613,1), 
  (103801619,2490292163363,0), (104417759,2430214104938,1), (106460039,2514475663088,1), (106527960,164032785001,1), (107163000,53416159651,0), (108734519,501619255988,1), 
  (108904619,544546967738,1), (109544400,1255392088651,0), (110100060,1966996678501,0), (110565119,963603201488,1), (113528520,1254313711351,1), (113837519,1789450608488,0), 
  (114007619,1832378320238,0), (116121600,2419417431901,1), (117100620,3057277604851,0), (119110619,3120209672738,0), (119410319,3195844212488,0), (120884400,1589792741776,0), 
  (122788559,599253877688,0), (124388460,2711699156251,1), (125023500,2601082530901,0), (127960560,1281086501626,1), (131389020,568403534476,1), (132994559,3174916582688,1), 
  (133982100,1733507255026,0), (134719319,592185173738,0), (134961120,2371367427976,0), (138097559,1229171387063,1), (138744900,903882564901,0), (139629539,1184649809963,0), 
  (139822319,1880016526238,1), (142248960,2025788979376,0), (142690259,2388219604313,0), (144925319,3167847878738,0), (145242839,2601264297713,0), (145265400,3117148283026,0), 
  (145821060,595176324751,0), (147007019,459624755363,1), (147177119,502552467113,1), (148837619,921608700863,1), (149249520,3116069905726,1), (151842600,1047597078151,0), 
  (152821620,1685457251101,0), (152896259,1730305761188,1), (153406559,1859088896438,0), (154938539,1814567319338,1), (156605400,217972388026,0), (157383119,3078215172113,1), 
  (160744500,1229262177151,0), (162316019,1089542264738,1), (163125900,2431238106151,0), (163681560,3142842696001,0), (164146619,1551526210238,0), (167110020,2430159728851,0), 
  (169249619,2839357562738,1), (169703100,361686901276,1), (170682120,999547074226,0), (173309339,3217183640213,1), (174352619,893612367113,1), (174465900,2765638759276,0), 
  (176370059,1187176886438,1), (178412339,1271438444588,1), (178605000,543352000276,0), (180986400,1745327929276,0), (181542060,2456932519126,0), (184970520,1744249551976,1), 
  (186576059,529263043313,1), (187563600,2909353272526,0), (188108039,484741466213,0), (188300819,1180108182488,0), (188542620,313636897351,0), (191168759,1688311260563,0), 
  (191679059,1817094395813,0), (192326400,2079728582401,0), (193403819,2467939534988,1), (193721339,1901355953963,1), (195830460,3201634996876,0), (196465500,3091018371526,1), 
  (198314039,3060404171213,1), (198506819,522194339363,0), (198824339,3189187306463,0), (198846900,1059417752401,0), (200588519,1047547764113,1), (201885059,1159180552688,0), 
  (203927339,1243442110838,0), (205861619,2378306828363,1), (206477759,2318228769938,0), (206988059,2447011905188,1), (210186900,1393818405526,1), (211580759,372483574313,0), 
  (212625119,851617866488,0), (213690960,2515724820001,1), (214326000,2405108194651,0), (215897519,1677465273488,0), (216067619,1720392985238,1), (216683759,1660314926813,0), 
  (216707400,373507575526,0), (217263060,1085112165376,1), (217728119,2139449218988,1), (220691520,372429198226,0), (221000519,2965296625988,0), (221170619,3008224337738,0), 
  (222831119,193704023363,0), (223284600,1537532918776,0), (224263620,2175393091726,0), (226273619,1062479142113,0), (226573319,1138113681863,1), (226890839,571530100838,1), 
  (227934119,1481535375863,0), (228047400,707908228651,1), (229951559,1775099895188,1), (231551460,1829814643126,1), (234567900,2921173946776,1), (235123560,399201988501,1), 
  (236779319,480199838738,0), (238552020,2920095569476,0), (240157559,1117186052063,1), (241145100,851622741901,1), (245260559,2405017404563,1), (245907900,21998051776,0), 
  (246792539,2360495827463,0), (246985319,3055862543738,1), (247302839,2489278962713,0), (249411960,1143904466251,0), (249853259,330489073688,1), (250047000,1033287840901,0), 
  (250363559,459272208938,0), (251895539,414750631838,0), (252405839,543533767088,0), (252428400,2235263769901,1), (254340119,1678398484613,1), (255466559,1747103561438,1), 
  (256000619,2097454718363,0), (256412520,2234185392601,1), (256998539,1702581984338,0), (257191319,2397948700613,1), (257508839,1831365119588,1), (259005600,165712565026,1), 
  (259443119,2966229837113,1), (259984620,803572737976,0), (263768400,2569664423026,1), (264546119,1020484641488,1), (265162259,960406583063,1), (267272460,457994289376,0), 
  (267907500,347377664026,1), (270844560,2260958182876,1), (274273020,1548275215726,0), (274752119,362570798363,0), (280472339,1159453109588,1), (281515619,2069458384613,0), 
  (281628900,1883754246151,1), (283533059,2363022903938,0), (285257819,3013868043113,0), (288149400,863443416151,1), (288705060,1575048006001,0), (290360819,1068122847488,0), 
  (290678339,501539266463,1), (292133520,862365038851,1), (293739059,1705109060813,1), (294726600,2027468759401,0), (295705620,2665328932351,1), (295781339,1789370618963,0), 
  (298842059,2992940413313,1), (299489400,1197844069276,0), (300374039,2948418836213,1), (300884339,3077201971463,0), (302993460,2319750483751,1), (303434759,918412082438,0), 
  (303628500,2209133858401,0), (305477039,1002673640588,1), (305669819,1698040356863,1), (305987339,1131456775838,0), (306009900,177533239276,1), (306565560,889137829126,1), 
  (308537759,2206243434938,0), (309048059,2335026570188,1), (310580039,2290504993088,0), (311090339,2419288128338,1), (312587100,1341558582526,1), (312854519,277648585988,1), 
  (313566120,1979418755476,1), (313640759,260498239313,1), (314151059,389281374563,1), (314685119,739632531488,1), (317349900,511933892401,0), (318127619,1608407650238,1), 
  (320786039,1632591149963,0), (320853960,1633840306876,0), (321489000,1523223681526,1), (323230619,2896239002738,1), (323870400,2725199610526,0), (324426060,203227652251,1), 
  (327854520,2724121233226,1), (328163519,907566095363,0), (328333619,950493807113,0), (331426620,1293508578601,0), (333266519,2195397447863,1), (334053839,1747376118338,0), 
  (335097119,2657381393363,0), (335210400,3059600263651,0), (337114559,2950945912688,0), (338714460,947930130001,1), (338839319,368214503738,0), (341730900,2039289433651,1), 
  (342217559,1005200717063,1), (342286560,2750894023501,1), (345715020,2038211056351,0), (348852539,2248510492463,0), (349045319,2943877208738,0), (349287120,607598401726,1), 
  (349362839,2377293627713,1), (351913259,218503738688,1), (353955539,302765296838,0), (354148319,998132013113,0), (354465839,431548432088,0), (356574960,262019953126,1), 
  (357210000,151403327776,0), (359058539,1590596649338,1), (359568839,1719379784588,1), (359591400,1353379256776,0), (360147060,2064983846626,0), (361333019,2811316790363,0), 
  (362629559,2922949578938,1), (363163619,39724187738,1), (364671839,3007211137088,0), (366168600,2517404600026,1), (367147620,3155264772976,0), (367222259,848421248063,0), 
  (368266619,1327555540238,0), (369264539,932682806213,1), (370931400,1687779909901,0), (371709119,2196330658988,1), (373369619,2615386892738,1), (374435460,2809686324376,0), 
  (376642019,207657751613,0), (376812119,250585463363,0), (377428259,190507404938,0), (377451900,667469079901,1), (378472619,669641697113,0), (381436020,666390702601,0), 
  (384029100,1831494423151,0), (385008120,2469354596101,1), (386848019,2783320456613,0), (387018119,2826248168363,0), (387635339,2335299127088,0), (388678619,11727853988,1), 
  (388791900,1001869733026,0), (390696059,305292373313,1), (392295960,2123776147501,1), (392738339,389553931463,0), (392931000,2013159522151,1), (395312400,3215135451151,1), 
  (395868060,693163492876,1), (397841339,1677385283963,0), (399296520,3214057073851,1), (405494759,806426747438,1), (406005059,935209882688,0), (406652400,315959556151,1), 
  (407729819,1586055021863,1), (410791500,1327249345276,1), (411108059,2223041235188,0), (415084619,208590962738,0), (415700759,148512904313,0), (416211059,277296039563,0), 
  (416745119,627647196488,0), (417157020,2528146896976,1), (418253339,361557597713,0), (419750100,459674069401,1), (420187619,1496422315238,1), (420729120,1097534242351,0), 
  (420803759,1436344256813,1), (421314059,1565127392063,1), (422846039,1520605814963,0), (424512900,2863625927401,1), (427949039,2808437167463,0), (428016960,751955793751,0), 
  (428652000,641339168401,1), (430223519,795580760363,0), (430393619,838508472113,0), (431009759,778430413688,1), (431033400,1843315097401,0), (431589060,2554919687251,1), 
  (435017520,1842236720101,1), (435326519,2083412112863,0), (437610600,3007340440651,0), (440599619,180594628988,1), (440899319,256229168738,0), (442260119,599650862738,0), 
  (442373400,2177715750526,1), (444277559,893215382063,0), (445532519,1425498269738,1), (445877460,66045616876,0), (446319839,977476940213,0), (449380559,2181046734563,0), 
  (449449560,1869009510376,1), (451105319,2831891873738,1), (451422839,2265308292713,0), (452878020,1156326543226,1), (454483559,235301538938,0), (455471100,2321430263776,1), 
  (456450120,2959290436726,1), (456525839,319563097088,0), (459076259,1394349756188,1), (459586559,1523132891438,1), (463737960,2613711988126,1), (464179259,2682181108688,1), 
  (466221539,2766442666838,0), (466754400,471494743651,0), (468666119,796513971488,1), (470326619,1215570205238,1), (473331600,1635520086901,0), (473599019,2041417612238,1), 
  (475429619,2503401557738,1), (476427539,2108528823713,1), (478094400,805895396776,1), (478702019,95672416613,1), (478872119,138600128363,1), (479488259,78522069938,1), 
  (480532619,557656362113,1), (481530539,162783628088,1), (481598460,1927801811251,0), (482233500,1817185185901,1), (483805019,1383503769113,0), (483975119,1426431480863,1), 
  (485170560,497189156626,0), (485635619,1845487714613,0), (488599020,3018082737601,0), (488908019,2671335121613,0), (489078119,2714262833363,0), (490738619,3133319067113,1), 
  (491192100,949609910026,0), (492171120,1587470082976,0), (494011019,725589925988,1), (494798339,277568596463,1), (497859059,1481138390813,0), (499901339,1565399948963,1), 
  (500094000,1131275009026,0), (502475400,2333250938026,0), (509052600,263699733151,0), (509789819,1474069686863,0), (510031620,901559906101,0), (510107339,907486105838,1), 
  (512657759,1982272764938,0), (513815400,2667651591151,0), (514700039,2066534323088,0), (517760759,36527569313,0), (517954500,445364832151,0), (519995819,816155843738,1), 
  (522247619,1384436980238,0), (523374059,1453142057063,0), (523908119,1803493213988,1), (524320020,1646262383851,1), (525098819,2103987196238,0), (527350619,2672268332738,0), 
  (527892120,215649729226,0), (528477059,2740973409563,1), (529011119,3091324566488,1), (530009039,2696451832463,0), (531675900,1981741414276,1), (532283519,683595425363,0), 
  (532453619,726523137113,0), (534114119,1145579370863,1), (535112039,750706636838,1), (535179960,3103647828751,0), (535815000,2993031203401,0), (537386519,1971426777863,1), 
  (537556619,2014354489613,0), (538172759,1954276431188,0), (538196400,961430584276,1), (538752060,1673035174126,1), (542180520,960352206976,0), (542489519,25681582238,1), 
  (544320119,487665527738,1), (544773600,2125455927526,0), (545752620,2763316100476,0), (549423119,1775496880238,0), (549536400,1295831237401,1), (552695519,2601344287238,1), 
  (553040460,2417737651876,0), (553675500,2307121026526,0), (556056900,275520407401,0), (556612560,987124997251,1), (560041020,274442030101,1), (561646559,1411147556438,0), 
  (562634100,1439545750651,1), (566749559,2698978908938,0), (567396900,609921060526,1), (568281539,2654457331838,0), (568791839,2783240467088,1), (570900960,1731827475001,1), 
  (571342259,624450578063,1), (573577319,1404078852488,0), (573917400,2823186778651,0), (574473060,301214820376,1), (576445259,1912281930563,1), (577489619,2391416222738,1), 
  (577901520,2822108401351,0), (580494600,753635573776,1), (580932119,26614793363,1), (581473620,1391495746726,1), (585257400,3157587431776,0), (585865019,1271518434113,1), 
  (586035119,1314446145863,1), (586651259,1254368087438,1), (588761460,1045917298126,1), (589396500,935300672776,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 91891440349, [
  (2340900,3046926686974,0), (3799019,2486696042762,0), (4378320,2513586160024,0), (4581360,2120194713499,1), (5103000,3087499151599,1), (7064939,2281202953037,1), 
  (7443900,2808957850099,1), (10206000,2849530314724,1), (12546900,2570989013224,0), (13324619,1617876485387,1), (15604920,696624099649,1), (15679559,2364175791062,0), 
  (17649900,2333020176349,1), (17781239,2516372156537,0), (18540900,2137490226349,0), (18840600,1307421149974,0), (19687320,1799679649399,1), (20412000,2373592640974,1), 
  (21659519,2878644715262,1), (22752900,2095051339474,0), (24790320,1561710812524,1), (24925439,2673151625537,1), (25004819,591033177512,0), (25810920,220686425899,0), 
  (28565460,1325098834999,1), (29046600,831483476224,0), (29893320,1323741975649,0), (30913920,3216294137149,0), (31185119,2009825157887,0), (33540059,2756124463562,1), 
  (33849900,1423583715724,0), (34149600,593514639349,1), (34996320,1085773138774,1), (35641739,2908320829037,1), (38952900,1185614878849,1), (39520019,37016839637,1), 
  (42785939,3065100298037,0), (43874460,611192324374,1), (44055900,947646041974,1), (44256359,2991293667062,0), (47628119,2165360345387,1), (48977460,373223487499,1), 
  (49045619,2401773830387,1), (50819400,2403011010724,1), (51400559,3148073136062,0), (53059860,1476279037249,0), (53502239,66692953412,1), (54080460,135254650624,0), 
  (55922400,2165042173849,1), (57380519,428965512137,0), (57959820,1631701646899,1), (58162860,1238310200374,1), (58684500,2205614638474,1), (60646439,223472422412,0), 
  (60725819,1374930522512,0), (61025400,1927073336974,1), (62116859,149665791437,1), (63062820,1393732810024,1), (65488619,2557309017887,1), (66128400,1689104500099,1), 
  (66906119,2793722502887,0), (68165820,1155763973149,0), (68890500,1729676964724,1), (69186420,3048316134649,0), (69261059,306445260437,0), (71362739,458641625912,1), 
  (72122400,1255605713224,1), (73268820,917795136274,0), (77225400,1017636876349,0), (79392420,2572378460899,1), (79977359,541614463937,1), (82628100,3183175511224,1), 
  (83349119,2949257690387,1), (84766619,3185671175387,1), (86229360,1546269871624,1), (87121559,698393932937,1), (87731100,2945206674349,1), (89223239,850590298412,1), 
  (91332360,1308301034749,1), (92352960,3200853196249,1), (93101519,1212862857137,1), (96435360,1070332197874,1), (96446819,2158827867512,1), (97455960,2962884359374,0), 
  (97837859,933563136437,1), (97937100,2469269000599,1), (101209619,107629814762,1), (102558960,2724915522499,0), (104400900,1521126497599,1), (104982059,1090342605437,0), 
  (106641360,594394524124,1), (109503900,1283157660724,0), (110962019,1604811529637,0), (111541320,749817133774,0), (112266000,1323730125349,0), (112561920,2642369295274,0), 
  (114227939,1399318439912,0), (114307319,2550776540012,0), (117369000,1085761288474,1), (117664920,2404400458399,0), (119070119,499578487262,1), (120487619,735991972262,1), 
  (121747320,273879460024,1), (122842559,1482291277937,1), (124812900,569251150099,1), (124944239,1634487643412,0), (125703900,373721200099,0), (127575000,609823614724,1), 
  (127870920,1928462784649,1), (128822519,1996760202137,1), (130806900,135752363224,0), (131106600,2539259834974,1), (131953320,3031518334399,1), (132088439,1791267112412,1), 
  (132167819,2942725212512,0), (132678000,371854777849,1), (132973920,1690493947774,1), (134707860,902354195374,0), (136930619,891527159762,0), (138076920,1452525110899,0), 
  (138348119,1127940644762,1), (140703059,1874239950437,0), (140831460,2556937519999,0), (142159320,2555580660649,1), (142804739,2026436315912,1), (146115900,2655422400724,0), 
  (150016860,188447684749,0), (150028319,101097336887,0), (151218900,2417453563849,1), (151419359,2109409153937,1), (154791119,1283475832262,1), (156140460,1843031009374,1), 
  (156208619,1519889317262,0), (160222860,2946086559124,0), (160665239,2418384988412,1), (163085400,401273147599,1), (165122820,3101509168774,1), (165325860,2708117722249,0), 
  (167809439,2575164457412,1), (167888819,493046009387,0), (168188400,163304310724,0), (169279859,2501357826437,0), (170225820,2863540331899,1), (170950500,203876775349,0), 
  (171246420,1522515945274,1), (172651619,1675424504762,0), (174069119,1911837989762,1), (175328820,2625571495024,1), (176424059,2658137295437,1), (178525739,2810333660912,0), 
  (179285400,2725413235099,0), (179585100,1895344158724,0), (180431820,2387602658149,0), (181452420,1046578271524,0), (182404019,3172606219637,0), (183497400,2682974348224,0), 
  (184688100,1657375321849,1), (185669939,2967113129912,1), (185749319,884994681887,1), (187140359,2893306498937,1), (189491400,2249475561349,0), (189791100,1419406484974,1), 
  (190512119,2067373177262,1), (191362500,2485577975974,1), (191658420,570640597774,0), (191929619,2303786662262,0), (193392360,3016077393499,0), (194594400,2011506724474,1), 
  (194894100,1181437648099,0), (195740820,1673696147524,1), (196386239,3202282333412,0), (200264519,330978344012,0), (203609819,1276943354387,0), (205000859,51678623312,1), 
  (205100100,705499974349,1), (208372619,2459321849762,1), (209790119,2695735334762,1), (212145059,208458092312,0), (214326000,3031506484099,1), (218907360,1826233209124,1), 
  (219429000,2793537647224,1), (219724920,878600269024,1), (221390939,517433926787,1), (221470319,1668892026887,0), (223807320,1981655818774,1), (226233119,2851270522262,0), 
  (226872900,2277027508849,0), (227650619,3087684007262,0), (228063600,1251428482474,0), (229635000,2317599973474,1), (232107239,752603130287,0), (232866900,1843528721974,1), 
  (233166600,1013459645599,0), (235985519,1114875689012,1), (237078900,1801089835099,0), (239116320,1267749308149,0), (239251439,909382599287,1), (239330819,2060840699387,1), 
  (240136920,3160301469649,0), (240721859,835575968312,0), (241870860,2372161717249,1), (243072900,1367591048224,1), (243372600,537521971849,0), (244944000,1603693462849,0), 
  (245511119,246056131637,0), (246973860,2134192880374,1), (247866059,992355437312,1), (252076860,1896224043499,1), (253097460,555199656874,1), (257111939,1301331271787,0), 
  (257179860,1658255206624,1), (257191319,2452789371887,0), (258200460,317230819999,1), (258381900,653684537599,1), (258582359,1227524640812,1), (261954119,401591319137,1), 
  (262282860,1420286369749,1), (265145400,2109049506349,1), (265726559,1384304109812,0), (267385860,1182317532874,1), (267828239,1536500475287,0), (271706519,1898773034012,0), 
  (272488860,944348695999,0), (273010500,1911653134099,1), (273306420,3230292304024,1), (274972439,1693279944287,1), (275051819,2844738044387,0), (275351400,1633111832599,1), 
  (277388820,1099771305649,1), (278113500,1673684297224,1), (280454400,1395142995724,0), (281232119,1029953476637,1), (283512420,2754354630274,1), (283587059,1776252782312,0), 
  (285688739,1928449147787,0), (286448400,961644208849,0), (287594820,623833631899,1), (292697820,385864795024,0), (292832939,2085228616787,0), (294303359,2011421985812,1), 
  (295452360,1490277204124,0), (296472960,149252817499,1), (297675119,1185488664137,0), (298525500,721808949724,0), (299092619,1421902149137,0), (301447559,2168201454812,0), 
  (301575960,3144860528749,0), (301757400,247737698224,0), (302903820,3143503669399,1), (303549239,2320397820287,1), (307427519,2682670379012,1), (310693439,2477177289287,0), 
  (311963400,3005376572599,0), (312163859,2403370658312,0), (315535619,1577437336637,1), (315864360,538401856624,0), (316884960,2430954018124,1), (316953119,1813850821637,0), 
  (319308059,2560150127312,1), (320967360,300433019749,1), (321987960,2192985181249,1), (325288019,3074619051512,0), (325867320,455855629399,0), (326887920,2348407790899,0), 
  (328553939,2869125961787,0), (328932900,751227319474,1), (330024359,2795319330812,1), (330970320,217886792524,1), (331990920,2110438954024,1), (333396119,1969386009137,0), 
  (334035900,513258482599,0), (334813619,2205799494137,1), (336798000,553830947224,1), (337093920,1872470117149,1), (337168559,2952098799812,1), (339138900,275289645724,1), 
  (339270239,3104295165287,0), (340029900,79759695724,0), (345132900,3075367406974,0), (345432600,2245298330599,1), (346414439,27498086162,0), (347004000,77893273474,0), 
  (347884859,3187268003312,0), (349033860,608392690999,1), (350054460,2500944852499,1), (350535600,2007329493724,0), (351256619,2361334681637,0), (351382320,2499587993149,0), 
  (352402920,1158563606524,1), (355638600,1769360656849,1), (356485320,2261619156274,1), (360741600,1531391819974,0), (361009019,624939848387,1), (364354319,1570904858762,1), 
  (365363460,1787038341874,0), (365745359,345640127687,1), (365844600,1293422983099,0), (370466460,1549069504999,1), (370534619,2989696839137,1), (372889559,502419596687,0), 
  (374991239,654615962162,0), (378869519,1016888520887,1), (379448820,2807547664399,0), (379651860,2414156217874,1), (380173500,147884107849,1), (380469420,1466523277774,0), 
  (382214819,1962853531262,1), (382514400,3102919354474,0), (385572420,1228554440899,1), (386977619,3145232026637,1), (387617400,2864950517599,1), (388395119,148068963512,1), 
  (388808100,1839351491224,1), (390379500,2905522982224,0), (390750059,894368269187,1), (393911100,1601382654349,0), (394757820,2093641153774,1), (395778420,752616767149,1), 
  (396730019,1408837193387,0), (399014100,1363413817474,0), (399995939,1203344103662,1), (401466359,1129537472687,1), (402615360,2960084725999,1), (403817400,1955514056974,1), 
  (404117100,1125444980599,0), (406255619,540017636012,0), (407718360,2722115889124,0), (408610559,1286316941687,0), (408920400,1717545220099,0), (410066820,1379734643149,0), 
  (410712239,1438513307162,0), (412821360,2484147052249,0), (417856439,1595292776162,0), (417935819,2746750876262,1), (419326859,1521486145187,1), (422698619,695552823512,1), 
  (423027360,2008209378499,0), (424116119,931966308512,1), (428130360,1770240541624,0), (428572739,1830461979662,1), (430992900,2459003678224,1), (432451019,2192734538387,1), 
  (435716939,1987241448662,0), (437187359,1913434817687,0), (439153920,346669927774,0), (440559119,1087501496012,1), (441198900,1983066004474,0), (441976619,1323914981012,1), 
  (443961000,2023638469099,0), (444256920,108701090899,1), (446433239,2222410652162,0), (447192900,1549567217599,0), (448339320,1211756640649,0), (450311519,2584683210887,0), 
  (451404900,1507128330724,0), (452595600,481529304349,1), (453442320,973787803774,0), (453656819,297071673137,1), (454462920,2866339965274,1), (455047859,2305383490187,1), 
  (457217460,737175826249,0), (457398900,1073629543849,0), (457698600,243560467474,1), (458419619,1479450168512,1), (462192059,2462162959187,1), (462320460,499206989374,1), 
  (463648320,497850130024,0), (464293739,2614359324662,1), (466402860,1602262539124,1), (467604900,597691870099,1), (467904600,3001199341849,1), (468172019,2976631883387,1), 
  (471505860,1364293702249,1), (471517319,689020345637,1), (472526460,23269315624,1), (472707900,359723033224,1), (472908359,2697332162687,0), (476608860,1126324865374,1), 
  (477697619,2107812326012,1), (479471400,1815088001974,0), (480052559,2854111631687,0), (482154239,3006307997162,1), (486032519,135004007762,1), (486814860,650387191624,0), 
  (489298439,3163087466162,0), (489377819,1080969018137,1), (489677400,1339150328224,1), (490768859,3089280835187,0), (491714820,805809801274,0), (494140619,2263347513512,0), 
  (494780400,1101181491349,1), (495558119,2499760998512,1), (495971100,75582464974,1), (497838420,2460393125899,0), (497913059,12483756062,1), (499883400,863212654474,1), 
  (500014739,164680121537,1), (501074100,3071190176224,1), (501920820,329872127524,1), (502941420,2222424289024,1), (503893019,526952680262,1), (505877400,429713867599,1), 
  (506177100,2833221339349,1), (507023820,91903290649,0), (507158939,321459590537,0), (508044420,1984455452149,1), (508629359,247652959562,0), (510798960,3088867861249,1), 
  (510980400,191745030724,0), (512001119,2655296186012,1), (512851500,427847445349,0), (513147420,1746486615274,0), (513418619,2891709671012,1), (514881360,958346862874,1), 
  (515901960,2850899024374,1), (516083400,3187352741974,1), (519984360,720378025999,0), (521186400,2949383905099,0), (521486100,2119314828724,0), (521753519,918901352762,0), 
  (525098819,1864866363137,0), (526107960,2374961350624,0), (526289400,2711415068224,1), (526489859,639601632062,0), (526589100,1881345991849,1), (529861619,3047244858512,1), 
  (530190360,244440352249,1), (531210960,2136992513749,0), (531279119,50081795387,0), (533634059,796381101062,0), (535815000,973775953474,0), (536313960,1899023676874,1), 
  (538155900,695234651974,1), (539614019,1310850025262,0), (540396360,3002079226624,1), (542879939,1105356935537,1), (543258900,457265815099,0), (545296320,3157501836274,1), 
  (546021000,497838279724,0), (547722119,205616982887,0), (548361900,219296978224,1), (549139619,442030467887,0), (551124000,259869442849,0), (553464900,3214904689474,0), 
  (553596239,1340526139037,0), (555502320,2681564162524,1), (556227000,21900605974,1), (556522920,1340539775899,1), (557474519,1702798697762,0), (558567900,2976935852599,0), 
  (559458900,2781405902599,0), (560605320,2443595325649,0), (560740439,1497305608037,1), (560819819,2648763708137,0), (561330000,3017508317224,1), (561625920,1102570939024,1), 
  (562210859,1423498977062,0), (563359860,314431186624,0), (564380460,2206983348124,1), (564561900,2543437065724,0), (564861600,1713367989349,1), (565582619,597565655387,1), 
  (567000119,833979140387,0), (568462860,76462349749,0), (569355059,1580278446062,1), (569483460,1969014511249,1), (570811320,1967657651899,0), (571456739,1732474811537,1), 
  (574767900,2067499391974,0), (575067600,1237430315599,1), (575335019,2094747370262,0), (578600939,1889254280537,0), (578668860,2834101224124,1), (578680319,3040712380637,0), 
  (579689460,1493076837499,0), (579870900,1829530555099,1), (580071359,1815447649562,1), (580170600,999461478724,1), (583443119,989514327887,0), (584792460,1255108000624,0), 
  (584860619,1225927812887,0), (586634400,51318975724,1), (589317239,2124423484037,1), (589396500,91891440349,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 12954455616499, [
  (86940,11902498560349,1), (551819,7821792116837,0), (1355400,13786731811249,1), (1587600,10803092902999,0), (1979100,12941553602374,0), (2468340,8675454490099,0), 
  (2891819,4012167548087,0), (3103319,13099101028712,1), (3402000,8344392658999,0), (4592819,2859651808712,1), (4804319,11946585289337,1), (4899780,4001626055824,0), 
  (5024819,3234195353087,0), (5189940,4987404124099,0), (5654819,4364244898712,0), (6458400,6871637374999,0), (6690600,3887998466749,0), (6725819,2081679613712,1), 
  (7082100,6026459166124,0), (7281180,774581985574,1), (7355819,3211729159337,0), (7576319,8511504264962,1), (7654500,2581813962124,0), (8426819,929163874337,0), 
  (8561819,170448416837,0), (9277319,7358988525587,0), (9412319,6600273068087,1), (9442440,13236990469099,0), (9860400,2261574417499,0), (10292940,12084474729724,1), 
  (10710900,1109058678124,0), (10943100,12137584811749,1), (11334600,263880469249,0), (12112319,5438128959962,0), (12962819,11867953611212,0), (14137319,8069562139337,0), 
  (14545440,6321896032849,1), (14663819,10715437871837,1), (14963400,9358645023124,1), (15838319,6917046399962,1), (16046100,5222490375499,1), (16636680,2109073894324,1), 
  (16688819,13346871051212,0), (17539319,5764530660587,1), (17947440,1711833075349,0), (18389819,12194355311837,1), (18412319,2726459374337,0), (18507780,13585704309574,1), 
  (18797940,559317335974,0), (19358280,12433188570199,1), (19839600,2750888117374,0), (19901819,6499175196212,1), (20038680,11511175978699,1), (20113319,1573943634962,0), 
  (20690100,1598372377999,0), (20889180,10358660239324,0), (20941319,3459499181837,1), (20963819,8003768286212,1), (21791819,9889323833087,1), (22113000,11013376476499,0), 
  (22453319,11776484108087,1), (22664819,6851252546837,1), (22885319,12151027652462,0), (23020319,11392312194962,1), (23050440,8808903680974,1), (23515319,13281077198087,1), 
  (23610780,6670609873324,1), (23870819,3809971804337,1), (24154319,10623968368712,1), (24365819,5698736807462,0), (24551100,7709498023624,1), (24581340,6734375350099,1), 
  (24586319,10998511913087,1), (24942600,9847958722999,1), (25004819,3041627978087,0), (25216319,12128561458712,0), (25431840,5581859610724,1), (25436819,3416171522462,0), 
  (25571819,2657456064962,0), (26422319,9087280716212,1), (27012780,2060546915824,1), (27302940,3046324984099,1), (27863280,908031176449,0), (28271819,1495311956837,0), 
  (28571400,4930558234999,0), (29195100,4085380026124,0), (29394180,12845667887449,1), (29684340,13831445955724,1), (30823319,6772620868712,0), (31147319,10556569787462,1), 
  (31673819,13202445519962,1), (32823900,13180144579999,1), (33447600,12334966371124,1), (33698819,1821713657462,1), (33906600,9043989932374,0), (33936840,8068867258849,0), 
  (34497180,5930573451199,0), (35399819,669197918087,0), (35721000,6585289688374,1), (35807940,5533332632224,1), (36250319,7099022569337,0), (36272819,11643291673712,0), 
  (37308600,4433926974874,0), (38159100,3281411235499,0), (38189340,2306288561974,1), (38550600,5419871934874,1), (38612819,7833667104962,0), (38824319,2908435543712,0), 
  (39123000,1975226730874,0), (39463319,251326714337,0), (39674819,9338260194962,1), (39973500,822710991499,1), (40525319,1755919804337,1), (40745819,7055694909962,0), 
  (40880819,6296979452462,0), (41164319,13110976016837,0), (41375819,8185744455587,1), (41596319,13485519561212,0), (41731319,12726804103712,1), (42014819,5528635626212,0), 
  (42226319,603404064962,1), (42803100,13669458279874,0), (43002180,8417581099324,1), (43292340,9403359167599,1), (43297319,12333003821837,0), (43375500,10224813075874,1), 
  (43432319,11574288364337,1), (43927319,13463053367462,1), (44226000,9072297336499,0), (44777819,5880712976837,0), (44873280,5882046472699,0), (45133319,10421772624962,0), 
  (45163440,6867824540974,1), (45581400,9904573531249,1), (45723780,4729530733324,0), (46013940,5715308801599,1), (47055600,7906879582999,1), (47833319,9259628516837,1), 
  (48683819,1677288126212,1), (49007819,5461237044962,0), (49415940,1105245844099,0), (49534319,8107112777462,1), (50384819,524772386837,0), (50684400,2989479094999,1), 
  (50708819,4308721305587,1), (51308100,2144300886124,0), (51559319,10738545956837,1), (51767100,12865489489249,0), (52158600,991785146749,0), (52409819,3156205566212,0), 
  (53668440,9354832189099,1), (54110819,2003689826837,1), (54228780,7216538381449,1), (54936900,11239065439999,0), (54961319,8433514478087,1), (55169100,8255426531749,1), 
  (55560600,10393887231124,0), (55787400,10086549700624,0), (55811819,851174087462,0), (56049840,6127788118849,1), (56684819,11825267843087,1), (57323819,9168159013712,1), 
  (57535319,4242927452462,0), (58385819,10672752103712,0), (58771440,2439737752849,1), (59024819,8015643274337,1), (59189400,5476486743124,1), (59236319,3090411713087,0), 
  (59456819,8390186818712,0), (59875319,433302883712,0), (60272100,1340332095499,0), (60302340,365209421974,0), (60663600,3478792794874,0), (60725819,6863127534962,0), 
  (60937319,1937895973712,0), (61152840,13224858724474,0), (61157819,7237671079337,1), (62008319,13667495730587,0), (62143319,12908780273087,0), (62638319,785380234337,0), 
  (62993819,5326439882462,1), (63441900,13726073088124,1), (63992819,5316811513712,1), (64292400,12573557348749,1), (64843319,11746636164962,0), (64916100,11728379139874,0), 
  (65405340,7462280027599,0), (65693819,4164295774337,1), (66339000,7131218196499,0), (66544319,10594120425587,0), (66868319,365904302462,1), (67394819,3011780034962,0), 
  (67836780,2788451593324,0), (68126940,3774229661599,1), (68777100,3827339743624,0), (69168600,5965800442999,0), (69367680,713923262449,1), (71528940,13176331745974,1), 
  (71971319,10920522126212,0), (71993819,1452626188712,0), (72089280,11038037938324,0), (72379440,12023816006599,1), (72821819,3338181735587,0), (72939780,9885522198949,0), 
  (73483319,5225342010587,0), (73647900,13908049257499,1), (73694819,300110449337,1), (73880100,10924410349249,0), (73910340,9949287675724,1), (74470680,7810993868074,0), 
  (74522819,2185665996212,1), (74545319,6729935100587,0), (74844000,9618225844624,1), (75373319,8615490647462,0), (75694500,8465710105249,0), (76246319,5577419361212,0), 
  (76466819,10877194466837,0), (76601819,10118479009337,1), (76631940,6261237309724,1), (77192280,4122943502074,1), (77317319,3294854076212,0), (77947319,4424903621837,1), 
  (78162840,4186708978849,0), (78167819,9724678727462,0), (78524100,7300292351749,0), (78723180,2048415171199,0), (79018319,2142338336837,1), (79153319,1383622879337,1), 
  (79648319,3272387882462,0), (79868819,8572162988087,1), (79947000,2703131408374,1), (80594280,13525045586449,1), (80854319,231107139962,1), (81302400,3535407603124,1), 
  (81853319,221478771212,0), (82776600,1537713654874,0), (83554319,13081128073712,1), (84199500,10952717753374,1), (84728819,9282736601837,1), (85136940,8748244957849,1), 
  (85255319,11928612334337,0), (85579319,1700396211212,0), (85697280,6609951150199,1), (86405400,10632478208749,1), (86429819,8130220862462,0), (86637600,7648839300499,0), 
  (87228180,4535422819324,1), (87280319,547880471837,1), (87488100,6496323561124,0), (87879600,8634784260499,0), (88130819,6977705123087,0), (88981319,13407529774337,0), 
  (89302500,4037623317124,0), (89389440,2985666260974,0), (89831819,5825189383712,0), (89854319,10369458488087,0), (89949780,847372453324,1), (90239940,1833150521599,1), 
  (90682319,12255014034962,1), (90800280,13707021755824,0), (91480680,12785009164324,0), (91555319,9216942748712,0), (91770840,13770787232599,0), (92132100,2872205563624,0), 
  (92383319,11102498295587,0), (92405819,1634602358087,1), (93233819,3520157904962,0), (93555000,12287209662124,1), (93895319,5407318179962,0), (94462319,5023146266837,0), 
  (94492440,10082736866599,0), (94957319,6911911269962,1), (95052780,7944443058949,0), (95312819,11452970918087,1), (95596319,4254802440587,0), (95760900,11966970117499,1), 
  (95993100,8983331209249,0), (96023340,8008208535724,1), (96384600,11121791908624,1), (96658319,5759395530587,0), (96878819,11059170636212,1), (96957000,7677146704624,0), 
  (97807500,6524630965249,1), (97864319,2718114788087,0), (98454780,3334380101449,0), (98579819,9906654896837,0), (98714819,9147939439337,1), (98744940,4320158169724,0), 
  (99430319,2324314506212,1), (99595440,3167642430349,1), (100013400,6204391420624,1), (100275840,2245629838849,0), (100564319,1555970679962,0), (100836180,107336031199,0), 
  (101414819,7985795331212,0), (102060000,762052268374,0), (102265319,403454940587,0), (102589319,4187403859337,0), (102997440,12569744514724,0), (103439819,10617228510587,1), 
  (103557780,10431450707074,1), (104498100,11470338857374,1), (104889600,13608799556749,0), (105088680,8356922376199,1), (105140819,9464712771212,1), (105348600,10317823117999,1), 
  (106312500,9011638613374,0), (107249940,6807165817849,1), (107692319,729856641212,1), (107714819,5274125745587,0), (107810280,4668872010199,0), (108518400,8691399068749,0), 
  (108542819,7159681292462,0), (108565319,11703950396837,1), (108750600,5707760160499,1), (109204319,9046841567462,1), (109601100,4555244421124,0), (109631340,3580121747599,0), 
  (109992600,6693705120499,0), (110191680,1441827939949,1), (111094319,12436990204337,0), (111415500,2096544177124,0), (111967319,9398918918087,0), (112322819,13939978566212,0), 
  (112606319,6741810088712,0), (112817819,1816578527462,0), (113173319,6357638175587,1), (113456819,13171634739962,1), (113668319,8246403178712,0), (113853600,12804830766124,0), 
  (114023819,12787462826837,1), (114444180,9691414284949,1), (114734340,10677192353224,0), (115589819,12393662544962,0), (116315280,7155879658324,1), (116575319,4052606696837,0), 
  (117455940,6989141987224,0), (117574319,4042978328087,1), (117873900,10025890977499,1), (118497600,9180712768624,0), (118986840,4914613656349,0), (119275319,2890462588712,1), 
  (119920500,4583551825249,0), (120449819,13104236158712,0), (121300319,5521895768087,1), (121418280,240785222074,0), (121708440,1226563290349,1), (122126400,4263312280624,1), 
  (122949180,12178421933074,1), (123209100,127157632999,1), (123600600,2265618332374,1), (123799680,11025906193699,0), (124173000,12833138170249,0), (126378900,12512898625624,0), 
  (126403319,2064348549962,1), (126521280,7337855827699,1), (127002600,11667720416749,1), (127064819,3951508824962,0), (127229400,11360382886249,1), (127253819,8494173201212,1), 
  (127276319,13038442305587,1), (127853100,10515204677374,1), (128052180,5263327496824,1), (129827819,4303586175587,0), (130183319,8844645823712,1), (130466819,1646477346212,1), 
  (130631400,6750319928749,1), (130678319,10733410826837,0), (130773780,1575277130824,0), (131033819,1262305433087,1), (131481900,5597804189374,0), (131744340,1639042607599,1), 
  (131749319,8450845541837,1), (131884319,7692130084337,0), (132304680,13512913841824,1), (132379319,9580895087462,0), (132599819,868505151212,1), (132734819,109789693712,1), 
  (133229819,1998554696837,1), (133585319,6539614344962,0), (134300819,13728154453712,0), (134465940,11963157283474,1), (134883900,987741231874,0), (135026280,9824863475824,0), 
  (135966600,10863751626124,1), (135996840,9888628952599,0), (136285319,5377470236837,1), (136358100,13002212325499,0), (136557180,7750335144949,1), (136847340,8736113213224,0), 
  (137781000,8405051382124,0), (138310319,8008903416212,1), (138718440,6200578586599,0), (138836819,10654779148712,0), (139278780,4062284778949,1), (139568940,5048062847224,0), 
  (139687319,3072438758087,1), (140011319,6856387676837,0), (140610600,7239633628624,1), (141461100,6087117889249,1), (141660180,835240708699,0), (141712319,5703871937462,0), 
  (142562819,12133696588712,1), (142970940,437999889724,0), (143413319,4551356198087,1), (143435819,9095625302462,0), (143531280,12311871123949,0), (143821440,13297649192224,1), 
  (144471600,13350759274249,0), (145062180,10237342793074,0), (145136819,7943109563087,1), (145322100,12198243534874,0), (145713600,324539192374,1), (145964819,9828665109962,1), 
  (146837819,6790593823712,0), (147476819,4133484994337,1), (147688319,13220418474962,1), (147783780,6549292427074,1), (147908819,4508028538712,0), (148491900,10571819485624,0), 
  (148538819,5638078084337,1), (148634280,5396776687699,1), (148759319,10937853189962,1), (149177819,2980969254962,0), (149342400,9419303746249,0), (149744819,2596797341837,0), 
  (149966100,8574125537374,0), (150239819,4485562344962,1), (150455340,4308026425099,0), (150595319,9026621993087,0), (151090319,10915386996212,0), (151310819,2202997059962,0), 
  (151389000,3976964593999,0), (151940819,3333046605587,1), (152036280,786713730199,0), (152161319,8632821711212,1), (153011819,1050481320587,0), (153295319,7864477884962,0), 
  (153827100,673086141124,1), (153857340,13710128509474,1), (154145819,282137494337,0), (154218600,2811546840499,1), (154996319,6711962145587,0), (155846819,13141786796837,0), 
  (156578940,10022078143474,0), (156697319,5559446406212,0), (157021319,9343395324962,0), (157139280,7883784335824,1), (157429440,8869562404099,1), (157547819,11989271057462,1), 
  (157847400,11906311394374,0), (157871819,1761054934337,1), (158079600,8922672486124,1), (158670180,5809256004949,1), (158960340,6795034073224,0), (159321600,9908617446124,0), 
  (159572819,608539194962,1), (160423319,7038363846212,0), (161273819,13468188497462,0), (161296319,4000292559962,1), (161391780,2121205638949,0), (162124319,5885848106837,1), 
  (162146819,10430117211212,0), (162242280,968689899574,1), (162332100,3160093789249,1), (162723600,5298554488624,1), (162922680,46677308074,0), (162997319,2847776820587,1), 
  (163182600,2007578049874,1), (163636319,190667991212,0), (163847819,9277601471837,1), (164486819,6620492642462,1), (164675819,11163157018712,1), (165337319,13050317293712,1), 
  (165904319,12666145380587,1), (166187819,5467976903087,0), (166352400,381154000624,1), (166399319,542745341837,1), (166494780,9218276244574,1), (167202900,13240803303124,1), 
  (167435100,10257164394874,1), (167465340,9282041721349,1), (167605319,11513629641212,1), (167888819,4315461163712,1), (168315840,8129525981974,1), (168320819,4690004708087,0), 
  (169171319,11119829359337,0), (169249500,7798464150874,1), (169801319,12249878904962,0), (169896780,4608213287074,0), (170021819,3537488968712,1), (170156819,2778773511212,1), 
  (170872319,9967313619962,0), (171037440,4441475615974,0), (171455400,7478224606249,0), (171687600,4494585697999,1), (172006319,9198969793712,1), (172079100,6633046397374,0), 
  (172278180,1381169216824,0), (172856819,1616629403087,1), (173707319,8046454054337,1), (174439440,13843577700349,1), (174881819,4248062582462,1), (174999780,11705283892699,0), 
  (175408319,6893938314962,1), (175707900,1715645909374,1), (175732319,10677887233712,0), (175940100,12744172042999,0), (176530680,9630755561824,1), (176790600,11591656303624,1), 
  (178283819,1943031103712,1), (179134319,8372855754962,1), (179542440,6928483264099,1), (179984819,790515364337,1), (180102780,4790189456449,0), (180192600,6981593346124,0), 
  (180783180,3868176864949,0), (180857819,11764609119962,1), (181073340,4853954933224,0), (181633680,2715661125574,1), (181685819,13650164666837,1), (181708319,4182268729337,0), 
  (182536319,6067824276212,1), (182857500,3370377362749,0), (183197819,7954984551212,0), (183409319,3029752989962,0), (184259819,9459577641212,1), (184355280,13039775801449,1), 
  (185110319,1877237250587,1), (185325840,13103541278224,1), (185465819,6418296898712,0), (185687100,2204959609249,0), (185886180,10965247470574,0), (186259500,12772479447124,1), 
  (186316319,12848121549962,1), (186811319,724721511212,0), (187661819,7154546162462,0), (187757280,8429712843949,1), (188017319,11695605810587,1), (188897940,8262975172849,1), 
  (189548100,8316085254874,1), (190138680,5202668773699,0), (190428840,6188446841974,1), (190717319,10533461702462,0), (191362500,5857385010874,1), (191567819,2951121311837,0), 
  (191891819,6735070230587,1), (192860280,1514618407699,1), (193150440,2500396475974,0), (193568400,5537145466249,1), (194391180,13452255118699,1), (194651100,1400990818624,0), 
  (195241680,12299739379324,1), (195615000,94806313999,0), (196144319,10859863403087,1), (196465500,12954455616499,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 10245356789153, [
  (640800,3837934142528,1), (1201500,6989042477903,1), (1395839,6953310235114,0), (1565939,6722807087239,1), (1979219,1803429574189,0), (2035919,1726595191564,0), 
  (2041319,11060720992564,0), (2052000,4684010999153,1), (2341800,13240036226903,1), (2829719,650913834814,1), (3182879,8579644419589,1), (3192300,10935004748153,1), 
  (3863279,7657631828089,0), (4042800,8629973269403,0), (4819500,11195676784778,0), (4893300,6324941790653,0), (5121900,10376110036778,0), (5670000,8890645306028,0), 
  (5972400,8071078558028,1), (6288419,9976181536564,1), (6498839,38215798864,1), (6690719,4760301617314,0), (7082219,8900500179814,1), (7138919,8823665797189,0), 
  (7265279,3047568870589,1), (7435379,2817065722714,1), (9355500,12914340606653,0), (10273500,10426370121653,1), (10557000,9658026295403,1), (10751339,8287802143864,0), 
  (11334719,3137921482939,1), (11687879,11066652067714,1), (12368279,10144639476214,1), (13398300,11298957086903,1), (14477400,13045093854278,0), (15003839,2525223446989,0), 
  (15587219,11387507827939,1), (15649319,6632634204439,0), (15876000,9254597644778,0), (16046219,6094793526064,1), (16178400,8435030896778,0), (16494419,10158157705939,0), 
  (18501300,11480933256278,1), (18778500,1388220376028,1), (19062000,619876549778,1), (19256339,10774809791989,1), (19351800,9175901777528,0), (19448219,1484730568564,1), 
  (19561500,13278292945403,1), (20202300,6870870298778,1), (20298719,332214829189,0), (20690219,4472413391689,1), (21043379,12401143976464,1), (21723779,11479131384964,1), 
  (22131900,6311975587403,1), (22680000,4826510856653,0), (22753800,13967940904403,0), (23508839,5012231095114,1), (23530500,2521479377903,0), (24148919,13797681093439,0), 
  (24683400,13409046193028,0), (24942719,12721999736689,0), (25976279,5716552688089,1), (26146379,5486049540214,1), (27761339,13261817440114,1), (27856800,137752031903,1), 
  (27931439,13031314292239,1), (28066500,4240143199778,1), (28611839,12109301700739,0), (28707300,11844885595028,1), (28917000,1935111721028,0), (29195219,6959421039814,1), 
  (29251919,6882586657189,0), (29378279,1106489730589,0), (29557800,9539854116278,1), (29786400,13591022362403,1), (30398879,13735635885214,1), (30408300,7234822637528,0), 
  (31487400,8980959404903,0), (32013839,7499238743239,1), (32035500,7495494674153,1), (32337900,6675927926153,0), (32886000,5190463195403,1), (33034439,6116219855989,0), 
  (33447719,1196842342939,0), (33509819,10454133761314,1), (33736500,2885431716653,0), (33906719,9916293082939,0), (34298219,44326603564,1), (34481279,8203560336214,1), 
  (35788500,11336250968528,0), (36072000,10567907142278,0), (36639000,9031219489778,0), (37116839,584144306989,0), (37212300,2806735849403,0), (37286939,353641159114,0), 
  (37308719,5306230125439,1), (37489500,6726188011028,1), (37700219,9446428687939,1), (38062800,501704370653,1), (38272500,4604095538528,0), (38607419,8217078565939,1), 
  (38733779,2440981639339,1), (39584279,1288465899964,1), (40540500,12469509970403,0), (40614300,7598774976278,1), (40842900,11649943222403,1), (41369339,8833730651989,1), 
  (41391000,10164478491653,1), (42219839,7681214912614,1), (42241500,7859447012903,0), (42411719,12403300731064,0), (42543900,7039880264903,1), (42803219,2531334251689,0), 
  (42859919,2454499869064,1), (43156379,10460064836464,0), (43836779,9538052244964,1), (45076500,176008750403,0), (45144000,14005234786028,1), (45427500,13236890959778,1), 
  (45717300,7780751145653,0), (45791939,2840648807239,1), (46278000,10931859481028,1), (46472339,1918636215739,0), (46567800,5475719666903,1), (46777500,9578110834778,0), 
  (46845000,9395171828528,1), (47055719,10780920596689,0), (47117819,6026046973189,0), (47238779,4927989287464,0), (47408879,4697486139589,1), (47418300,3170688188153,0), 
  (47646900,7221856434278,1), (48089279,3775473548089,0), (48259379,3544970400214,0), (48268800,865656709403,0), (49347900,2611793476778,0), (49874339,11320738300114,0), 
  (49896000,1126328746028,0), (50044439,11090235152239,1), (50198400,306761998028,0), (50519819,1415984015689,0), (50916719,878143337314,1), (51048900,12013895561153,0), 
  (51308219,5018341899814,1), (51364919,4941507517189,1), (51597000,10528430830403,0), (51899400,9708864082403,1), (52341779,12025059893089,0), (53649000,4967085040403,1), 
  (53932500,4198741214153,1), (54499500,2662053561653,0), (54783000,1893709735403,1), (54977339,4405643863864,0), (55072800,10449734963153,0), (55622819,8513054621314,1), 
  (55923300,8144703484403,0), (56019719,7975213942939,0), (56594279,6262481196214,0), (57002400,9890840251778,1), (57624300,3534640526903,0), (57852900,7585808773028,1), 
  (58401000,6100344042278,1), (58474800,1229609048153,0), (58703400,5280777294278,0), (59399939,12424727060989,0), (59875319,2750475924439,0), (60080339,11502714469489,1), 
  (60102000,1490281084778,1), (60663719,6352833808564,0), (60720419,6275999425939,0), (60725819,1597960185064,0), (61867379,13129048653964,1), (62937000,7819007864153,0), 
  (63004500,7636068857903,0), (63288000,6867725031653,0), (63652439,6662148364114,1), (64127819,11000062269439,0), (64138500,4562693552903,1), (64332839,5740135772614,0), 
  (64428300,13118718780653,0), (64705500,3026005900403,1), (64916219,590255111689,1), (64972919,513420729064,0), (64989000,2257662074153,1), (65099279,8749488844339,1), 
  (65269379,8518985696464,1), (65278800,10813687301903,1), (67208400,10254792590528,0), (67734839,1130072815114,0), (68058900,7949761111778,0), (68380319,5237483572564,0), 
  (68607000,6464296381028,0), (68755439,13759218969739,1), (68777219,4699642894189,0), (68909400,5644729633028,1), (69225419,8763007074064,1), (69457500,4159264902278,1), 
  (69627719,3547127154814,1), (70019219,7687325717314,0), (70075919,7610491334689,0), (70372379,1603891260214,1), (71442000,12793023160403,0), (72082800,6385600513778,1), 
  (72360000,10305052675403,1), (72837839,8227143420739,1), (73007939,7996640272864,0), (73143000,8182960202903,0), (73477919,3000428377189,0), (73494000,7231677370403,0), 
  (73783800,1775537556278,0), (73993500,5877928724153,1), (74271719,1924747020439,0), (74328419,1847912637814,0), (74454779,10083980753089,1), (74634300,13482671119403,1), 
  (74862900,3521674323653,0), (75305279,8931465013714,0), (75484800,11177639640653,1), (75713400,1216642844903,0), (76261500,13743343156028,0), (76563900,12923776408028,1), 
  (77112000,11438311677278,0), (77730419,11250014722189,0), (78132719,6034134802939,1), (78264900,8313713450528,1), (78524219,10174333365439,1), (78707279,4321402056214,0), 
  (78877379,4090898908339,0), (79727879,2938383168964,1), (80014500,3571934408528,1), (80797500,1449841936028,1), (80865000,1266902929778,0), (81148500,498559103528,0), 
  (81342839,10714151068864,1), (81438300,9054584331278,1), (81512939,10483647920989,0), (81648000,13156975499153,1), (81999000,12205692666653,0), (82363439,9331132181614,1), 
  (82566000,10669005014153,0), (82838819,13669046086939,0), (82849500,9900661187903,1), (82959779,12570988401214,1), (83139300,4444521373778,1), (83367900,8495689619903,0), 
  (83989800,2139489895028,1), (85068900,3885626662403,1), (86467500,95130452903,1), (86615939,3568553484739,1), (86637719,8521142451064,0), (87029219,12661341013564,0), 
  (87488219,7368626711689,0), (87620400,10982697268028,0), (88062779,5655893964964,0), (89370000,6240918226028,0), (90153000,4118825753528,1), (90504000,3167542921028,0), 
  (90868439,11818139829739,1), (90890219,2758563754189,0), (91003500,1813794274778,0), (91338419,6821927934064,0), (91354500,862511442278,0), (91644300,9418536670028,1), 
  (91740719,1606048014814,0), (92132219,5746246577314,0), (92188919,5669412194689,0), (92485379,13674977162089,1), (92723400,11164673437403,1), (93345300,4808473712528,0), 
  (93573900,8859641958653,1), (94424400,6554610479903,0), (94950839,6286064280739,0), (95120939,6055561132864,0), (95274900,4249579001153,0), (95801339,5133548541364,0), 
  (95823000,2764114270403,0), (95993219,9855634359814,1), (96125400,1944547522403,1), (96446819,9240959298814,0), (96737879,7912398465214,1), (97418279,6990385873714,0), 
  (97875000,11214933522278,1), (99848819,4630896341314,1), (99859500,5836526738528,0), (100053839,13383134886364,1), (100223939,13152631738489,1), (100426500,4299839086028,1), 
  (100637219,8233254225439,0), (100693919,8156419842814,0), (100699319,3478380601939,1), (100710000,3531495259778,0), (100820279,2380322916214,1), (100999800,12087520487528,1), 
  (101228400,2126523691778,0), (101670779,1227807176839,0), (101840879,997304028964,0), (101850300,9782489008778,0), (102078900,13833657254903,0), (102929400,11528625776153,0), 
  (103455839,8773071928864,1), (103477500,10043161045403,1), (103625939,8542568780989,1), (104101319,12880482686314,0), (104306339,7620556189489,0), (104951819,11727966946939,1), 
  (105178500,5433098087903,1), (105348719,11190126268564,1), (105480900,4613531339903,1), (105740219,1318159789189,1), (105923279,9477393521839,0), (107163000,54691304153,1), 
  (107514000,13115573513528,1), (108013500,11761824867278,0), (108364500,10810542034778,1), (108931500,9273854382278,0), (109142219,10720261873564,0), (109198919,10643427490939,1), 
  (109714500,7151761909778,0), (109992719,9567746134189,0), (110049419,9490911751564,0), (110345879,3484311677089,1), (110583900,4795507509278,1), (111205800,12451472826278,0), 
  (111434400,2490476030528,1), (112284900,185444551778,1), (112833000,12712144862903,1), (113683500,10407113384153,1), (113985900,9587546636153,1), (114301919,3728333054689,1), 
  (114428279,11964401169964,0), (116586000,2540736115403,1), (116869500,1772392289153,0), (117159300,10328417516903,0), (117233939,4114481992864,1), (117720000,13479525852278,1), 
  (118009800,8023386038153,1), (118106219,7914555219814,0), (118497719,12054753782314,0), (118554419,11977919399689,0), (118680779,6201822473089,0), (118860300,5718354559403,0), 
  (119088900,9769522805528,0), (119531279,5049306733714,0), (119710800,3413323080653,1), (119939400,7464491326778,1), (120789900,5159459848028,1), (121316339,12594571485739,1), 
  (121338000,3673995117278,1), (121486439,12364068337864,0), (122166839,11442055746364,0), (122188500,1368963638528,1), (122490900,549396890528,1), (122750219,6292175085439,0), 
  (123341400,12256530453653,0), (123600719,5139659346064,1), (123783779,13298893078714,1), (125091000,7514751411653,0), (125941500,5209719932903,1), (126611219,10401562867939,1), 
  (126792000,2904688454153,0), (127064819,9786887806939,0), (127075500,2136344627903,0), (127365300,10692369855653,0), (127461719,9249047128564,1), (127853219,13389245691064,0), 
  (128036279,7536314381839,1), (128215800,8387338376903,0), (128886779,6383798642464,0), (129066300,6082306898153,1), (129843000,8648010413528,0), (129916800,3777275419403,0), 
  (130671839,13929063394489,1), (130841939,13698560246614,1), (130995900,5523412186778,1), (132105719,7626666994189,1), (132288779,1773735684964,1), (132458879,1543232537089,1), 
  (133309379,390716797714,1), (133596000,12488766707903,1), (134730000,9415391402903,1), (135094439,7935981549739,1), (135229500,8061642756653,1), (135297000,7878703750403,1), 
  (135569819,12273895455064,0), (135580500,7110359924153,0), (135966719,11736054776689,0), (136080000,5756611277903,1), (136358219,1864088297314,0), (136414919,1787253914689,1), 
  (136420319,11121379715689,1), (136541279,10023322029964,0), (136720800,13361353673153,1), (137561879,8640303142714,1), (137571300,11056322194403,1), (138650400,12802458961778,1), 
  (139198500,11316994231028,1), (139346939,2173402852864,0), (139500900,10497427483028,1), (140197439,1020887113489,0), (140219219,5973476079814,0), (140351400,8192396004278,1), 
  (140667419,10036840259689,0), (140672819,5358801018814,1), (140899500,6706931273528,0), (141201900,5887364525528,0), (141461219,8961158902939,0), (141814379,2877724445839,0), 
  (142951500,1145585483528,0), (143235000,377241657278,1), (143524800,8933266885028,1), (143734500,13035658052903,0), (143802000,12852719046653,1), (144085500,12084375220403,1), 
  (144279839,9500976606364,1), (144375300,6628235406278,1), (144449939,9270473458489,0), (144471719,210897382939,0), (144863219,4351095945439,1), (144925319,13608387363814,0), 
  (145225800,4323203927528,0), (145322219,13070546685439,0), (145770419,3121745823439,0), (146066879,11127310790839,0), (146747279,10205298199339,0), (147155400,3764309216153,1), 
  (147703500,2278844485403,0), (147777300,11420274533153,0), (148005900,1459277737403,1), (148532339,3738397909489,1), (148554000,13985978048528,0), (148702439,3507894761614,0), 
  (148856400,13166411300528,1), (149172419,12523847907814,0), (149382839,2585882170114,1), (149574719,7307967988564,1), (150022919,11371332168439,1), (150028319,6693292927564,0), 
  (150999779,4442719502464,1), (151169879,4212216354589,0), (152239500,3997508307278,0), (152307000,3814569301028,0), (152880300,11602250702528,1), (152954939,11757481106614,1), 
  (153090000,1692476828528,1), (153635339,10835468515114,1), (153730800,9297219223778,1), (153805439,10604965367239,1), (153827219,1545389291689,1), (154218719,5685587854189,1), 
  (154275419,5608753471564,0), (154280819,930714230689,0), (154291500,12448327559153,1), (154581300,6992187745028,1), (154809900,11043355991153,1), (156510900,6433293033653,0), 
  (157037339,6225405557614,1), (157682819,10332816315064,1), (158079719,9794975636689,0), (158533319,9180300575689,1), (158930219,8642459897314,1), (159062400,13530363639278,0), 
  (161095500,8020240771028,0), (161385300,2564100956903,1), (161595000,6666492124778,0), (161662500,6483553118528,0), (161946000,5715209292278,1), (162140339,13322476163239,0), 
  (162235800,259069478153,1), (162310439,13091973015364,1), (162332219,4032396939814,0), (162785819,3417721878814,0), (163086300,11966203041278,1), (163296000,2056429167278,1), 
  (163757279,1167148453714,1), (163927379,936645305839,0), (164787300,7356140083778,1), (165015900,11407308329903,1), (165637800,5051108605028,0), (166392839,7559897466364,1), 
  (167038319,11667308223814,0), (167243339,6407381726989,0), (167826719,1257501066064,1), (167883419,1180666683439,1), (168009779,9416734798714,0), (168179879,9186231650839,1), 
  (168860279,8264219059339,1), (169030379,8033715911464,1), (170950500,9335475942278,1), (171018000,9152536936028,1), (171301500,8384193109778,1), (171495839,644803030114,1), 
  (171665939,414299882239,0), (171687719,5366888848564,1), (172135919,9430253028439,0), (172141319,4752213787564,1), (172262279,3654156101839,0), (172441800,623021816903,1), 
  (173112779,2501640362464,0), (173282879,2271137214589,1), (173292300,12330155380028,0), (174142800,10025123901278,0), (174371400,64127105528,0), (174897839,10046905114489,1), 
  (175067939,9816401966614,1), (175770000,10285795937903,1), (175918439,8663886227239,0), (176072400,9466229189903,1), (176790719,12463959454189,1), (179455500,297326196653,0), 
  (179523000,114387190403,1), (179806500,13358208406028,1), (180000839,3131810678239,0), (180096300,7902068591903,0), (180192719,7853896496689,0), (180373500,11821520753528,0), 
  (180584219,11994095059189,1), (180646319,7239221435689,0), (180657000,11053176927278,1), (180946800,5597037113153,0), (181787879,4758144862714,1), (182025900,7343173880528,0), 
  (183424500,3552677671028,1), (183498300,12694107718778,1), (184253339,11381397023239,0), (184423439,11150893875364,0), (184577400,428079444278,0), (184893419,6154681979689,1), 
  (184898819,1476642738814,0), (185125500,12954779755403,1), (185295719,938802060439,0), (185427900,12135213007403,0), (185687219,5079000622939,1), (185870279,13238234355589,0), 
  (186040379,13007731207714,0), (186720779,12085718616214,0), (187960500,5271341492903,1), (188028000,5088402486653,0), (188311500,4320058660403,1), (188811000,2966310014153,0), 
  (188878500,2783371007903,1), (189162000,2015027181653,0), (189526439,4235799439114,0), (189548219,9188388405439,0), (189729000,478339529153,1), (189939719,13328586967939,1), 
  (189996419,13251752585314,0), (190012500,13722160744778,1), (191152800,5960989451903,0), (192758339,13868404671364,1), (194248919,7489173888439,0), (194481000,1611598531028,0), 
  (194651219,2273293969189,1), (194783400,792031783028,0), (195099419,6336658149064,1), (196465500,10245356789153,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 3217528569487, [
  (204239,14531860933706,0), (714420,567955543387,0), (840899,6316590094931,0), (2780039,6323869141706,1), (5841839,22264981578956,1), (6327839,21192188732831,1), 
  (6964499,12976917894056,1), (7717680,13199874668212,0), (8368920,4607826503512,1), (8903639,12984196940831,0), (12310380,10579417829212,1), (12451439,2630619456581,1), 
  (13841280,1298633191087,1), (22963619,11962357422131,0), (24494400,6056356811737,0), (25743539,24994624119581,0), (27517320,22640798335387,0), (27556200,12716684610862,0), 
  (28805339,15713839481456,0), (29048220,13360013697262,0), (29087100,3435899972737,0), (29087219,18622685221256,1), (29927999,6425775796556,0), (30579120,4079229059137,0), 
  (31867139,6433054843331,1), (32110020,20020341496387,1), (32863320,7446654745762,0), (32989799,22366888233806,1), (34394220,23387767183012,1), (34928939,22374167280581,1), 
  (35414939,21301374434456,0), (35925120,14106982544887,1), (37990739,13093382642456,0), (38476739,12020589796331,0), (38986920,20767310344012,1), (40517820,11486525705887,1), 
  (41052539,3812598004331,1), (42175199,19746431394806,0), (42928380,1517004594337,0), (44459280,17458117031587,1), (45236999,10465646756681,1), (47521080,24118444830712,1), 
  (48298799,1184862118556,0), (48988919,21352327761881,1), (55112400,22215840652237,0), (55112519,2790758485631,0), (57892439,15823025183081,0), (58135320,13578385100512,1), 
  (58174200,3654271375987,1), (60954239,6542240544956,1), (61197120,20238712899637,0), (62728020,10957928261512,0), (64016039,22483352982206,1), (64258920,1677143623387,0), 
  (65138699,13195289297306,1), (67077839,13202568344081,0), (68074020,20985681747262,1), (70139639,3921783705956,1), (71262299,19855617096431,0), (73546380,17676488434837,0), 
  (73687439,18790103297081,1), (74324099,10574832458306,1), (75077280,8395703796712,1), (76608180,24336816233962,0), (76749239,9509318658956,1), (78076019,21461513463506,0), 
  (79669980,5775246957712,1), (90323219,9560271986381,1), (91815120,11176299664762,1), (93103139,22592538683831,0), (93346020,1895515026637,1), (93385019,279487348256,1), 
  (93589139,21519745837706,1), (94876920,17836627463887,1), (94915800,7912513739362,1), (96164939,13311754045706,0), (97161120,21204053150512,1), (99226739,4030969407581,0), 
  (99712739,2958176561456,0), (101753820,18583596311512,0), (102633480,17894859838087,0), (103284720,9302811673387,0), (103411199,10684018159931,0), (104164380,8614075199962,1), 
  (104815620,22027035262,1), (105350339,10691297206706,1), (106472999,1403233521806,1), (107226180,15274402999087,0), (108898139,337719722456,1), (109534799,17344345959056,1), 
  (110224919,12289914527006,0), (110287980,21934730798212,1), (112596599,8063561320931,1), (119410319,9669457688006,0), (120902220,11394671068012,0), (122190239,22701724385456,0), 
  (122433120,2113886429887,1), (124002900,8130885142612,1), (125494920,8774214229012,1), (125533919,16329785487131,1), (125738039,12348146901206,0), (126374699,4132876062431,0), 
  (128313839,4140155109206,1), (128556720,15434542028137,1), (128595719,7049000849006,1), (129310020,2860855277512,1), (129436499,20073988499681,0), (132498299,10793203861556,1), 
  (134437439,10800482908331,1), (134782380,24773559040462,0), (134923439,9727690062206,0), (135560099,1512419223431,0), (136964520,6900726237637,1), (138621899,17453531660681,0), 
  (139375080,22153102201462,1), (141047039,16388017861331,0), (142373819,3118315590506,0), (153051120,18273370270387,1), (154582020,8992585632262,1), (154621019,16438971188756,0), 
  (156112920,24933698069512,0), (156151800,15009584344987,1), (157643820,15652913431387,0), (157682700,5728799706862,0), (159213600,21669912144112,1), (160462739,20190453248081,0), 
  (161458920,9739554479887,0), (162989820,458769841762,0), (163524539,10909668609956,1), (164010539,9836875763831,1), (164520720,16399882279012,1), (166051620,7119097640887,0), 
  (167072339,556091125706,0), (169113420,13779425440012,0), (173195939,7216418924831,1), (177584519,9887829091256,1), (180646319,607044453131,0), (185238900,15227955748237,1), 
  (186769800,5947171110112,1), (186769919,7267372252256,1), (188261820,6590500196512,1), (189549839,20299638949706,1), (189792720,22531612633762,1), (189831719,23208484689506,0), 
  (190035839,19226846103581,1), (191323620,13250827995637,0), (191362500,3326714271112,0), (192611639,11018854311581,1), (192854520,3970043357512,1), (193097639,9946061465456,0), 
  (193607820,16618253682262,1), (195138720,7337469044137,1), (195673439,1738069673456,1), (196669620,23278581481387,1), (198200520,13997796843262,0), (199080180,13309060369837,1), 
  (199731420,4717012205137,0), (199857899,8391118425806,1), (202283039,7325604626456,1), (203672880,10688603530837,1), (205344839,23266717063706,1), (205981499,15051446224931,0), 
  (206734680,17348931329962,1), (209043299,5770661586806,0), (215857019,7376557953881,1), (217348920,6808871599762,1), (220410720,13469199398887,1), (221980500,19486198111612,0), 
  (221980619,14036885753006,1), (222821399,1839976328306,1), (224760539,1847255375081,1), (225756720,23496952884637,1), (227822339,17788367812331,1), (228944999,8500304127431,0), 
  (230349420,20876496045637,0), (231880320,11595711407512,1), (232006799,24441416564681,0), (232759980,10906974934087,1), (233411220,2314926769387,0), (233945939,24448695611456,0), 
  (234290880,1626190295962,0), (234431939,23375902765331,0), (235068599,15160631926556,0), (235821780,17567302733212,1), (237352680,8286518095087,1), (237493739,14095118127206,0), 
  (238130399,5879847288431,1), (238883580,24227630532337,1), (244944119,7485743655506,1), (249497820,13687570802137,0), (250785839,11237225714831,1), (251028720,4406786164012,1), 
  (251067719,14146071454631,0), (252559620,20347898601262,1), (252598500,10423784876737,0), (254129519,4865286816506,1), (254333639,883648230581,0), (255621420,1786329325012,0), 
  (255660300,17084112675862,1), (256909439,17897553513956,1), (257191200,7803328037737,0), (257191319,20806399253756,0), (257395439,16824760667831,1), (259436520,21094867448887,1), 
  (260457239,7543976029706,0), (262498320,2533298172637,0), (266439780,8504889498337,0), (267217499,5989032990056,1), (269642639,4923519190706,0), (271032480,5884432659337,1), 
  (272563380,21825545096587,1), (274031219,7594929357131,1), (277093019,23536041794381,0), (280154700,19922940918112,1), (280154819,14255257156256,1), (281685600,10642156279987,1), 
  (282934739,2065626778331,1), (283216619,4974472518131,1), (284708520,2004700728262,1), (284747400,17302484079112,1), (286239420,17945813165512,1), (286482539,16933946369456,1), 
  (287119199,8718675530681,0), (287809200,23962811878237,0), (289301220,24606140964637,1), (289340100,14682027240112,0), (289340219,11634800317256,1), (289544339,7653161731331,0), 
  (292120139,24667067014706,0), (293116320,18692782013137,0), (293242799,15379003329806,1), (294647220,9411997375012,1), (295181939,15386282376581,0), (295526880,8723260901587,0), 
  (295667939,14313489530456,1), (296178120,131212736887,1), (296304599,6098218691681,1), (297057780,24664373338837,0), (297709020,16072325174137,0), (298588680,15383588700712,0), 
  (298729739,5032704892331,0), (300119580,6102804062587,0), (301650480,22043916499837,0), (303118319,7704115058756,1), (312303600,1579743045112,0), (313795620,2223072131512,1), 
  (316857420,8883399930637,1), (316896300,24181183281487,0), (318145439,8835140279081,0), (318388320,24824512367887,0), (318427200,14900398643362,1), (318631439,7762347432956,0), 
  (319919220,15543727729762,1), (319958100,5619614005237,0), (321693239,23703459870206,1), (323734320,9630368778262,0), (324755039,14422675232081,0), (325391699,6207404393306,1), 
  (327330839,6214683440081,1), (327675780,15601960103962,1), (327816839,5141890593956,1), (328453499,22148516830556,0), (329857920,22951024376512,1), (330392639,22155795877331,1), 
  (330878639,21083003031206,1), (332268480,12981503264962,1), (333799380,3700718626837,0), (334577099,3586947554306,1), (344452500,8458442247487,1), (344452619,21133956358631,0), 
  (347475420,25042883771137,1), (347514300,15118770046612,0), (349006320,15762099133012,0), (350576100,21779097845737,0), (350780339,23812645571831,1), (351416999,15597374733056,0), 
  (353356139,15604653779831,0), (353637900,3217528569487,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 19821519533047, [
  (4320659,5592220954436,1), (6429780,21197259373522,1), (7382459,21533333391686,1), (7960680,11916474735397,1), (9491580,2635690097272,1), (10444259,12252548753561,1), 
  (12553380,9296017896397,0), (14730779,4303829675261,1), (16567859,18912876552686,1), (17792579,20244942112511,0), (19629659,9632091914561,0), (23916179,1683372836261,1), 
  (30618000,10759106298172,1), (33101579,24284813072636,0), (42593159,3080949817061,0), (43171380,233604661522,1), (44702280,16174717098772,1), (48716759,9741277616186,1), 
  (49941479,11073343176011,0), (51778559,460492978061,0), (55112400,13597934540422,1), (56065079,17733670975136,1), (59126879,8452886337011,1), (61236000,1696693063297,1), 
  (62188679,24393998774261,0), (62766900,17637805500547,1), (64297800,8357020862422,1), (70727580,9732760702897,1), (75320280,7112303863897,0), (76851180,23053416301147,1), 
  (79028579,11182528877636,0), (82090379,1901744239511,0), (87261300,20476633742797,1), (91854000,17856176903797,1), (93384900,8575392265672,1), (94915800,24516504702922,1), 
  (96446700,15235720064797,0), (102876480,16611459905272,1), (103829159,19240433657561,0), (104407380,7330675267147,1), (106890959,9959649019436,0), (109000080,4710218428147,1), 
  (111177479,2010929941136,1), (116076359,7339192180436,0), (120362879,24612370177511,1), (120941100,18074548307047,1), (122472000,8793763668922,1), (124002900,24734876106172,0), 
  (126486479,6050800901261,0), (129548279,21991913338511,0), (132916259,19349619359186,1), (135025380,23490159107647,0), (135978059,10068834721061,0), (139618080,20869702268647,0), 
  (143326379,18061228080011,1), (145163459,7448377882061,1), (148225259,23389490319311,1), (149449979,24721555879136,0), (155573579,6159986602886,1), (157682700,22332790670422,1), 
  (158635379,22101099040136,0), (167174280,5146961234647,1), (168705180,21088073671897,1), (170236080,11807289033772,1), (171188759,16838348221811,1), (174250559,7557563583686,0), 
  (175475279,8889629143511,0), (181598879,15549956942636,0), (183708000,15890834274547,0), (184660679,6269172304511,1), (185238900,6610049636422,1), (186769800,22551162073672,0), 
  (187722479,22210284741761,0), (197792280,21306445075147,0), (199323180,12025660437022,1), (200854080,2744875798897,1), (203915880,9405203598022,0), (210685979,15659142644261,0), 
  (213747779,6378358006136,0), (215856900,22769533476922,1), (217387800,13488748838797,1), (219871379,13038685805261,1), (221980500,10868291999797,1), (222933179,3757901167136,1), 
  (223511400,1587507361672,0), (225042300,17528619798922,0), (225994979,19699013604386,0), (232424759,7775934986936,0), (233002980,9623575001272,1), (236064780,16283902800397,0), 
  (237595680,7003118162272,0), (239773079,15768328345886,0), (241610159,5155478147936,0), (248005800,4426335603922,0), (251067600,11086663403047,1), (252598500,1805878764922,1), 
  (254129400,17746991202172,1), (255660300,8466206564047,1), (257191200,24407319001297,0), (258143879,10527414667886,1), (263620980,561161766397,1), (264573659,23826233125811,1), 
  (267635459,14545448487686,1), (270697259,5264663849561,1), (274983779,22537841846636,1), (278045579,13257057208511,1), (280154700,11305034806297,0), (281685600,2024250168172,0), 
  (283216500,17965362605422,0), (289340100,6064121128297,1), (290292779,1355815731386,1), (293660759,23935418827436,0), (294238980,16720645606897,1), (296722559,14654634189311,1), 
  (297300780,23380973406022,1), (299784359,5373849551186,1), (301893480,20760516567022,0), (304070879,22647027548261,1), (307132679,13366242910136,1), (308969759,2753392712186,1), 
  (310194479,4085458272011,0), (312303600,18183734008672,1), (313256279,20026570709261,0), (313834500,8902949370547,1), (316318079,10745786071136,0), (316896300,15563277169672,1), 
  (319379879,1465001433011,0), (322441679,17406113870261,0), (326387880,23599344809272,0), (328871459,5483035252811,0), (329449680,5037775533022,1), (331933259,21424147690061,1), 
  (336219779,13475428611761,0), (338056859,2862578413811,1), (341118659,18803690851061,0), (344452500,25062433211047,1), (345983400,15781648572922,0), (347514300,6500863934797,0), 
  (349045200,22441976372047,0), (351528779,17515299571886,1), (352107000,3880407095797,0), (353637900,19821519533047,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 10967795413807, [
  (1530900,1687010775682,1), (5892059,4142257944941,0), (8953859,20083370382191,1), (15077459,1521801105941,1), (16533720,21711668453707,1), (18064620,12430883815582,0), 
  (19595520,3150099177457,1), (21507239,14820619563866,1), (24569039,5539834925741,1), (27556200,20466951455182,1), (29087100,11186166817057,0), (30618000,1905382178932,0), 
  (30692639,12200162724866,1), (38040959,20192556083816,1), (44089920,5988927419707,1), (47151720,12649255218832,1), (47226359,17572099244816,1), (48682620,3368470580707,0), 
  (53275320,748013741707,0), (56717939,21590133064616,0), (58174200,11404538220307,0), (59779739,12309348426491,1), (61236000,18064866019432,0), (62766900,8784081381307,0), 
  (64066259,4360629348191,1), (65828700,15444409180432,1), (73251659,1740172509191,0), (76238820,12867626622082,0), (76313459,17681284946441,0), (79300620,19527954421207,0), 
  (79375259,8400500308316,1), (80831520,10247169783082,1), (82362420,966385144957,0), (82437059,24341612745566,0), (83893320,16907497582207,0), (85805039,21699318766241,1), 
  (88866839,12418534128116,0), (90323100,18283237422682,1), (91854000,9002452784557,1), (91928639,3137749489991,1), (94990439,19078861927241,1), (96215159,20410927487066,1), 
  (97977600,22323108382807,1), (102338759,1849358210816,1), (108387720,19746325824457,1), (108462359,8509686009941,0), (109918620,10465541186332,1), (114585959,15170013809066,1), 
  (116042220,23786196784582,0), (121015739,3246935191616,0), (125533800,6600367348807,1), (127139339,9907262990741,1), (130201139,626478352616,0), (137549459,8618871711566,0), 
  (140536620,1403127951457,0), (140611259,24559984148816,1), (142067520,17344240388707,0), (143598420,8063455750582,0), (143673059,15279199510691,0), (145129320,24004568187832,1), 
  (146734859,5998414872566,0), (156151800,22759851189307,1), (156226439,10016448692366,0), (159213600,4198281913057,0), (160512959,2067729614066,0), (162350039,16676776491491,0), 
  (163574759,18008842051316,1), (165411839,7395991853366,1), (166636559,8728057413191,1), (169698359,24669169850441,1), (175747320,14942154952957,0), (177278220,5661370314832,0), 
  (178883759,22048713011441,0), (182251739,19406419032116,0), (188300700,4416653316307,1), (191437139,16785962193116,1), (192661859,18118027752941,1), (192893400,1796196477307,1), 
  (194498939,7505177554991,1), (197560739,23446289992241,1), (198785459,24778355552066,1), (201847259,15497570913941,1), (207896220,21820854155332,1), (207970859,22157898713066,0), 
  (214019820,9919612678207,0), (218918700,20576137156807,1), (223511400,17955680317807,1), (223586039,7614363256616,0), (226573200,24616008116932,0), (229709639,14274691055741,0), 
  (230934359,15606756615566,0), (233996159,6325971977441,0), (236983320,22039225558582,1), (240045120,3477656282332,1), (240119759,12986299776566,1), (241576020,19418768719582,1), 
  (244637820,857199443332,1), (246168720,16798311880582,1), (249611339,17004333596366,0), (251067600,2232939283807,0), (252598500,18174051721057,0), (256959659,24996726955316,0), 
  (257191200,15553594882057,1), (261858539,5103092119241,1), (263083259,6435157679066,1), (266145059,22376270116316,1), (269132220,3696027685582,0), (272194020,10356355484707,1), 
  (273724920,1075570846582,0), (276786720,7735898645707,1), (278317620,23677011082957,1), (278698439,17113519297991,0), (284747400,25052750923432,1), (284822039,23773847097116,1), 
  (286278300,15771966285307,1), (289108559,15825128018816,1), (289340100,22432294084432,1), (290871000,13151509446307,1), (290945639,5212277820866,1), (298293959,13204671179816,1), 
  (301281120,10574726887957,0), (305873820,7954270048957,0), (307404720,23895382486207,1), (307479359,10584214340816,1), (308935620,14614597848082,0), (310466520,5333813209957,1), 
  (310847339,7941920361491,0), (313909139,23883032798741,1), (316896300,6709553050432,1), (316970939,14602248160616,0), (318427200,22650665487682,1), (319958100,13369880849557,0), 
  (321257459,6653529082316,1), (321489000,4089096211432,0), (323094539,21262575959741,0), (324319259,22594641519566,1), (326156339,11981791321616,1), (333430020,17453426090332,1), 
  (336566459,10693400042441,0), (339628259,1412615404316,0), (341084520,21493297050457,0), (342615420,12212512412332,1), (346058039,14711433862241,0), (347514300,22869036890932,1), 
  (352107000,20248580051932,0), (352181639,21371761661366,1), (353406359,22703827221191,0), (353637900,10967795413807,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 19449120745433, [
  (1088640,37935473205008,0), (2865780,29642443660208,1), (2940419,19658656407079,1), (4592819,29559893127454,0), (5103119,33235811748829,1), (7095600,5573871107183,1), 
  (7212240,48034741133,1), (7654500,3617194009808,1), (8743140,22103546469383,1), (11226600,13043559583433,0), (12247319,625682196829,1), (12976319,35903062459954,0), 
  (14750100,31778439497183,1), (15260400,39130276739933,0), (15309000,29821762399808,1), (16643880,17959573586333,1), (18249419,3826729671454,0), (18881100,39248127973433,0), 
  (19901819,13727966391829,1), (20412119,17403885013204,0), (20630819,6968851529329,1), (22914900,23298350004308,0), (22963500,13989835664183,0), (24052140,32476188123758,1), 
  (25903919,16929013866454,1), (26535600,23416201237808,1), (28066619,30506169208204,1), (30059100,114586025933,0), (35210819,39932534781829,1), (35721119,1571958277579,1), 
  (35939819,33173419919329,0), (37830240,20793318049883,1), (38272500,24362477318558,1), (39361140,812334652508,1), (39607380,12500288505083,0), (41138280,34555800233333,0), 
  (42865319,10998323851204,0), (43594319,4239208988704,0), (45878400,17839064923058,1), (45927000,8530550582933,0), (47261880,38704856895083,0), (48867419,14199371325829,1), 
  (49499100,17956916156558,0), (50519819,24100608046204,0), (51030119,27776526667579,1), (51248819,17341493183704,0), (53139240,31165959704258,0), (56521919,27301655520829,1), 
  (57153600,2124989420933,0), (58174319,37202892241204,1), (58684619,40878810862579,0), (58903319,30443777378704,1), (60677100,20859869334683,1), (60793740,15334032968633,0), 
  (64101780,29096515152083,0), (64176419,40403939715829,1), (66339119,11944599931954,0), (66557819,1509566448079,0), (68331600,5027942599058,0), (68890500,3071265501683,0), 
  (69979140,21557617961258,1), (70225380,33245571813833,0), (71756280,13264588416458,1), (71830919,11469728785204,1), (73483319,21370965505579,1), (74212319,14611850643079,1), 
  (76102740,25706674623008,0), (76545000,29275833891683,0), (77633640,5725691225633,1), (77879880,17413645078208,1), (79485419,24572012980204,1), (80117100,38702199465308,1), 
  (81137819,34473249700579,0), (81648119,38149168321954,1), (81866819,27714134838079,1), (83640600,15400584253433,1), (84199500,13443907156058,1), (85288140,31930259615633,1), 
  (87139919,37674297175204,0), (88792319,5539038769954,1), (89521319,40816419033079,1), (91295100,41605152643433,1), (91805400,6920494760558,0), (94719780,7805303335208,1), 
  (94794419,8740086244579,1), (96957119,22317241586329,0), (97175819,11882208102454,1), (98949600,25773225907808,0), (99066240,20247389541758,0), (100843380,11954359996958,1), 
  (102374280,34009871725208,0), (104101319,31743607159954,1), (104830319,24984492297454,1), (106604100,9941299172183,0), (110028780,18177944989583,0), (110103419,34944654634579,0), 
  (110735100,17410987648433,1), (111755819,2809396229329,1), (112266119,6485314850704,0), (114375240,30620031196133,1), (117757919,6010443703954,0), (119410319,15911680424329,0), 
  (120139319,9152565561829,1), (121913100,20313940826558,0), (122423400,27665778069308,0), (123560640,36843616188758,1), (123806880,6495074915708,1), (125337780,28550586643958,1), 
  (125412419,19112727898954,1), (126044100,27783629302808,1), (127575119,32689883240704,1), (127793819,22254849756829,0), (130077900,11833851333683,1), (131461380,32699643305708,1), 
  (133066919,32215012093954,0), (133698600,11951702567183,0), (135229619,3755672310079,0), (137222100,30686582480933,0), (137732400,38038419723683,0), (139115880,16867716570083,1), 
  (140721419,3280801163329,1), (141353100,38156270957183,1), (142884119,16857956505079,0), (143102819,6422923021204,1), (144876600,14854655745308,1), (144993240,9328819379258,0), 
  (145435500,12897978647933,0), (146770380,1035789834458,0), (148375919,16383085358329,1), (150028319,26284322078704,1), (150538619,29960240700079,1), (153090000,39102547037933,0), 
  (155955780,7259374827083,1), (156030419,29485369553329,0), (157682819,39386606273704,0), (158411819,32627491411204,1), (160695900,32579134642433,0), (163610280,33463943217083,0), 
  (163684919,551158622704,0), (164316600,32696985875933,1), (166066319,3693280480579,0), (167840100,9395370664058,1), (167956740,3869534298008,1), (168350400,16747207906808,1), 
  (168399000,7438693566683,0), (171264780,17632016481458,1), (171339419,13653442817704,1), (171971100,16865059140308,1), (172991819,23554679538079,1), (173502119,27230598159454,0), 
  (173720819,16795564675579,0), (175494600,35599939054058,1), (176004900,915281171183,0), (176053500,33643261956683,0), (178993919,26755727012704,0), (180646319,36656963733079,1), 
  (181156619,40332882354454,1), (181375319,29897848870579,0), (183265740,14242175952383,1), (184796640,36297687680633,0), (185042880,5949146407583,0), (186573780,28004658135833,0), 
  (186648419,39858011207704,1), (187280100,27237700794683,1), (188300819,7722752802454,1), (188811119,11398671423829,1), (189029819,963637939954,1), (190803600,3936085582808,0), 
  (190920240,40446744342383,1), (192451140,20465760945008,0), (192697380,32153714797583,0), (194302919,10923800277079,1), (194934600,11405774059058,1), (195955319,20825036997454,0), 
  (196465619,24500955618829,1), (196684319,14065922134954,1), (199017000,28183976875433,1), (200105640,4633834209383,1), (200351880,16321788061958,1), (201957419,24026084472079,0), 
  (203609819,33927321192454,0), (204338819,27168206329954,1), (206112600,14308727237183,1), (206229240,8782890871133,0), (206622900,21660564479933,0), (211264319,4993110261829,1), 
  (211774619,8669028883204,1), (211993319,40270490524954,1), (213767100,40513295627183,0), (214277400,5828637744308,1), (217191780,6713446318958,1), (217266419,8194157736454,0), 
  (217898100,5946488977808,1), (218918819,18095394456829,1), (219429119,21771313078204,0), (221980500,22724691794183,0), (224920919,21296441931454,0), (225552600,32151057367808,1), 
  (227083619,34873597273204,0), (227302319,24438563789329,1), (229076100,8849442155933,1), (229192740,3323605789883,1), (229586400,16201279398683,1), (230723640,25379117518133,1), 
  (230969880,37067071370708,1), (232575419,34398726126454,0), (233207100,16319130632183,1), (234227819,2263467721204,1), (234738119,5939386342579,0), (234956819,37540847984329,0), 
  (236847240,29528174179883,0), (238624380,21235144635083,0), (240155280,1254161237708,0), (240229919,5464515195829,0), (241882319,15365751916204,1), (242611319,8606637053704,0), 
  (244385100,19222083810308,1), (244501740,13696247444258,1), (244895400,26573921053058,0), (244944000,17265406712933,1), (246278880,5403217899458,1), (247884419,18566799390829,0), 
  (249536819,28468036111204,0), (250047119,32143954732579,0), (250265819,21708921248704,1), (252039600,3390157074683,0), (252549900,10741994317433,0), (252598500,1433479977308,0), 
  (253933380,31607786289458,0), (255464280,11626802892083,0), (255538919,31669083585829,1), (257191319,41570320306204,1), (257920319,34811205443704,1), (259810740,24068889098633,1), 
  (261587880,15775859553833,0), (264845819,12636109375579,1), (265356119,16312027996954,0), (265574819,5876994513079,0), (267348600,13762798729058,1), (267465240,8236962363008,1), 
  (267858900,21114635971808,1), (270773280,21999444546458,1), (271479600,21232487205308,1), (272500319,25738393570579,0), (273010619,29414312191954,0), (273229319,18979278708079,1), 
  (275003100,39967367119058,0), (275119740,34441530753008,1), (275562000,38010690021683,0), (278427780,6167517810833,1), (278502419,28939441045204,1), (280883819,32081562903079,0), 
  (282657600,24135440383433,1), (282774240,18609604017383,1), (283167900,31487277626183,0), (284551380,10316574472583,0), (286156919,5230114579,0), (287809319,9906466834954,1), 
  (288319619,13582385456329,1), (290822400,15655350890558,0), (290871000,6346836550433,0), (292205880,36521142862583,0), (293811419,13107514309579,0), (294443100,15773202124058,1), 
  (295463819,23008751029954,0), (296192819,16249636167454,0), (297966600,34508082037808,0), (298476900,41859919280558,1), (299614140,9001262274383,0), (299860380,20689216126958,0), 
  (303118319,36111035224954,0), (303628619,39786953846329,0), (303847319,29351920362454,1), (307268640,35205830664383,0), (309120419,39312082699579,0), (311283119,10852742915704,1), 
  (313275600,2844228566558,0), (315169380,31061857781333,1), (316700280,11080874383958,0), (317406600,10313917042808,0), (319156319,13519993626829,0), (322577640,3541977193133,0), 
  (322823880,15229931045708,1), (324429419,23480155963954,1), (326810819,26622277821829,0), (328701240,7691033854883,1), (330478380,41434499435708,0), (332009280,21453516038333,0), 
  (332083919,36582440158954,0), (332715600,20686558697183,1), (333736319,4447181753704,1), (334465319,39724562016829,0), (336239100,39421438610933,1), (337886640,13914618847508,1), 
  (339663780,5621589302708,0), (339738419,7648229228329,0), (341390819,17549465948704,0), (341901119,21225384570079,0), (342119819,10790351086204,0), (344010240,18063675509258,0), 
  (344403900,30941349118058,0), (345541140,40119187237508,0), (347318280,31826157692708,1), (347392919,20750513423329,1), (348024600,31059200351558,0), (349555619,34327668765079,0), 
  (349774319,23892635281204,0), (352058400,15109422382433,0), (353195640,24287260501883,0), (353441880,35975214354458,0), (355047419,33852797618329,1), (355679100,15227273615933,1), 
  (356699819,1717539213079,0), (357210119,5393457834454,0), (357428819,36994919476204,1), (359319240,28436317163633,0), (360850140,8455333766258,0), (361096380,20143287618833,1), 
  (362627280,162304221458,1), (364354319,14819823408079,0), (365083319,8060708545579,1), (366857100,18130226794058,0), (367367400,25482064036808,1), (367416000,16173549696683,1), 
  (368750880,4311360883208,1), (372008819,27922107603079,1), (372737819,21162992740579,1), (374628240,38808958818008,1), (378010919,31123155077704,1), (379663319,41024391798079,1), 
  (380173619,2663815293829,1), (380392319,34265276935579,0), (382676400,35854705691183,0), (382725000,26546191351058,0), (383813640,2996048685008,1), (384059880,14684002537583,1), 
  (385665419,2188944147079,1), (389937240,7145105346758,1), (390330900,20022778955558,1), (391468140,29200617075008,0), (393319919,15291228342079,0), (394972319,25192465062454,1), 
  (395482619,28868383683829,0), (395701319,18433350199954,1), (397591740,33349673736758,0), (398034000,36918833005433,1), (400899780,5075660794583,0), (400974419,28393512537079,1), 
  (401606100,4308703453433,1), (403137119,41970667878829,1), (403355819,31535634394954,1), (405246240,17517747001133,0), (405639900,30395420609933,1), (405688500,21086906269808,0), 
  (406777140,39573258729383,1), (408628919,41495796732079,1), (411010319,2601423464329,1), (414431640,23741331993758,0), (414677880,35429285846333,0), (417935819,22462822521829,0), 
  (418446119,26138741143204,0), (418664819,15703707659329,0), (420438600,33416225021558,0), (420948900,40768062264308,0), (422332380,19597359110708,0), (423863280,41652870838958,1), 
  (424569600,40885913497808,1), (426100619,39241025338204,0), (428093100,17584298285933,1), (428209740,12058461919883,1), (428652000,15627621188558,1), (429986880,3765432375083,0), 
  (431592419,38766154191454,0), (433973819,41908276049329,0), (435747600,1752371550308,1), (436257900,9104208793058,0), (439172280,9989017367708,0), (439246919,9831943260829,1), 
  (440899319,19733179981204,1), (441628319,12974065118704,0), (443402100,27956939940308,1), (443912400,35308777183058,0), (446826780,36193585757708,0), (447533100,35426628416558,1), 
  (448553819,32835464176204,0), (449064119,36511382797579,0), (451173240,6599176838633,1), (452704140,28654688566883,0), (456208319,3901253245579,1), (456718619,7577171866954,1), 
  (458711100,38329581594683,0), (458827740,32803745228633,1), (459221400,3644923711808,1), (460358640,12822761831258,0), (460604880,24510715683833,0), (462210419,7102300720204,0), 
  (463862819,17003537440579,0), (464373119,20679456061954,0), (464591819,10244422578079,1), (466482240,16971818493008,0), (466875900,29849492101808,1), (466924500,20540977761683,0), 
  (469864919,20204584915204,1), (471517319,30105821635579,1), (472027619,33781740256954,1), (472246319,23346706773079,0), (474136740,1139891757383,1), (474530400,14017565366183,0), 
  (477444780,14902373940833,0), (478151100,14135416599683,1), (479171819,1171610704954,0), (479682119,4847529326329,0), (479900819,36448990968079,0), (482184900,40222133756183,0), 
  (482233500,30913619416058,1), (485173919,4372658179579,1), (485805600,40339984989683,1), (487336619,17949813521329,1), (487555319,7514780037454,1), (489445740,11512533411758,1), 
  (492753780,25275015595208,1), (492828419,17474942374579,1), (493460100,24508058254058,0), (494480819,27376179094954,0), (494991119,31052097716329,1), (495209819,20617064232454,0), 
  (497100240,37717101801758,1), (498877380,29424072256958,0), (500482919,30577226569579,1), (501114600,8676131518433,1), (502135319,40478463289954,1), (502645619,2117886785704,1), 
  (502864319,33719348427454,1), (506285640,1904191668758,1), (506531880,13592145521333,1), (508062780,35647657249583,1), (508137419,1643015638954,0), (508769100,34880699908433,0), 
  (510300119,15220170980704,0), (510518819,4785137496829,1), (512292600,11579084696558,0), (512409240,6053248330508,0), (515791919,14745299833954,0), (516423600,19048773172808,0), 
  (517444319,24646536554329,0), (517954619,28322455175704,1), (518173319,17887421691829,0), (519947100,37783653086558,0), (521594640,12276833323133,1), (521840880,23964787175708,0), 
  (523371780,3983803778333,0), (525098819,37748820749329,0), (525827819,30989705886829,1), (527718240,16425889984883,0), (529495380,8132860440083,1), (531100919,40949868223954,1), 
  (531732600,29421414827183,0), (533263619,12490528440079,1), (537149880,34337428830083,0), (538755419,12015657293329,1), (539387100,13589488091558,1), (543027240,26798531639258,0), 
  (543469500,30367690907933,0), (544558140,6817548241883,1), (546335280,40561013822708,0), (546409919,25117941488329,0), (548062319,35019178208704,1), (548572619,38695096830079,0), 
  (550565100,16492441269683,1), (550681740,10966604903633,1), (551075400,23844278512433,0), (551124000,14535764172308,1), (552458880,2673575358833,0), (553989780,24729087087083,1), 
  (554064419,38220225683329,1), (555716819,6084967278079,1), (556227119,9760885899454,0), (556445819,41362347541204,1), (558729900,8012351776808,0), (558778500,40740332562308,0), 
  (559867140,17190189896258,0), (560113380,28878143748833,0), (561718919,9286014752704,1), (563371319,19187251473079,1), (565990740,21339246558008,0), (569373419,22388298947704,1), 
  (570005100,34334771400308,1), (571025819,32289535668079,1), (571536119,35965454289454,0), (573528600,11033156188433,0), (573645240,5507319822383,1), (574038900,18384993431183,0), 
  (574087500,9076479091058,1), (575176140,27562831550633,1), (575422380,39250785403208,0), (576953280,19269802005833,0), (577027919,35490583142704,0), (578680319,3355324737454,0), 
  (579190619,7031243358829,1), (581183100,37237724578433,1), (581299740,31711888212383,0), (583076880,23418858667583,1), (585314100,2670917929058,1), (586845119,20133527553829,0), 
  (587063819,9698494069954,1), (588837600,21405797842808,1), (588954240,15879961476758,0), (589396500,19449120745433,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 46649581253641, [
  (5216519,36533688029483,0), (5443319,35751034965983,0), (10708319,33288246368483,1), (12428640,52488807690916,0), (12712680,49655895710941,0), (16869719,48673372355483,1), 
  (17531640,17269419833416,0), (20525519,38675407561358,0), (21972719,31063678426733,0), (24316319,41299863876608,1), (25628519,21065713632608,1), (25855319,20283060569108,0), 
  (26717040,8845323008041,0), (27001080,6012411028066,0), (27556319,14413162592858,1), (31120319,17820271971608,0), (31820040,28596736468666,1), (32104080,25763824488691,0), 
  (35040600,24692989904641,1), (36806400,17741278041391,0), (37281719,33205397958608,0), (40143600,44444403365266,0), (42384719,15595704029858,0), (45246600,9225015507766,0), 
  (45651600,11665140406516,1), (46040519,5597739235733,0), (50754600,31416553867141,0), (51143519,42958846625108,1), (51532319,2352297574733,0), (56133000,44031924048016,0), 
  (57693719,17737423561733,1), (58355640,10368323564041,0), (58639680,7535411584066,1), (61236000,8812536190516,0), (62796719,127729632983,0), (65140319,10363915082858,0), 
  (68380319,38448015117233,1), (68561640,49871150485291,1), (71555519,27490872228233,0), (71782319,26708219164733,0), (77747040,41447053659916,1), (78105719,2269449164858,1), 
  (82733400,30591595232641,0), (83134080,3394753822441,0), (83208719,39630556554233,1), (85552319,49866742004108,1), (86070600,2323919238391,1), (87953040,25979079263041,1), 
  (88792319,22980040720358,0), (91173600,22075332699016,1), (91967519,12022897831358,0), (92356319,26387150099108,0), (96276600,41826746159641,0), (96681600,44266871058391,0), 
  (101784600,9047483200891,0), (103620719,24162582157358,1), (105964319,34398767607233,1), (106887600,28798896661516,0), (107276519,14164617363233,0), (109204319,7512066323483,0), 
  (109385640,42970054215916,1), (111067319,16789073678483,0), (112379519,51525724752608,0), (112606319,50743071689108,0), (114488640,7750666358416,1), (114772680,4917754378441,0), 
  (117369000,6194878984891,1), (117871319,48280283091608,0), (119591640,27502079819041,1), (119875680,24669167839066,0), (122472000,25946292445516,0), (124032719,8694607760483,0), 
  (124694640,47253493279666,1), (126376319,18930793210358,0), (129135719,46055715149858,0), (131479319,1321099281608,0), (132791519,36057750355733,1), (134719319,29405199315983,0), 
  (137894519,18448056426983,0), (138121319,17665403363483,1), (138866400,27973938027016,0), (139267080,777096616816,1), (142203600,54677063350891,1), (143969400,47725351487641,1), 
  (144444719,48197434681733,1), (147306600,19457675493391,1), (151891319,40823926202858,1), (152409600,39209088954016,0), (152814600,41649213852766,1), (153203519,20589775958858,0), 
  (155131319,13937224919108,0), (158306519,2980082030108,0), (158533319,2197428966608,1), (158695319,17344334297858,1), (163296000,19045196176141,1), (168399000,38796609636766,1), 
  (169959719,15119766356108,1), (172303319,25355951805983,1), (173615519,5121801561983,1), (178718519,42482908951358,0), (179107319,1876359900983,1), (180091080,48846801665566,1), 
  (185194080,13627413808066,0), (189896400,5604867360766,1), (190371719,54622593277358,1), (193233600,32307992684641,0), (194999400,25356280821391,0), (195955319,37972077443483,0), 
  (199130519,27014934554483,0), (203844600,19280143186516,1), (204622319,23769492893483,1), (205205400,9888306424516,0), (205680719,1793511491108,0), (211729680,50369802221566,1), 
  (213127319,49390804330358,0), (216367319,22504103046608,0), (216548640,17983326344041,1), (216832680,15150414364066,1), (218230319,31781110401608,1), (219429000,16427538970516,1), 
  (219769319,10764307094108,1), (221935680,34901827824691,0), (226092719,41296338412358,0), (226754640,2515351947166,0), (227038680,54653241285316,0), (229635000,959564573641,0), 
  (231195719,23686644483608,0), (231857640,22266765407791,1), (236224080,46229144459941,0), (236779319,7036128649733,0), (239954519,51049787078858,0), (240181319,50267134015358,1), 
  (241043040,13842668582416,0), (241327080,11009756602441,0), (245057519,33440093150108,1), (245284319,32657440086608,1), (245446319,47804345417858,1), (246029400,2987210155141,0), 
  (246146040,33594082043041,0), (246430080,30761170063066,0), (251132400,22738623615766,1), (251607719,8218670086733,1), (254469600,49441748939641,0), (256235400,42490037076391,1), 
  (257191319,46538955570983,1), (259572600,14222361082141,0), (259977600,16662485980891,1), (260366519,35581812681983,1), (262294319,28929261642233,0), (265696319,17189465689733,0), 
  (265858319,32336371020983,1), (267862680,47752145015941,0), (272019719,47721497007983,0), (275562000,13809881764891,0), (277784640,35117082599041,0), (279466319,40347988529108,0), 
  (280665000,33561295225516,0), (280778519,20113838285108,0), (282706319,13461287245358,0), (282887640,54868496059666,1), (287254080,23860073793691,1), (297534719,14643828682358,0), 
  (300396600,7321264812766,1), (302279040,30976424837416,1), (305499600,27072678273391,0), (306520319,41224318214108,0), (307265400,20120966410141,0), (311785319,38761529616608,1), 
  (312368400,39872379870766,1), (312843719,16785548214233,0), (316110600,14044828775266,0), (323711640,47967399790291,1), (325393319,46773147124733,1), (326592000,46411612416766,1), 
  (326705519,26538996880733,0), (328814640,12748011932791,0), (338358719,38678681206733,0), (339020640,52250838854041,1), (342014519,28680716412608,1), (343387080,21242416588066,1), 
  (343461719,21068987277983,0), (343942319,22028165372858,1), (352220519,48432129873233,1), (352447319,47649476809733,0), (352609319,7825580822858,0), (353192400,32971283601391,1), 
  (353309040,8607354171166,1), (356529600,4703607607141,1), (358770719,23210706809858,0), (362037600,26895145966516,0), (363398400,17503309204516,1), (364354319,6560190975983,1), 
  (366217319,15837198330983,1), (367529519,50573849405108,0), (369457319,43921298365358,0), (372632519,32964155476358,1), (377622000,24042541750516,1), (379182719,7742732412983,0), 
  (379844640,45349742584666,1), (384285719,45103839802358,1), (384947640,10130354727166,0), (386629319,369223934108,0), (390050640,29881768187791,0), (393044519,17496181079483,1), 
  (393433319,31860433347233,0), (394417080,53844147239941,0), (399236040,21457671362416,1), (399520080,18624759382441,1), (404697719,29635865405483,1), (407041319,39872050855358,1), 
  (407559600,37305338259016,1), (409325400,30353626395766,0), (409442040,5989696965541,0), (410281319,12985349571608,1), (412662600,2085950401516,1), (413683319,1245553619108,1), 
  (413845319,16392458950358,0), (419531400,14885651998891,0), (423273600,44028902221516,0), (425109719,14167891008608,1), (426055680,396346477816,0), (430693319,52488176492858,0), 
  (436261680,39899173399066,0), (439360319,38285591942858,0), (440418719,16309610540483,0), (441364680,4679785541566,0), (445521719,53670717929858,1), (451105319,37020202095983,1), 
  (454507319,25280406143483,0), (455653080,16007102176816,0), (459772319,22817617545983,0), (465458400,27735969190141,0), (469200600,1908418094641,0), (470561400,47487382650766,0), 
  (473898600,19219706656516,0), (474303600,21659831555266,0), (474692519,10595084810108,1), (479795519,47956192199483,1), (480022319,47173539135983,0), (482188680,52749490590316,1), 
  (484785000,54026615196766,1), (486345719,22734769136108,0), (487291680,17530102732816,0), (491448719,5125075207358,1), (492110640,40114428173416,1), (492394680,37281516193441,0), 
  (493792319,15361260657233,0), (494991000,38558640799891,1), (500207519,32488217802608,1), (500434319,31705564739108,1), (500596319,46852470070358,1), (506399040,51441744808666,1), 
  (506683080,48608832828691,0), (506757719,7266794739233,0), (511786080,13389444971191,1), (514722600,12318610387141,0), (516488400,5366898523891,0), (516605040,35973770411791,1), 
  (520619519,17020243405733,1), (520846319,16237590342233,0), (521008319,31384495673483,1), (525333600,54261562207141,1), (526111319,13774801744733,0), (530436600,19042174349641,1), 
  (533218680,30380419924066,1), (535539600,38793587810266,1), (543140640,17745357507166,1), (543424680,14912445527191,1), (546021000,16189570133641,1), (548527680,34663858987816,0), 
  (552684719,13691953334858,0), (555028319,23928138784733,1), (556340519,3693988540733,1), (557713080,26239762162441,1), (557787719,51053060724233,0), (561443519,41055095930108,1), 
  (561670319,40272442866608,1), (562532040,48824087603041,1), (563371319,34402544890358,1), (566773319,22662748937858,0), (566935319,37809654269108,1), (567518400,37968629175766,1), 
  (567919080,10771787765566,1), (570855600,9700953181516,1), (572738040,33356113206166,1), (573096719,53194780256108,1), (576363600,31892491540891,0), (586569600,16424517144016,0), 
  (587347319,22341679872233,0), (589351680,27762762718441,1), (594454680,47514176179066,1), (598611719,20117111930483,1), (600955319,30353297380358,1), (602267519,10119147136358,1), 
  (604195319,3466596096608,1), (604376640,34879113762166,1), (607597319,46697601462233,0), (613562040,26455016936791,0), (618665040,46206430397416,0), (618949080,43373518417441,1), 
  (622679519,49621974057608,1), (624607319,42969423017858,0), (626988600,7083295975891,0), (628171319,46376532396608,1), (628754400,131584112641,0), (632091600,26834709436516,1), 
  (632496600,29274834335266,1), (633274319,28766838467858,1), (633857400,19882997573266,1), (634332719,6790857065483,0), (637599600,49026247795891,1), (641779319,54388149904733,0), 
  (642978000,6670816658641,0), (643091519,34153999660733,1), (645200640,27978017492791,1), (648081000,26422230119266,0), (650587680,44896518973441,1), (653184000,46173643579891,1), 
  (655406640,12510043095916,1), (655690680,9677131115941,1), (659847719,28683990057983,1), (660509640,32261456556541,0), (665431319,12033474224108,1), (667294319,21310481579108,0), 
  (668606519,1076331335108,0), (668833319,293678271608,0), (669695040,23837359731166,0), (673709519,38437438724483,0), (674098319,52801690992233,0), (679784400,32733314764516,1), 
  (679901040,8369385334291,0), (680259719,13216015661108,1), (687706319,5842507182233,0), (689018519,40579158256358,0), (694121519,22969464327608,1), (694510319,37333716595358,0), 
  (696514680,2776034846566,1), (699111000,4053159453016,0), (701333640,25360360287166,0), (701617680,22527448307191,0), (704214000,23804572913641,0), (706436640,45111773747791,0), 
  (709317000,43555986374266,0), (709430519,25111183859483,0), (714760319,6718836867233,0), (715906080,33854764942441,0), (721083719,37250868185483,0), (726112080,18386790545566,1), 
  (726186719,19641174256733,1), (728530319,29877359706608,0), (730814400,10364244098266,0), (730931040,40971115986166,0), (731770319,2990658422858,1), (734945519,47004316851983,0), 
  (735172319,46221663788483,0), (735334319,6397767801608,1), (739254600,1847981564641,1), (740437319,43758875190983,0), (744762600,24039519924016,1), (746598719,4173199859858,0), 
  (749865600,43790933384641,1), (752363640,2991289620916,0), (752647680,158377640941,1), (755244000,1435502247391,1), (757750680,19909791101566,0), (761907719,6314919391733,0), 
  (765450000,40938329168641,1), (767010719,43676026781108,1), (770666519,33678061986983,0), (772113719,26066332852358,1), (772594319,27025510947233,0), (775769519,16068368058233,0), 
  (775996319,15285714994733,0), (780872519,53429475447608,1), (781261319,12822926397233,1), (781961040,18602045319916,1), (785181600,14698298755891,0), (787422719,28208052384233,0), 
  (790689600,36889837115266,0), (792525719,10598358455483,1), (795387600,54201125677141,1), (795792600,1670449257766,0), (800895600,21421862718391,0), (801511319,37178847987233,1), 
  (801673319,52325753318483,0), (803677680,32760108292816,0), (808496640,373632415291,1), (808780680,52511521753441,1), (812937719,50101185376733,0), (813599640,20125045875916,1), 
  (813883680,17292133895941,0), (816593519,40103220582608,1), (822085319,36857778921608,0), (823069080,8868037070566,0), (828172080,28619450531191,1), (828246719,52242904908608,0), 
  (833349719,34633210979858,0), (835693319,44869396429733,0), (836211600,47300029407766,0), (837005519,24635246185733,1), (838933319,17982695145983,0), (842335319,6242899193483,0), 
  (854707680,10391037626566,0), (857028600,18804205512766,0), (857417519,9167271788858,1), (859345319,2514720749108,1), (859810680,30142451087191,1), (861208319,11791728104108,0), 
  (862520519,46528379178233,1), (862747319,45745726114733,0), (864629640,52726776527791,1), (869732640,17507388670291,1), (870016680,14674476690316,0), (874835640,37258802130916,1), 
  (877829519,48670098710108,1), (879202080,6250379864941,1), (879276719,41058369575483,0), (883159319,30277751717858,1), (884305080,26001793325566,1), (884860319,24407853741608,0), 
  (888035519,13450710852608,0), (888262319,12668057789108,1), (888424319,27814963120358,1), (889124040,48586118766166,1), (894110400,37730660338891,1), (894227040,13366730908666,1), 
  (894585719,43200089107358,0), (899213400,2511272481391,1), (902550600,29214397805266,0), (902955600,31654522704016,0), (903344519,15592430384483,0), (915943680,27524793881566,1), 
  (923756519,124455987608,1), (935051040,6465634639291,0), (935335080,3632722659316,0), (935409719,12264140313608,0), (940037400,50580977530141,0), (940438080,23384136119941,1), 
  (940512719,49625247702983,0), (942856319,4890631834733,0), (943374600,22313301535891,1), (945257040,45968461560541,1), (948477600,42064714996516,1), (959088600,29036865498391,1), 
  (964467000,41652235679266,1), (964580519,24159308511983,0), (969570000,6432847821766,1), (971792640,27740048655916,0), (972076680,24907136675941,1), (975175319,3304172922233,0), 
  (976233719,36298992837983,1), (977179680,44658550136566,1), (981336719,18689298909233,0), (981998640,12272074259041,0), (986439719,1079604980483,1), (986920319,2038783075358,0), 
  (988783319,11315790430358,1), (990095519,46052441504483,1), (991184040,3847977433666,1), (995198519,28442747575733,0), (995425319,27660094512233,1), (996287040,23599390894291,1), 
  (996571080,20766478914316,1), (1001273400,12743932467016,1), (1001748719,3221324512358,0), (1004610600,39447057790891,0), (1005015600,41887182689641,0), (1010118600,6667794832141,0), 
  (1010507519,30584467107608,0), (1015221600,26419208292766,1), (1015837319,12192120115358,0), (1015999319,27339025446608,0), (1018003680,37757453867191,0), (1022822640,5370977989666,1), 
  (1023106680,2538066009691,1), (1025703000,3815190616141,1), (1029607319,35350642954733,0), (1033028640,44873804910916,0), (1036022519,52477600100108,1), (1036411319,11871051049733,1), 
  (1042214040,36449708085541,0), (1042572719,27256177036733,1), (1047317040,1230320228041,0), (1047601080,53368209566191,1), (1047675719,9646483107983,1), (1050537600,52297374982141,1), 
  (1052303400,45345663118891,1), (1052420040,20981733688666,1), (1055640600,17077987124641,0), (1057406400,10126275261391,1), (1060743600,36829400585266,0), (1061148600,39269525484016,0), 
  (1062509400,29877688722016,1), (1062984719,11788202639858,0), (1066251600,4050137626516,1), (1069033680,15388383200941,1), (1070431319,4414694160983,0), (1071354600,23801551087141,0), 
  (1071743519,39151345235108,1), (1073671319,32498794195358,0), (1073852640,37972708641541,1), (1075534319,41775801550358,1), (1076846519,21541651306358,0), (1077073319,20758998242858,1), 
  (1082338319,18296209645358,0), (1083396719,51291029561108,1), (1086939000,20948946871141,1), (1089161640,42256147705291,1), (1090843319,43917521082233,1), (1092155519,23683370838233,1), 
  (1093528080,11247725439316,1), (1093602719,16071641703608,1), (1097485319,5291023845983,1), (1098631080,30999138899941,0), (1102361519,43434784298858,1), (1102588319,42652131235358,0), 
  (1102750319,2828235248483,0), (1103333400,22976592452641,0), (1103450040,53583464340541,0), (1108436400,42728005913266,1), (1108911719,18213361235483,1), (1111773600,14460329919016,1), 
  (1114495319,1562845401608,0), (1116358319,10839852756608,1), (1116876600,34211743379641,1), (1117281600,36651868278391,1), (1117670519,45576503830733,1), (1122384600,1432480420891,0), 
  (1122773519,27966809901983,0), (1123162319,42331062169733,1), (1125166680,12770725995316,0), (1127763000,14047850601766,1), (1129323719,2745386838608,0), (1129985640,35355051435916,1), 
  (1130269680,32522139455941,1), (1132866000,33799264062391,0), (1134426719,40106494227983,0), (1136770319,50342679677858,1), (1138082519,30108529433858,1), (1140191640,19887077039041,1), 
  (1143412319,11716182441608,0), (1143574319,26863087772858,1), (1149661080,8630068233691,0), (1154764080,28381481694316,0), (1157182319,34874705280983,0), (1159466400,20358935247016,1), 
  (1163597519,52001662426358,1), (1163824319,51219009362858,0), (1164569400,40110348707641,0), (1167906600,11842672713391,1), (1168311600,14282797612141,1), (1170147719,26780239362983,1), 
  (1173414600,34034211072766,0), (1176196680,45372456647191,0), (1177594319,19406730884108,0), (1178793000,46649581253641,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 40043043393979, [
  (340319,22039233981077,0), (508680,75903209560804,1), (583319,14673531887327,0), (1428840,26472473856454,1), (2041319,49881587895452,1), (2284319,42515885801702,1), 
  (2721600,17975399921104,1), (3207600,67914860116729,0), (3742319,77723941809827,0), (3985319,70358239716077,0), (4422600,73660107749854,0), (4568400,17179904094979,1), 
  (4908600,44197299374854,1), (5443319,26164027153577,1), (5686319,18798325059827,1), (6123600,49942547007979,0), (6531840,34722060201454,1), (6609600,20479738632979,0), 
  (6632280,6400444604179,1), (6804000,24575068997104,0), (7144319,54006381067952,1), (7312680,60435235163929,0), (7387319,46640678974202,1), (8232840,11004499459579,1), 
  (8845319,2446466411702,0), (9013680,36717674422054,1), (9088319,74483032888577,0), (9253440,12654416728579,1), (9525600,2507425524229,0), (9671400,25429490439979,0), 
  (10011600,52446885719854,0), (10034280,38367591691054,0), (10546319,30288820326077,1), (10714680,13000113680179,0), (10789319,22923118232327,1), (11372400,1711929698104,1), 
  (11634840,42971646546454,1), (11735280,14650030949179,1), (12247319,58131174240452,0), (12415680,68684821508929,1), (12490319,50765472146702,0), (13335840,19254085804579,0), 
  (13948319,6571259584202,1), (14191319,78607826061077,0), (15036840,74938793633329,1), (15137280,46617178036054,1), (15649319,34413613498577,0), (15892319,27047911404827,0), 
  (16838280,22899617294179,1), (17350319,62255967412952,0), (17518680,76934407853929,1), (17593319,54890265319202,1), (18030600,42724158956104,1), (18176400,65646223871854,0), 
  (18438840,27503672149579,1), (18516600,13261350581104,0), (18539280,78584325122929,0), (18711000,17356680945229,1), (19051319,10696052756702,1), (19219680,53216847112054,0), 
  (19294319,3330350662952,0), (19459440,29153589418579,1), (19877400,41928663129979,1), (20217600,68946058409854,1), (20752319,38538406671077,0), (20995319,31172704577327,1), 
  (21432600,74691306042979,1), (21918600,45228497667979,0), (21941280,31149203639179,1), (22113000,49323828032104,1), (22453319,66380760585452,1), (22696319,59015058491702,1), 
  (23279400,73895810216854,0), (23541840,35753258494579,1), (23619600,21510936926104,0), (23642280,7431642897304,1), (23814000,25606267290229,1), (24397319,7455143835452,0), 
  (24562440,37403175763579,0), (25855319,42663199843577,1), (26023680,37748872715179,0), (26098319,35297497749827,1), (26263440,13685615021704,1), (26943840,67720405581454,0), 
  (27021600,53478084012979,0), (27216000,57573414377104,1), (27556319,70505553757952,0), (27799319,63139851664202,1), (27964440,69370322850454,0), (28722600,29760523271104,0), 
  (28745280,15681229242304,1), (29257319,18945639101702,1), (29425680,69716019802054,0), (29500319,11579937007952,1), (29937600,35505770904229,1), (30423600,6042962529229,0), 
  (30618000,10138292893354,1), (30958319,46787993016077,0), (31201319,39422290922327,0), (32124600,61727670357979,0), (32319000,65823000722104,1), (32659319,74630346930452,0), 
  (32902319,67264644836702,1), (33848280,23930815587304,0), (34360319,23070432274202,0), (34528680,77965606147054,0), (34603319,15704730180452,1), (34768440,53902348453579,0), 
  (35040600,43755357249229,0), (35549280,213254845429,1), (36061319,50912786188577,0), (36304319,43547084094827,0), (36469440,30184787711704,0), (36887400,42959861423104,1), 
  (37149840,4817309700829,1), (37762319,78755140102952,1), (37930680,30530484663304,1), (38005319,71389438009202,0), (38442600,75722504336104,0), (38588400,19242300681229,1), 
  (38850840,60502017529579,0), (39706319,19829523352952,1), (40289400,74927008509979,1), (41164319,55037579361077,1), (41332680,62497631750179,0), (41407319,47671877267327,0), 
  (41990400,51209447768104,0), (42330600,78226843047979,1), (42353280,64147549019179,1), (42525000,2919904841479,0), (43108319,75514231181702,1), (43273440,14716813314829,1), 
  (43691400,27491887026229,1), (43953840,68751603874579,0), (44031600,54509282306104,1), (44226000,58604612670229,1), (44566319,31320018619202,0), (44809319,23954316525452,1), 
  (44974440,70401521143579,0), (45246600,60254529939229,0), (45927000,34887051928354,1), (46267319,59162372533577,1), (46435680,70747218095179,0), (46510319,51796670439827,1), 
  (46675440,46683960401704,1), (46947600,36536969197354,0), (47433600,7074160822354,1), (47456280,72397135364179,0), (47968319,7602457877327,1), (48136680,47029657353304,0), 
  (48211319,236755783577,0), (48376440,22966399659829,0), (48648600,12819408455479,1), (49157280,48679574622304,1), (49329000,66854199015229,0), (49669319,35444811791702,0), 
  (49837680,23312096611429,1), (49912319,28079109697952,0), (50077440,78651107488579,0), (50757840,53283629477704,0), (50858280,24962013880429,0), (51030000,43136638273354,1), 
  (51370319,63287165706077,0), (51613319,55921463612327,0), (51778440,54933546746704,0), (52050600,44786555542354,1), (52196400,67708620458104,1), (52536600,15323747167354,0), 
  (52559280,1244453138554,0), (53071319,11727251049827,1), (53314319,4361548956077,1), (53751600,21068994800479,1), (53897400,43991059716229,1), (54159840,5848507993954,0), 
  (54260280,56929160967304,0), (54432000,75103785360229,1), (54772319,39569604964202,1), (55015319,32203902870452,1), (55598400,20273498974354,1), (55860840,61533215822704,0), 
  (55938600,47290894254229,1), (56473319,67411958878577,1), (56641680,7844122214554,1), (56716319,60046256784827,0), (57153600,53036141887354,1), (57639600,23573333512354,1), 
  (57662280,9494039483554,1), (57834000,27668663876479,1), (58174319,15852044222327,0), (58417319,8486342128577,1), (58854600,29318581145479,0), (59000400,52240646061229,0), 
  (59340600,79258041341104,1), (59363280,65178747312304,1), (59535000,3951103134604,0), (59875319,43694398136702,0), (60118319,36328696042952,0), (60283440,15748011607954,1), 
  (60555600,5601020403604,1), (60701400,28523085319354,0), (60963840,69782802167704,0), (61064280,41461186570429,0), (61236000,59635810963354,1), (61819319,64171049957327,1), 
  (61984440,71432719436704,0), (62256600,61285728232354,0), (62664840,46065241425829,0), (62765280,17743625828554,1), (63520319,12611135301077,1), (64365840,22347680683954,0), 
  (64638000,12200689479604,0), (65146680,48060855646429,0), (65221319,40453489215452,1), (65386440,23997597952954,1), (65658600,13850606748604,0), (65804400,36772671664354,1), 
  (66144600,63790066944229,1), (66679319,75661545223577,0), (66847680,24343294904554,0), (66922319,68295843129827,0), (67767840,54314827770829,1), (67845600,40072506202354,1), 
  (68380319,24101630567327,0), (68623319,16735928473577,1), (69206400,68739818751229,0), (69546600,16354945460479,0), (69569280,2275651431679,0), (70081319,51943984481702,1), 
  (71247600,72039653289229,0), (71782319,384069825452,1), (71950680,32592881249554,1), (72025319,72420636302327,1), (72190440,8529623556079,0), (72462600,77784900922354,0), 
  (72608400,21304697267479,0), (72870840,62564414115829,0), (73483319,28226423739827,1), (73726319,20860721646077,1), (74163600,54067340180479,1), (74649600,24604531805479,0), 
  (74844000,28699862169604,1), (75184319,56068777654202,0), (75427319,48703075560452,0), (75864600,30349779438604,0), (76373280,66209945605429,0), (76545000,4982301427729,1), 
  (76885319,4508862997952,0), (77128319,76545429474827,1), (77293440,16779209901079,0), (77565600,6632218696729,1), (77711400,29554283612479,1), (77973840,70814000460829,0), 
  (78051600,56571678892354,0), (78074280,42492384863554,0), (78586319,32351216912327,1), (78754680,17124906852679,0), (78829319,24985514818577,1), (78994440,72463917729829,1), 
  (79412400,5836722870604,1), (79752600,32854118150479,1), (80287319,60193570826702,1), (80455680,72809614681429,0), (80530319,52827868732952,0), (80695440,48746356987954,1), 
  (81453600,9136557408604,0), (81648000,13231887772729,1), (81988319,8633656170452,0), (82156680,49092053939554,0), (82231319,1267954076702,0), (82396440,25028796246079,0), 
  (83689319,36476010084827,0), (83932319,29110307991077,0), (84097440,1311235504204,0), (84369600,70566512870479,0), (84515400,14086309215604,0), (84777840,55346026063954,0), 
  (85050000,45199034859604,0), (85390319,64318363999202,0), (85633319,56952661905452,1), (85798440,56995943332954,0), (86216400,69771017044354,1), (86579280,3306849724804,1), 
  (87091319,12758449342952,0), (87334319,5392747249202,1), (88280280,58991557553554,0), (88792319,40600803257327,0), (89035319,33235101163577,1), (89618400,22335895560604,1), 
  (89958600,49353290840479,0), (89981280,35273996811679,0), (90153000,53448621204604,0), (90493319,68443157171702,0), (90661680,9906518800804,1), (90736319,61077455077952,1), 
  (90901440,65245529677954,0), (91659600,25635730098604,1), (91682280,11556436069804,0), (91854000,29731060462729,1), (92194319,16883242515452,0), (92437319,9517540421702,0), 
  (92602440,41527968936079,1), (92874600,31380977731729,1), (93020400,54303042647479,0), (93360600,1918169356729,1), (93555000,6013499720854,1), (93895319,44725596429827,1), 
  (94063680,41873665887679,1), (94138319,37359894336077,1), (94303440,17810408194204,0), (94575600,7663416989854,1), (95596319,72567950344202,0), (95839319,65202248250452,1), 
  (96004440,73495116022954,1), (96276600,63348124818604,0), (97297319,21008035687952,0), (97540319,13642333594202,1), (97705440,49777555281079,1), (97977600,39630564076729,1), 
  (98123400,62552628992479,1), (98463600,10167755701729,1), (98486280,75490730243554,1), (98998319,48850389602327,1), (99241319,41484687508577,1), (99406440,26059994539204,1), 
  (99678600,15913003334854,0), (99824400,38835068250604,1), (100699319,76692743516702,0), (100942319,69327041422952,1), (101107440,2342433797329,0), (101525400,15117507508729,1), 
  (101787840,56377224357079,0), (101865600,42134902788604,0), (101888280,28055608759804,0), (102400319,25132828860452,0), (102568680,2688130748929,0), (102643319,17767126766702,1), 
  (103226400,70802215337479,1), (103488840,32659663615204,0), (104269680,58372838577679,1), (104344319,45609480681077,0), (104509440,34309580884204,0), (104927400,47084654595604,1), 
  (105290280,60022755846679,1), (105462000,78197380239604,1), (105802319,1415268118577,0), (106045319,73451834595452,0), (106210440,10592020142329,0), (106482600,445028937979,1), 
  (106991280,36305195104804,0), (107503319,29257622032952,0), (107671680,10937717093929,0), (107746319,21891919939202,0), (108591840,40909249960204,1), (109204319,57099975947327,0), 
  (109372680,66622424922679,0), (109447319,49734273853577,1), (109612440,42559167229204,1), (110030400,55334240940604,0), (110292840,17191689218329,1), (110393280,68272342191679,1), 
  (110905319,5540061291077,0), (111148319,77576627767952,0), (111313440,18841606487329,1), (111993840,72876397047079,0), (112071600,58634075478604,0), (112094280,44554781449804,1), 
  (112606319,33382415205452,1), (112774680,19187303438929,1), (112849319,26016713111702,1), (113014440,74526314316079,0), (113286600,64379323111729,0), (113772600,34916514736729,0), 
  (114307319,61224769119827,0), (114550319,53859067026077,0), (115133400,63583827285604,0), (115668000,15294284358979,0), (116008319,9664854463577,0), (116176680,51154450525804,0), 
  (116251319,2299152369827,0), (116688600,16944201627979,1), (116834400,39866266543729,0), (117709319,37507208377952,1), (117877680,27436889783929,0), (117952319,30141506284202,1), 
  (118797840,57408422650204,1), (118898280,29086807052929,1), (119410319,65349562292327,0), (119653319,57983860198577,0), (119818440,59058339919204,1), (120236400,71833413630604,1), 
  (120599280,5369246311054,1), (120771000,23543870703979,1), (121111319,13789647636077,1), (121279680,59404036870804,0), (121354319,6423945542327,1), (121791600,25193787972979,0), 
  (122199840,9973301166454,0), (122277600,75133248168604,1), (122300280,61053954139804,1), (122812319,41632001550452,1), (123055319,34266299456702,0), (123220440,11623218435454,0), 
  (123492600,1476227231104,1), (123978600,51415687426729,0), (124173000,55511017790854,1), (124513319,69474355464827,0), (124756319,62108653371077,1), (124921440,67307926264204,0), 
  (125193600,57160935059854,0), (125339400,680731404979,0), (125702280,13618832656054,1), (126214319,17914440808577,0), (126382680,67653623215804,0), (126457319,10548738714827,1), 
  (126622440,43590365522329,1), (127302840,18222887511454,1), (127380600,3980565942979,1), (127403280,69303540484804,0), (127575000,8075896307104,0), (127915319,45756794722952,1), 
  (128158319,38391092629202,0), (128323440,19872804780454,1), (128595600,9725813576104,0), (129104280,45585979742929,1), (129616319,73599148637327,0), (129859319,66233446543577,0), 
  (130024440,75557512609204,0), (130782600,35947713029854,0), (130805280,21868419001054,1), (130977000,40043043393979,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 12592742671627, [
  (291719,123499989379826,0), (2575800,106870263258877,1), (9083459,55255806272726,0), (9443099,51209349508376,1), (10716419,108458359151201,0), (12538919,81135937149326,0), 
  (13961160,57062981309452,1), (17350200,102743736980002,1), (17884800,960132682627,0), (22963500,105946517561002,0), (23221199,66604533437501,1), (32406599,34831494264626,1), 
  (36924660,24307270821952,0), (40848300,94313907572002,0), (45927000,73190807073502,1), (46184699,50226678193751,0), (47934180,20070750058477,1), (50519819,96884674778951,1), 
  (55010459,22500095785226,0), (55370099,18453639020876,0), (55622700,90187381293127,0), (56643419,75702648663701,1), (67894200,75351990723127,0), (68788559,37895279714351,1), 
  (69182219,74366423648576,0), (73483319,80506819535201,0), (79120800,81757551885127,0), (79606919,59324793419951,0), (81429419,32002371418076,0), (89268480,112441853633227,1), 
  (91752059,21517424470601,0), (92145719,57988568404826,1), (96446819,64128964291451,1), (102084300,49001841397627,1), (113469660,125304044825077,1), (114715559,5139569226851,1), 
  (115075199,1093112462501,0), (123900959,99476015430851,1), (132133680,68112458773477,0), (145435500,15322385212252,0), (146864459,83098160187101,1), (150319919,108978291063701,1), 
  (150504480,67129787458852,0), (159396660,59792623850077,0), (167402700,17483568861877,0), (170187599,62673848179001,0), (170406180,55556103086602,0), (171460919,119922857821826,0), 
  (173283419,92600435819951,0), (174705660,79991978650702,0), (177767460,58809952535452,1), (178629300,23889130023877,0), (183606059,82115488872476,1), (192791459,50342449699601,0), 
  (194424419,103545002578076,0), (197669160,47236268163202,1), (201592800,117242904913252,0), (205675200,4927213175002,0), (206671500,96119804414752,0), (208678680,42999747399727,1), 
  (211264319,108349173449576,0), (215754959,33964594455851,0), (216039960,46253596848577,0), (216114599,29918137691501,1), (216367200,113116378634377,0), (221980500,116319159215377,1), 
  (227049480,42017076085102,0), (228638700,98280988064377,0), (229533059,49359778384976,0), (229892699,45313321620626,1), (229926719,85830922319201,1), (235941660,34679912476327,1), 
  (239078099,13540282447751,1), (239330700,80360668146877,0), (252496559,32981923141226,0), (252856199,28935466376876,1), (254312460,33697241161702,0), (254639700,100560022947502,1), 
  (257191319,75593462962076,0), (261681959,1208883968351,1), (262828800,71930838738877,0), (265137419,27089014844951,1), (266911200,85724632377502,1), (269914680,123797166602227,1), 
  (274214160,22123556789452,1), (275819699,12557611133126,1), (275853719,53075211831701,1), (280154819,59215607718326,1), (283216500,71007093041002,0), (285005099,106894057337126,0), 
  (286278419,38033581603076,1), (288100919,10711159601201,0), (289874700,52968921890002,1), (297177660,115477331678827,1), (298783199,122289241266251,1), (303118319,42837752474576,0), 
  (308187180,111240810915352,0), (311064419,120442789734326,1), (311248980,90058784800102,1), (320141160,82721621191327,0), (321746699,105911386022501,1), (321780719,20319501344201,0), 
  (324064800,26618772564502,1), (326081819,26459897230826,0), (328147200,40412566203127,0), (332205419,5277871115576,1), (334027919,104064934490576,0), (338511960,81738949876702,1), 
  (338839200,22492246285627,1), (349521480,77502429113227,0), (351110700,7656855715627,1), (353895599,57760491605876,0), (355168919,115009501248701,0), (358413660,70165265504452,0), 
  (376499459,45429093126476,0), (376859099,41382636362126,1), (377111700,9935890598752,0), (378132419,98631646004951,0), (389383200,121209985405627,0), (390671219,97295420989826,0), 
  (399747960,36426883702327,1), (400075200,103289665488127,1), (402918419,54931368759326,0), (413600699,40399965047501,1), (415056960,56626238502952,0), (415384200,123489020288752,1), 
  (422426459,12673382638976,0), (425881919,38553513515576,0), (430659180,20616678566602,0), (436204559,28068566568101,1), (438347700,90733309801252,1), (445749599,118358556007751,1), 
  (448845419,22175658271826,1), (457922160,12296843643202,0), (459168059,11690711324351,1), (459561719,48161855258576,0), (461845800,82303480393252,0), (468713099,101980700764001,1), 
  (468931680,8060322879727,0), (471808919,5797803028076,0), (471993480,112987782141352,0), (476620200,78176954114377,1), (480885660,105650618532577,0), (482491199,117375884693126,1), 
  (491316959,89649302284601,0), (494772419,115529433161201,0), (496194660,125849973333202,0), (499256460,104667947217952,1), (505197000,48624024207877,0), (509789819,21546540657701,0), 
  (511855200,30585853056877,0), (514280459,73271447040851,0), (517735919,99151577917451,1), (519158160,93094262845702,0), (523081800,36991414218877,1), (528160500,15868313720377,1), 
  (528418199,84620174205626,1), (528452219,125137774904201,1), (532753319,5168685413951,1), (533229480,67675715966977,0), (537243959,56893591797101,0), (537528960,92111591531077,0), 
  (537603599,52847135032751,1), (537856200,32864887940002,1), (538876919,110096144675576,0), (543469500,36067668521002,1), (546045300,4235703731377,0), (548538480,87875070767602,0), 
  (551022059,72288775726226,1), (551415719,108759919660451,1), (553131180,56102031594727,1), (560567099,36469279789001,0), (561354300,24435058532002,1), (561840419,93718289431826,0), 
  (568440180,76301386395352,1), (571501980,55119360280102,1), (574345199,51864463718126,0), (574379219,92382064416701,0), (576128700,20308532253127,0), (583170959,24137881309601,1), 
  (586626419,50018012186201,0), (588400200,5473141683127,1), (595703160,67981551471952,0), (596949059,39533065238726,0), (597308699,35486608474376,0), (598764960,46799525356702,1), 
  (604705500,116865087723502,1), (606134459,7760026065851,0), (611363700,98826916572502,1), (614367180,10789965420352,0), (619912559,23155209994976,1), (624607319,65766749815826,1), 
  (627669000,84109377236002,1), (629457599,113445199434626,1), (630730919,44584723700576,0), (632737980,9807294105727,1), (637037460,34243169669827,0), (637364700,101105951455627,0), 
  (642876059,6777354751226,0), (643235699,2730897986876,1), (649636200,86270560885627,0), (652061459,101113800955226,1), (656939160,22669485297577,1), (660328200,68350240968127,1), 
  (665839559,116508984884351,0), (665941500,71553021549127,1), (666199199,112462528120001,0), (666233219,26870643441701,1), (676657919,11829013213076,0), (679902660,116023260186952,1), 
  (683826300,59920411560127,1), (687908700,73714205198752,0), (688803059,100131129640601,0), (697988459,68358090467726,1), (698600700,55793885281252,0), (699621419,121560643346201,0), 
  (704214000,58996665862252,1), (706789800,27164701072627,1), (710872200,40958494711252,1), (712126199,79706817632501,0), (712160219,120224418331076,1), (721236960,82284878384827,0), 
  (721311599,47933778459626,0), (721564200,23038174793752,1), (722098800,47364055873252,1), (724407419,77860366100576,0), (727177500,26240955374752,0), (729184680,99230383736602,0), 
  (734730059,67375419153101,0), (739424819,109986958973951,0), (747370919,61482510856826,1), (757693559,50997563909351,0), (759509460,69728522697952,1), (766878959,19224524736476,1), 
  (770518980,65492001934477,0), (772108200,121755913913752,1), (775111680,33718962761602,1), (779411160,58154838325702,1), (780657059,34619708665601,1), (781016699,30573251901251,1), 
  (783334800,2051989698877,0), (789842459,2846669492726,0), (790202099,124909698105251,1), (791475419,56049222371201,0), (793482480,32736291446977,1), (802374660,25399127838202,1), 
  (803980199,14195396657501,1), (806298300,95405764588252,0), (808315319,60853393242701,0), (810380700,109199558226877,1), (813384180,21162607074727,0), (814438919,39671367127451,0), 
  (816261419,12348945125576,0), (820745460,24416456523577,0), (826686000,94482018890377,1), (826977719,38335142112326,0), (831278819,44475537998951,0), (833344200,76443847739377,1), 
  (836129099,92153987617751,0), (837402419,23293511883701,0), (854242319,28097682755201,0), (858732959,79822589138351,1), (859092599,75776132374001,1), (870027480,7623580073227,1), 
  (872904719,5579431624826,1), (874620180,101960026277227,0), (881981460,105213875726077,1), (882308700,45967172135002,0), (882843300,70293053214502,0), (883329419,116647286773076,0), 
  (885151919,89324864771201,0), (889929180,122159381077852,0), (892990980,100977354962602,1), (895474559,78839917823726,1), (897617700,66166526935627,0), (904659959,47066878650851,1), 
  (905806800,37537342727002,0), (908115419,72947009527451,1), (909889200,51331136365627,0), (912892680,89403670590352,0), (918797699,58415605815626,0), (920581200,33410816448127,1), 
  (923132819,105073602400826,0), (931263480,88420999275727,0), (935856180,56647960102852,0), (940155660,81083835666952,1), (941761199,42037750571876,0), (941795219,82555351270451,0), 
  (944079300,24980987040127,1), (951165180,76847314903477,0), (954042419,40191299039951,1), (958526460,80101164352327,0), (958853700,20854460761252,0), (963119160,48328125179452,1), 
  (964365059,29706352092476,0), (964758719,66177496026701,1), (971125200,6019070191252,0), (973550459,124042798296476,0), (973910099,119996341532126,1), (977005919,23813443796201,0), 
  (987328559,13328496848726,1), (987722219,49799640782951,1), (992023319,55940036669576,1), (994088700,99372845080627,0), (996873599,103618486288376,1), (998146919,34758010554326,1), 
  (999969419,7435588552451,1), (1005315300,105778406242627,0), (1010292059,123060126981851,0), (1010651699,119013670217501,1), (1012401180,31535248729102,0), (1014986819,39562181425826,0), 
  (1015462980,10353222613852,0), (1019762460,34789098177952,1), (1025703000,104854660544752,1), (1028278800,73022695755127,1), (1030771980,30552577414477,0), (1032361200,86816489393752,1), 
  (1035364680,124889023618477,1), (1042800599,70862775800876,0), (1043053200,68896169476252,0), (1048666500,72098950057252,1), (1053735480,123906352303852,1), (1056219059,90304416494351,1), 
  (1056578699,86257959730001,0), (1058034960,22232742491077,0), (1068859919,84411508198076,1), (1070633700,74260133706877,0), (1073637180,112332667931602,0), (1079576219,110397705184826,1), 
  (1080998460,115586517380452,0), (1081325700,56339813789377,1), (1086939000,59542594370377,1), (1088367959,42153522077726,1), (1088727599,38107065313376,0), (1096600680,79576957444102,1), 
  (1100900160,104012833008202,0), (1102505699,53502249242501,1), (1102539719,94019849941076,1), (1104823800,47909984381377,0), (1111691099,21729210069626,0), (1111909680,99776312244727,1), 
  (1114971480,78594286129477,1), (1119270960,103030161693577,1), (1123863660,71257122520702,1), (1125109559,41170850763101,1), (1125469199,37124393998751,0), (1131869700,28948067532502,0), 
  (1134294959,9397811590226,1), (1134873180,67020601757227,1), (1135927919,62600364468701,0), (1137750419,35277942466826,1), (1142234460,70274451206077,0), (1143096300,35353628694502,0), 
  (1148175000,14230528196002,0), (1153243980,66037930442602,1), (1158891419,46222509224951,1), (1160713919,18900087223076,1), (1166059800,2597918207002,0), (1170142200,16391711845627,0), 
  (1171036559,8415140275601,1), (1171396199,4368683511251,1), (1171430219,44886284209826,0), (1173145680,54464246070352,0), (1176207480,33282219955102,0), (1180506960,57718095519202,0), 
  (1181854919,29844653981201,1), (1186447500,1674172509127,0), (1191516480,53481574755727,1), (1193105700,109745486735002,0), (1194359699,114100313644376,0), (1203545099,82327274471501,1), 
  (1203797700,91825166817502,0), (1206640919,112253862112451,0), (1211418180,41907890383477,0), (1214479980,20725864268227,0), (1219106700,112024521618127,0), (1229604419,95876006868701,1), 
  (1231378200,97189131048127,0), (1239927059,85391059921226,0), (1240286699,81344603156876,1), (1241742960,12406029344827,0), (1244621819,1893114365201,1), (1247683500,82471591711627,1), 
  (1250745419,106820573626826,1), (1252752480,8169508581352,0), (1254341700,64433420560627,1), (1257345180,102505954785352,1), (1265568300,70838981722627,1), (1272435599,33193708740251,1), 
  (1272654180,122705309585977,0), (1280015460,125959159034827,1), (1284608160,94186119861952,0), (1285956000,69915236024752,1), (1286213699,48588892669376,1), (1292614200,51877064873752,1), 
  (1295399099,16815853496501,0), (1296672419,74064863139326,1), (1299917160,114385474662577,0), (1303306200,33956744956252,0), (1308817559,36257494189976,1), (1309211219,72728638124201,0), 
  (1313512319,78869034010826,0), (1315577700,19121354386252,0), (1318362599,437998252751,1), (1319635919,57687007895576,1), (1321458419,30364585893701,0), (1322880660,81629764175077,0), 
  (1326804300,25526915548252,0), (1330886700,39320709186877,0), (1331781059,19879638946226,1), (1332140699,15833182181876,0), (1332174719,56350782880451,0), (1340966459,114216085150226,1), 
  (1341251460,80647092860452,0), (1347192000,24603169850377,1), (1352260980,76410572096977,1), (1353850200,6564998699377,1), (1354744559,3501783702476,0), (1356853680,44637532924102,0), 
  (1361153160,69073408488202,1), (1364289599,93791773142126,0), (1364542200,114754164158752,1), (1365076800,12970559861377,0), (1365562919,24931297408076,0), (1377708059,113233413835601,0), 
  (1378067699,109186957071251,0), (1378101719,23595072392951,0), (1379523960,68090737173577,0), (1379851200,8844033582502,0), (1384116660,36317698000702,1), (1399425660,56517052801327,1), 
  (1401031199,92809101827501,0), (1405366319,13357613035826,1), (1408428000,105400589052877,0), (1409856959,65082519418976,1), (1411489919,118285072297451,1), (1413312419,90962650295576,0), 
  (1418089680,125434952126602,1), (1422389160,23761342313827,0), (1423635059,80477703348101,0), (1423994699,76431246583751,0), (1424028719,116948847282326,0), (1426312800,93767979063877,0), 
  (1431391500,72644878565377,0), (1433398680,19524821550352,1), (1434453419,101907217053701,0), (1440759960,22778670999202,1), (1441087200,89641452785002,1), (1446598559,64099848104351,1), 
  (1446700500,92844233366002,1), (1446958199,60053391340001,0), (1446992219,100570992038576,0), (1449276300,61012268576377,1), (1451293319,106711387925201,0), (1453358700,74806062215002,1), 
  (1455783959,32326808931476,1), (1456362180,112878596439727,0), (1457416919,85529361809951,1), (1460661660,11204986626952,1), (1463723460,116132445888577,0), (1464050700,56885742297502,1), 
  (1469562059,47721992860601,0), (1474256819,90333532681451,1), (1482202919,41829084564326,0), (1483625160,104558761516327,0), (1487548800,48455912889502,1), (1492919219,67815281551076,1), 
  (1494634680,100322240752852,1), (1501995960,103576090201702,1), (1502070599,121634127056501,1), (1502323200,44329386610627,0), (1510512300,15700202402002,1), (1514594700,29493996040627,1), 
  (1515489059,14966282373101,0), (1515882719,51437426307326,0), (1517598180,67566530265352,0), (1520183819,57577822193951,0), (1524959460,70820379714202,1), (1525034099,105256271812751,1), 
  (1532907180,87765885065977,1), (1535968980,66583858950727,1), (1538452559,124697912506226,0), (1538812199,120651455741876,1), (1538846219,35059571063576,0), (1540595700,31773030923752,0), 
  (1544861160,59246695341952,0), (1551093419,118805004209951,0), (1560170160,79446050142577,1), (1561416059,108320057262476,0), (1561775699,104273600498126,0), (1563231960,58264024027327,0), 
  (1563559200,125126805813127,0), (1570601459,76547018089601,1), (1570961099,72500561325251,1), (1572234419,3640085591201,1), (1574056919,102427148966201,1), (1574241480,54027503263852,0), 
  (1583133660,46690339655077,1), (1584739199,87895745254376,1), (1584773219,2303860576076,1), (1589074319,8444256462701,1), (1595197919,113371715724326,1), (1597204980,21271792776352,0), 
  (1607343059,75564346774976,0), (1607702699,71517890010626,1), (1612037819,118175886595826,1), (1616888099,39744850837751,0), (1617106680,9698108404102,0), (1619983919,69671438478701,1), 
  (1621406160,34133983968202,0), (1624467960,12951957852952,0), (1630306559,59186491531226,0), (1630408500,83017520219752,0), (1630700219,95657635465451,0), (1635001319,101798031352076,1), 
  (1641124919,80616005236826,1), (1652375700,85178703869377,1), (1653270059,42808636287476,0), (1653372000,50261809732252,0), (1653629699,38762179523126,1), (1653663719,79279780221701,0), 
  (1657964819,85420176108326,0), (1664088419,64238149993076,0), (1671256800,38629199743252,1), (1675339200,52422993381877,1), (1676627219,62901924977951,0), (1678342680,90495527606602,0), 
  (1680928319,69042320864576,0), (1682642160,114931403170702,1), (1685703960,93749377055452,0), (1687051919,47860294749326,1), (1688874419,20537872747451,1), (1691644500,37705454045377,1), 
  (1693651680,110694882407227,0), (1696713480,89512856291977,0), (1699197059,10052925799976,1), (1699556699,6006469035626,1), (1701012960,113948731856077,1), (1701340200,54702028265002,1), 
  (1708382459,104389372003976,0), (1709529300,26072844056377,0), (1711837919,4160017503701,0), (1713611700,39866637695002,1), (1716615180,77939171919727,1), (1720914660,102375047483827,0), 
  (1722520199,115738099168751,0), (1722554219,30146214490451,0), (1724303700,21946317777502,1), (1726855319,36286610377076,1), (1731345959,88011516760226,0), (1731705599,83965059995876,1), 
  (1732978919,15104584261826,0), (1734801419,113891647636826,1), (1734985980,76956500605102,1), (1736575200,7110927207502,0), (1739578680,45183461432227,0), (1743878160,69619336996327,0), 
  (1745124059,103406700689351,0), (1745483699,99360243925001,1), (1745517719,13768359246701,1), (1754309459,71633661516476,0), (1755942419,124836214394951,0), (1757764919,97513792393076,0), 
  (1762576200,9389962090627,0), (1766841660,36863626508827,1), (1768087559,87028845445601,1), (1768189500,12592742671627,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 15142113497989, [
  (2551619,23059492048832,1), (3475019,45934763092457,1), (4592819,66988539335957,1), (7246260,87430327020514,0), (10206119,30156562654457,0), (13413600,15994801834489,0), 
  (16431660,104463296474014,1), (34274459,47401086626132,0), (36377100,58577225468239,0), (39395160,20936234730889,1), (39438900,64254881952739,1), (41928959,54498157231757,0), 
  (45927000,100306960765489,1), (46447020,54830942728039,0), (47457900,103145789007739,0), (49583459,61595227837382,0), (57237959,68692298443007,0), (59340600,101159649101989,0), 
  (62358660,63518658364639,1), (62402400,106837305586489,1), (64842239,41579813393357,1), (68283119,21950303968832,0), (70421400,19618727264614,1), (71442119,86933127499457,0), 
  (75937619,29047374574457,1), (77139659,87144682017632,0), (79096619,94030198105082,1), (81137819,11849760015332,0), (83592119,36144445180082,1), (84794159,94241752623257,0), 
  (85365900,23310243843364,0), (86751119,101127268710707,0), (87674519,124002539754332,1), (90867539,65709853452482,0), (91854000,59362322656114,0), (93384900,62201150898364,0), 
  (99100260,5541050801764,0), (101559420,30919274072164,1), (108285660,22574020255264,1), (108329400,65892667477114,0), (114817500,101944746289864,1), (122063760,48123474435514,1), 
  (124522920,73501697705914,0), (126128459,6456448516757,0), (131249160,65156443889014,1), (133732739,105453448843982,1), (137781000,18417684546739,0), (139311900,21256512788989,1), 
  (141387239,112550519449607,0), (145027260,90705898069264,0), (147486420,116084121339664,1), (151194600,19270372883239,1), (152482619,100018080630707,1), (160137119,107115151236332,0), 
  (161264520,15524090143039,0), (163296119,45988489390082,1), (170449920,32557059596539,0), (170950619,53085559995707,0), (171874019,75960831039332,0), (172991819,97014607282832,0), 
  (177176160,24211805779639,0), (182721539,24765215343107,1), (190376039,31862285948732,0), (195018959,70330083967382,1), (207191520,100688937410539,0), (210277739,50314669523357,1), 
  (223103160,109376653047139,0), (230155020,17161875667414,1), (231165900,65476721947114,1), (232186619,109862124840707,1), (236682119,51976371915707,0), (239340420,34194845120914,1), 
  (248419019,20822051718707,0), (251612039,88638850793732,0), (253118520,59744299301164,1), (256073519,27919122324332,1), (257191319,48972898567832,0), (259266539,95735921399357,0), 
  (266921039,102832992004982,0), (269030160,68432014937764,1), (269073900,111750662159614,1), (279218459,22288375252382,0), (286822739,121285375579607,1), (286872959,29385445858007,0), 
  (288975600,22545943931989,1), (291993660,111014438571514,1), (294477239,2272960808357,1), (294527459,36482516463632,1), (299045520,18799661191789,0), (300056400,67114507471489,0), 
  (302131739,9370031413982,1), (308230920,35832630645289,1), (320881619,3934663200707,1), (321489000,106858102862989,1), (323019900,109696931105239,1), (324040619,68917486731332,0), 
  (324964019,91792757774957,0), (326081819,112846534018457,0), (328536119,11031733806332,1), (328735260,53036831008639,0), (331194420,78415054279039,1), (331695119,76014557336957,0), 
  (333736319,119943604624082,1), (337920660,70069800462139,1), (340273019,105986898986207,1), (343466039,47694212684357,1), (355763459,93259081308632,1), (357866100,24183729456364,0), 
  (360884160,112652224095889,0), (360927900,29861385940864,0), (363417959,100356151914257,1), (367416000,65913464753614,0), (371022239,73243666864607,1), (378726959,114550293125507,1), 
  (380829600,66766153090114,1), (383847660,29125162352764,0), (386331239,87437808075857,0), (389772119,67808298651332,0), (390974159,125905606094507,1), (391910400,111334716629614,1), 
  (392931119,6681636805082,1), (400084920,80052839803414,0), (401509019,36653978454332,0), (406283159,13990261928882,1), (406811160,71707585986514,1), (409163519,43751049059957,0), 
  (410281319,64804825303457,0), (412356539,111567848134982,1), (413863020,105602293983664,1), (414873900,27807654886489,1), (416818019,50848119665582,0), (420011039,118664918740607,0), 
  (423048420,122635263437164,1), (429818400,31499171465239,1), (435320039,6749574574982,1), (436826520,22075232240539,1), (437837400,70390078520239,1), (443552760,13729978423639,0), 
  (455271959,59411513804882,0), (466516260,56312402057389,0), (472683600,110986362248239,1), (475173659,77863897379507,1), (475701660,73345371510889,0), (475745400,116664018732739,0), 
  (477130619,84749413466957,1), (481626119,26863660541957,0), (482233500,26606612168614,0), (482753520,107240079508039,1), (483764400,29445440410864,0), (486826319,9666045982832,0), 
  (489280619,33960731147582,1), (489479760,98894825691139,1), (490482659,92058038590757,0), (491938920,124273048961539,0), (492439619,98943554678207,0), (493363019,121818825721832,0), 
  (496556039,63526139419982,0), (511865039,77720280631232,1), (516507959,116188078649882,0), (518610600,70041724138864,1), (521672400,75719380623364,1), (528680520,66295441398664,1), 
  (529691400,114610287678364,1), (531766739,96172664205857,0), (541574100,112624147772614,0), (544592160,74983157035264,0), (544635900,118301804257114,0), (547075739,110366805417107,0), 
  (551124000,28244397692989,1), (551718659,22725118058882,1), (555716819,73539681433457,0), (558171119,97834366598207,1), (559373159,29822188664507,1), (560829420,125910834485914,0), 
  (561330119,36707704751957,1), (562253519,59582975795582,1), (565825619,104931437203832,0), (567555660,117565580669014,1), (567599400,34774742513989,0), (571025819,87733822644707,0), 
  (573101039,8387360099357,0), (574087500,70826821326739,1), (581333760,17005549472389,0), (583792920,42383772742789,0), (590519160,34038518925889,1), (596064539,29678571916232,1), 
  (597571020,67933226923039,1), (608361959,75243440540507,1), (613526400,119939589781489,0), (615966239,48130955490857,1), (616016459,82340511146132,1), (620014500,29882183217364,0), 
  (621545400,32721011459614,1), (627260760,102170396739889,0), (629719920,1439134633414,0), (634716119,42695587277582,0), (635918159,100792894720757,1), (636446160,119203366193389,0), 
  (636489900,36412528038364,0), (638798519,4444196474957,1), (643572659,107889965326382,1), (644508900,75303435093364,0), (647570819,32595043324082,0), (652683420,44021558267164,0), 
  (655225319,39692113929707,0), (657300539,86455136761232,1), (661762019,25735408291832,1), (664955039,93552207366857,1), (665941500,115047030484864,1), (672609539,100649277972482,1), 
  (673187760,61225758630514,1), (677252459,13007590614257,0), (682373160,78258728084014,1), (682416900,121577375305864,0), (684906959,20104661219882,1), (689425020,112153436081164,1), 
  (690435900,34358796983989,1), (692561459,27201731825507,0), (696151260,103808182264264,1), (698610420,3076920157789,0), (700215959,34298802431132,0), (712463159,45654115400132,1), 
  (713399400,76941220617739,1), (718915619,120763363939457,0), (720117659,52751186005757,1), (721573920,45659343791539,1), (726570119,1750949168207,0), (727772159,59848256611382,1), 
  (728300160,37314089974639,1), (728343900,80632737196489,0), (731770319,110662819985957,1), (733845539,31316357440607,1), (735352020,71208797971789,0), (736362900,119523644251489,1), 
  (738307019,96706114348082,0), (742078260,62863544154889,0), (744537420,88241767425289,0), (748245600,117537504345739,0), (751307400,123215160830239,1), (756809039,52607569257482,0), 
  (758315520,113791221605539,0), (759326400,35996582508364,0), (769056239,63962882226482,1), (769106459,98172437881757,1), (771209100,34010442602614,0), (774227160,122478937242139,1), 
  (776760959,105269508487382,0), (781279020,30264159862414,0), (782289900,78579006142114,1), (788005260,21918906045514,0), (790464420,47297129315914,1), (794172600,76592866236364,1), 
  (796662659,123721892062007,0), (797234400,82270522720864,1), (799543019,27373193816207,1), (800660819,48426970059707,1), (803115119,72721655224457,0), (804317159,4709477290757,0), 
  (805253400,121161429775864,0), (806274119,11594993378207,0), (808315319,55524040665332,0), (810769619,79818725830082,1), (813427920,89879552949664,0), (813928619,18692063983832,1), 
  (814852019,41567335027457,1), (817136100,119175289870114,1), (818045039,109384134102482,1), (822506519,48664405633082,0), (833354039,123578275313732,1), (833932260,107083753313014,0), 
  (843161400,41325884611489,0), (845651459,43033658561132,0), (863063100,78230651760739,1), (866124900,83908308245239,0), (872005619,10485805298207,1), (873133020,74484369020539,0), 
  (873207659,68583112741382,0), (875164619,75468628828832,0), (879660119,17582875903832,0), (880862159,75680183347007,0), (886026600,120813075394489,1), (888516659,82777253952632,0), 
  (890473619,89662770040082,1), (891397019,112538041083707,0), (895576500,36433325314864,0), (897107400,39272153557114,1), (902244539,61342425387482,1), (902822760,108721538837389,1), 
  (909899039,68439495993107,0), (912008160,125754508290889,0), (917553539,75536566598732,0), (919060020,33539730911164,1), (928245420,50572700364664,1), (929850959,121101435223007,0), 
  (931953600,79868437285114,0), (934971660,42227446547764,0), (935015400,85546093769614,1), (937505459,2089020451757,0), (941503500,121598172582364,0), (942023520,76122154544914,0), 
  (945109739,101086020778982,0), (948749760,67776900728014,1), (956205119,88553581960082,1), (957935160,84809870181514,1), (957978900,2019032026489,0), (960287519,50302191157457,0), 
  (963859619,95650652565707,1), (964987020,118704578178664,0), (965061659,27638474632007,0), (965997900,40909939081489,0), (972716159,34735545237632,0), (974673119,41621061325082,0), 
  (975596519,64496332368707,0), (977880600,38923799175739,1), (980898660,1282808438389,1), (994098539,20397787278107,1), (1003905900,87183879293989,0), (1006395959,65962655902382,0), 
  (1010394000,123235958106739,1), (1014000239,38850170852732,0), (1020099420,94792909522789,1), (1021704959,80156797113632,0), (1023807600,124088646443239,1), (1026825660,86447655705889,1), 
  (1032750119,33414802639457,1), (1033357500,39708896363614,1), (1033877520,120342363703039,0), (1034888400,42547724605864,1), (1037950319,16217188080332,1), (1040404619,40511873245082,1), 
  (1043062920,11265847779664,1), (1043563619,105494696775707,0), (1046771100,40561584700114,0), (1048059119,47608943850707,1), (1049789160,2920593962764,0), (1049832900,46239241184614,1), 
  (1051218119,112591767381332,0), (1052141519,9357553048082,1), (1053259319,30411329291582,0), (1055334539,77174352123107,0), (1056841020,36815301959914,0), (1059796019,16454623653707,0), 
  (1060913819,37508399897207,1), (1062989039,84271422728732,1), (1066026420,53848271413414,0), (1070643539,91368493334357,1), (1072752660,45503017596514,1), (1072796400,88821664818364,1), 
  (1078298039,98465563939982,0), (1086530760,71052471776764,0), (1090595459,17920947187382,0), (1092698100,125726431967614,0), (1095759900,5294603075239,0), (1098199739,116917947514607,1), 
  (1102248000,41346681887989,0), (1109494260,113634895410514,0), (1116949619,111482579301332,0), (1118151659,43470401367632,0), (1118723400,47877026708989,1), (1120108619,50355917455082,0), 
  (1121032019,73231188498707,1), (1125731520,38453087484289,1), (1127763119,57452988060707,0), (1133460659,57664542578882,0), (1136341019,87425329709957,1), (1138625100,84781793858239,0), 
  (1139534039,29132643408107,1), (1141643160,47140803120889,1), (1154843039,43326784619357,1), (1157880420,98068480571539,1), (1161588600,1254732115114,0), (1164650400,6932388599614,1), 
  (1167140459,88891653243632,0), (1171138500,42984467412364,0), (1172669400,45823295654614,1), (1174744739,61779168193982,0), (1174794959,95988723849257,1), (1187570160,6196165011514,0), 
  (1187613900,49514812233364,1), (1190053739,75973309405232,1), (1193494619,56343799980707,1), (1195632900,88405719288364,0), (1196653619,121326623511332,1), (1201149119,63440870586332,0), 
  (1203807420,57123842462164,1), (1205231519,25189479783707,0), (1206349319,46243256027207,0), (1208803619,70537941191957,1), (1210533660,48778588645264,0), (1211962619,9411279345707,0), 
  (1212886019,32286550389332,0), (1214003819,53340326632832,0), (1220540519,39383620994957,1), (1224311760,74328042825514,0), (1226770920,99706266095914,0), (1231388039,114297490675607,0), 
  (1240029000,44622252936739,0), (1240549020,125255720276164,0), (1241559900,47461081178989,0), (1247275260,116910466459264,0), (1249734420,16179204352789,1), (1256460660,7833950535889,1), 
  (1258944239,13737459478982,1), (1258994459,47947015134257,0), (1262992500,87204676570489,0), (1278896159,66399398708882,0), (1279467900,93735021391489,1), (1280853119,73284914796332,0), 
  (1285348619,15399161871332,1), (1286476020,84311082166789,0), (1286550659,73496469314507,0), (1287486900,6516443069614,1), (1290548819,124311032689082,1), (1293003119,22496232476957,1), 
  (1293202260,75965828349889,1), (1298203319,5298617917832,0), (1299369600,4530303163864,1), (1300278539,52061640749357,0), (1308919500,46260038461114,0), (1316165760,118548251983639,1), 
  (1318624920,17816989877164,0), (1320230459,104723579979257,1), (1322333100,47112726797614,0), (1325351160,9471736060264,0), (1325394900,52790383282114,0), (1327884959,111820650584882,1), 
  (1331883000,88842462094864,0), (1335489239,84708165535232,1), (1341588420,60399413510914,1), (1345296600,89695150431364,0), (1348358400,95372806915864,1), (1355366520,85948867691164,1), 
  (1356377400,8154228593989,0), (1359439319,62075182762832,1), (1361893619,86369867927582,1), (1364551920,102981837144664,1), (1365052619,25243206081332,1), (1367093819,69172253368457,0), 
  (1369548119,93466938533207,0), (1371321900,11845745172739,1), (1373630519,55215547730582,0), (1376823539,123032346805607,1), (1378330020,2421805948039,0), (1382402819,83366394579707,0), 
  (1385056260,120186037508014,0), (1391223600,48750512321989,1), (1392132539,11117002639982,1), (1394285400,54428168806489,1), (1408019760,36658975764889,0), (1410478920,62037199035289,0), 
  (1412084459,63778941869882,0), (1417205160,53691945218389,1), (1417248900,97010592440239,1), (1425267900,9792014118364,0), (1430983260,79241399398639,1), (1433442420,104619622669039,0), 
  (1437150600,7805874212614,1), (1447220520,4059591472414,1), (1447295159,96425466655757,0), (1449252119,103310982743207,0), (1450175519,76768409957,0), (1453747619,45425229818207,0), 
  (1453946760,121823823032389,1), (1454949659,103522537261382,0), (1456405920,21092560925914,1), (1456906619,110408053348832,0), (1458947819,28227615259082,0), (1460114100,50388297846364,0), 
  (1463132160,12747307109014,1), (1468677539,82087708696232,0), (1480974959,1543091943632,0), (1486139400,98648377964614,0), (1493147520,89224438739914,0), (1499873760,80879184923014,1), 
  (1503888239,114734233482107,0), (1503938459,22834303760507,0), (1506041100,9443659736989,1), (1511542739,121831304087732,1), (1515591000,51173395034239,1), (1518142619,41075132816957,0), 
  (1523840159,41286687335132,1), (1525296420,22730346450289,0), (1525797119,48172203422582,1), (1531494659,48383757940757,1), (1532022660,14385092633389,0), (1537568039,19851858769982,1), 
  (1538554500,93755818667989,0), (1539074520,48279800630539,0), (1540085400,96594646910239,1), (1545800760,39934546813639,1), (1548259920,65312770084039,1), (1551968100,94608507004489,0), 
  (1561518000,10228756924864,0), (1563048900,13067585167114,0), (1568764260,82516970447389,0), (1571223420,107895193717789,1), (1572828959,86707939211132,1), (1574931600,11081445261364,0), 
  (1577949660,99549939900889,0), (1577993400,16759101745864,1), (1580433239,59595454161482,1), (1580483459,93805009816757,1), (1585001520,7335162521164,1), (1586012400,55650008800864,0), 
  (1588087739,66692524767107,1), (1594186920,24368131974664,1), (1600385159,112257393391382,1), (1600913160,16022878157764,0), (1600956900,59341525379614,1), (1602342119,119142909478832,1), 
  (1603265519,15908695145582,1), (1604383319,36962471389082,1), (1606837619,61257156553832,1), (1608039659,119354463997007,1), (1610920019,23005765751207,1), (1615694159,342049225757,0), 
  (1617150420,66950555608414,1), (1617651119,7227565313207,0), (1618574519,30102836356832,1), (1619692319,51156612600332,0), (1621767539,97919635431857,1), (1629422039,105016706037482,0), 
  (1630408500,11866542449239,1), (1641719459,24472089284882,1), (1646840160,101187725425264,0), (1653372000,54448966082989,1), (1654902900,57287794325239,1), (1656978239,4456674840857,0), 
  (1664632739,11553745446482,1), (1664682959,45763301101757,0), (1666785600,55301654419489,0), (1672287239,18650816052107,1), (1676855520,51555371679289,1), (1676930159,57118614070757,1), 
  (1677866400,99870217958989,1), (1678887119,64004130158207,0), (1680928319,107933177445332,0), (1683382619,6118377233207,0), (1687465019,93976471807457,1), (1689749100,97884078053239,1), 
  (1694196119,78198271369457,1), (1695119519,101073542413082,1), (1699299000,13504327973614,1), (1699819020,94137795313039,1), (1705967039,49877926716857,1), (1709004420,111170764766539,1), 
  (1712712600,14357016310114,0), (1721276039,64072067928107,0), (1722262500,56086751607364,0), (1723793400,58925579849614,0), (1725918959,102539865946757,1), (1731967920,27643703023414,1), 
  (1733523239,75427380897107,1), (1738694160,19298449206514,0), (1741177739,82524451502732,1), (1745226000,98669175241114,1), (1745746020,53193157203664,1), (1746756900,101508003483364,1), 
  (1748832239,89621522108357,0), (1754931420,70226126657164,0), (1759927619,77089083289457,1), (1761129659,9076905355757,1), (1761657660,61880872840264,1), (1761701400,105199520062114,0), 
  (1763086619,15962421443207,1), (1765127819,59891468730332,0), (1767582119,84186153895082,0), (1768189500,15142113497989,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 94686942240692, [
  (1701000,2910294152567,1), (3071639,68493623168371,1), (4592819,104863553690296,0), (5759219,116634812189296,1), (10651500,15420433669442,1), (14900879,19727822609896,1), 
  (15187500,22901676188192,1), (15309000,25354021708817,1), (25960500,72196998514442,0), (26035139,111076046802121,1), (27556319,21336491947171,0), (28678979,95721070940896,0), 
  (29087219,99841011415546,1), (30496500,79678241033192,0), (30618000,82130586553817,1), (32319000,116463423842567,1), (35220539,77665222104871,0), (37864379,62310246243646,0), 
  (39973500,18742220888192,1), (45805500,10345320501317,1), (45927000,12797666021942,0), (50519819,63918915580921,1), (52050719,16313949672421,0), (56578500,59640642827567,1), 
  (58184039,120247645738621,0), (58563000,15622629413192,0), (60827879,104892669877396,0), (64233000,88028925250067,0), (71587919,87373044153796,0), (71962139,70131408692746,1), 
  (73872000,72399194258192,1), (75014219,58896373306171,1), (81147539,36720583995496,0), (83791379,21365608134271,0), (85900500,62962430046317,1), (94551419,3845982410671,0), 
  (96957000,33906901669442,0), (110160000,6139649031317,0), (112266000,90683466514442,1), (116518500,50406074359442,0), (117514919,46428406044421,0), (119410319,65556701105296,0), 
  (120532979,13831794722146,0), (127575000,21350545982567,1), (129718379,106530455401771,1), (140778000,119692778721317,0), (140852639,71769194217121,1), (142373819,108139124739046,1), 
  (142884000,78127110827567,0), (143496479,56414218355896,1), (143904719,60534158830546,1), (147136500,37849718672567,0), (152681879,23003393658646,0), (158071500,6341844775067,1), 
  (160623000,57841100708192,1), (160744500,60293446228817,0), (162445500,94626283517567,1), (166459979,98996641989646,1), (166503719,36383321494921,1), (166868219,103116582464296,0), 
  (171396000,107136423034442,1), (173380500,63118409620067,0), (175932000,114617665553192,1), (186405419,48066191568796,0), (186705000,37803502502567,0), (188300819,67194486629671,0), 
  (188689500,119894974465067,1), (191241000,45284745021317,1), (191362500,47737090541942,0), (193063500,82069927830692,0), (195965039,123523216787371,1), (198608879,108168240926146,0), 
  (200718000,110458210253192,1), (206671500,104513655386942,1), (209368919,90648615202546,0), (211264319,109776910263421,0), (212430719,121548168762421,0), (212795219,62171944354921,0), 
  (217323000,25247146815692,0), (218928539,39996155044246,1), (221980500,35180734855067,1), (227083500,12069761344442,0), (232332419,7121553459421,0), (234227819,26249848520296,0), 
  (235394219,38021107019296,0), (235758719,104754367988671,0), (240286500,110411994083192,1), (241892039,82578578677996,0), (244535879,67223602816771,0), (249925500,94782263091317,0), 
  (255595500,41079073551317,0), (255670139,32462341632121,0), (257191319,68832272154046,0), (258357719,80603530653046,1), (261954000,85345498879442,0), (264855539,125161002311746,0), 
  (270904500,97855638396317,1), (273010500,56289970502567,0), (277263000,16012578347567,0), (281321219,123185954286796,0), (286213500,28522717864442,0), (290462879,26278964707396,1), 
  (301597139,117627188899621,0), (303118319,27887634044671,1), (304649219,106392153513046,1), (306058500,92780525228192,1), (307881000,3456222660692,0), (313426379,68861388341146,0), 
  (316831500,15966362177567,0), (321367500,23447604696317,1), (324186419,51341762617546,1), (324560639,34100127156496,0), (327612719,22865091769921,0), (332140500,72742927022567,1), 
  (333746039,689302459246,0), (334125000,28724913608192,0), (336676500,80224169541317,1), (336798000,82676515061942,0), (338499000,117009352350692,0), (347524139,76682550790246,0), 
  (349045319,113052481312171,1), (350167979,61327574929021,0), (350576219,65447515403671,1), (351985500,10891249009442,1), (359353379,27916750231771,0), (362758500,60186571335692,1), 
  (364743000,16168557921317,0), (367294500,67667813854442,1), (367416000,70120159375067,1), (372008819,29525419569046,1), (376771500,6731793709442,0), (378067500,116963136180692,1), 
  (380052000,72945122766317,0), (382316879,70499173865521,0), (385722000,19241933226317,0), (393451139,35737912680871,0), (394972319,72107843202796,0), (396503219,24502877294296,0), 
  (401031000,76018498071317,0), (402636539,2327087983621,0), (403137000,34452830177567,0), (405280379,113081597499271,1), (410670000,60388767079442,1), (413343000,114340368533192,1), 
  (416340000,6685577539442,1), (422698500,50952002867567,0), (425600039,44909511617371,1), (428243879,29554535756146,1), (433755000,21896474490692,0), (442065719,42934463592421,1), 
  (446958000,120238707229442,0), (451494000,1610464371317,0), (453316500,38395647180692,0), (461967419,54617333666296,1), (462267000,50905786697567,1), (464373000,9340118803817,1), 
  (464985479,22020722344021,1), (468625500,95172212025692,1), (482112000,115163594061317,1), (487948979,64603145977771,1), (488357219,68723086452421,0), (492885000,38349431010692,1), 
  (494490539,46547297141746,1), (494869500,120440902973192,0), (497134379,31192321280521,1), (497421000,45830673529442,0), (499243500,82615856338817,0), (508194000,95125995855692,1), 
  (508268639,122540545472746,0), (510912479,107185569611521,0), (512730000,102607238374442,0), (512851500,105059583895067,0), (517454039,89129720775496,1), (525487500,107884547286317,0), 
  (528039000,33274317842567,1), (530857919,56255119190671,0), (531232139,39013483729621,0), (533919719,87154672750546,1), (543469500,92503228208192,0), (546466500,110957922591317,1), 
  (548572500,69392254697567,0), (553821419,98837542824421,0), (556105500,95328191599442,0), (557247719,70360871976796,0), (566024879,32830106804896,0), (568134000,85891427387567,1), 
  (571414500,25995271067567,1), (574087500,79946872521317,1), (577084500,98401566904442,1), (577159139,124178330997121,1), (578680319,34438776142171,0), (579190500,56835899010692,0), 
  (580211219,112943295610546,0), (583443000,16558506855692,0), (586344539,90767506299871,0), (588988379,75412530438646,1), (592393500,29068646372567,0), (602766479,25296293392771,1), 
  (602810219,88792458274921,1), (607702500,85845211217567,0), (609808500,44279543323817,0), (611951879,117994954072396,1), (612238500,93326453736317,0), (623011500,16512290685692,0), 
  (623086139,83233692887746,1), (624607319,119603623409671,0), (627547500,23993533204442,0), (645675419,16948266605671,0), (648693479,110461140660271,0), (648737219,47847820165546,1), 
  (649101719,114581081134921,1), (655235039,92405291824246,0), (655614000,86047406961317,1), (657878879,77050315963021,1), (658165500,11437177517567,1), (659988000,48222360326942,1), 
  (668938500,60732499843817,0), (670923000,16714486429442,0), (672065219,31054019391796,1), (675297000,104998925171942,1), (678198539,8878230081121,0), (682951500,7277722217567,1), 
  (686232000,73491051274442,1), (688783500,124990307207567,1), (691602419,102113113873171,1), (691976639,84871478412121,0), (694620479,69516502550896,0), (694664219,6903182056171,1), 
  (695028719,73636443025546,1), (698260500,64054287062567,0), (699556500,48176144156942,0), (703805879,36105677853646,1), (709317000,34998758685692,0), (714565919,18586052130046,0), 
  (717583979,112098926184646,0), (717627719,49485605689921,1), (724125539,94043077348621,0), (724626000,91775323530692,0), (728878500,51497931375692,0), (737829000,64008070892567,1), 
  (739424819,80296770824671,1), (739935000,22442402998817,1), (740591219,92068029323671,0), (740955719,32691804916171,0), (744187500,108274496220692,0), (747089039,10516015605496,1), 
  (749732879,121270525121146,1), (753138000,120784635737567,0), (759496500,38941575688817,1), (763510979,71154288075271,1), (768447000,51451715205692,1), (770553000,9886047311942,0), 
  (772983000,58932957724442,0), (774805500,95718140533817,1), (783756000,108228280050692,1), (783830639,2982202193371,1), (786518219,51123391214296,0), (786882719,117856652183671,0), 
  (788292000,115709522569442,1), (793016039,95680862872996,1), (795659879,80325887011771,0), (799065000,38895359518817,0), (808315319,81934556349046,1), (809437979,30209649965896,1), 
  (809481719,93705814848046,1), (814374000,95671924363817,0), (815979539,12153801129871,1), (829683000,26339003831942,1), (829757639,88147049460871,1), (831278819,124516979982796,1), 
  (831667500,108430475794442,0), (836041500,70605429160067,1), (838943039,54736224763621,1), (846976500,39097555262567,1), (852721139,4619987717746,0), (855364979,115374497233396,1), 
  (855408719,52761176738671,1), (859005000,29660791050692,1), (862285500,95874120107567,0), (870061500,605262673817,0), (875684639,47202411351496,0), (877205819,83572341873421,0), 
  (877594500,26541199575692,1), (878736719,35967375964921,1), (883264500,98947495412567,0), (884870039,13791586654246,1), (885370500,57381827518817,1), (889623000,17104435363817,1), 
  (900679500,114158392363817,1), (901335719,11816538629296,1), (901700219,78549799598671,1), (904932000,73881000208817,1), (907833539,56374010287996,0), (913882500,86391139725692,0), 
  (920241000,4548079676942,1), (921237419,23499408703171,0), (923132819,42627703764046,1), (924255479,117012282757771,1), (924299219,54398962263046,1), (929191500,17058219193817,1), 
  (933440879,83601458060521,0), (933727500,24539461712567,1), (935550000,61324644521942,1), (944200919,66081832336921,1), (944500500,73834784038817,0), (946606500,32269116145067,1), 
  (947627219,37605161489296,1), (950859000,118101209366942,0), (956404379,74396317396,0), (961794000,86593335469442,1), (964345500,11983106025692,0), (966168000,48768288835067,1), 
  (967164419,108664255970671,1), (967538639,91422620509621,1), (970182479,76067644648396,1), (970226219,13454324153671,1), (970590719,80187585123046,1), (975118500,61278428351942,0), 
  (979367879,42656819951146,1), (979654500,68759670870692,0), (979776000,71212016391317,1), (981477000,105544853680067,1), (990127919,25137194227546,0), (992412000,74036979782567,1), 
  (993554219,122770008756796,0), (994963500,125536235715692,1), (996786000,36211933148192,1), (1002331379,85239243584896,0), (1004440500,64600215570692,0), (1005736500,48722072665067,0), 
  (1007721000,4704059250692,1), (1010394000,58655660704442,0), (1013465639,50477982400246,1), (1016153219,98619171421171,0), (1016517719,39242947013671,1), (1019749500,121376780415692,1), 
  (1021045500,105498637510067,1), (1022651039,17067157702996,0), (1025703000,115432225549442,0), (1028700000,7777434555692,0), (1030806000,92321252038817,0), (1036054919,110302041495046,0), 
  (1036429139,93060406033996,0), (1038339000,118257188940692,1), (1039116719,15092109678046,0), (1039481219,81825370647421,0), (1046115000,22988331506942,1), (1048258379,44294605475521,1), 
  (1050367500,108820424728817,1), (1059018419,26774979751921,0), (1059318000,121330564245692,1), (1059392639,9533344290871,1), (1062444719,124407794281171,0), (1065676500,39487504196942,0), 
  (1071221879,86877029109271,0), (1076733000,10431975820067,1), (1080985500,96264069041942,1), (1089936000,108774208558817,0), (1092042000,67208540665067,1), (1094185379,3349967366146,0), 
  (1096294500,26931148510067,0), (1104945419,111939827019421,1), (1105245000,39441288026942,0), (1107351000,123985105510067,0), (1107963479,79343215697146,1), (1108007219,16729895202421,0), 
  (1109781000,46922530545692,1), (1114505039,61287366861121,0), (1125090000,103699095390692,0), (1128283139,11171129815246,0), (1130926979,121925639330896,1), (1130970719,59312318836171,1), 
  (1135863000,26884932340067,0), (1137468539,103869790494871,1), (1140399000,34366174858817,1), (1140520500,36818520379442,1), (1142221500,71151357668192,0), (1150872419,70995188910046,1), 
  (1151172000,83661497185067,1), (1151246639,53753553448996,0), (1152767819,90123483970921,1), (1154298719,42518518062421,1), (1155829500,93595085224442,1), (1157530500,1818437136317,0), 
  (1160432039,20342728751746,0), (1163075879,4987752890521,0), (1168465500,96420048615692,1), (1171138500,24262164692567,1), (1176897719,18367680726796,1), (1191550500,57927756026942,0), 
  (1196799419,30050550800671,0), (1198694819,49178845861546,1), (1206859500,114704320871942,0), (1209002879,90152600158021,1), (1217065500,68482373850692,0), (1219762919,72632974434421,1), 
  (1220137139,55391338973371,0), (1222168500,45371400340067,0), (1222824719,103532527994296,1), (1223189219,44156303586796,1), (1226421000,5094008185067,1), (1231966379,6625538414896,1), 
  (1237477500,102147965185067,1), (1245744479,82618786745896,0), (1245788219,20005466251171,1), (1250680500,74380712546942,0), (1252286039,64562937909871,1), (1265689919,31688336325046,0), 
  (1265989500,5047792015067,1), (1267585319,50816631385921,0), (1268095500,89591609498192,1), (1268707979,125201210379646,0), (1268751719,62587889884921,1), (1272348000,49314217343192,1), 
  (1277893379,91790385682396,1), (1283283000,17806343445692,1), (1285834500,69305599378817,1), (1285956000,71757944899442,0), (1287657000,106090782188192,1), (1290548819,93399055019671,1), 
  (1291715219,105170313518671,1), (1292079719,45794089111171,0), (1296607500,118600921705067,0), (1298213039,23618299800496,1), (1298592000,74582908290692,0), (1301265000,2425024367567,1), 
  (1311616919,116853183592546,1), (1313901000,5249987758817,0), (1314634979,84256572270271,1), (1318275000,93534426501317,1), (1321176539,66200723434246,1), (1325929500,121922708923817,0), 
  (1329210000,62026552603817,0), (1334580419,33326121849421,0), (1334954639,16084486388371,1), (1337598479,729510527146,1), (1337642219,64225675409296,1), (1341238500,52589788391942,0), 
  (1342534500,36711645486317,0), (1344140039,108783147067996,1), (1346783879,93428171206771,0), (1350189000,65099927908817,1), (1356547500,109366353236942,0), (1359439319,95036840544046,0), 
  (1360605719,106808099043046,1), (1362501000,103421798370692,0), (1371856500,40033432705067,1), (1375137000,106246761761942,1), (1380881639,101249333655871,1), (1382913000,10977904328192,1), 
  (1387165500,96809997550067,1), (1402474500,27477077018192,1), (1406488979,2367296051521,1), (1411425000,39987216535067,0), (1413030539,110420932592371,0), (1417783500,84253641863192,0), 
  (1426734000,96763781380067,0), (1428329819,96674626068421,0), (1429452479,44949719685271,0), (1429860719,49069660159921,1), (1431270000,104245023898817,1), (1435994039,26893870849246,0), 
  (1438637879,11538894988021,0), (1448401500,71697286176317,1), (1449772139,102887119180246,0), (1452415979,87532143319021,0), (1452459719,24918822824296,1), (1452824219,91652083793671,1), 
  (1458957539,69476294482996,1), (1461888000,91688668211942,0), (1463710500,2364365644442,1), (1472361419,36601692898171,0), (1472735639,19360057437121,1), (1474645500,96965977123817,0), 
  (1475379479,4005081575896,0), (1477318500,24808093200692,0), (1484564879,96703742255521,1), (1486674000,87529212911942,1), (1489954500,27633056591942,0), (1492627500,81584658045692,1), 
  (1495324919,79184116531921,0), (1497220319,98312411592796,0), (1498386719,110083670091796,1), (1498751219,50707445684296,0), (1503279000,2318149474442,1), (1504884539,28531656373621,0), 
  (1505263500,84409621436942,1), (1513039500,115250249380067,1), (1518288419,121766540165671,1), (1520183819,14785349849671,0), (1521306479,89169928843396,1), (1521350219,26556608348671,0), 
  (1523245500,69028302358817,0), (1526242500,87482996741942,1), (1527848039,71114080007371,0), (1541626139,20997842961496,1), (1544313719,69139031982421,1), (1544678219,9762807574921,1), 
  (1550811539,113696503641121,0), (1553455379,98341527779896,1), (1564215419,80821902056296,0), (1566110819,99950197117171,1), (1567233479,48225290734021,1), (1567277219,111721455616171,1), 
  (1572169500,5593720523192,1), (1574275500,90137538006317,0), (1587478500,62370285368192,1), (1587553139,106162690228996,0), (1589074319,16423135374046,0), (1589584500,20804617474442,1), 
  (1590196979,90807714367771,1), (1590240719,28194393873046,0), (1592014500,69851527886942,0), (1599382379,57396889670521,0), (1602787500,119146850213192,0), (1607323500,518607355067,1), 
  (1610142419,39877263946921,1), (1613568719,11400593099296,1), (1619702039,115334289165496,1), (1622345879,99979313304271,1), (1622632500,57295172200067,1), (1622754000,59747517720692,1), 
  (1633105919,82459687580671,0), (1633405500,106590494526317,0), (1633480139,65218052119621,0), (1639764000,24747434477567,0), (1642665539,31807227422371,1), (1653250500,44738816513192,1), 
  (1659131219,29832179397421,0), (1664023500,94034138839442,1), (1665629039,74389651056121,1), (1668272879,59034675194896,1), (1673784000,80856753368192,1), (1678036500,40579361213192,0), 
  (1679032919,41515049471296,1), (1679407139,24273414010246,0), (1682459219,13038378623671,1), (1683990000,34634806346942,0), (1686987000,53089500730067,1), (1688592539,116972074689871,1), 
  (1693345500,97355926058192,1), (1696626000,37459769738192,0), (1699299000,91411371191942,1), (1702296000,109866065575067,0), (1708654500,28023005526317,1), (1711556039,33445012946746,1), 
  (1723963500,84799570371317,0), (1724959919,570411361921,1), (1732914000,97309709888192,1), (1737450000,104790952406942,1), (1747923419,43152834995671,0), (1750329000,112520606839442,0), 
  (1750985219,74052388555546,0), (1760126879,103254884353021,1), (1768068000,92234596720067,0), (1768189500,94686942240692,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 135175893453308, [
  (3125160,33002584140233,1), (4071719,21209347384579,1), (4485960,131585140962983,0), (4528559,107517698238304,0), (4560599,110379737268154,0), (4596480,214078603739708,0), 
  (5581199,206899897504654,1), (6229559,109580094824554,0), (6577200,135244640006183,0), (7603200,84797764777433,1), (8056800,117658617051683,0), (8380919,58194992831329,0), 
  (12012959,21309520933054,1), (13065599,120691720199404,0), (13331160,57751343175233,0), (13948319,234336755878579,1), (14277719,33583726902079,1), (16102919,14622772890079,1), 
  (16733160,66000929520233,1), (16843680,148494392296958,1), (16885919,68506975762579,0), (18204480,8870143407833,0), (18586919,70569372348829,0), (21946680,160868771814458,0), 
  (22218959,33683900450554,1), (22591199,227523863367154,1), (22782719,43895709833329,1), (23271599,133066099716904,0), (24607919,24934755821329,1), (29716200,138420076019933,0), 
  (30169800,171280928294183,1), (31812480,41868488787833,1), (32659319,18816312615454,0), (32797199,1691437172779,0), (32988719,56270089350829,0), (33793200,201241330766183,1), 
  (34819200,150794455537433,1), (35272800,183655307811683,0), (35554680,193867117194458,1), (35596919,91193338211329,0), (35721000,221796550075808,1), (38674800,191904894156683,1), 
  (38896200,213615710283683,1), (38956680,202116703539458,1), (39228959,54307866313054,0), (40206960,218205797585483,1), (40317480,62492454650333,1), (40824000,234170929593308,0), 
  (41950559,152890423135804,1), (42298200,221865296628683,1), (42865319,31190692132954,0), (43003199,14065816690279,1), (43324200,171418421399933,0), (43949160,131997620280233,0), 
  (44059680,214491083056958,0), (45309960,230580177102983,1), (47401200,234239676146183,0), (48754559,161140009480804,1), (49669319,39440278477954,1), (50455559,163202406067054,1), 
  (51370319,41502675064204,1), (51508199,24377799621529,1), (51823919,57933101201329,1), (52282800,224903239536683,1), (52454160,152621586142733,0), (53524919,59995497787579,0), 
  (53814960,12997337253608,0), (53925480,95490800030333,0), (54307919,113879700660079,0), (57291599,174314031441904,1), (57557160,164995965660233,0), (57667680,9282622725083,0), 
  (57939959,76994228761804,1), (58312199,32627385966529,1), (59875319,51814657995454,0), (60013199,34689782552779,0), (60328919,68245084132579,0), (60787800,7320399687308,0), 
  (61009200,29031215814308,0), (61069680,17532209070083,1), (61111919,122129287005079,1), (62319960,33621303116108,1), (62812919,124191683591329,1), (65437200,225040732642433,1), 
  (66062160,185619931522733,0), (67465559,183826371929554,0), (67497599,186688410959404,1), (68040000,61960814641433,0), (68518199,45001765484029,1), (68709719,99580417662079,0), 
  (69166559,185888768515804,1), (69514200,49655181676808,0), (70534919,80619463650079,1), (70540200,237415112159933,1), (70935480,136738731755333,0), (71275680,42280968105083,1), 
  (74395800,40318745067308,0), (74949959,97618194624304,1), (75970559,194138354860804,0), (76002599,197000393890654,0), (76038480,149113111272833,1), (76545000,82584780503933,1), 
  (77023199,55313748415279,0), (78019200,70279147539308,0), (79039919,90931446581329,0), (79045200,19832272310558,0), (79498800,52693124584808,0), (79780680,62904933967583,1), 
  (79822919,144815649453829,1), (81648000,94959160021433,0), (84018719,118141986938329,1), (84475559,204450337792054,1), (84543480,169737077135333,0), (84773160,230992656420233,0), 
  (85719719,120204383524579,0), (87091319,84813003375454,1), (88003800,73317090447308,0), (88175160,1035437053358,1), (89245919,103305826098829,1), (91959959,118242160486804,0), 
  (93012599,217624359753154,0), (93660959,120304557073054,1), (93895319,93062589720454,1), (94033199,75937714277779,1), (94224719,130516366455829,0), (94713599,219686756339404,1), 
  (95596319,95124986306704,1), (96790680,104152865692583,0), (98040960,120241959738608,0), (98533919,167502011902579,1), (101517599,227936342684404,0), (101611800,106315435827308,0), 
  (101783160,34033782433358,0), (101893680,116527245210083,1), (103186559,227136700240804,0), (104101319,105436969237954,1), (104887559,229199096827054,0), (106656480,223359388377833,0), 
  (106714800,118689815344808,0), (106886160,46408161950858,1), (106996680,128901624727583,0), (107038919,177813994833829,1), (109663200,94078549415558,0), (110288160,54657748295858,0), 
  (110338200,148650217816808,0), (110670959,140928522935554,1), (111234719,151140332318329,1), (111648960,153240305118608,0), (111691559,237448683172054,0), (111723599,2103916490029,0), 
  (111759480,235733767895333,0), (112266000,169205437126433,0), (112606319,115748952169204,0), (112744199,98624076726529,1), (113740200,156899804161808,0), (114307319,117811348755454,1), 
  (114445199,100686473312779,0), (115219800,139313781207308,1), (115391160,67032127813358,1), (115543919,188125977765079,1), (117369000,181579816643933,0), (119175959,151240505866804,0), 
  (119739719,161452315249579,1), (120153960,173864270981108,0), (120196559,9553860391429,1), (120228599,12415899421279,1), (120264480,18150928045958,1), (120494160,79406507330858,0), 
  (120771000,189829402988933,1), (120876959,153302902453054,1), (121249199,108936059657779,1), (121440719,163514711835829,0), (123265919,144553757823829,0), (124006680,170149556452583,0), 
  (124966919,146616154410079,1), (127348200,189898149541808,0), (128374200,139451274313058,1), (128827800,172312126587308,1), (128999160,100030473193358,0), (129109680,182523935970083,0), 
  (129381959,163614885384304,1), (129945719,173826694767079,0), (130402559,21928239908929,1), (130434599,24790278938779,0), (132451200,202272529059308,1), (132511680,190773522315083,0), 
  (133471919,156928137341329,0), (133761960,206862616361108,1), (136879200,160075240175558,1), (137238599,33039865283779,1), (137332800,192936092449808,1), (137504160,120654439055858,0), 
  (138864960,219236995878608,1), (138939599,35102261870029,0), (139822319,148747297549204,1), (139960199,131622422106529,0), (140608559,34302619426429,0), (141976919,167240120272579,0), 
  (142377480,71773239288458,0), (142435800,205310471967308,0), (142759919,221124323145079,0), (146009160,141278404918358,1), (146059200,235270874439308,0), (146119680,223771867695083,0), 
  (146391959,184238851246804,1), (147369960,1654156029233,1), (147444599,45414244801279,0), (148327319,159059280480454,1), (148465199,141934405037779,1), (148656719,196513057215829,1), 
  (149461200,5313655072433,1), (151112160,153652784435858,0), (151264919,231436306076329,1), (152472960,14028535546733,0), (153090000,29993667554558,0), (154564200,17688034589933,0), 
  (154896959,194550834178054,0), (155460719,204762643560829,0), (155874960,22278121891733,0), (155917559,52864188702679,0), (155949599,55726227732529,1), (155985480,104771584668458,0), 
  (157161719,206825040147079,1), (158533319,171433659997954,1), (158671199,154308784555279,1), (158986919,187864086135079,1), (158992200,213697551418058,0), (159617160,174276750298358,0), 
  (159769919,3541483295704,1), (160687919,189926482721329,0), (161088480,117145964185958,1), (163069200,38312000452433,1), (163401959,204862817109304,0), (164454599,66038210663779,1), 
  (164548800,20725977497933,0), (164720160,186651129815858,1), (164830680,30937786880708,1), (165337319,179683246342954,0), (165666719,217137023078329,1), (166123559,65238568220179,1), 
  (167176199,164620767486529,1), (167491919,198176069066329,1), (168172200,50686379969933,1), (168232680,39187373225708,1), (168274919,13853466226954,0), (169192919,200238465652579,0), 
  (169975919,15915862813204,0), (170100000,71241599279558,1), (172959599,76350193595029,0), (173053800,41349943360433,0), (173335680,51561752743208,1), (174660599,78412590181279,1), 
  (174696480,150144309565958,1), (175543319,192057625860454,0), (175681199,174932750417779,1), (176329559,77612947737679,0), (177697919,210550448583829,1), (177703200,20863470603683,1), 
  (178098480,158393895910958,1), (178438680,63936132260708,1), (178480919,26227845744454,1), (181558800,61973909222933,0), (181730160,227899061540858,0), (181780200,83684725349933,0), 
  (181840680,72185718605708,0), (183133559,85862534082679,0), (183201480,170768275428458,0), (183708000,104239944659558,0), (184186199,185244733349029,0), (184377719,1616579815204,1), 
  (185182200,91934311694933,0), (186202919,220862431515079,0), (186208200,41487436466183,1), (186833160,2066635346483,0), (186985919,36539828675704,1), (188193960,100649192169233,1), 
  (190617959,237861162489304,0), (191181719,9866166160204,0), (191595960,108898778514233,1), (191638559,96174517013929,0), (191670599,99036556043779,1), (191936160,14441014863983,0), 
  (192213000,124863910522058,1), (192318959,1716753363679,1), (192691199,195556716280279,0), (193339559,98236913600179,0), (194392199,197619112866529,1), (194713200,62111402328683,1), 
  (195490919,46851811606954,1), (196408919,233236811032579,1), (196698960,121273158031733,0), (196809480,203766620808458,1), (197191919,48914208193204,1), (199816200,74485781846183,1), 
  (200175599,109348538975029,1), (200269800,107346634120433,1), (200441160,35064980726483,0), (200551680,117558443503208,1), (201387719,22240545677704,1), (203893200,137307036592433,0), 
  (203995919,57163794538204,1), (204913919,5341988251954,0), (205696919,59226191124454,0), (208321200,95109747708683,0), (208680599,119660521906279,0), (209056680,138182409365708,1), 
  (209328959,22340719226179,1), (210306960,154271503411733,1), (210349559,118860879462679,1), (210924000,170236635419558,0), (211264319,235367954171704,1), (212050559,120923276048929,0), 
  (212398200,157931002454933,0), (213418919,15653971183204,1), (213424200,107484127226183,0), (214159680,150556788883208,0), (214201919,69538174055704,1), (216826200,115733713571183,0), 
  (217451160,76312912451483,0), (217501200,170305381972433,1), (217833959,32652702157429,0), (218397719,42864511540204,0), (219907199,228555061660279,1), (220555559,131235258980179,0), 
  (220903200,178554968317433,0), (221608199,230617458246529,0), (221929200,128108093088683,0), (222554160,88687291968983,0), (222706919,79850156986954,1), (226006200,190929347834933,0), 
  (227316960,195519435136733,0), (227657160,101061671486483,0), (227934000,211484567144558,0), (228039959,45027081674929,0), (228274319,17785114322329,0), (229060559,141547241911429,0), 
  (230113199,2722635465904,0), (230434200,148732058951183,1), (230887800,181592911225433,0), (231059160,109311257831483,1), (231169680,191804720608208,1), (232129919,38340333631954,0), 
  (232419960,207893814654233,0), (232912919,92224536504454,0), (233037000,223858946662058,1), (234511200,211553313697433,1), (235537200,161106438468683,1), (236162160,121685637348983,0), 
  (236779319,28097097253579,1), (236917199,10972221810904,1), (237565559,151859224842679,1), (238933919,46589919976954,0), (239614200,223927693214933,0), (239674680,212428686470708,0), 
  (239716919,100474122849454,1), (240924960,228517780516733,0), (241417919,102536519435704,0), (241542000,6276106812683,0), (244042200,181730404331183,1), (244495800,214591256605433,1), 
  (245049959,65651047537429,0), (245613719,75862856920204,1), (246027960,2685354322358,1), (246070559,162171207773929,1), (247123199,23346601328404,1), (248119200,6344853365558,1), 
  (249540480,93428403444083,0), (249598800,226965636122933,0), (249880680,237177445505708,0), (249922919,112848502366954,1), (250047000,26900072675183,0), (252547200,202354370193683,0), 
  (253000800,235215222467933,0), (253282680,7220226138833,0), (254118719,86174839851454,1), (254643480,105802782961583,1), (255490319,50783459702329,0), (255819719,88237236437704,0), 
  (257191319,52845856288579,1), (257329199,35720980845904,1), (257644919,69276282425704,0), (257650200,214728749711183,0), (258275160,175307948591483,1), (258427919,123160485298204,1), 
  (259635960,35683699702358,1), (262059959,86275013399929,1), (263080559,182795173636429,1), (263148480,126426748824083,1), (263378160,187682328108983,0), (263760959,88337409986179,0), 
  (264324719,98549219368954,0), (264781559,184857570222679,0), (265834199,46032963777154,1), (266149919,79588265356954,1), (266155200,235352715573683,0), (266608800,30006762136058,1), 
  (266780160,195931914453983,1), (270232200,59967164608058,1), (270564959,96586996331179,0), (271258200,9520289379308,0), (271711800,42381141653558,1), (272265959,98649392917429,0), 
  (272638199,54282550122154,1), (273286559,195169553153929,0), (273318599,198031592183779,1), (275113800,50630727998558,0), (276645960,76931631427358,0), (276756480,159425094204083,1), 
  (277263000,92896763435183,0), (279763200,30144255241808,1), (280216800,63005107516058,0), (280498680,73216916898833,0), (281334719,119173185231454,0), (281748960,89306010944858,1), 
  (282844199,66656929639654,1), (283840200,92965509988058,0), (284866200,42518634759308,1), (285261480,180049060066583,1), (285491160,3097833639608,1), (285601680,85591296416333,1), 
  (288268200,50768221104308,1), (290253960,109929976807358,0), (290871000,125895108815183,1), (291997559,217855915602679,1), (293050199,79031309157154,0), (293365919,112586610736954,0), 
  (293371200,63142600621808,0), (293824800,96003452896058,0), (293996160,23721799502108,1), (294106680,106215262278833,0), (297448200,125963855368058,1), (298344719,139797151093954,0), 
  (298758960,130553942669858,1), (299099160,36096179019608,0), (299376000,146519074677683,1), (300502559,228167898533929,0), (301417319,106468167531079,0), (301555199,89343292088404,1), 
  (301876200,83766566484308,1), (302329800,116627418758558,1), (302653919,176782796540704,0), (303571919,124960990254454,1), (303972480,225421784964083,1), (304354919,178845193126954,1), 
  (304479000,158893454195183,0), (307338599,1072718196904,1), (308359199,97592878433404,0), (308550719,152171530611454,0), (309922319,116780150462329,1), (310060199,99655275019654,1), 
  (310375919,133210576599454,0), (312076919,135272973185704,0), (315484200,116764911864308,1), (315937800,149625764138558,0), (317055719,162483513542704,1), (317469960,175926667567358,1), 
  (317544599,13447097714404,1), (318087000,191891799575183,1), (318427319,127092133393579,1), (318565199,109967257950904,0), (319561200,179586166610558,0), (320581919,145584956116954,0), 
  (321364919,199469158989454,0), (324442800,170249730001058,1), (324664200,191960546128058,0), (324724680,180461539383833,0), (324996959,162583687091179,1), (325974960,196550633429858,1), 
  (326017559,20897041615804,1), (326049599,23759080645654,1), (327070199,120279240882154,0), (327261719,174857893060204,1), (327718559,22959438202054,0), (328066200,200210132473058,1), 
  (329092200,149763257244308,1), (329827680,192835918901333,1), (329869919,209781141920704,0), (331077960,208925012947358,0), (331695000,224890144955183,1), (333501959,172895670022429,0), 
  (334522559,31209024547054,1), (334554599,34071063576904,0), (335097000,233139731300183,0), (335202959,174958066608679,1), (335766719,185169875991454,1), (337138319,149778495842329,0), 
  (338050800,203248075381058,1), (338332680,213459884763833,0), (339292919,168271318565704,0), (339582960,229548978809858,0), (339693480,73835635874708,0), (340200000,7307305105808,1), 
  (343059599,44383046508154,1), (343325160,143340801504608,0), (343435680,225834264281333,0), (344080199,140903206744654,1), (344271719,195481858922704,0), (344728559,43583404064554,1), 
  (345643319,160090478773579,1), (346096919,176520904910704,0), (346555800,223872041243558,0), (346837680,234083850626333,0), (347797919,178583301496954,0), (348580919,232467504369454,0), 
  (348705000,27931270968308,1), (351940680,8251424431958,0), (353190960,24340518477983,1), (353301480,106833981254708,0), (354286199,153277586262154,0), (354477719,207856238440204,0), 
  (354934559,55957783582054,0), (356761800,10413994566683,1), (357043680,20625803949458,0), (357085919,4572681588829,0), (359710200,224009534349308,0), (360335160,184588733229608,0), 
  (360385200,40374397038683,0), (360445680,28875390294458,0), (360717959,205894015402429,1), (361738559,64207369927054,1), (361770599,67069408956904,1), (361806480,127457947117208,1), 
  (362313000,60929616348308,1), (362982719,218168221371454,0), (363439559,66269766513304,0), (364492199,165651965779654,0), (364807919,199207267359454,1), (364813200,236383913866808,0), 
  (365438160,196963112747108,1), (365548680,41249769811958,1), (365590919,14884664520079,0), (368890200,60998362901183,1), (369222959,216205998333679,1), (370243559,74519352858304,0), 
  (370311480,148081912979708,0), (370541160,209337492264608,0), (370818000,81553582210808,0), (370923959,218268394919929,1), (372859319,193088824153579,1), (372997199,175963948710904,1), 
  (373318200,18801074017433,1), (373943160,217587078609608,1), (374053680,61873735674458,1), (374095919,25196647451329,1), (375303960,77962829720483,0), (375414480,160456292497208,1), 
  (377395200,81622328763683,0), (378421200,31175453534933,0), (378780599,87693374819404,0), (379046160,229961458127108,1), (379663319,201338410498579,0), (379801199,184213535055904,1), 
  (379992719,585381522079,1), (380481599,89755771405654,1), (381364319,203400807084829,0), (381817919,219831233221954,1), (382600919,35508630382579,0), (383919480,181080258359708,1), 
  (384426000,114551927590808,1), (386926200,51799419397433,1), (387285599,98005357750654,1), (387379800,84660271671683,0), (388497719,10897364453329,0), (388911960,110961175100483,0), 
  (388954559,97205715307054,0), (388986599,100067754336904,1), (392023919,232205612739454,1), (392931000,135175893453308,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1803354309190781, [
  (3680640,1594372645199681,0), (14288519,1769201623443928,0), (16002479,1249581785631853,1), (24018120,749139670163231,1), (29597519,674069036145178,0), (30618000,1710546462809531,0), 
  (36265320,1140788781892106,1), (43642800,1514530398690656,0), (45441119,1208141363558803,0), (49523519,201485589810178,1), (61236000,1617738616428281,1), (74260800,1421722552309406,1), 
  (77238479,1156773939250603,1), (89812800,387725292388781,1), (90833519,581261189763928,1), (91854000,1524930770047031,1), (92547479,61641351951853,0), (97501320,955173089129606,1), 
  (98596440,877896071136431,1), (104878800,1328914705928156,1), (106677119,1115333517177553,0), (110759519,108677743428928,1), (120430800,294917446007531,0), (128119320,862365242748356,0), 
  (129071999,1657172240878828,0), (135496800,1236106859546906,1), (151048800,202109599626281,0), (152069519,488453343382678,0), (154888200,1320252640265906,0), (171995519,15869897047678,0), 
  (174998999,515635730389453,1), (183222119,2071254334904428,1), (185506200,1227444793884656,0), (190307999,1564364394497578,0), (190450440,599472531992681,1), (215019479,2019886910596228,1), 
  (216124200,1134636947503406,1), (221068440,506664685611431,1), (233231519,2066923302073303,1), (233315640,898313797340306,0), (233390279,705727805837728,1), (242902800,2067547311889406,1), 
  (244458119,1978446488523178,0), (257191319,829367499089803,0), (263933640,805505950959056,0), (269914799,157397443357828,0), (274541519,302837650620178,1), (282304440,321048992848931,1), 
  (294551640,712698104577806,0), (294626279,612919959456478,0), (303895800,725663704450031,1), (305694119,1885638642141928,0), (318427319,736559652708553,1), (321489000,828871922187656,1), 
  (327136320,259114241270231,1), (331150799,64589596976578,1), (334513800,632855858068781,0), (345507120,1918518534566981,1), (351086519,1258758468347053,1), (352800479,739138630534978,0), 
  (355787640,527082411815306,0), (355862279,520112113075228,0), (357754320,166306394888981,1), (371012519,786175022012053,1), (374015999,1285940855353828,0), (376125120,1825710688185731,1), 
  (379663319,643751806327303,1), (382725000,643256229425156,0), (395749800,447240165306281,0), (398727479,1741463371452478,0), (411301800,1557104156792531,1), (413343000,550448383043906,0), 
  (414036479,646330784153728,1), (418990320,2124551953533356,1), (440899319,550943959946053,1), (441919800,1464296310411281,1), (443475119,604890362080678,1), (443961000,457640536662656,1), 
  (449608320,2031744107152106,1), (450703440,1954467089158931,1), (453622799,2022835155620953,1), (456985800,261624472543781,1), (480226320,1938936260770856,0), (496487999,1100325162591328,0), 
  (503155800,1278680617648781,1), (504711119,512082515699428,1), (506995200,252962406881531,1), (511796999,5192575292578,1), (511939440,1768851396396431,1), (513906120,1408075379470106,1), 
  (514858799,1930027309239703,0), (533773800,1185872771267531,1), (536508479,460715091391228,0), (537613200,160154560500281,0), (542557440,1676043550015181,1), (544524120,1315267533088856,1), 
  (554804640,2067692661744056,1), (564391800,1093064924886281,0), (565947119,419274669318178,1), (568231200,67346714119031,0), (570029519,1556480146976428,0), (573032999,2056245980318203,0), 
  (575142120,1222459686707606,1), (597744479,367907245009978,0), (598849200,2118400119144656,1), (603793440,1490427857252681,1), (616040640,1882076968981556,0), (625384800,1895042568853781,0), 
  (634268999,1963438133936953,0), (639916319,1321249084910428,1), (646658640,1789269122600306,1), (656002800,1802234722472531,1), (657266519,794719236440803,1), (672575519,1843447900548928,0), 
  (673596000,1905442940210156,1), (677276640,1696461276219056,0), (692501519,1370864454213928,0), (695504999,1870630287555703,1), (697614120,851228301182606,1), (707894640,1603653429837806,1), 
  (713875799,556471182797203,1), (732790800,582621769789406,1), (733811519,1750640054167678,0), (734832000,1719827247447656,0), (735525479,1231020216355603,1), (738587279,1011993698895853,0), 
  (741574440,1072792548537056,1), (753737519,1278056607832678,1), (756740999,1777822441174453,0), (762388319,1135633392147928,0), (763408800,489813923408156,1), (767248200,1607956964047781,0), 
  (771097320,1057261720148981,1), (775111799,463663336415953,1), (794026800,397006077026906,1), (795047519,1657832207786428,1), (799823279,919185852514603,0), (802810440,887176855774556,0), 
  (814973519,1185248761451428,0), (815132279,1967914516622728,1), (817976999,1685014594793203,1), (823624319,1042825545766678,1), (824644800,304198230645656,1), (826686000,1441403708303906,1), 
  (828484200,1422341271285281,0), (833428440,794369009393306,0), (836347799,370855490034703,1), (859102200,1329533424904031,0), (866013120,340785146085731,0), (876209519,1092440915070178,1), 
  (876368279,1875106670241478,1), (885880800,118582537883156,0), (894664440,608753316630806,0), (896631120,247977299704481,1), (897583799,278047643653453,1), (900169319,1998746363493553,0), 
  (920338200,1143917732141531,0), (925282440,515945470249556,0), (927249120,155169453323231,1), (937529640,907594581978431,0), (937604279,1782298823860228,0), (946873800,920560181850656,1), 
  (952754519,2048361732797053,0), (955757999,404266314731953,0), (957867120,62361606941981,0), (968147640,814786735597181,0), (970114320,454010718670856,0), (974128799,1233968461380328,1), 
  (978755519,1379408668642678,1), (988485120,2113415011967606,0), (995778479,1908517494938728,1), (998765640,721978889215931,1), (1000732320,361202872289606,0), (1008109800,734944489088156,1), 
  (1016993999,311458468350703,0), (1019103120,2020607165586356,1), (1022641319,1813130670731053,0), (1025703000,838152706825781,0), (1029383640,629171042834681,0), (1031350320,268395025908356,1), 
  (1038727800,642136642706906,1), (1041705479,766980984449353,0), (1057014479,1815709648557478,0), (1060076279,1596683131097728,0), (1061968320,175587179527106,0), (1063063440,98310161533931,0), 
  (1069345800,549328796325656,0), (1071144119,725540562376303,1), (1075226519,1862746040034553,1), (1083877319,1720322824349803,1), (1086939000,652537014063281,1), (1093538999,1267379286077578,0), 
  (1093681440,5502315152681,1), (1096600799,1048352768617828,0), (1115515800,1566384941430656,0), (1116536519,98660388581428,0), (1136621279,408742697417728,0), (1139465999,125842775588203,0), 
  (1145113319,1627514977968553,1), (1147689119,1681461380103178,1), (1148175000,466921321300781,1), (1154774999,1174571439696328,1), (1154917440,1963747873797056,1), (1156884120,1602971856870731,1), 
  (1157836799,955544922236578,1), (1177772519,5852542200178,0), (1180591200,355051037900906,0), (1185535440,1870940027415806,0), (1187502120,1510164010489481,0), (1208925119,1588653533721928,1), 
  (1213007519,581997759973303,1), (1216010999,1081763593315078,0), (1218120120,1417356164108231,1), (1228400640,25920041356556,1), (1234381799,1911465739963453,0), (1239008519,2056905947225803,1), 
  (1240722479,1537286109413728,0), (1270161119,1495845687340678,1), (1274243519,489189913592053,1), (1282894319,346766697907303,1), (1289636640,1984165600000931,1), (1291603320,1623389583074606,0), 
  (1298980800,1997131199873156,0), (1300244519,1964098100844553,0), (1309974120,1138932624964481,0), (1315553519,868965513545803,1), (1317267479,349345675733728,1), (1320254640,1891357753619681,0), 
  (1329598800,1904323353491906,1), (1331397119,1403037840959428,0), (1340592120,1046124778583231,1), (1344130319,253958851526053,1), (1350872640,1798549907238431,0), (1360216800,1811515507110656,1), 
  (1363194479,1351670416651228,1), (1375768800,777518247190031,0), (1376789519,776157667164553,1), (1381565279,37511311892728,1), (1384552440,1267689025937681,1), (1396715519,303574220829553,0), 
  (1399718999,803340054171328,0), (1405366319,161151005144803,1), (1410226200,1802853441448406,1), (1415027999,1852068718279453,0), (1415170440,1174881179556431,0), (1418089799,1633042200819703,1), 
  (1439739479,163729982971228,0), (1440844200,1710045595067156,1), (1458110279,993432129619603,1), (1460954999,710532207790078,0), (1471462200,1617237748685906,0), (1476263999,1759260871898203,0), 
  (1478373120,628489469867606,0), (1498240800,406286861665031,0), (1499261519,590541974402053,1), (1502080200,1524429902304656,1), (1507024440,896457640412681,1), (1519187519,117958528067053,0), 
  (1519271640,1288106752141556,1), (1528858800,313479015283781,0), (1540561799,1447426508057203,0), (1555870799,352293920758453,1), (1560497519,497734128020803,1), (1562211479,2121975541615603,0), 
  (1568260440,710841947650181,1), (1570227120,350065930723856,1), (1580507640,1102491059379056,0), (1580582279,807816436857103,0), (1589074319,2026588717407928,1), (1591650119,2080535119542553,0), 
  (1593934200,1246006363160906,0), (1595732519,1073879345793928,1), (1598735999,1573645179135703,0), (1600845120,257258084342606,1), (1604383319,931456130109178,0), (1617106799,259486074377203,0), 
  (1621733519,404926281639553,0), (1637042519,1453654945747678,0), (1641818279,715008590475853,1), (1651087800,929840966488781,0), (1652886119,1987727273161303,1), (1656968519,981071499412678,1), 
  (1662081120,71642391580106,0), (1668195119,892594685862553,1), (1674328320,463291503308981,1), (1684683479,1936359848853103,1), (1697257800,1946897111593781,1), (1699992479,841227261554353,1), 
  (1703054279,622200744094603,1), (1704946320,370483656927731,0), (1718204519,888263653031428,0), (1721207999,1388029486373203,0), (1726855319,745840437346678,0), (1735564320,277675810546481,1), 
  (1736516999,292896899074453,0), (1736659440,200398792553306,1), (1739578799,73870381614703,0), (1761228479,748419415173103,0), (1764290279,529392897713353,0), (1766182320,184867964165231,0), 
  (1767277440,107590946172056,1), (1790667119,706978993100053,1), (1792951200,642755361682781,1), (1797895440,14783099790806,0), (1799862120,1797868334271356,0), (1800814799,2124923786640328,1), 
  (1820750519,1175231406603928,1), (1822464479,655611568791853,1), (1823569200,549947515301531,1), (1828513440,2065836504816431,1), (1830480120,1705060487890106,1), (1840676519,702647960268928,0), 
  (1840835279,1485313715440228,1), (1850347800,1482857879687531,0), (1851903119,614171146718803,1), (1854187200,457139668920281,1), (1855985519,1751376624377053,1), (1861098120,1612252641508856,1), 
  (1862050799,2032115940259078,1), (1864636319,1608953408692303,0), (1877359799,936983352960328,0), (1883700479,562803722410603,1), (1910563319,467416898202928,1), (1917221519,1658568777995803,1), 
  (1920224999,14473359930703,0), (1922334120,1426636948746356,1), (1925872319,1516145562311053,0), (1934581320,1818286060475231,0), (1941958800,48166425866906,1), (1952952120,1333829102365106,1), 
  (1958531519,2038344377949553,1), (1959552000,151374643604531,1), (1960245479,1518724540137478,0), (1963232640,2086254231020306,1), (1974375119,428555453956303,0), (1981460999,2065526764956328,0), 
  (1989684119,1477284118064428,0), (1993850640,1993446384639056,1), (2003194800,2006411984511281,1), (2019767519,1945536531568303,1), (2020788000,2109620202248906,0), (2026435320,1539862521331481,0), 
  (2050920119,1384476271683178,0), (2051406000,2016812355867656,1), (2079982800,786799031828156,1), (2081003519,1852728685187053,0), (2085779279,1114082329915228,1), (2087671320,1354246828568981,1), 
  (2103932999,1879911072193828,1), (2110600800,693991185446906,0), (2112156119,1291668425301928,0), (2119384440,1184161964194556,0), (2141218800,601183339065656,0), (2142239519,1759920838805803,1), 
  (2143953479,1240301000993728,0), (2162249640,1483003229542181,0), (2170816319,1144914176786053,1), (2171836800,508375492684406,1), (2177474519,192204805172053,0), (2180477999,691970638513828,0), 
  (2180620440,998546271432056,1), (2205189479,1147493154612478,0), (2211238440,905738425050806,0), (2223560279,1977195301260853,0), (2236912200,1440902840561531,1), (2241713999,599162792132578,0), 
  (2256070320,843803673472106,0), (2263447800,1217545290270656,0), (2264711519,1574305146043303,1), (2281041000,1320753508008281,1), (2284721640,1111771844017181,1), (2284796279,1884387454879603,0), 
  (2294065800,1124737443889406,0), (2299946519,6589112409553,1), (2305059120,266538868980731,1), (2308597319,2008027148131678,1), (2311659000,1227945661627031,1), (2324683800,1031929597508156,1), 
  (2327661479,961877461849978,1), (2340235800,2141793588994406,0), (2341256519,386364712363303,0), (2342277000,1135137815245781,0), (2346032279,1791579608498353,0), (2349019440,488103116335181,1), 
  (2357100119,920437039776928,1), (2361182519,2057642517435178,0), (2364185999,413547099370078,1), (2379494999,1462275763478203,0), (2379637440,395295269953931,0), (2385919800,846313904745656,1), 
  (2407268279,1698771762117103,0), (2422418519,1964834671053928,1), (2431069319,1822411455369178,1), (2432089800,1863370049850656,0), (2434131000,856714276102031,1), (2440730999,1369467917096953,1), 
  (2440873440,209679577191431,1), (2442840120,1992764811671981,1), (2443792799,1150441399637203,0), (2463728519,200749019600803,1), (2465442479,1824990433195603,1), (2471491440,116871730810181,1), 
  (2473458120,1899956965290731,1), (2483654519,1872026824672678,0), (2483813279,510831328437103,0), (2494881119,1783550011122553,0), (2497165200,652036146320906,0), (2498963519,776894237373928,1), 
  (2501966999,1276660070715703,1), (2514356640,415712996157806,1), (2527783200,559228299939656,0), (2545049279,418023482055853,1), (2553541319,1636795762606678,1), (2554318800,335870749648781,0), 
  (2565312120,1621533426146981,0), (2571912000,439078967386406,0), (2581573799,2013554370982828,0), (2586200519,15133326838303,1), (2587914479,1639374740433103,0), (2602530000,346271121005156,0), 
  (2608177320,1920374691494606,0), (2615554800,150255056886281,1), (2621435519,591278544611428,1), (2624438999,1091044377953203,0), (2626548120,1435917733384481,0), (2630086319,448855328926678,0), 
  (2636828640,44481610632806,1), (2646172800,57447210505031,0), (2649150479,1546566894051853,0), (2664459479,451434306753103,1), (2667521279,232407789293353,1), (2676790800,2108500615530656,1), 
  (2682671519,498470698230178,0), (2685674999,998236531571953,0), (2691322319,356047482545428,0), (2692342800,1074503355610031,0), (2693898119,409993884680053,0), (2696182200,48785144842781,1), 
  (2700031320,1641951152350856,0), (2701126440,1564674134357681,1), (2707408800,2015692769149406,0), (2723981519,878246298183928,1), (2725002000,2118900986887031,0), (2726800200,2099838549868406,1), 
  (2743907519,405662851848928,1), (2753578800,888887662847531,1), (2757418200,2007030703487156,0), (2762362440,1379058441595181,1), (2765281799,1735130831839078,0), (2786931479,265818613990603,0), 
  (2805302279,1095520760638978,0), (2813794319,170431789782928,0), (2814814800,703271970085031,0), (2816370119,224378191917553,0), (2835845640,1585091860561556,0), (2841826799,547190398159078,1), 
  (2848167479,173010767609353,1), (2854216440,1100634902451431,0), (2856183120,739858885525106,1), (2866463640,1492284014180306,1), (2877606119,131570345536303,1), (2879890200,1635799317962156,1), 
  (2886801120,647051039143856,1), (2903062799,454382551777828,0), (2922998519,1648551423148303,0), (2924712479,1128931585336228,1), (2927699640,1306668321417806,1), (2927774279,909905067876478,1), 
  (2937043800,1319633921290031,1), (2942924519,1175967976813303,1), (2948037120,461435346381356,1), (2954151119,1087491163263178,0), (2954637000,1422842139027656,0), (2964298799,361574705396578,1), 
  (2967661800,1226826074908781,1), (2970639479,2131256326253728,1), (2983213800,192828814988156,1), (2985255000,1330034292646406,0), (2985948479,1036123738954978,1), (2989010279,817097221495228,1), 
  (2990902320,760276611728981,1), (2998279800,1134018228527531,1), (3000078119,2089815904180678,1), (3004160519,1083160130432053,1), (3007163999,1582925963773828,1), (3015387119,994683316881928,1), 
  (3021520320,667468765347731,0), (3022615440,590191747354556,0), (3025534799,268766859015328,1), (3044449800,7213122225656,0), (3045470519,1462935730385803,1), (3046491000,1144418599883906,0), 
  (3048289200,1125356162865281,0), (3050246279,724289375113978,0), (3065396519,990352284050803,0), (3065555279,1773018039222103,1), (3068399999,1490118117392578,1), (3076623119,901875470500678,1), 
  (3085818120,43800037665731,1), (3105685800,1965458680870031,0), (3108420479,850508046192478,0), (3109525200,939740470102781,1), (3116436120,2094853442691356,0), (3126716640,703417319939681,1), 
  (3137859119,809067624119428,0), (3140143200,846932623721531,0), (3167942519,1277320037623303,0), (3169656479,757700199811228,1), (3175705440,126152515448306,0), (3177672120,1909237749928856,1), 
  (3201379200,661316930959031,1), (3203177519,1853465255396428,0), (3211828319,1711042039711678,0), (3218570640,424993780795931,0), (3220537320,64217763869606,0), (3227914800,437959380668156,0), 
  (3238908120,1723622057166356,1), (3244487519,89379603943303,1), (3245508000,541167598405781,0), (3246201479,1713621017538103,1), (3249263279,1494594500078353,0), (3251155320,2115271168895231,0), 
  (3258532800,345151534286906,0), (3264413519,1760657409015178,1), (3289150800,252343687905656,1), (3304702800,1362207679391906,0), (3312391320,1929655476132731,0), (3313486440,1852378458139556,1), 
  (3319768800,159535841524406,1), (3321567119,530644084975678,1), (3325649519,1667849562633928,1), (3335320800,1269399833010656,1), (3336876119,1579372749083803,1), (3343009320,1836847629751481,0), 
  (3343961999,1072482808676953,0), (3347023799,853456291217203,1), (3350386800,66727995143156,0), (3365938800,1176591986629406,1), (3367980000,169936212880781,1), (3368673479,1528005324775603,0), 
  (3369778200,150873775862156,1), (3374722440,1666762765377056,1), (3387044279,213846220017103,1), (3389888999,2074807549594453,1), (3398598000,77128366499531,0), (3405197999,979674962295703,0), 
  (3408259799,760648444835953,1), (3427174800,990976293866906,1), (3429909479,1435197478394353,1), (3431014200,2109119334506531,1), (3435958440,1481147072614556,0), (3456772319,1339810654186678,1), 
  (3459348119,1393757056321303,1), (3466433999,886867115914453,0), (3468543120,1027563209306981,0), (3478823640,1779988337962181,0), (3484804799,1716569262562828,1), (3489431519,1862009469825178,0), 
  (3492250200,1923503641744031,0), (3497194440,1295531379852056,1), (3499161120,934755362925731,0), (3509441640,1687180491580931,0), (3509516279,28230527254603,1), (3518008319,1247002807805428,1), 
  (3518785800,1700146091453156,0), (3522868200,1830695795362781,1), (3524666519,294293436191428,1), (3536379000,1803354309190781,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (1020719,1251776309821538,1), (5880719,114069964420913,0), (24569039,638647410788888,1), (28333919,1332327627918788,0), (30692639,191313591231263,1), (36498719,21262118039663,0), 
  (55187039,545839564407638,1), (62256719,1066160617059038,0), (65250479,1514443139046338,1), (67116719,2072315523065288,1), (88792319,556954899913913,1), (89569919,1146711935156288,1), 
  (89744879,1868969112222713,0), (119410319,464147053532663,1), (120187919,1053904088775038,1), (120362879,1776161265841463,0), (257191319,46511744817038,1), (258143879,1358525957125838,0), 
  (261273719,462909615580913,0), (287809319,2097565149842663,1), (288586919,543460933678163,0), (290945639,1546308148397513,0), (291891719,370101769199663,0), (296751719,1376256675205913,1), 
  (318427319,2004757303461413,1), (319204919,450653087296913,1), (321563639,1453500302016263,1), (322509719,277293922818413,1), (327369719,1283448828824663,1), (346058039,1808026275192638,0), 
  (349045319,1911949457080163,1), (349822919,357845240915663,1), (349997879,1080102417982088,0), (352181639,1360692455635013,1), (356121479,632768598424463,0), (357987719,1190640982443413,1), 
  (380615879,987294571600838,0), (383745719,91678230055913,1), (386739479,539960752043213,1), (388605719,1097833136062163,1), (407294039,1622410582430138,0), (419223719,1005025289680913,0), 
  (437912039,1529602736048888,1), (441851879,801678878838338,1), (575693039,1111967427333263,1), (578680319,1215890609220788,0), (579632879,384043570122713,0), (581816639,664633607775638,0), 
  (582762719,1632288479984663,1), (585756479,2080571001971963,1), (587622719,494582134584038,0), (606311039,1019159580952013,0), (610250879,291235723741463,0), (612434639,571825761394388,0), 
  (613380719,1539480633603413,1), (616374479,1987763155590713,1), (639916319,1030274916458288,0), (640693919,1620031951700663,0), (640868879,198427877360213,1), (643052639,479017915013138,1), 
  (643998719,1446672787222163,0), (648858719,308966441821538,0), (667547039,833543888189513,0), (670534319,937467070077038,1), (671311919,1527224105319413,0), (677610479,1802147462828213,0), 
  (679476719,216158595440288,1), (698165039,740736041808263,1), (701152319,844659223695788,1), (701929919,1434416258938163,0), (702104879,12812184597713,0), (704288639,293402222250638,1), 
  (708228479,1709339616446963,1), (710094719,123350749059038,0), (732547919,1341608412556913,0), (732722879,2063865589623338,1), (735852719,1168249248078413,1), (740712719,30542902677788,1), 
  (900946919,831165257460038,0), (903305639,1834012472179388,1), (904251719,657806092981538,0), (909111719,1663960998987788,0), (927800039,44677193948888,1), (930787319,148600375836413,0), 
  (934869719,564998246600288,0), (937863479,1013280768587588,0), (939729719,1571153152606538,1), (962182919,645549564697538,1), (964541639,1648396779416888,0), (989036039,2002922752593263,0), 
  (992023319,2106845934480788,1), (992800919,552741718316288,0), (995159639,1555588933035638,0), (996105719,379382553837788,1), (999099479,827665075825088,1), (1000965719,1385537459844038,0), 
  (1025777639,1462781086654388,1), (1026723719,286574707456538,1), (1029717479,734857229443838,0), (1054036919,367126025553788,0), (1056395639,1369973240273138,0), (1057341719,193766861075288,1), 
  (1062201719,1199921767081538,0), (1080890039,1724499213449513,1), (1083877319,1828422395337038,0), (1084829879,996575356238963,0), (1222610879,578940047523338,0), (1225740719,1827184957385288,1), 
  (1228734479,131606227965713,1), (1230600719,689478611984663,0), (1249289039,1214056058352638,1), (1253228879,486132201142088,0), (1256358719,1734377111004038,1), (1259352479,38798381584463,1), 
  (1261218719,596670765603413,1), (1282894319,1225171393858913,0), (1286030639,673914392413763,0), (1286976719,1641569264622788,0), (1314289919,1722120582720038,0), (1316648639,581106546032513,1), 
  (1317594719,1548761418241538,1), (1320588479,1997043940228838,0), (1344130319,1039555701096413,0), (1345082879,207708661998338,0), (1347266639,488298699651263,1), (1351206479,1904236093847588,1), 
  (1377884639,395490853270013,1), (1378830719,1363145725479038,1), (1381824479,1811428247466338,1), (1402379039,750016826446388,0), (1405366319,853940008333913,1), (1406318879,22092969235838,0), 
  (1540160039,332381517730763,0), (1543924919,1026061734860663,0), (1552089719,1858857476388413,1), (1574542919,933253888479413,0), (1576901639,1936101103198763,1), (1601396039,146765824968263,1), 
  (1605160919,840446042098163,0), (1608465719,667086877619663,1), (1613325719,1673241783625913,0), (1635778919,747638195716913,1), (1635953879,1469895372783338,1), (1638137639,1750485410436263,0), 
  (1643943719,1580433937244663,1), (1662632039,2105011383612638,1), (1666571879,1377087526402088,1), (1668755639,1657677564055013,1), (1672695479,929753706844463,0), (1674561719,1487626090863413,0), 
  (1699373639,1564869717673763,0), (1723868039,1919395690850138,0), (1727632919,469214656573163,1), (1727807879,1191471833639588,1), (1861649039,1501760382134513,1), (1865588879,773836524923963,0), 
  (1867772639,1054426562576888,0), (1868718719,2022081434785913,1), (1871712479,326502705366338,0), (1896206879,681028678542713,0), (1902330479,233694858985088,0), (1904196719,791567243004038,0), 
  (1926649919,2009824906501913,0), (1929008639,868810869814388,1), (1932948479,140887012603838,0), (1934814719,698759396622788,1), (1953503039,1223336842990763,1), (1957267919,1917017060120663,0), 
  (1957442879,495412985780213,1), (1963566479,48079166222588,1), (1965432719,605951550241538,0), (1984121039,1130528996609513,1), (1987885919,1824209213739413,0), (1991190719,1650850049260913,1), 
  (2018678879,309797293017713,1), (2021808719,1558042202879663,0), (2045357039,944913303847013,0), (2190207719,1047599047782788,1), (2193201479,1495881569770088,1), (2213756039,434470148750138,0), 
  (2216743319,538393330637663,0), (2248313879,1757599696565213,1), (2256303719,1868138261026538,1), (2274992039,248854455987638,1), (2277979319,352777637875163,1), (2278931879,1664791850183963,1), 
  (2305610039,156046609606388,1), (2308597319,259969791493913,0), (2311733639,1852574041455638,0), (2340167879,1479176157421463,1), (2342351639,1759766195074388,1), (2343297719,583559815876538,0), 
  (2366846039,2114292168250763,0), (2370610919,664111133973788,1), (2504627039,1696656859535138,0), (2510750639,1249323039977513,0), (2538232319,1707772195041413,1), (2547174719,986463720404663,1), 
  (2565863039,1511041166772638,0), (2568850319,1614964348660163,0), (2572932719,2031362219424038,0), (2575926479,335783490004463,1), (2596481039,1418233320391388,1), (2599468319,1522156502278913,1), 
  (2603550719,1938554373042788,1), (2606544479,242975643623213,0), (2608410719,800848027642163,1), (2630863919,2019105691140038,1), (2633222639,878091654452513,0), (2634168719,1845746526661538,0), 
  (2637162479,150167797241963,0), (2657717039,1232617627628888,0), (2661481919,1926297844758788,1), (2661656879,504693770418338,0), (2664786719,1752938680280288,1), (2667780479,57359950860713,1), 
  (2688335039,1139809781247638,0), (2691322319,1243732963135163,0), (2692274879,411885924037088,1), (2826116039,722174472532013,0), (2829103319,826097654419538,0), (2829880919,1415854689661913,1), 
  (2830055879,2138111866728338,0), (2833185719,1242495525183413,1), (2836179479,1690778047170713,0), (2856734039,629366626150763,1), (2859721319,733289808038288,1), (2860498919,1323046843280663,0), 
  (2860673879,2045304020347088,1), (2862857639,182032806593138,1), (2868663719,11981333401538,1), (2891116919,1230238996899413,0), (2891291879,1952496173965838,0), (2899281719,2063034738427163,1), 
  (2917970039,443750933388263,0), (2925039719,964071986039663,0), (2928033479,1412354508026963,1), (2929899719,1970226892045913,0), (2948588039,350943087007013,1), (2982193319,362058422513288,0), 
  (2985329639,1954662672475013,0), (2989269479,1226738815264463,0), (2991135719,1784611199283413,1), (3013588919,859007611374413,0), (3013763879,1581264788440838,0), (3147605039,1891553336935763,0), 
  (3157668479,716295660167588,1), (3159534719,1274168044186538,1), (3178223039,1798745490554513,0), (3181987919,348564456277538,0), (3182162879,1070821633343963,1), (3184346639,1351411670996888,1), 
  (3185292719,175205291799038,1), (3211828319,1809860826060788,1), (3212780879,978013786962713,0), (3214964639,1258603824615638,1), (3220770719,1088552351424038,0), (3242446319,1717052979679538,0), 
  (3243223919,162948763515038,0), (3243398879,885205940581463,1), (3246528719,2133450850443413,0), (3251388719,995744505042788,0), (3270077039,1520321951410763,0), (3273841919,70140917133788,0), 
  (3274016879,792398094200213,1), (3276200639,1072988131853138,1), (3282006719,902936658661538,0), (3303682319,1531437286917038,1), (3304634879,699590247818963,0), (3307764719,1947835157680913,0), 
  (3312624719,810128812280288,1), (3331313039,1334706258648263,1), (3335077919,2028386475778163,1), (3335252879,606782401437713,0), (3473033879,189147092722088,1), (3475217639,469737130375013,0), 
  (3476163719,1437392002584038,0), (3499712039,824263103551388,1), (3502699319,928186285438913,0), (3503476919,1517943320681288,0), (3503651879,96339246340838,0), (3509775479,1792866678190088,0), 
  (3530330039,731455257170138,1), (3534269879,3531399959588,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [79380, 79674, 80640, 88830, 89070, 89798, 90090, 91590, 98280, 98520, 99248, 99540, 101040, 106808, 107730, 107970, 108024, 108698, 109914, 110490, 117474, 118440, 119364, 119940, 125708, 129390, 135158, 136374, 278070, 278798, 279090, 280590, 286358, 287280, 288540, 289464, 290040, 296970, 297698, 305258]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,0,48),(18,0,412),(8,0,167),(16,0,232),(19,0,79),(13,0,202),(3,0,382),(4,0,388),(9,0,214),(10,0,212),(20,0,77),(21,0,93),(11,0,174),(12,0,172),(17,0,145),(22,0,379),(23,0,44),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,61,33),(18,347,334),(8,423,87),(16,89,314),(19,375,463),(14,0,100),(3,176,157),(4,324,294),(9,312,38),(10,284,14),(20,469,548),(21,401,477),(11,30,199),(12,503,104),(17,61,194),(22,128,511),(23,253,295),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,145,78),(18,16,14),(8,317,475),(16,438,156),(19,275,357),(13,179,116),(3,30,26),(4,97,92),(9,282,10),(10,192,390),(20,223,312),(21,233,317),(11,41,233),(12,371,553),(17,163,277),(22,104,489),(23,526,5),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,143,109),(18,141,230),(8,41,279),(16,493,244),(19,166,257),(13,125,72),(3,260,415),(4,329,81),(9,415,158),(10,224,454),(20,13,103),(21,8,104),(11,60,328),(12,537,242),(17,241,371),(22,283,116),(23,6,53),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,88,132),(18,30,112),(8,456,196),(16,408,151),(19,269,363),(13,210,162),(3,312,71),(4,187,362),(9,257,7),(10,193,420),(20,245,342),(21,213,304),(11,16,286),(12,150,423),(17,518,115),(22,42,472),(23,29,77),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,153,85),(18,150,248),(8,506,245),(16,242,483),(19,448,552),(15,0,119),(5,0,67),(6,0,67),(9,419,168),(10,145,365),(20,136,228),(21,87,177),(11,520,229),(12,121,400),(17,511,113),(22,356,194),(23,556,41),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,115,141),(18,166,267),(8,353,94),(16,423,174),(19,449,553),(13,35,265),(3,288,60),(4,12,203),(9,208,451),(10,402,176),(20,242,337),(21,238,335),(11,104,380),(12,349,51),(17,377,504),(22,398,246),(23,532,15),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,36,24),(18,68,184),(8,69,333),(16,277,21),(19,279,374),(13,24,259),(3,381,192),(4,397,189),(9,336,91),(10,92,326),(20,134,227),(21,106,199),(11,106,394),(12,333,52),(17,262,393),(22,288,130),(23,516,567),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,113,1),(18,298,50),(8,86,398),(16,480,258),(19,333,434),(13,251,218),(3,84,22),(4,243,185),(9,338,109),(10,439,227),(20,35,127),(21,15,121),(11,129,476),(12,510,306),(17,447,60),(22,559,449),(23,11,67),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,58,24),(18,179,369),(8,503,319),(16,393,167),(19,444,561),(13,64,38),(3,158,101),(4,110,57),(9,182,450),(10,403,194),(20,266,365),(21,218,323),(11,85,432),(12,119,484),(17,212,350),(22,339,223),(23,33,86),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,123,148),(18,307,72),(8,36,363),(16,230,497),(19,63,163),(15,64,52),(5,92,77),(6,118,108),(9,348,122),(10,350,149),(20,148,258),(21,91,190),(11,20,376),(12,95,470),(17,208,347),(22,46,521),(23,562,50),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,87,33),(18,318,87),(8,391,211),(16,410,186),(19,65,165),(13,155,133),(3,121,87),(4,350,311),(9,129,404),(10,161,410),(20,259,363),(21,242,353),(11,171,535),(12,327,112),(17,50,216),(22,92,567),(23,538,28),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,6,85),(18,222,6),(8,112,441),(16,267,31),(19,456,6),(13,143,129),(3,219,217),(4,303,302),(9,263,47),(10,308,102),(20,144,257),(21,110,210),(11,173,546),(12,315,114),(17,468,94),(22,560,463),(23,523,10),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,135,163),(18,429,272),(8,373,258),(16,318,101),(19,94,200),(15,60,54),(5,18,58),(6,38,77),(9,89,382),(10,68,335),(20,395,497),(21,318,431),(11,301,161),(12,78,513),(17,475,105),(22,159,89),(23,352,401),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,84,62),(18,20,306),(8,130,5),(16,463,271),(19,514,61),(13,98,94),(3,339,56),(4,157,295),(9,267,64),(10,190,474),(20,47,150),(21,21,137),(11,189,61),(12,489,362),(17,154,302),(22,268,195),(23,16,75),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,31,85),(18,330,190),(8,32,426),(16,382,182),(19,57,170),(13,184,177),(3,402,127),(4,25,159),(9,103,401),(10,162,434),(20,273,391),(21,223,342),(11,144,22),(12,93,547),(17,425,36),(22,31,553),(23,37,99),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,147,48),(18,370,228),(8,39,432),(16,47,350),(19,329,441),(14,48,45),(3,94,242),(4,80,216),(9,82,380),(10,473,277),(20,508,62),(21,414,520),(11,219,94),(12,433,311),(17,201,354),(22,412,351),(23,266,325),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,95,40),(18,26,323),(8,82,478),(16,213,3),(19,233,341),(15,131,130),(5,35,88),(6,88,142),(9,274,71),(10,109,381),(20,162,280),(21,97,205),(11,87,529),(12,70,526),(17,419,31),(22,343,281),(23,1,62),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,106,94),(18,397,278),(8,255,165),(16,449,259),(19,482,38),(14,115,116),(3,151,322),(4,225,417),(9,270,68),(10,38,321),(20,288,403),(21,186,298),(11,6,462),(12,426,322),(17,139,294),(22,6,519),(23,481,536),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,149,148),(18,372,257),(8,154,60),(16,253,46),(19,68,181),(13,273,277),(3,51,251),(4,220,3),(9,188,481),(10,60,338),(20,161,279),(21,117,228),(11,236,138),(12,285,183),(17,171,329),(22,273,213),(23,525,22),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,118,109),(18,89,47),(8,84,51),(16,32,361),(19,509,69),(14,109,121),(3,347,274),(4,419,330),(9,13,332),(10,217,47),(20,525,78),(21,419,532),(11,288,245),(12,402,367),(17,412,39),(22,108,86),(23,274,336),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,30,157),(18,191,156),(8,463,442),(16,384,215),(19,400,532),(13,128,150),(3,206,152),(4,172,126),(9,471,307),(10,126,426),(20,286,408),(21,252,382),(11,302,274),(12,277,251),(17,491,150),(22,79,63),(23,548,47),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,77,157),(18,115,98),(8,296,276),(16,434,272),(19,99,214),(14,38,53),(3,395,353),(4,142,105),(9,192,25),(10,257,97),(20,302,428),(21,194,315),(11,72,46),(12,396,378),(17,352,527),(22,292,277),(23,487,547),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,119,40),(18,90,78),(8,188,179),(16,239,58),(19,236,358),(13,119,142),(3,303,280),(4,141,118),(9,107,432),(10,276,121),(20,179,303),(21,124,243),(11,303,293),(12,263,252),(17,383,3),(22,548,544),(23,529,30),(24,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,76,116),(18,297,346),(8,450,493),(16,287,129),(19,431,11),(15,47,67),(5,51,76),(6,128,9),(9,430,283),(10,27,344),(20,421,551),(21,330,455),(11,418,463),(12,34,65),(17,391,23),(22,140,171),(23,361,419),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,90,100),(18,240,328),(8,229,300),(16,226,75),(19,404,554),(13,246,16),(3,141,304),(4,60,224),(9,41,387),(10,20,348),(20,189,325),(21,128,257),(11,357,438),(12,243,317),(17,58,263),(22,258,301),(23,537,39),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,49,8),(18,19,164),(8,496,107),(16,278,139),(19,44,185),(15,107,147),(5,134,86),(6,98,50),(9,361,230),(10,249,130),(20,436,8),(21,337,469),(11,490,47),(12,16,138),(17,70,275),(22,434,496),(23,363,429),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,59,62),(18,389,116),(8,168,290),(16,7,386),(19,285,426),(14,94,133),(3,8,318),(4,242,140),(9,354,227),(10,180,66),(20,554,128),(21,430,554),(11,404,547),(12,355,497),(17,322,515),(22,96,165),(23,283,349),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,25,8),(18,36,414),(8,240,28),(16,144,413),(19,354,87),(13,211,93),(3,329,234),(4,194,98),(9,238,12),(10,313,93),(20,540,268),(21,310,36),(11,158,493),(12,231,555),(17,104,509),(22,501,90),(23,132,284),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,88,132),(18,157,112),(8,287,83),(16,474,251),(19,539,259),(15,1,80),(5,7,127),(6,2,123),(9,410,174),(10,264,45),(20,432,153),(21,180,465),(11,97,434),(12,204,543),(17,102,506),(22,219,405),(23,97,249),(24,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,52,17),(18,172,124),(8,134,427),(16,164,431),(19,540,260),(13,36,186),(3,301,220),(4,20,359),(9,191,454),(10,67,310),(20,535,264),(21,341,60),(11,249,27),(12,427,199),(17,486,373),(22,271,442),(23,71,226),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,142,69),(18,75,48),(8,352,169),(16,6,285),(19,360,98),(13,26,180),(3,397,349),(4,403,351),(9,325,94),(10,218,481),(20,431,151),(21,203,492),(11,250,38),(12,410,200),(17,379,261),(22,143,344),(23,51,211),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,98,148),(18,282,316),(8,118,474),(16,62,356),(19,7,287),(15,141,84),(5,78,104),(6,70,96),(9,144,428),(10,438,240),(20,101,404),(21,409,147),(11,369,216),(12,188,30),(17,386,271),(22,340,540),(23,440,17),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,50,48),(18,305,350),(8,365,232),(16,228,4),(19,416,150),(13,254,144),(3,105,191),(4,248,346),(9,329,112),(10,95,358),(20,319,60),(21,118,410),(11,268,120),(12,27,452),(17,30,456),(22,435,61),(23,115,275),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,23,78),(18,325,382),(8,174,44),(16,148,445),(19,142,437),(13,157,61),(3,136,253),(4,354,54),(9,114,408),(10,279,87),(20,550,283),(21,347,78),(11,317,179),(12,397,265),(17,188,64),(22,547,187),(23,76,237),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,71,78),(18,252,322),(8,498,378),(16,204,499),(19,386,127),(14,54,9),(3,319,39),(4,314,35),(9,331,124),(10,415,226),(20,4,301),(21,278,12),(11,88,521),(12,522,394),(17,13,446),(22,167,402),(23,7,168),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,112,132),(18,226,300),(8,390,285),(16,500,299),(19,544,271),(13,146,58),(3,237,374),(4,308,50),(9,242,50),(10,433,245),(20,448,177),(21,207,504),(11,319,192),(12,381,266),(17,54,480),(22,439,83),(23,57,219),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,137,132),(18,337,52),(8,325,271),(16,119,440),(19,137,443),(13,185,114),(3,417,292),(4,33,319),(9,92,406),(10,280,110),(20,6,313),(21,324,64),(11,291,230),(12,175,115),(17,546,440),(22,487,172),(23,145,302),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,31,85),(18,34,190),(8,362,322),(16,451,275),(19,314,64),(15,132,88),(5,41,142),(6,95,55),(9,259,74),(10,233,65),(20,458,201),(21,189,496),(11,226,175),(12,155,96),(17,543,436),(22,206,470),(23,107,268),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,43,100),(18,148,388),(8,192,210),(16,35,378),(19,337,101),(15,122,92),(5,111,125),(6,7,27),(9,4,335),(10,399,254),(20,133,451),(21,423,173),(11,504,522),(12,136,154),(17,291,209),(22,328,34),(23,448,36),(24,0,90),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [306180, 306420, 307148, 307440, 308364, 308940, 316598, 316890, 317814, 325320, 326048, 326340, 327840, 333608, 334530, 334824, 475358, 476520, 479040, 485970, 486698, 494258, 495420, 496440, 497940, 504870, 504924, 505598, 507390, 513158, 514374, 515048, 516264, 516840, 524498, 532058, 533220, 533274, 675990, 676914]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,162,1),(18,176,425),(8,439,461),(16,196,29),(19,206,523),(13,220,165),(3,189,250),(4,88,145),(9,171,20),(10,63,374),(20,355,98),(21,129,444),(11,391,416),(12,540,7),(17,476,401),(22,423,136),(23,124,293),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,107,24),(18,54,308),(8,359,383),(16,105,453),(19,308,71),(13,39,262),(3,257,311),(4,368,15),(9,19,356),(10,26,342),(20,18,338),(21,331,83),(11,348,377),(12,152,184),(17,232,156),(22,191,497),(23,148,315),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,2,148),(18,183,10),(8,402,429),(16,436,284),(19,492,243),(15,51,22),(5,129,8),(6,61,93),(9,183,35),(10,448,300),(20,473,225),(21,197,508),(11,294,329),(12,125,166),(17,230,153),(22,490,221),(23,111,279),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,136,33),(18,199,25),(8,247,286),(16,122,467),(19,493,244),(13,131,79),(3,218,305),(4,183,271),(9,459,311),(10,248,101),(20,15,332),(21,356,105),(11,439,483),(12,352,387),(17,86,541),(22,532,272),(23,85,255),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,14,33),(18,121,393),(8,68,117),(16,178,20),(19,176,494),(14,40,15),(3,408,103),(4,148,251),(9,176,29),(10,375,239),(20,37,354),(21,288,43),(11,209,259),(12,478,521),(17,462,392),(22,151,467),(23,18,194),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,56,85),(18,96,374),(8,462,11),(16,469,327),(19,318,82),(13,121,76),(3,313,14),(4,144,263),(9,96,439),(10,391,258),(20,472,224),(21,215,529),(11,442,500),(12,336,389),(17,495,423),(22,427,160),(23,69,240),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,144,40),(18,335,263),(8,436,47),(16,421,296),(19,108,422),(15,113,99),(5,66,23),(6,34,130),(9,105,469),(10,199,76),(20,488,253),(21,200,525),(11,349,478),(12,100,237),(17,438,378),(22,193,549),(23,116,289),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,106,94),(18,348,278),(8,289,401),(16,110,484),(19,109,425),(13,256,228),(3,50,335),(4,107,396),(9,386,262),(10,469,336),(20,36,360),(21,359,123),(11,508,68),(12,328,459),(17,306,239),(22,243,18),(23,92,263),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,156,94),(18,276,218),(8,111,231),(16,160,30),(19,343,115),(14,101,88),(3,248,130),(4,69,372),(9,100,466),(10,132,6),(20,50,376),(21,292,58),(11,278,405),(12,456,26),(17,164,90),(22,443,217),(23,24,205),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,51,148),(18,358,379),(8,431,122),(16,83,478),(19,103,428),(13,8,3),(3,336,371),(4,197,238),(9,363,258),(10,470,354),(20,52,386),(21,344,111),(11,477,118),(12,98,318),(17,144,76),(22,178,2),(23,157,335),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,114,100),(18,51,82),(8,477,171),(16,409,311),(19,267,46),(15,38,36),(5,9,32),(6,4,23),(9,40,421),(10,412,315),(20,503,277),(21,204,536),(11,410,62),(12,75,303),(17,140,72),(22,478,305),(23,120,299),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,77,157),(18,67,98),(8,331,12),(16,97,498),(19,268,48),(13,106,101),(3,302,360),(4,24,86),(9,316,211),(10,214,119),(20,48,383),(21,364,138),(11,4,218),(12,307,515),(17,525,461),(22,517,352),(23,98,277),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,167,40),(18,398,15),(8,40,250),(16,448,351),(19,111,438),(13,95,96),(3,403,80),(4,406,78),(9,437,340),(10,355,272),(20,500,275),(21,224,553),(11,5,235),(12,292,517),(17,404,358),(22,417,245),(23,82,258),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,126,116),(18,175,284),(8,314,59),(16,502,416),(19,294,86),(15,28,42),(5,79,6),(6,71,138),(9,271,189),(10,124,40),(20,174,524),(21,439,212),(11,131,406),(12,57,348),(17,413,370),(22,15,447),(23,458,70),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,75,17),(18,203,315),(8,57,323),(16,154,73),(19,156,507),(13,45,66),(3,107,332),(4,250,70),(9,443,365),(10,244,173),(20,397,171),(21,144,482),(11,23,316),(12,474,192),(17,71,15),(22,110,551),(23,144,323),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,138,1),(18,113,237),(8,480,241),(16,248,157),(19,557,324),(14,21,31),(3,281,99),(4,161,410),(9,266,186),(10,52,445),(20,296,74),(21,526,309),(11,45,344),(12,406,130),(17,128,79),(22,260,112),(23,375,544),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,36,24),(18,285,184),(8,396,320),(16,310,109),(19,85,16),(15,142,48),(5,83,15),(6,72,147),(9,132,434),(10,94,377),(20,401,322),(21,505,440),(11,515,421),(12,264,168),(17,496,142),(22,202,157),(23,528,227),(24,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,101,116),(18,192,99),(8,56,492),(16,376,188),(19,52,548),(13,67,164),(3,179,2),(4,125,363),(9,146,456),(10,189,2),(20,281,207),(21,416,350),(11,359,289),(12,283,201),(17,437,74),(22,78,35),(23,243,472),(24,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,49,8),(18,229,164),(8,173,124),(16,247,52),(19,58,564),(13,149,264),(3,252,122),(4,321,192),(9,229,53),(10,89,379),(20,167,99),(21,302,236),(11,456,397),(12,463,407),(17,190,356),(22,318,293),(23,162,408),(24,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,72,8),(18,342,352),(8,98,106),(16,364,200),(19,225,158),(13,188,41),(3,10,29),(4,44,58),(9,72,411),(10,398,251),(20,295,235),(21,425,362),(11,425,436),(12,256,267),(17,138,312),(22,373,378),(23,248,486),(24,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,137,132),(18,40,52),(8,144,159),(16,191,25),(19,392,335),(15,134,53),(5,50,56),(6,97,109),(9,239,80),(10,345,207),(20,187,124),(21,285,226),(11,363,379),(12,236,250),(17,129,310),(22,82,87),(23,214,451),(24,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,149,148),(18,154,257),(8,468,43),(16,283,134),(19,421,371),(15,123,56),(5,114,36),(6,14,80),(9,475,339),(10,62,388),(20,429,377),(21,515,462),(11,83,163),(12,216,305),(17,407,56),(22,192,241),(23,542,247),(24,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,45,69),(18,63,171),(8,139,224),(16,353,216),(19,389,339),(13,40,183),(3,273,62),(4,376,162),(9,6,362),(10,157,19),(20,314,265),(21,428,378),(11,495,24),(12,233,330),(17,351,545),(22,64,115),(23,251,498),(24,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,71,78),(18,206,322),(8,21,125),(16,367,236),(19,21,524),(13,132,6),(3,236,47),(4,190,11),(9,447,317),(10,362,243),(20,310,260),(21,450,400),(11,17,127),(12,431,531),(17,215,402),(22,416,462),(23,195,442),(24,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,161,132),(18,100,238),(8,246,354),(16,217,81),(19,396,352),(13,123,4),(3,330,178),(4,152,4),(9,77,445),(10,56,392),(20,199,146),(21,311,265),(11,19,139),(12,414,533),(17,89,289),(22,304,370),(23,174,423),(24,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,15,132),(18,216,426),(8,178,342),(16,339,233),(19,14,527),(13,160,59),(3,102,90),(4,285,276),(9,417,313),(10,363,262),(20,323,284),(21,433,391),(11,550,177),(12,205,390),(17,20,247),(22,360,448),(23,256,505),(24,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,131,94),(18,249,33),(8,181,349),(16,507,390),(19,280,239),(14,34,123),(3,208,202),(4,345,333),(9,399,289),(10,211,106),(20,563,522),(21,52,6),(11,65,248),(12,527,149),(17,342,547),(22,134,240),(23,459,164),(24,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,79,85),(18,339,122),(8,218,387),(16,162,48),(19,186,138),(15,115,63),(5,70,73),(6,36,39),(9,93,473),(10,318,219),(20,216,173),(21,294,256),(11,499,121),(12,181,374),(17,14,242),(22,67,166),(23,221,468),(24,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,133,24),(18,253,61),(8,288,467),(16,201,93),(19,23,543),(13,247,148),(3,171,210),(4,75,119),(9,11,395),(10,271,177),(20,214,172),(21,320,277),(11,86,295),(12,386,31),(17,311,517),(22,10,109),(23,181,433),(24,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,90,100),(18,32,328),(8,46,284),(16,262,163),(19,210,177),(15,108,69),(5,140,55),(6,100,11),(9,333,237),(10,21,407),(20,456,426),(21,524,495),(11,201,468),(12,161,430),(17,317,537),(22,179,323),(23,551,264),(24,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,102,157),(18,402,283),(8,220,458),(16,491,405),(19,458,419),(14,95,58),(3,40,232),(4,253,30),(9,327,235),(10,427,340),(20,10,545),(21,57,27),(11,133,398),(12,508,215),(17,4,249),(22,430,565),(23,463,175),(24,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,51,148),(18,60,379),(8,260,507),(16,146,64),(19,353,320),(15,39,143),(5,17,84),(6,5,76),(9,21,424),(10,70,465),(20,233,197),(21,300,269),(11,551,272),(12,157,444),(17,255,465),(22,363,493),(23,228,480),(24,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,61,33),(18,4,334),(8,423,184),(16,388,314),(19,43,19),(14,28,130),(3,93,314),(4,416,212),(9,17,423),(10,480,385),(20,356,320),(21,401,371),(11,482,199),(12,503,229),(17,488,194),(22,22,162),(23,133,399),(24,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,103,85),(18,404,312),(8,330,88),(16,189,103),(19,189,153),(13,97,19),(3,419,243),(4,413,226),(9,422,347),(10,13,413),(20,230,196),(21,326,290),(11,146,441),(12,363,85),(17,528,224),(22,294,441),(23,187,445),(24,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,22,40),(18,212,204),(8,303,127),(16,133,79),(19,531,508),(15,100,74),(5,103,96),(6,127,116),(9,433,381),(10,289,234),(20,248,222),(21,305,281),(11,53,417),(12,132,505),(17,463,177),(22,56,249),(23,233,494),(24,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,34,55),(18,333,401),(8,132,10),(16,235,192),(19,566,547),(15,93,77),(5,27,71),(6,45,89),(9,178,139),(10,467,424),(20,482,471),(21,530,519),(11,335,200),(12,106,550),(17,226,455),(22,168,403),(23,560,286),(24,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,98,148),(18,235,316),(8,297,190),(16,301,273),(19,525,515),(13,260,223),(3,12,177),(4,47,196),(9,196,161),(10,86,50),(20,371,361),(21,448,434),(11,182,63),(12,127,20),(17,169,408),(22,38,278),(23,271,530),(24,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,46,109),(18,273,354),(8,304,195),(16,462,432),(19,237,229),(14,80,67),(3,126,291),(4,93,247),(9,170,136),(10,384,351),(20,45,34),(21,70,53),(11,254,140),(12,462,341),(17,454,183),(22,420,58),(23,471,198),(24,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,37,62),(18,53,367),(8,269,345),(16,116,476),(19,486,55),(13,9,65),(3,413,182),(4,280,56),(9,16,366),(10,278,146),(20,23,155),(21,533,113),(11,95,181),(12,523,40),(17,106,12),(22,9,342),(23,287,59),(24,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,84,62),(18,416,306),(8,91,176),(16,170,27),(19,168,298),(14,117,11),(3,190,390),(4,244,38),(9,224,81),(10,408,281),(20,42,168),(21,478,50),(11,429,523),(12,76,173),(17,481,415),(22,199,538),(23,222,557),(24,0,179),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [683258, 684180, 693924, 696390, 702158, 703080, 703374, 711608, 712530, 713498, 722274, 722948, 723240, 730508, 731670, 872258, 873180, 873420, 873474, 874440, 875364, 881708, 882630, 882870, 882924, 883598, 885390, 892320, 892374, 894840, 900608, 902790, 903714, 904290, 910058, 920430, 921398, 922614, 923190, 930120]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,83,24),(18,161,118),(8,253,384),(16,16,396),(19,511,95),(15,125,17),(5,119,89),(6,16,132),(9,461,342),(10,185,71),(20,154,298),(21,46,195),(11,220,364),(12,294,446),(17,531,453),(22,65,438),(23,80,430),(24,0,180),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,35,94),(18,188,149),(8,504,146),(16,177,50),(19,368,516),(13,224,22),(3,215,156),(4,103,45),(9,141,30),(10,305,198),(20,374,520),(21,321,458),(11,112,275),(12,118,291),(17,197,130),(22,169,539),(23,332,110),(24,0,181),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,66,141),(18,258,327),(8,455,182),(16,254,150),(19,364,519),(14,35,82),(3,222,356),(4,352,73),(9,383,293),(10,332,250),(20,290,447),(21,153,301),(11,202,457),(12,35,296),(17,448,409),(22,20,436),(23,555,360),(24,0,182),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,67,69),(18,260,356),(8,64,313),(16,441,357),(19,105,253),(13,250,78),(3,181,366),(4,83,265),(9,479,402),(10,387,312),(20,509,93),(21,417,4),(11,225,501),(12,467,170),(17,430,385),(22,453,317),(23,280,64),(24,0,183),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,27,148),(18,38,197),(8,334,123),(16,495,422),(19,286,452),(15,109,27),(5,147,112),(6,103,65),(9,318,241),(10,153,85),(20,184,351),(21,61,221),(11,346,108),(12,247,3),(17,432,397),(22,54,509),(23,89,450),(24,0,184),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,147,48),(18,58,228),(8,78,374),(16,145,80),(19,149,312),(13,195,46),(3,299,209),(4,353,259),(9,0,418),(10,273,212),(20,405,3),(21,332,490),(11,238,10),(12,68,420),(17,96,49),(22,152,33),(23,341,130),(24,0,185),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,39,33),(18,408,142),(8,502,307),(16,240,166),(19,545,135),(14,96,22),(3,55,387),(4,261,175),(9,312,240),(10,82,14),(20,304,470),(21,158,319),(11,271,40),(12,19,357),(17,155,109),(22,306,183),(23,561,366),(24,0,186),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,167,40),(18,187,15),(8,368,236),(16,482,437),(19,466,76),(15,30,105),(5,90,122),(6,74,105),(9,236,195),(10,357,322),(20,195,373),(21,65,237),(11,407,262),(12,219,58),(17,122,97),(22,348,269),(23,95,457),(24,0,187),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,118,109),(18,211,47),(8,121,497),(16,132,92),(19,322,502),(13,49,189),(3,133,241),(4,267,379),(9,415,374),(10,18,454),(20,419,28),(21,339,502),(11,307,162),(12,49,481),(17,318,295),(22,445,377),(23,344,142),(24,0,188),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,128,85),(18,219,66),(8,74,454),(16,377,341),(19,51,223),(15,101,37),(5,110,5),(6,129,24),(9,419,384),(10,406,365),(20,544,142),(21,406,10),(11,197,66),(12,211,67),(17,44,21),(22,507,446),(23,334,126),(24,0,189),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,152,157),(18,280,223),(8,77,27),(16,211,195),(19,319,505),(14,81,32),(3,144,27),(4,99,412),(9,155,140),(10,46,34),(20,335,521),(21,167,355),(11,393,345),(12,532,485),(17,38,28),(22,298,266),(23,4,387),(24,0,190),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,98,148),(18,368,316),(8,118,75),(16,366,356),(19,222,397),(15,21,112),(5,52,19),(6,99,63),(9,348,334),(10,165,149),(20,557,170),(21,409,30),(11,261,216),(12,188,140),(17,283,271),(22,214,190),(23,338,137),(24,0,191),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,61,33),(18,380,334),(8,457,421),(16,49,37),(19,224,398),(13,77,252),(3,418,320),(4,283,191),(9,129,118),(10,423,410),(20,90,278),(21,552,184),(11,409,365),(12,405,360),(17,146,136),(22,264,242),(23,314,113),(24,0,192),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,110,163),(18,57,88),(8,444,466),(16,455,460),(19,246,433),(15,15,116),(5,121,137),(6,17,37),(9,89,97),(10,330,335),(20,226,422),(21,79,267),(11,538,2),(12,164,190),(17,5,9),(22,332,350),(23,106,476),(24,0,193),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,6,85),(18,390,6),(8,112,148),(16,22,31),(19,218,402),(13,110,23),(3,285,365),(4,387,52),(9,103,116),(10,425,434),(20,108,306),(21,542,176),(11,383,419),(12,182,224),(17,493,502),(22,200,218),(23,365,188),(24,0,194),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,20,69),(18,169,421),(8,23,225),(16,270,155),(19,35,362),(15,126,124),(5,126,143),(6,19,43),(9,449,350),(10,303,215),(20,450,221),(21,151,486),(11,356,15),(12,364,21),(17,114,332),(22,516,52),(23,186,60),(24,0,220),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,140,141),(18,195,21),(8,282,479),(16,415,320),(19,451,230),(13,226,227),(3,230,308),(4,112,188),(9,127,37),(10,431,334),(20,94,444),(21,418,191),(11,253,484),(12,203,438),(17,313,523),(22,41,156),(23,416,320),(24,0,221),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,86,163),(18,73,336),(8,194,400),(16,333,238),(19,9,330),(13,42,43),(3,295,378),(4,395,61),(9,463,369),(10,393,302),(20,333,105),(21,54,396),(11,206,437),(12,380,42),(17,43,272),(22,406,510),(23,438,337),(24,0,222),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,32,125),(18,108,373),(8,202,406),(16,501,398),(19,272,53),(14,110,111),(3,405,76),(4,23,114),(9,442,345),(10,241,150),(20,7,349),(21,245,18),(11,290,512),(12,137,369),(17,362,26),(22,186,312),(23,90,535),(24,0,223),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,113,1),(18,215,50),(8,86,301),(16,349,258),(19,179,517),(13,134,135),(3,269,368),(4,207,317),(9,416,324),(10,151,59),(20,328,102),(21,82,422),(11,306,539),(12,15,253),(17,441,132),(22,155,290),(23,380,278),(24,0,224),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,162,1),(18,134,425),(8,409,131),(16,394,306),(19,417,202),(14,42,44),(3,31,169),(4,166,293),(9,130,44),(10,285,197),(20,350,117),(21,19,365),(11,77,321),(12,133,379),(17,298,510),(22,367,484),(23,328,215),(24,0,225),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,161,132),(18,321,238),(8,67,343),(16,256,172),(19,203,560),(15,49,59),(5,65,10),(6,135,82),(9,376,301),(10,58,457),(20,465,247),(21,155,499),(11,422,164),(12,342,69),(17,337,6),(22,228,393),(23,193,73),(24,0,226),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,111,33),(18,344,271),(8,326,96),(16,402,330),(19,66,403),(13,75,100),(3,65,340),(4,28,298),(9,56,470),(10,181,115),(20,112,467),(21,426,206),(11,322,69),(12,174,496),(17,532,228),(22,333,486),(23,420,327),(24,0,227),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,57,55),(18,225,151),(8,233,9),(16,323,252),(19,173,522),(13,163,187),(3,128,410),(4,297,164),(9,389,321),(10,152,81),(20,352,131),(21,62,408),(11,276,26),(12,358,102),(17,282,497),(22,97,270),(23,444,343),(24,0,228),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,3,17),(18,264,196),(8,239,16),(16,485,412),(19,446,232),(14,36,49),(3,239,109),(4,357,219),(9,370,297),(10,464,382),(20,19,369),(21,249,34),(11,347,98),(12,107,439),(17,32,276),(22,466,49),(23,96,546),(24,0,229),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,121,8),(18,351,287),(8,277,62),(16,138,71),(19,344,132),(15,117,135),(5,82,48),(6,44,145),(9,65,482),(10,100,30),(20,241,30),(21,494,275),(11,210,536),(12,334,84),(17,274,494),(22,407,566),(23,410,313),(24,0,230),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,4,116),(18,265,224),(8,348,150),(16,183,112),(19,182,533),(13,253,5),(3,199,116),(4,87,6),(9,465,407),(10,49,463),(20,239,29),(21,513,299),(11,362,142),(12,539,320),(17,551,251),(22,338,504),(23,368,272),(24,0,231),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,29,116),(18,375,407),(8,273,135),(16,308,266),(19,340,136),(13,11,62),(3,375,18),(4,217,279),(9,319,272),(10,356,319),(20,366,156),(21,67,427),(11,339,178),(12,332,171),(17,487,210),(22,396,17),(23,447,351),(24,0,232),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,145,78),(18,415,14),(8,280,141),(16,470,425),(19,60,411),(14,97,125),(3,72,134),(4,270,336),(9,294,244),(10,208,171),(20,39,396),(21,254,45),(11,408,251),(12,82,499),(17,267,503),(22,174,392),(23,103,554),(24,0,233),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,146,8),(18,417,44),(8,380,265),(16,168,124),(19,348,146),(13,99,153),(3,25,146),(4,5,120),(9,393,357),(10,266,232),(20,254,54),(21,516,316),(11,427,297),(12,512,376),(17,236,472),(22,30,261),(23,373,282),(24,0,234),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,103,85),(18,194,312),(8,152,72),(16,229,197),(19,558,347),(15,32,70),(5,95,33),(6,75,12),(9,225,197),(10,17,477),(20,491,294),(21,162,527),(11,548,471),(12,298,206),(17,243,485),(22,212,460),(23,203,93),(24,0,235),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,28,17),(18,234,377),(8,204,151),(16,312,291),(19,131,503),(13,230,31),(3,180,38),(4,383,237),(9,191,169),(10,329,310),(20,375,175),(21,98,460),(11,496,426),(12,506,449),(17,22,297),(22,431,105),(23,394,307),(24,0,236),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,75,17),(18,160,315),(8,19,476),(16,358,343),(19,376,188),(14,89,132),(3,369,258),(4,343,215),(9,403,385),(10,475,453),(20,394,190),(21,35,404),(11,263,203),(12,55,11),(17,424,158),(22,47,321),(23,342,246),(24,0,237),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,117,69),(18,128,294),(8,420,377),(16,152,136),(19,526,327),(13,219,25),(3,283,173),(4,340,228),(9,325,310),(10,9,481),(20,271,71),(21,521,334),(11,498,443),(12,491,450),(17,444,185),(22,327,12),(23,378,291),(24,0,238),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,74,148),(18,343,126),(8,185,191),(16,212,214),(19,154,538),(15,94,2),(5,40,46),(6,48,52),(9,144,145),(10,238,240),(20,506,318),(21,168,540),(11,48,54),(12,270,273),(17,449,200),(22,494,209),(23,208,104),(24,0,239),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,166,109),(18,86,420),(8,471,63),(16,354,379),(19,193,26),(13,15,136),(3,235,36),(4,115,337),(9,247,281),(10,116,140),(20,169,566),(21,446,263),(11,9,107),(12,71,178),(17,343,91),(22,310,59),(23,443,357),(24,0,240),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,6,85),(18,93,6),(8,428,24),(16,91,121),(19,479,299),(15,86,8),(5,138,81),(6,73,8),(9,259,290),(10,28,65),(20,300,119),(21,507,343),(11,467,11),(12,245,350),(17,82,368),(22,385,131),(23,427,347),(24,0,241),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,19,141),(18,37,387),(8,103,212),(16,335,368),(19,160,562),(14,74,1),(3,37,307),(4,168,27),(9,252,286),(10,432,472),(20,420,243),(21,40,436),(11,386,511),(12,17,131),(17,331,77),(22,32,399),(23,348,261),(24,0,242),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,58,24),(18,8,369),(8,503,115),(16,125,167),(19,304,133),(13,190,47),(3,362,233),(4,165,41),(9,167,209),(10,450,10),(20,297,118),(21,528,366),(11,51,183),(12,453,5),(17,361,111),(22,315,81),(23,390,312),(24,0,243),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,83,24),(18,114,118),(8,424,100),(16,260,315),(19,473,302),(13,234,102),(3,131,143),(4,300,305),(9,19,70),(10,297,342),(20,423,255),(21,90,481),(11,29,217),(12,241,434),(17,309,62),(22,368,163),(23,462,385),(24,0,244),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [930174, 1071924, 1072598, 1072890, 1080158, 1081080, 1081320, 1081374, 1083264, 1089608, 1090824, 1091790, 1093290, 1099058, 1100220, 1100948, 1102740, 1108508, 1110690, 1111614, 1112190, 1118880, 1119120, 1119174, 1128330, 1128570, 1128624, 1269158, 1270080, 1270374, 1271048, 1271340, 1272264, 1272840, 1278608, 1279824, 1280498, 1280790, 1281714, 1288980]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,30,157),(18,152,156),(8,430,105),(16,420,477),(19,190,31),(14,69,8),(3,244,254),(4,360,369),(9,483,54),(10,138,191),(20,86,486),(21,272,108),(11,100,298),(12,554,186),(17,73,374),(22,141,534),(23,119,31),(24,0,245),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,108,62),(18,270,59),(8,14,361),(16,234,175),(19,535,513),(14,37,14),(3,259,271),(4,365,381),(9,354,303),(10,118,66),(20,315,291),(21,354,328),(11,494,309),(12,189,13),(17,172,148),(22,354,256),(23,204,192),(24,0,275),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,57,55),(18,355,151),(8,53,403),(16,383,337),(19,429,405),(15,118,90),(5,87,99),(6,46,57),(9,51,1),(10,225,178),(20,533,516),(21,28,2),(11,352,180),(12,411,240),(17,394,366),(22,279,184),(23,504,496),(24,0,276),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,21,109),(18,371,170),(8,405,251),(16,72,19),(19,430,406),(13,263,209),(3,114,149),(4,135,160),(9,330,277),(10,15,440),(20,69,58),(21,181,161),(11,510,336),(12,56,461),(17,256,229),(22,325,230),(23,477,465),(24,0,277),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,67,69),(18,46,356),(8,386,299),(16,473,443),(19,460,442),(15,110,95),(5,14,74),(6,110,29),(9,285,254),(10,389,360),(20,204,191),(21,255,246),(11,67,526),(12,393,286),(17,152,127),(22,397,337),(23,296,288),(24,0,278),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,19,141),(18,70,387),(8,140,48),(16,127,98),(19,315,303),(13,199,169),(3,323,115),(4,371,150),(9,458,426),(10,53,23),(20,427,416),(21,522,509),(11,524,424),(12,232,129),(17,338,323),(22,483,437),(23,519,513),(24,0,279),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,135,163),(18,381,272),(8,49,465),(16,39,12),(19,424,413),(13,13,268),(3,392,187),(4,227,19),(9,304,275),(10,16,471),(20,85,76),(21,164,154),(11,480,381),(12,409,321),(17,81,57),(22,262,210),(23,541,533),(24,0,280),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,80,125),(18,422,311),(8,55,472),(16,218,187),(19,139,130),(14,98,84),(3,83,294),(4,275,74),(9,280,250),(10,327,301),(20,324,316),(21,357,348),(11,549,458),(12,165,63),(17,387,372),(22,44,8),(23,209,202),(24,0,281),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,42,1),(18,17,361),(8,267,200),(16,106,86),(19,284,276),(14,29,18),(3,139,379),(4,14,256),(9,460,436),(10,366,343),(20,100,91),(21,131,122),(11,341,265),(12,160,77),(17,327,314),(22,222,181),(23,421,417),(24,0,282),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,41,132),(18,202,178),(8,422,412),(16,459,456),(19,72,70),(15,33,29),(5,101,85),(6,81,66),(9,212,205),(10,148,142),(20,220,218),(21,262,260),(11,135,111),(12,368,351),(17,363,360),(22,85,76),(23,301,298),(24,0,283),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,52,17),(18,132,124),(8,97,92),(16,202,199),(19,311,309),(14,24,23),(3,338,316),(4,193,177),(9,202,201),(10,79,78),(20,347,346),(21,361,360),(11,49,43),(12,141,134),(17,65,63),(22,341,336),(23,213,212),(24,0,284),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,134,62),(18,239,242),(8,482,485),(16,43,44),(19,215,216),(13,232,235),(3,198,203),(4,393,398),(9,175,177),(10,460,462),(20,95,96),(21,192,193),(11,71,79),(12,18,22),(17,165,166),(22,313,314),(23,490,491),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,53,116),(18,135,158),(8,203,216),(16,391,399),(19,45,49),(13,221,229),(3,296,328),(4,349,389),(9,309,314),(10,141,147),(20,564,567),(21,55,59),(11,74,89),(12,2,23),(17,25,29),(22,189,201),(23,469,470),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,11,24),(18,349,3),(8,460,22),(16,450,466),(19,238,247),(15,96,106),(5,49,97),(6,51,106),(9,132,151),(10,353,377),(20,237,244),(21,266,273),(11,193,266),(12,345,415),(17,33,45),(22,383,415),(23,304,308),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,76,116),(18,251,346),(8,133,205),(16,14,38),(19,211,221),(13,266,7),(3,63,245),(4,64,241),(9,146,172),(10,461,2),(20,115,126),(21,174,182),(11,39,125),(12,359,451),(17,520,538),(22,250,299),(23,550,553),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,142,69),(18,378,48),(8,177,254),(16,347,373),(19,382,390),(15,23,40),(5,61,130),(6,101,26),(9,320,341),(10,400,430),(20,14,26),(21,38,47),(11,542,70),(12,337,432),(17,514,533),(22,545,14),(23,514,521),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,25,8),(18,289,414),(8,240,338),(16,381,413),(19,219,231),(13,69,103),(3,129,357),(4,257,82),(9,229,264),(10,347,379),(20,11,25),(21,63,77),(11,137,237),(12,542,72),(17,264,281),(22,475,531),(23,475,484),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,153,85),(18,69,248),(8,506,149),(16,435,483),(19,408,427),(15,16,44),(5,132,109),(6,21,141),(9,60,102),(10,113,160),(20,251,272),(21,268,286),(11,257,411),(12,324,480),(17,268,292),(22,71,154),(23,310,322),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,75,17),(18,109,315),(8,57,217),(16,18,73),(19,8,28),(13,204,255),(3,282,267),(4,214,195),(9,32,76),(10,418,479),(20,130,145),(21,201,219),(11,195,370),(12,530,143),(17,53,93),(22,300,394),(23,500,507),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,124,17),(18,42,255),(8,379,45),(16,69,123),(19,245,262),(14,75,102),(3,53,52),(4,173,171),(9,233,291),(10,88,139),(20,140,164),(21,146,160),(11,530,152),(12,79,281),(17,442,469),(22,491,13),(23,439,449),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,165,69),(18,13,232),(8,281,449),(16,369,426),(19,387,407),(13,192,249),(3,377,388),(4,170,186),(9,152,217),(10,105,166),(20,31,53),(21,68,94),(11,196,387),(12,519,145),(17,470,505),(22,177,289),(23,482,495),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,73,48),(18,241,102),(8,298,13),(16,77,149),(19,445,478),(13,138,212),(3,82,231),(4,39,178),(9,156,231),(10,455,55),(20,479,512),(21,538,3),(11,213,470),(12,126,385),(17,157,195),(22,458,16),(23,539,552),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,20,69),(18,120,421),(8,209,433),(16,492,66),(19,2,32),(13,238,28),(3,153,300),(4,306,53),(9,6,73),(10,419,19),(20,141,176),(21,183,208),(11,167,423),(12,316,6),(17,428,457),(22,235,375),(23,559,9),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,136,33),(18,159,25),(8,213,440),(16,159,245),(19,266,295),(14,71,105),(3,261,407),(4,367,102),(9,468,55),(10,260,331),(20,389,418),(21,377,402),(11,240,503),(12,61,331),(17,203,238),(22,24,149),(23,225,241),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,46,109),(18,392,354),(8,336,138),(16,60,165),(19,59,104),(13,269,91),(3,326,266),(4,373,290),(9,83,185),(10,204,294),(20,493,537),(21,543,22),(11,282,52),(12,101,458),(17,367,420),(22,161,349),(23,545,564),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,161,132),(18,275,238),(8,246,52),(16,479,81),(19,167,208),(13,81,170),(3,396,324),(4,229,155),(9,417,34),(10,175,262),(20,160,200),(21,187,225),(11,234,13),(12,288,60),(17,112,173),(22,512,111),(23,566,21),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,106,94),(18,313,278),(8,255,58),(16,143,259),(19,439,483),(14,136,43),(3,89,16),(4,278,210),(9,399,9),(10,4,106),(20,402,442),(21,384,415),(11,308,90),(12,41,392),(17,414,460),(22,316,481),(23,231,250),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,4,116),(18,49,224),(8,170,136),(16,221,206),(19,546,157),(15,111,61),(5,21,133),(6,112,83),(9,271,261),(10,51,40),(20,496,114),(21,358,531),(11,204,168),(12,473,435),(17,265,521),(22,263,526),(23,384,466),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,124,17),(18,77,255),(8,415,388),(16,371,360),(19,394,33),(13,201,105),(3,342,277),(4,378,301),(9,443,431),(10,179,173),(20,147,343),(21,56,241),(11,99,75),(12,312,280),(17,445,192),(22,371,51),(23,54,156),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,16,1),(18,427,177),(8,339,318),(16,454,446),(19,228,401),(14,99,50),(3,104,33),(4,282,222),(9,266,256),(10,458,445),(20,61,240),(21,451,72),(11,136,101),(12,248,218),(17,501,237),(22,502,197),(23,305,388),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,135,163),(18,81,272),(8,373,357),(16,108,101),(19,125,305),(15,43,137),(5,39,22),(6,18,146),(9,453,446),(10,96,90),(20,276,464),(21,135,314),(11,553,537),(12,464,448),(17,206,451),(22,433,126),(23,40,140),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,97,48),(18,95,286),(8,222,207),(16,305,297),(19,126,306),(13,113,12),(3,372,331),(4,59,16),(9,232,228),(10,352,346),(20,382,5),(21,280,468),(11,148,132),(12,105,88),(17,47,326),(22,474,175),(23,14,114),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,147,48),(18,24,228),(8,39,30),(16,355,350),(19,369,3),(14,30,120),(3,155,125),(4,22,1),(9,448,441),(10,25,22),(20,400,21),(21,222,412),(11,485,473),(12,246,230),(17,434,179),(22,95,390),(23,515,46),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,18,100),(18,428,209),(8,438,434),(16,142,141),(19,518,140),(13,104,10),(3,59,44),(4,18,8),(9,367,364),(10,44,43),(20,274,462),(21,152,345),(11,149,143),(12,92,89),(17,467,217),(22,372,69),(23,565,101),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,146,8),(18,208,44),(8,208,249),(16,205,222),(19,147,338),(15,35,139),(5,107,139),(6,84,122),(9,194,210),(10,268,283),(20,517,139),(21,363,546),(11,273,323),(12,454,492),(17,473,227),(22,542,287),(23,389,479),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,159,62),(18,139,1),(8,375,425),(16,442,458),(19,391,36),(14,26,127),(3,350,68),(4,204,338),(9,190,207),(10,206,221),(20,67,269),(21,452,89),(11,194,252),(12,222,282),(17,199,458),(22,204,525),(23,311,396),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,105,55),(18,231,94),(8,413,469),(16,95,115),(19,292,495),(15,103,66),(5,124,30),(6,134,41),(9,379,396),(10,309,328),(20,292,484),(21,139,333),(11,56,128),(12,443,507),(17,416,170),(22,129,457),(23,45,151),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,68,109),(18,244,105),(8,263,327),(16,290,313),(19,293,496),(13,236,159),(3,211,358),(4,399,129),(9,160,181),(10,111,131),(20,399,32),(21,287,484),(11,208,284),(12,81,158),(17,284,2),(22,176,503),(23,23,123),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,118,109),(18,174,47),(8,84,158),(16,340,361),(19,555,180),(14,90,56),(3,399,161),(4,355,111),(9,373,392),(10,247,265),(20,415,49),(21,230,429),(11,543,57),(12,217,297),(17,133,405),(22,388,122),(23,522,56),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,66,141),(18,376,327),(8,499,128),(16,346,385),(19,187,383),(13,168,120),(3,7,327),(4,206,117),(9,295,337),(10,144,184),(20,182,392),(21,69,270),(11,231,366),(12,257,404),(17,364,116),(22,358,127),(23,68,177),(24,0,57),(0,0,0)]
] = true := by decide +kernel

private def list22_4 : List ℕ := [1289220, 1289274, 1289948, 1290240, 1291740, 1297508, 1298430, 1298670, 1300614, 1301190, 1306958, 1307880, 1308120, 1308174, 1308848, 1310064, 1310640, 1317570, 1317624, 1318590, 1320090, 1468824, 1469790, 1470714, 1471290, 1477058, 1478274, 1479240, 1480164, 1480740, 1487430, 1488398, 1488690, 1497120, 1497848, 1498140, 1499064, 1506330, 1506624, 1507298]
private lemma col22_ok_4 : checkRows22 orbitTable list22_4 [
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,13,163),(18,259,213),(8,410,34),(16,268,307),(19,289,501),(13,267,208),(3,77,401),(4,72,402),(9,134,179),(10,112,155),(20,417,59),(21,271,472),(11,184,334),(12,442,24),(17,107,398),(22,117,485),(23,87,200),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,129,125),(18,295,247),(8,414,42),(16,427,468),(19,17,213),(14,83,59),(3,188,97),(4,124,34),(9,110,154),(10,417,468),(20,80,289),(21,456,102),(11,258,402),(12,191,344),(17,411,175),(22,488,286),(23,318,409),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,76,116),(18,383,346),(8,450,90),(16,84,129),(19,470,116),(15,24,146),(5,64,42),(6,107,79),(9,305,349),(10,64,104),(20,308,514),(21,145,352),(11,123,280),(12,416,4),(17,103,396),(22,422,207),(23,49,161),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,42,1),(18,396,361),(8,306,435),(16,280,326),(19,472,118),(13,80,34),(3,42,389),(4,304,240),(9,86,131),(10,324,364),(20,412,56),(21,289,498),(11,277,430),(12,59,225),(17,489,260),(22,461,257),(23,27,136),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,130,55),(18,296,279),(8,15,175),(16,118,176),(19,297,510),(13,71,30),(3,148,110),(4,266,230),(9,219,268),(10,7,61),(20,305,513),(21,159,372),(11,279,444),(12,45,227),(17,382,151),(22,359,142),(23,8,117),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,88,132),(18,76,112),(8,287,484),(16,179,251),(19,499,144),(15,18,3),(5,135,20),(6,22,53),(9,49,106),(10,237,296),(20,546,188),(21,373,17),(11,395,58),(12,395,46),(17,388,162),(22,529,365),(23,397,501),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,39,33),(18,97,142),(8,26,238),(16,334,397),(19,355,18),(13,18,270),(3,268,355),(4,128,223),(9,223,287),(10,349,421),(20,192,413),(21,74,282),(11,296,525),(12,238,472),(17,34,353),(22,48,459),(23,72,190),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,155,55),(18,410,35),(8,445,163),(16,255,321),(19,467,120),(13,115,83),(3,321,9),(4,409,91),(9,62,128),(10,325,383),(20,430,73),(21,274,489),(11,244,486),(12,413,73),(17,330,98),(22,411,239),(23,94,210),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,59,62),(18,45,116),(8,168,385),(16,317,386),(19,323,551),(14,76,65),(3,70,213),(4,184,332),(9,224,296),(10,213,281),(20,445,87),(21,239,453),(11,105,355),(12,162,424),(17,17,344),(22,376,205),(23,527,81),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,101,116),(18,18,99),(8,56,292),(16,104,188),(19,474,128),(13,194,171),(3,393,135),(4,181,347),(9,138,220),(10,231,299),(20,317,538),(21,166,389),(11,340,34),(12,29,289),(17,55,375),(22,53,477),(23,12,128),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,58,24),(18,227,369),(8,328,101),(16,161,263),(19,114,325),(15,83,81),(5,75,28),(6,137,92),(9,461,61),(10,452,71),(20,560,215),(21,379,33),(11,461,207),(12,370,108),(17,66,389),(22,236,103),(23,402,508),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,10,94),(18,246,400),(8,70,358),(16,324,411),(19,534,192),(13,139,137),(3,95,386),(4,49,339),(9,141,234),(10,108,198),(20,209,438),(21,81,297),(11,353,110),(12,208,529),(17,269,37),(22,345,208),(23,78,199),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,126,116),(18,123,284),(8,490,274),(16,241,332),(19,81,296),(13,240,231),(3,164,41),(4,320,201),(9,476,78),(10,77,172),(20,446,97),(21,279,501),(11,312,73),(12,384,146),(17,549,333),(22,107,563),(23,100,218),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,71,78),(18,165,322),(8,498,283),(16,400,499),(19,350,24),(14,72,68),(3,275,159),(4,375,249),(9,457,59),(10,378,483),(20,109,344),(21,464,134),(11,382,145),(12,144,475),(17,319,100),(22,476,364),(23,326,424),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,20,69),(18,256,421),(8,23,329),(16,55,155),(19,254,480),(15,10,9),(5,94,60),(6,47,10),(9,149,246),(10,24,122),(20,341,562),(21,151,380),(11,247,15),(12,364,122),(17,544,332),(22,414,295),(23,61,184),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,32,125),(18,201,373),(8,202,505),(16,302,398),(19,504,161),(14,2,3),(3,315,247),(4,108,29),(9,143,243),(10,428,54),(20,455,113),(21,245,466),(11,172,512),(12,137,486),(17,258,26),(22,68,533),(23,534,91),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,72,8),(18,168,352),(8,98,407),(16,94,200),(19,93,307),(13,48,50),(3,229,167),(4,104,43),(9,66,164),(10,444,74),(20,336,561),(21,171,399),(11,399,185),(12,8,354),(17,288,68),(22,347,229),(23,20,139),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,96,8),(18,281,103),(8,20,392),(16,227,344),(19,248,485),(13,84,107),(3,411,74),(4,236,309),(9,409,39),(10,292,401),(20,457,123),(21,283,517),(11,367,221),(12,361,209),(17,234,10),(22,401,322),(23,105,230),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,44,141),(18,317,137),(8,25,399),(16,387,5),(19,528,199),(14,137,10),(3,106,184),(4,284,370),(9,383,15),(10,134,250),(20,125,367),(21,471,148),(11,445,300),(12,113,534),(17,540,335),(22,180,99),(23,330,434),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,124,17),(18,423,255),(8,415,293),(16,243,360),(19,423,106),(13,172,197),(3,376,61),(4,62,153),(9,359,474),(10,39,163),(20,454,121),(21,306,537),(11,465,324),(12,552,418),(17,88,422),(22,145,77),(23,42,169),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,45,69),(18,320,171),(8,139,17),(16,82,216),(19,258,497),(13,166,191),(3,64,195),(4,21,146),(9,479,117),(10,195,312),(20,353,22),(21,175,413),(11,466,338),(12,548,419),(17,498,308),(22,37,557),(23,26,150),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,93,109),(18,145,292),(8,160,270),(16,184,224),(19,481,301),(14,27,87),(3,364,226),(4,208,76),(9,170,215),(10,323,351),(20,368,186),(21,545,386),(11,337,459),(12,300,425),(17,315,334),(22,80,137),(23,398,25),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,5,157),(18,250,406),(8,33,164),(16,26,65),(19,377,209),(13,239,89),(3,225,112),(4,405,277),(9,142,187),(10,236,270),(20,120,518),(21,390,211),(11,350,492),(12,163,308),(17,399,418),(22,50,119),(23,122,331),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,54,157),(18,180,345),(8,364,495),(16,78,117),(19,67,457),(14,91,20),(3,414,309),(4,364,258),(9,360,398),(10,361,405),(20,138,532),(21,329,157),(11,124,267),(12,295,440),(17,252,273),(22,259,334),(23,55,262),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,95,40),(18,147,323),(8,262,394),(16,375,419),(19,212,42),(13,225,86),(3,317,238),(4,361,269),(9,278,322),(10,380,429),(20,20,414),(21,253,85),(11,351,505),(12,151,310),(17,287,304),(22,515,23),(23,108,317),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,53,116),(18,360,158),(8,18,206),(16,428,486),(19,399,240),(15,97,31),(5,53,63),(6,58,68),(9,101,162),(10,143,200),(20,263,88),(21,457,293),(11,479,113),(12,498,124),(17,290,321),(22,118,225),(23,488,125),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,64,1),(18,301,111),(8,193,382),(16,169,237),(19,97,490),(14,85,25),(3,201,263),(4,130,179),(9,98,159),(10,75,135),(20,378,210),(21,547,394),(11,396,44),(12,272,487),(17,534,11),(22,374,473),(23,403,34),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,147,48),(18,403,228),(8,78,275),(16,10,80),(19,565,385),(13,82,241),(3,58,137),(4,312,400),(9,69,133),(10,451,41),(20,137,541),(21,393,229),(11,412,80),(12,139,365),(17,83,121),(22,346,452),(23,131,340),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,26,48),(18,331,163),(8,404,110),(16,61,131),(19,235,80),(14,16,93),(3,255,346),(4,274,377),(9,284,351),(10,123,183),(20,152,559),(21,336,170),(11,187,414),(12,269,500),(17,459,499),(22,535,73),(23,63,276),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,65,100),(18,304,138),(8,305,2),(16,363,433),(19,379,226),(13,74,233),(3,163,272),(4,272,392),(9,198,273),(10,136,205),(20,40,439),(21,259,100),(11,413,91),(12,120,366),(17,492,542),(22,227,357),(23,112,324),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,145,78),(18,101,14),(8,317,76),(16,68,156),(19,435,283),(13,21,193),(3,279,108),(4,134,385),(9,204,292),(10,8,98),(20,487,339),(21,172,11),(11,433,166),(12,314,38),(17,174,222),(22,505,75),(23,178,376),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,155,55),(18,106,35),(8,272,37),(16,319,403),(19,162,20),(15,87,41),(5,12,106),(6,78,28),(9,218,306),(10,394,12),(20,55,459),(21,240,92),(11,332,76),(12,469,207),(17,435,482),(22,3,150),(23,160,364),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,118,109),(18,119,47),(8,121,395),(16,503,92),(19,164,22),(13,206,111),(3,306,168),(4,232,89),(9,2,88),(10,202,287),(20,149,1),(21,398,244),(11,481,228),(12,109,436),(17,303,355),(22,36,198),(23,135,346),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,60,163),(18,127,144),(8,268,114),(16,471,87),(19,155,25),(13,242,158),(3,174,205),(4,326,358),(9,463,84),(10,203,302),(20,165,33),(21,387,234),(11,451,281),(12,466,290),(17,141,202),(22,562,182),(23,207,406),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,126,116),(18,262,284),(8,314,166),(16,303,416),(19,331,194),(15,11,114),(5,100,116),(6,49,64),(9,135,253),(10,154,259),(20,65,481),(21,248,103),(11,389,222),(12,447,274),(17,134,198),(22,291,482),(23,166,372),(24,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,89,1),(18,274,299),(8,162,3),(16,487,102),(19,332,195),(13,57,257),(3,147,196),(4,147,198),(9,416,43),(10,416,59),(20,163,27),(21,403,258),(11,541,374),(12,83,494),(17,522,40),(22,330,527),(23,143,354),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,138,1),(18,207,237),(8,480,346),(16,34,157),(19,30,436),(14,4,103),(3,334,404),(4,116,174),(9,130,248),(10,84,197),(20,183,46),(21,349,198),(11,318,155),(12,220,53),(17,376,433),(22,522,146),(23,74,297),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,87,33),(18,405,87),(8,391,315),(16,40,186),(19,227,96),(13,272,213),(3,354,166),(4,391,180),(9,56,193),(10,447,115),(20,523,387),(21,179,42),(11,554,472),(12,261,167),(17,67,159),(22,492,153),(23,191,393),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,150,17),(18,324,9),(8,316,235),(16,126,276),(19,47,475),(14,138,106),(3,120,344),(4,291,106),(9,370,18),(10,256,382),(20,424,287),(21,1,441),(11,28,507),(12,196,103),(17,124,204),(22,55,309),(23,415,65),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,96,8),(18,413,103),(8,351,278),(16,288,429),(19,512,372),(15,75,50),(5,47,128),(6,20,104),(9,65,203),(10,359,30),(20,75,507),(21,251,120),(11,454,368),(12,421,335),(17,348,427),(22,564,234),(23,172,383),(24,0,125),(0,0,0)]
] = true := by decide +kernel

private def list22_5 : List ℕ := [1508514, 1516748, 1517040, 1517964, 1524308, 1525230, 1525524, 1666058, 1667274, 1667948, 1668240, 1669164, 1676724, 1678614, 1679190, 1686120, 1686848, 1688064, 1688640, 1694408, 1695570, 1695624, 1697514, 1698090, 1703858, 1705020, 1706040, 1714524, 1715490, 1722758, 1864508, 1866398, 1874880, 1877640, 1883408, 1884330, 1885590, 1886514, 1892858, 1893780]
private lemma col22_ok_5 : checkRows22 orbitTable list22_5 [
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,108,62),(18,353,59),(8,14,452),(16,24,175),(19,196,62),(14,62,39),(3,172,11),(4,31,287),(9,58,199),(10,298,436),(20,194,66),(21,354,209),(11,372,309),(12,189,116),(17,48,148),(22,231,480),(23,79,306),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,67,69),(18,125,356),(8,386,397),(16,279,443),(19,121,4),(15,144,127),(5,131,136),(6,136,139),(9,478,150),(10,120,275),(20,89,534),(21,255,136),(11,517,526),(12,393,398),(17,18,127),(22,276,561),(23,179,391),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,32,125),(18,140,373),(8,234,244),(16,461,130),(19,122,5),(13,27,275),(3,228,256),(4,407,7),(9,269,429),(10,376,73),(20,193,70),(21,411,284),(11,103,115),(12,39,48),(17,429,516),(22,320,29),(23,152,369),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,80,125),(18,74,311),(8,55,73),(16,9,187),(19,365,242),(14,129,112),(3,1,43),(4,366,411),(9,472,147),(10,48,210),(20,211,83),(21,357,227),(11,440,458),(12,165,187),(17,285,372),(22,508,233),(23,83,319),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,79,85),(18,254,122),(8,218,291),(16,365,48),(19,143,37),(15,138,133),(5,54,115),(6,59,114),(9,225,413),(10,291,477),(20,331,212),(21,485,374),(11,232,310),(12,372,457),(17,320,417),(22,389,124),(23,509,182),(24,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,30,157),(18,277,156),(8,463,38),(16,15,215),(19,15,455),(13,245,244),(3,21,221),(4,213,418),(9,400,95),(10,411,128),(20,549,434),(21,188,76),(11,126,205),(12,212,304),(17,507,78),(22,479,238),(23,201,413),(24,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,91,141),(18,198,80),(8,389,464),(16,100,298),(19,388,274),(14,122,118),(3,204,398),(4,132,327),(9,222,412),(10,223,397),(20,452,340),(21,16,463),(11,151,239),(12,148,244),(17,7,135),(22,39,387),(23,425,84),(24,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,160,163),(18,366,27),(8,309,35),(16,171,257),(19,489,521),(15,98,140),(5,59,120),(6,60,124),(9,89,166),(10,263,335),(20,552,17),(21,549,25),(11,50,326),(12,9,276),(17,403,189),(22,1,425),(23,19,333),(24,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,0,48),(18,309,412),(8,470,223),(16,407,489),(19,175,205),(14,86,128),(3,214,416),(4,138,341),(9,82,163),(10,201,277),(20,104,135),(21,95,125),(11,540,255),(12,347,54),(17,117,431),(22,244,91),(23,499,244),(24,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,119,40),(18,394,78),(8,4,266),(16,63,147),(19,77,112),(15,26,68),(5,72,3),(6,111,42),(9,274,358),(10,306,381),(20,327,364),(21,340,370),(11,401,130),(12,1,287),(17,346,123),(22,164,28),(23,259,543),(24,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,82,94),(18,409,92),(8,360,116),(16,264,342),(19,78,113),(13,85,161),(3,75,297),(4,323,131),(9,57,137),(10,107,186),(20,433,466),(21,488,518),(11,552,287),(12,221,509),(17,211,513),(22,211,66),(23,236,518),(24,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,131,94),(18,338,33),(8,181,443),(16,309,390),(19,317,349),(14,17,57),(3,270,88),(4,281,113),(9,270,353),(10,242,321),(20,449,478),(21,432,459),(11,333,59),(12,343,64),(17,41,369),(22,418,284),(23,167,456),(24,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,143,109),(18,28,230),(8,6,341),(16,392,504),(19,342,380),(14,13,61),(3,45,23),(4,55,36),(9,13,113),(10,414,47),(20,116,158),(21,99,142),(11,37,403),(12,326,117),(17,339,131),(22,518,424),(23,503,252),(24,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,102,157),(18,55,283),(8,220,61),(16,294,405),(19,498,541),(14,77,134),(3,100,119),(4,202,218),(9,192,308),(10,466,97),(20,463,505),(21,438,475),(11,390,211),(12,323,135),(17,278,59),(22,113,25),(23,173,464),(24,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,144,40),(18,31,263),(8,120,459),(16,88,210),(19,83,123),(13,198,33),(3,5,34),(4,199,231),(9,107,226),(10,1,121),(20,348,388),(21,367,405),(11,55,446),(12,176,10),(17,307,101),(22,395,303),(23,223,512),(24,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,167,40),(18,133,15),(8,40,447),(16,219,351),(19,241,288),(13,243,87),(3,193,361),(4,334,94),(9,452,90),(10,320,449),(20,468,519),(21,474,523),(11,31,487),(12,538,437),(17,257,46),(22,440,391),(23,303,32),(24,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,60,163),(18,268,144),(8,89,501),(16,36,180),(19,415,471),(15,12,76),(5,105,26),(6,54,119),(9,121,260),(10,274,395),(20,362,411),(21,351,397),(11,533,428),(12,514,417),(17,253,42),(22,148,100),(23,267,563),(24,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,73,48),(18,210,102),(8,261,180),(16,282,418),(19,110,152),(14,5,66),(3,348,154),(4,122,335),(9,115,255),(10,209,333),(20,474,529),(21,443,491),(11,455,360),(12,299,202),(17,483,301),(22,408,361),(23,180,474),(24,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,114,100),(18,181,82),(8,161,80),(16,76,225),(19,250,300),(13,51,173),(3,265,69),(4,121,348),(9,41,173),(10,228,348),(20,359,409),(21,369,421),(11,122,35),(12,153,62),(17,526,336),(22,84,40),(23,229,524),(24,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,72,8),(18,386,352),(8,419,393),(16,128,289),(19,440,506),(15,5,82),(5,31,1),(6,115,94),(9,361,23),(10,446,130),(20,38,84),(21,5,71),(11,243,212),(12,501,468),(17,535,349),(22,274,255),(23,35,355),(24,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,139,100),(18,288,269),(8,85,65),(16,203,362),(19,409,476),(13,88,237),(3,19,391),(4,246,205),(9,378,46),(10,72,222),(20,477,542),(21,479,535),(11,92,78),(12,511,495),(17,464,293),(22,132,125),(23,309,43),(24,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,84,62),(18,329,306),(8,91,71),(16,370,27),(19,129,191),(14,139,70),(3,132,85),(4,296,252),(9,354,22),(10,373,66),(20,143,208),(21,107,165),(11,165,147),(12,275,255),(17,245,51),(22,506,498),(23,510,273),(24,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,46,109),(18,359,354),(8,304,302),(16,274,432),(19,273,334),(14,63,6),(3,185,175),(4,42,32),(9,48,206),(10,422,114),(20,490,555),(21,447,503),(11,519,514),(12,271,268),(17,187,539),(22,101,98),(23,185,489),(24,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,86,163),(18,332,336),(8,194,198),(16,59,238),(19,418,488),(13,167,53),(3,92,98),(4,37,46),(9,455,126),(10,441,133),(20,372,435),(21,375,437),(11,186,188),(12,123,128),(17,219,16),(22,382,384),(23,234,531),(24,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,45,69),(18,104,171),(8,453,1),(16,114,304),(19,56,124),(15,71,14),(5,118,16),(6,87,131),(9,285,462),(10,196,360),(20,51,111),(21,9,88),(11,311,361),(12,477,525),(17,223,35),(22,550,7),(23,38,362),(24,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,110,163),(18,12,88),(8,129,183),(16,190,374),(19,34,102),(13,207,108),(3,278,3),(4,163,313),(9,304,480),(10,290,471),(20,492,2),(21,487,548),(11,154,224),(12,490,551),(17,167,524),(22,428,455),(23,316,52),(24,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,138,1),(18,146,237),(8,8,81),(16,207,389),(19,204,270),(13,29,203),(3,246,409),(4,415,154),(9,251,435),(10,35,216),(20,489,565),(21,506,13),(11,246,327),(12,111,195),(17,550,384),(22,185,226),(23,254,558),(24,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,28,17),(18,205,377),(8,172,312),(16,345,51),(19,477,567),(14,124,78),(3,216,150),(4,139,65),(9,202,414),(10,339,78),(20,178,267),(21,119,196),(11,299,447),(12,226,377),(17,160,529),(22,495,4),(23,517,292),(24,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,108,62),(18,302,59),(8,50,199),(16,193,404),(19,373,459),(13,151,73),(3,78,17),(4,325,268),(9,175,388),(10,253,462),(20,504,24),(21,510,32),(11,315,475),(12,87,260),(17,235,80),(22,465,556),(23,260,2),(24,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,158,24),(18,411,243),(8,31,243),(16,90,329),(19,393,491),(15,55,25),(5,144,38),(6,31,62),(9,132,368),(10,170,377),(20,72,159),(21,24,115),(11,435,102),(12,428,80),(17,125,512),(22,536,74),(23,48,379),(24,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,65,100),(18,91,138),(8,126,500),(16,395,17),(19,183,412),(15,19,34),(5,2,44),(6,32,69),(9,4,123),(10,137,254),(20,293,530),(21,101,338),(11,260,117),(12,50,482),(17,221,286),(22,144,380),(23,127,520),(24,0,195),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,27,148),(18,117,197),(8,334,219),(16,295,422),(19,326,12),(15,89,104),(5,25,69),(6,85,133),(9,183,315),(10,182,300),(20,68,311),(21,442,112),(11,42,489),(12,43,493),(17,161,225),(22,331,554),(23,356,197),(24,0,196),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,159,62),(18,266,1),(8,411,369),(16,33,194),(19,217,464),(13,147,196),(3,142,32),(4,66,386),(9,99,249),(10,5,159),(20,526,205),(21,376,48),(11,215,170),(12,441,391),(17,95,182),(22,537,224),(23,370,220),(24,0,197),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,51,148),(18,186,379),(8,431,417),(16,322,478),(19,328,29),(13,52,109),(3,276,227),(4,127,84),(9,24,180),(10,341,29),(20,81,334),(21,461,150),(11,264,241),(12,234,213),(17,110,205),(22,541,247),(23,329,163),(24,0,198),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,9,55),(18,391,220),(8,201,230),(16,372,42),(19,530,220),(15,6,46),(5,37,62),(6,120,144),(9,344,28),(10,103,267),(20,321,16),(21,109,368),(11,384,415),(12,12,36),(17,118,220),(22,133,450),(23,138,540),(24,0,199),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,129,125),(18,419,247),(8,446,488),(16,23,208),(19,384,88),(13,274,68),(3,385,67),(4,404,79),(9,27,200),(10,230,386),(20,543,231),(21,383,66),(11,283,325),(12,412,460),(17,316,406),(22,248,555),(23,377,232),(24,0,200),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,102,157),(18,7,283),(8,256,308),(16,457,135),(19,117,367),(13,175,261),(3,4,124),(4,85,200),(9,316,3),(10,409,119),(20,202,460),(21,37,291),(11,330,378),(12,223,278),(17,443,548),(22,366,93),(23,345,196),(24,0,201),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,152,157),(18,364,223),(8,77,137),(16,1,195),(19,356,54),(14,64,104),(3,200,337),(4,51,176),(9,33,213),(10,80,252),(20,219,475),(21,534,235),(11,96,159),(12,346,408),(17,299,400),(22,558,307),(23,285,121),(24,0,202),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,151,116),(18,110,41),(8,237,350),(16,359,56),(19,134,395),(15,72,120),(5,123,68),(6,90,40),(9,271,464),(10,317,40),(20,345,44),(21,114,385),(11,448,8),(12,549,94),(17,340,439),(22,429,196),(23,146,549),(24,0,203),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,99,17),(18,130,71),(8,491,102),(16,8,223),(19,10,261),(13,122,215),(3,223,96),(4,310,182),(9,443,148),(10,443,173),(20,556,261),(21,388,84),(11,343,474),(12,383,518),(17,536,108),(22,523,311),(23,382,242),(24,0,204),(0,0,0)]
] = true := by decide +kernel

private def list22_6 : List ℕ := [1895040, 1895964, 1896540, 1903470, 1904198, 1904490, 1905414, 1911758, 1912920, 1912974, 1913940, 1914864, 1921208, 1922130, 1922424, 2062958, 2066064, 2066640, 2072408, 2073570, 2073624, 2074298, 2074590, 2082780, 2083074, 2083748, 2085540, 2092230, 2092470, 2092524, 2093490, 2094990, 2100758, 2101920, 2101974, 2102648, 2104440, 2111130, 2111424, 2112390]
private lemma col22_ok_6 : checkRows22 orbitTable list22_6 [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,73,48),(18,153,102),(8,298,418),(16,444,149),(19,282,563),(13,32,130),(3,264,160),(4,2,307),(9,232,440),(10,168,346),(20,217,483),(21,39,307),(11,385,531),(12,193,338),(17,143,250),(22,57,426),(23,350,206),(24,0,205),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,122,48),(18,84,43),(8,119,252),(16,494,209),(19,536,234),(14,131,41),(3,28,363),(4,384,289),(9,448,157),(10,295,22),(20,236,501),(21,541,250),(11,160,313),(12,325,476),(17,519,99),(22,267,45),(23,290,134),(24,0,206),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,164,100),(18,56,23),(8,7,156),(16,293,505),(19,119,378),(13,17,126),(3,352,287),(4,380,299),(9,367,79),(10,311,43),(20,110,384),(21,470,178),(11,388,544),(12,179,339),(17,553,137),(22,528,329),(23,339,189),(24,0,207),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,18,100),(18,167,209),(8,438,142),(16,414,141),(19,277,1),(13,60,174),(3,123,197),(4,95,158),(9,216,438),(10,169,372),(20,238,515),(21,26,296),(11,354,18),(12,541,197),(17,490,87),(22,11,413),(23,407,270),(24,0,208),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,81,55),(18,293,340),(8,487,186),(16,250,475),(19,461,172),(15,62,128),(5,80,113),(6,113,140),(9,379,111),(10,117,328),(20,129,406),(21,454,169),(11,304,527),(12,520,177),(17,484,85),(22,308,121),(23,371,238),(24,0,209),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,46,109),(18,310,354),(8,336,29),(16,430,165),(19,462,174),(13,152,1),(3,91,186),(4,331,9),(9,160,391),(10,370,131),(20,234,510),(21,44,325),(11,453,119),(12,169,401),(17,357,471),(22,353,173),(23,353,216),(24,0,210),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,93,109),(18,236,292),(8,160,367),(16,481,224),(19,141,414),(14,52,114),(3,284,394),(4,288,414),(9,373,108),(10,42,265),(20,250,528),(21,545,264),(11,223,459),(12,300,535),(17,213,334),(22,546,386),(23,294,147),(24,0,211),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,92,69),(18,418,107),(8,321,79),(16,336,85),(19,487,207),(15,57,136),(5,4,91),(6,33,117),(9,119,372),(10,288,57),(20,370,82),(21,126,407),(11,12,314),(12,502,235),(17,246,380),(22,419,285),(23,153,3),(24,0,212),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,160,163),(18,319,27),(8,481,257),(16,401,158),(19,454,178),(13,178,55),(3,370,224),(4,10,273),(9,134,390),(10,371,155),(20,252,539),(21,31,313),(11,420,169),(12,516,262),(17,191,324),(22,296,147),(23,411,281),(24,0,213),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,104,125),(18,357,65),(8,489,264),(16,67,331),(19,171,450),(14,46,119),(3,66,333),(4,63,328),(9,110,371),(10,220,468),(20,485,206),(21,216,500),(11,502,242),(12,279,25),(17,478,92),(22,72,520),(23,58,485),(24,0,214),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,16,1),(18,29,177),(8,371,157),(16,417,181),(19,74,351),(13,2,145),(3,341,212),(4,245,123),(9,86,343),(10,129,364),(20,249,536),(21,49,346),(11,516,270),(12,147,471),(17,24,184),(22,43,500),(23,358,224),(24,0,215),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,64,1),(18,385,111),(8,193,486),(16,464,237),(19,313,41),(14,113,51),(3,118,6),(4,209,101),(9,299,63),(10,261,37),(20,270,553),(21,547,276),(11,292,44),(12,272,32),(17,426,11),(22,253,120),(23,300,155),(24,0,216),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,63,132),(18,129,362),(8,356,197),(16,325,96),(19,100,381),(15,121,65),(5,93,102),(6,1,6),(9,49,326),(10,33,296),(20,385,107),(21,132,424),(11,81,460),(12,479,301),(17,452,75),(22,114,26),(23,158,13),(24,0,217),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,14,33),(18,155,393),(8,104,451),(16,472,265),(19,520,249),(13,214,117),(3,145,183),(4,68,109),(9,223,8),(10,164,421),(20,41,329),(21,395,130),(11,534,358),(12,319,142),(17,126,279),(22,215,123),(23,395,269),(24,0,218),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,75,17),(18,79,315),(8,19,376),(16,54,343),(19,336,75),(14,107,55),(3,310,359),(4,401,26),(9,45,323),(10,435,235),(20,499,232),(21,220,514),(11,1,392),(12,254,74),(17,178,328),(22,369,280),(23,66,497),(24,0,219),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,144,40),(18,245,263),(8,436,448),(16,120,296),(19,432,310),(15,85,73),(5,98,108),(6,3,15),(9,405,75),(10,3,174),(20,43,476),(21,200,80),(11,464,478),(12,100,110),(17,554,378),(22,319,326),(23,239,171),(24,0,246),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,115,141),(18,221,267),(8,324,355),(16,269,439),(19,264,145),(14,7,135),(3,373,48),(4,137,221),(9,87,265),(10,459,158),(20,495,380),(21,73,511),(11,176,214),(12,455,488),(17,207,8),(22,138,170),(23,367,321),(24,0,247),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,158,24),(18,193,243),(8,214,259),(16,53,246),(19,410,291),(13,54,37),(3,289,383),(4,133,233),(9,11,184),(10,482,177),(20,379,262),(21,550,445),(11,400,450),(12,313,356),(17,233,52),(22,421,444),(23,414,359),(24,0,248),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,114,100),(18,399,82),(8,477,66),(16,107,311),(19,50,500),(15,7,4),(5,43,117),(6,125,56),(9,333,36),(10,229,407),(20,57,502),(21,204,96),(11,528,62),(12,75,180),(17,240,72),(22,19,62),(23,245,183),(24,0,249),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,11,24),(18,303,3),(8,147,242),(16,185,380),(19,27,468),(13,92,90),(3,49,298),(4,262,96),(9,346,52),(10,316,36),(20,498,393),(21,116,551),(11,371,491),(12,91,214),(17,186,555),(22,464,524),(23,493,437),(24,0,250),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,127,157),(18,341,39),(8,153,248),(16,352,45),(19,290,184),(14,141,140),(3,165,406),(4,315,143),(9,327,31),(10,167,340),(20,166,63),(21,295,185),(11,449,555),(12,429,536),(17,474,325),(22,265,324),(23,149,88),(24,0,251),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,74,148),(18,2,126),(8,185,294),(16,2,214),(19,197,90),(15,78,79),(5,57,146),(6,30,121),(9,21,221),(10,269,465),(20,398,282),(21,539,435),(11,320,431),(12,66,194),(17,180,552),(22,188,252),(23,455,405),(24,0,252),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,39,33),(18,11,142),(8,26,143),(16,198,397),(19,198,91),(13,176,182),(3,15,290),(4,90,356),(9,298,5),(10,69,255),(20,494,390),(21,141,23),(11,469,25),(12,302,422),(17,19,410),(22,232,302),(23,436,381),(24,0,253),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,37,62),(18,136,367),(8,269,437),(16,261,476),(19,89,550),(13,124,140),(3,240,262),(4,322,344),(9,425,153),(10,99,307),(20,285,180),(21,476,381),(11,488,116),(12,465,86),(17,120,500),(22,409,499),(23,473,426),(24,0,254),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,97,48),(18,62,286),(8,187,366),(16,338,57),(19,469,361),(14,60,73),(3,412,13),(4,234,254),(9,245,467),(10,369,125),(20,185,79),(21,303,202),(11,513,150),(12,399,33),(17,176,1),(22,543,60),(23,154,102),(24,0,255),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,47,40),(18,143,384),(8,227,408),(16,496,231),(19,366,263),(15,145,13),(5,141,13),(6,143,13),(9,433,165),(10,11,234),(20,410,309),(21,544,449),(11,375,21),(12,47,259),(17,395,254),(22,468,5),(23,460,412),(24,0,256),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,98,148),(18,64,316),(8,297,494),(16,28,273),(19,201,107),(13,20,56),(3,367,24),(4,390,48),(9,352,85),(10,437,188),(20,407,307),(21,555,467),(11,532,190),(12,258,483),(17,147,530),(22,410,514),(23,422,374),(24,0,257),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,7,125),(18,291,189),(8,311,54),(16,249,488),(19,255,159),(13,248,14),(3,73,286),(4,239,40),(9,355,104),(10,314,83),(20,299,203),(21,480,392),(11,545,269),(12,445,156),(17,341,214),(22,102,254),(23,478,435),(24,0,258),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,123,148),(18,173,72),(8,221,473),(16,153,406),(19,359,265),(13,63,112),(3,140,351),(4,100,316),(9,196,444),(10,286,50),(20,531,441),(21,127,29),(11,506,227),(12,44,340),(17,84,477),(22,454,27),(23,502,454),(24,0,259),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,68,109),(18,214,105),(8,228,483),(16,328,74),(19,84,559),(14,126,12),(3,249,46),(4,149,374),(9,170,420),(10,127,351),(20,198,106),(21,308,214),(11,14,305),(12,375,90),(17,390,259),(22,251,404),(23,159,109),(24,0,260),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,152,157),(18,314,223),(8,113,372),(16,173,424),(19,549,447),(13,154,205),(3,111,345),(4,342,156),(9,142,397),(10,31,270),(20,527,437),(21,149,51),(11,32,331),(12,249,544),(17,466,345),(22,216,381),(23,446,400),(24,0,261),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,70,40),(18,217,131),(8,335,108),(16,13,281),(19,370,278),(13,141,200),(3,207,57),(4,292,151),(9,278,42),(10,187,429),(20,425,330),(21,7,483),(11,33,342),(12,239,546),(17,359,231),(22,106,275),(23,428,386),(24,0,262),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,29,116),(18,424,407),(8,95,416),(16,70,348),(19,13,484),(15,58,91),(5,11,145),(6,35,25),(9,101,377),(10,404,200),(20,92,12),(21,217,140),(11,153,518),(12,14,373),(17,365,244),(22,297,471),(23,257,217),(24,0,263),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,95,40),(18,326,323),(8,262,93),(16,137,419),(19,542,453),(13,181,258),(3,384,380),(4,17,13),(9,120,394),(10,32,293),(20,547,461),(21,133,41),(11,3,373),(12,28,403),(17,305,193),(22,158,362),(23,506,461),(24,0,264),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,42,1),(18,363,361),(8,267,99),(16,316,86),(19,251,169),(14,47,79),(3,81,79),(4,71,67),(9,98,375),(10,337,135),(20,213,132),(21,312,232),(11,82,452),(12,353,159),(17,69,479),(22,530,135),(23,165,118),(24,0,265),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,160,163),(18,22,27),(8,309,145),(16,465,257),(19,148,73),(15,129,20),(5,29,34),(6,86,91),(9,288,67),(10,456,246),(20,443,358),(21,549,473),(11,509,326),(12,9,382),(17,300,189),(22,456,70),(23,467,431),(24,0,266),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,43,100),(18,365,388),(8,370,226),(16,506,292),(19,556,465),(13,271,70),(3,35,86),(4,211,260),(9,198,477),(10,396,205),(20,440,357),(21,14,497),(11,93,497),(12,210,37),(17,27,450),(22,400,21),(23,432,392),(24,0,267),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,120,78),(18,162,261),(8,381,295),(16,220,11),(19,40,529),(13,216,44),(3,162,343),(4,77,255),(9,204,14),(10,282,98),(20,326,256),(21,493,420),(11,109,7),(12,388,284),(17,248,149),(22,88,335),(23,492,452),(24,0,268),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,12,62),(18,83,182),(8,310,215),(16,300,99),(19,420,346),(14,108,19),(3,325,113),(4,408,169),(9,26,328),(10,91,368),(20,229,157),(21,322,247),(11,141,36),(12,329,228),(17,296,196),(22,237,469),(23,170,129),(24,0,269),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,93,109),(18,185,292),(8,189,109),(16,140,452),(19,321,252),(13,127,222),(3,194,400),(4,167,394),(9,2,302),(10,476,287),(20,558,480),(21,156,86),(11,156,64),(12,198,97),(17,381,280),(22,203,451),(23,453,418),(24,0,270),(0,0,0)]
] = true := by decide +kernel

private def list22_7 : List ℕ := [2113890, 2119658, 2120820, 2120874]
private lemma col22_ok_7 : checkRows22 orbitTable list22_7 [
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,13,163),(18,85,213),(8,410,344),(16,490,307),(19,151,92),(13,118,217),(3,293,117),(4,136,382),(9,125,427),(10,156,442),(20,453,381),(21,20,512),(11,157,84),(12,185,99),(17,266,168),(22,94,355),(23,441,404),(24,0,271),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,142,69),(18,290,48),(8,177,155),(16,41,373),(19,345,281),(15,45,102),(5,45,24),(6,126,102),(9,449,279),(10,367,215),(20,122,64),(21,231,163),(11,285,256),(12,524,504),(17,270,181),(22,282,552),(23,265,235),(24,0,272),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,38,163),(18,200,395),(8,340,332),(16,113,447),(19,316,256),(13,156,276),(3,54,20),(4,264,235),(9,463,300),(10,478,302),(20,9,511),(21,143,75),(11,134,114),(12,545,528),(17,218,119),(22,139,432),(23,511,483),(24,0,273),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,154,125),(18,233,5),(8,347,337),(16,286,111),(19,39,537),(14,33,92),(3,170,138),(4,318,286),(9,442,276),(10,304,150),(20,246,181),(21,327,261),(11,198,191),(12,309,293),(17,508,421),(22,513,220),(23,176,141),(24,0,274),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3 ++ (list22_4 ++ (list22_5 ++ (list22_6 ++ (list22_7)))))))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (forall_append (checkRows22_sound orbitTable_ok col22_ok_3) (forall_append (checkRows22_sound orbitTable_ok col22_ok_4) (forall_append (checkRows22_sound orbitTable_ok col22_ok_5) (forall_append (checkRows22_sound orbitTable_ok col22_ok_6) (checkRows22_sound orbitTable_ok col22_ok_7)))))))

set_option maxRecDepth 4096 in
private def list23 : List ℕ := [78458, 79620, 89124, 91014, 98574, 108990, 117420, 118148, 126924, 136320, 276908, 278124, 280014, 287574, 295808, 296730, 297990, 298914, 315924, 334770, 477248, 477540, 485730, 486024, 486990, 488490, 495180, 495474, 497364, 503708, 504630, 515340, 522608, 523770, 532980, 673808, 674970, 684420, 684474, 685440, 693630, 694598, 695814, 705264, 705840, 712770, 715290, 722220, 884814, 894264, 902498, 910980, 911948, 913164, 913740, 919508, 920670, 920724, 928958, 929880, 1070708, 1071870, 1073814, 1074390, 1082340, 1090530, 1092714, 1099980, 1101240, 1119848, 1121064, 1282290, 1298724, 1299398, 1299690, 1309140, 1317330, 1318298, 1319514, 1325858, 1326780, 1468530, 1468770, 1477980, 1487724, 1495958, 1497174, 1499640, 1505408, 1516020, 1518540, 1525470, 1675508, 1676430, 1677398, 1677690, 1684958, 1685880, 1687140, 1695330, 1696298, 1696590, 1704780, 1706964, 1707540, 1713308, 1714470, 1715198, 1716414, 1723680, 1723920, 1865430, 1865724, 1866690, 1867614, 1873958, 1876140, 1884570, 1885298, 1887090, 1894074, 1894748, 1903230, 2063880, 2065140, 2075514, 2081858, 2084964, 2093198, 2094414, 2102940, 2103864, 2111370]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [80348, 81564, 82140, 87908, 97358, 100464, 116258, 117180, 126630, 126870, 127598, 127890, 128814, 136080, 277830, 287520, 288248, 297024, 299490, 306474, 314708, 315630, 315870, 318390, 324158, 325080, 325374, 327264, 476280, 476574, 478464, 484808, 487914, 496148, 505890, 506814, 514080, 514320, 523530, 523824, 524790, 525714, 526290, 674730, 675024, 675698, 677490, 685148, 686364, 686940, 692708, 693870, 694890, 703320, 704048, 704340, 712824, 713790, 714714, 721058, 721980, 724164, 724740, 731430, 731724, 874148, 875940, 883890, 891158, 892080, 893048, 893340, 901530, 901770, 901824, 911220, 911274, 912240, 921690, 1071630, 1082048, 1083840, 1090770, 1091498, 1100274, 1102164, 1109430, 1109670, 1109724, 1110398, 1117958, 1120140, 1121640, 1127408, 1270320, 1279530, 1279770, 1288058, 1291164, 1316408, 1327020, 1327074, 1467608, 1469498, 1478220, 1478948, 1486508, 1487670, 1489614, 1490190, 1496880, 1506570, 1507590, 1509090, 1514858, 1515780, 1516074, 1666980, 1667220, 1669740, 1676670, 1686174, 1705074, 1705748, 1714230, 1716990, 1723974, 1865670, 1868190, 1875120, 1875174, 1875848, 1877064, 1884624, 1894020, 1902308, 1903524, 1905990, 1912680, 1913648, 1915440, 1922370, 2064120, 2064174, 2064848, 2073330, 2076090, 2083020, 2084040, 2091308, 2101680, 2110208, 2112098, 2113314, 2120580]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([78458, 79380, 79620, 79674, 80348, 80640, 81564, 82140, 87908, 88830, 89070, 89124, 89798, 90090, 91014, 91590, 97358, 98280, 98520, 98574, 99248, 99540, 100464, 101040, 106808, 107730, 107970, 108024, 108698, 108990, 109914, 110490, 116258, 117180, 117420, 117474, 118148, 118440, 119364, 119940, 125708, 126630, 126870, 126924, 127598, 127890, 128814, 129390, 135158, 136080, 136320, 136374] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([78458, 79380, 79620, 79674, 80348, 80640, 81564, 82140, 87908, 88830, 89070, 89124, 89798, 90090, 91014, 91590, 97358, 98280, 98520, 98574, 99248, 99540, 100464, 101040, 106808, 107730, 107970, 108024, 108698, 108990, 109914, 110490, 116258, 117180, 117420, 117474, 118148, 118440, 119364, 119940, 125708, 126630, 126870, 126924, 127598, 127890, 128814, 129390, 135158, 136080, 136320, 136374] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([78458, 79620, 89124, 91014, 98574, 108990, 117420, 118148, 126924, 136320, 276908, 278124, 280014, 287574, 295808, 296730, 297990, 298914, 315924, 334770, 477248, 477540, 485730, 486024, 486990, 488490, 495180, 495474, 497364, 503708, 504630, 515340, 522608, 523770, 532980, 673808, 674970, 684420, 684474, 685440, 693630, 694598, 695814, 705264, 705840, 712770, 715290, 722220, 884814, 894264, 902498, 910980, 911948, 913164, 913740, 919508, 920670, 920724, 928958, 929880, 1070708, 1071870, 1073814, 1074390, 1082340, 1090530, 1092714, 1099980, 1101240, 1119848, 1121064, 1282290, 1298724, 1299398, 1299690, 1309140, 1317330, 1318298, 1319514, 1325858, 1326780, 1468530, 1468770, 1477980, 1487724, 1495958, 1497174, 1499640, 1505408, 1516020, 1518540, 1525470, 1675508, 1676430, 1677398, 1677690, 1684958, 1685880, 1687140, 1695330, 1696298, 1696590, 1704780, 1706964, 1707540, 1713308, 1714470, 1715198, 1716414, 1723680, 1723920, 1865430, 1865724, 1866690, 1867614, 1873958, 1876140, 1884570, 1885298, 1887090, 1894074, 1894748, 1903230, 2063880, 2065140, 2075514, 2081858, 2084964, 2093198, 2094414, 2102940, 2103864, 2111370] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([80348, 81564, 82140, 87908, 97358, 100464, 116258, 117180, 126630, 126870, 127598, 127890, 128814, 136080, 277830, 287520, 288248, 297024, 299490, 306474, 314708, 315630, 315870, 318390, 324158, 325080, 325374, 327264, 476280, 476574, 478464, 484808, 487914, 496148, 505890, 506814, 514080, 514320, 523530, 523824, 524790, 525714, 526290, 674730, 675024, 675698, 677490, 685148, 686364, 686940, 692708, 693870, 694890, 703320, 704048, 704340, 712824, 713790, 714714, 721058, 721980, 724164, 724740, 731430, 731724, 874148, 875940, 883890, 891158, 892080, 893048, 893340, 901530, 901770, 901824, 911220, 911274, 912240, 921690, 1071630, 1082048, 1083840, 1090770, 1091498, 1100274, 1102164, 1109430, 1109670, 1109724, 1110398, 1117958, 1120140, 1121640, 1127408, 1270320, 1279530, 1279770, 1288058, 1291164, 1316408, 1327020, 1327074, 1467608, 1469498, 1478220, 1478948, 1486508, 1487670, 1489614, 1490190, 1496880, 1506570, 1507590, 1509090, 1514858, 1515780, 1516074, 1666980, 1667220, 1669740, 1676670, 1686174, 1705074, 1705748, 1714230, 1716990, 1723974, 1865670, 1868190, 1875120, 1875174, 1875848, 1877064, 1884624, 1894020, 1902308, 1903524, 1905990, 1912680, 1913648, 1915440, 1922370, 2064120, 2064174, 2064848, 2073330, 2076090, 2083020, 2084040, 2091308, 2101680, 2110208, 2112098, 2113314, 2120580] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h23 hrem q hq
  have hq' : q % 198450 ∈ ([78458, 79380, 79620, 79674, 80348, 80640, 81564, 82140, 87908, 88830, 89070, 89124, 89798, 90090, 91014, 91590, 97358, 98280, 98520, 98574, 99248, 99540, 100464, 101040, 106808, 107730, 107970, 108024, 108698, 108990, 109914, 110490, 116258, 117180, 117420, 117474, 118148, 118440, 119364, 119940, 125708, 126630, 126870, 126924, 127598, 127890, 128814, 129390, 135158, 136080, 136320, 136374] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
