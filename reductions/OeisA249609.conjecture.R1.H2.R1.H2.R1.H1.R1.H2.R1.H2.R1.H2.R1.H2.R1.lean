import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 545 on 14 classes mod 9450.
   Unconditionally proves 147/294 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (0 finite column-22 checks), H2 (0 finite column-23 checks), and H3 (0 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private lemma lift21 (q : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 198450) + 545)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose 21) = true := by
  apply (periodic_column (t := 90) (l := 321489000) (d := 194896477400625) (z := 18)
    (ds := spec21) (by omega) (by decide) period21 (by decide)
    (fun e => by rw [pow_add]; exact falling21 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 545 - 90) % (321489000 + 321489000) + 90 = 3240 * (q % 198450) + 545 by omega]
  exact hc

private lemma lift22 (q : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 2182950) + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose 22) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 2143861251406875) (z := 19)
    (ds := spec22) (by omega) (by decide) period22 (by decide)
    (fun e => by rw [pow_add]; exact falling22 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 545 - 90) % (3536379000 + 3536379000) + 90 = 3240 * (q % 2182950) + 545 by omega]
  exact hc

private lemma lift23 (q : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 2182950) + 545)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose 23) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 49308808782358125) (z := 19)
    (ds := spec23) (by omega) (by decide) period23 (by decide)
    (fun e => by rw [pow_add]; exact falling23 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 545 - 90) % (3536379000 + 3536379000) + 90 = 3240 * (q % 2182950) + 545 by omega]
  exact hc

private def checkRows21 (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow21 orbs (3240 * r + 545 - 90) ws && checkRows21 orbs rs wss
  | _, _ => false

private theorem checkRows21_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)},
      checkRows21 orbs rs wss = true →
        ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows21, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow21_sound horbs h.1
      rwa [show 3240 * r + 545 - 90 + 90 = 3240 * r + 545 by omega] at h1
    · exact checkRows21_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (21, 19, [
  (5,20,1), (6,19,0)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (20369349, 15440515, [
  (95,20216150,0), (2520,15440515,1)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10693908225, 4081488349, [
  (95,7488500807,0), (2520,10192293049,0), (2615,10543903157,0), (5040,5609189524,0), (5135,2905397282,1), (7560,1026085999,1), 
  (7655,5960799632,1), (10080,7136890699,0), (10175,9016201982,0), (12600,2553787174,1), (12695,1377696107,1), (15120,8664591874,1), 
  (15215,4433098457,0), (17640,4081488349,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 18508421914, [
  (22680,10258835569,1), (45360,2009249224,1), (68040,13008697684,0), (90720,4759111339,0), (113400,15758559799,1), (123575,6768259307,0), 
  (136080,7508973454,1), (158760,18508421914,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (97987168125, 77973883046, [
  (85775,38400787003,1), (123575,76455062878,0), (132300,83054699171,1), (255875,62664276253,1), (293675,2731384003,1), (425975,86927765503,1), 
  (463775,26994873253,0), (472500,82121488046,1), (510300,27580482296,1), (596075,13204086628,1), (642600,32661298421,1), (680400,76107460796,1), 
  (812700,81188276921,0), (850500,26647271171,1), (936275,61731065128,1), (974075,1798172878,0), (982800,31728087296,0), (1106375,85994554378,0), 
  (1144175,26061662128,0), (1276475,12270875503,0), (1314275,50325151378,1), (1323000,30794876171,0), (1360800,74241038546,1), (1446575,36534364753,0), 
  (1493100,79321854671,0), (1530900,24780848921,0), (1663200,29861665046,1), (1701000,73307827421,0), (1786775,85061343253,1), (1824575,25128451003,0), 
  (1833300,78388643546,1), (1956875,11337664378,1), (1994675,49391940253,0), (2126975,35601153628,1), (2164775,73655429503,0), (2173500,77455432421,1), 
  (2211300,22914426671,1), (2297075,59864642878,1), (2343600,27995242796,1), (2381400,71441405171,1), (2513700,76522221296,1), (2551500,21981215546,0), 
  (2637275,10404453253,0), (2675075,48458729128,0), (2683800,27062031671,1), (2807375,34667942503,0), (2845175,72722218378,0), (2977475,58931431753,1), 
  (3015275,96985707628,1), (3024000,26128820546,0), (3061800,69574982921,1), (3147575,83194921003,0), (3194100,74655799046,1), (3231900,20114793296,0), 
  (3364200,25195609421,0), (3402000,68641771796,0), (3487775,33734731378,0), (3525575,71789007253,0), (3534300,73722587921,0), (3657875,57998220628,1), 
  (3695675,96052496503,1), (3827975,82261709878,0), (3865775,22328817628,1), (3874500,72789376796,1), (3912300,18248371046,0), (3998075,8538031003,0), 
  (4044600,23329187171,0), (4082400,66775349546,0), (4214700,71856165671,1), (4252500,17315159921,1), (4338275,57065009503,0), (4376075,95119285378,1), 
  (4384800,22395976046,1), (4508375,81328498753,0), (4546175,21395606503,0), (4678475,7604819878,1), (4716275,45659095753,0), (4725000,21462764921,0), 
  (4762800,64908927296,0), (4848575,31868309128,0), (4895100,69989743421,1), (4932900,15448737671,0), (5065200,20529553796,0), (5103000,63975716171,0), 
  (5188775,80395287628,0), (5226575,20462395378,1), (5235300,69056532296,1), (5358875,6671608753,1), (5396675,44725884628,0), (5528975,30935098003,1), 
  (5566775,68989373878,1), (5575500,68123321171,0), (5613300,13582315421,1), (5699075,55198587253,0), (5745600,18663131546,0), (5783400,62109293921,1), 
  (5915700,67190110046,1), (5953500,12649104296,0), (6039275,5738397628,0), (6077075,43792673503,1), (6085800,17729920421,1), (6209375,30001886878,1), 
  (6247175,68056162753,0), (6379475,54265376128,1), (6417275,92319652003,0), (6426000,16796709296,0), (6463800,60242871671,1), (6549575,78528865378,1), 
  (6596100,65323687796,1), (6633900,10782682046,1), (6766200,15863498171,1), (6804000,59309660546,0), (6889775,29068675753,0), (6927575,67122951628,0), 
  (6936300,64390476671,1), (7059875,53332165003,1), (7097675,91386440878,0), (7229975,77595654253,1), (7267775,17662762003,1), (7276500,63457265546,1), 
  (7314300,8916259796,1), (7400075,3871975378,1), (7446600,13997075921,1), (7484400,57443238296,1), (7616700,62524054421,1), (7654500,7983048671,0), 
  (7740275,52398953878,1), (7778075,90453229753,0), (7786800,13063864796,0), (7910375,76662443128,1), (7948175,16729550878,0), (8080475,2938764253,0), 
  (8118275,40993040128,1), (8127000,12130653671,1), (8164800,55576816046,0), (8250575,27202253503,0), (8297100,60657632171,0), (8334900,6116626421,1), 
  (8467200,11197442546,1), (8505000,54643604921,0), (8590775,75729232003,0), (8628575,15796339753,0), (8637300,59724421046,0), (8760875,2005553128,0), 
  (8798675,40059829003,1), (8930975,26269042378,1), (8968775,64323318253,0), (8977500,58791209921,0), (9015300,4250204171,1), (9101075,50532531628,0), 
  (9147600,9331020296,1), (9185400,52777182671,0), (9317700,57857998796,0), (9355500,3316993046,1), (9441275,1072342003,0), (9479075,39126617878,0), 
  (9487800,8397809171,1), (9611375,25335831253,1), (9649175,63390107128,0), (9781475,49599320503,0), (9819275,87653596378,1), (9828000,7464598046,1), 
  (9865800,50910760421,1), (9951575,73862809753,1), (9998100,55991576546,0), (10035900,1450570796,1), (10168200,6531386921,1), (10206000,49977549296,0), 
  (10291775,24402620128,0), (10329575,62456896003,0), (10338300,55058365421,1), (10461875,48666109378,1), (10499675,86720385253,0), (10631975,72929598628,0), 
  (10669775,12996706378,0), (10678500,54125154296,0), (10716300,97571316671,1), (10802075,97193087878,1), (10848600,4664964671,1), (10886400,48111127046,1), 
  (11018700,53191943171,0), (11056500,96638105546,1), (11142275,47732898253,0), (11180075,85787174128,1), (11188800,3731753546,0), (11312375,71996387503,1), 
  (11350175,12063495253,1), (11482475,96259876753,1), (11520275,36326984503,0), (11529000,2798542421,1), (11566800,46244704796,1), (11652575,22536197878,0), 
  (11699100,51325520921,0), (11736900,94771683296,0), (11869200,1865331296,0), (11907000,45311493671,1), (11992775,71063176378,0), (12030575,11130284128,1), 
  (12039300,50392309796,1), (12162875,95326665628,1), (12200675,35393773378,1), (12332975,21602986753,1), (12370775,59657262628,0), (12379500,49459098671,1), 
  (12417300,92905261046,0), (12503075,45866476003,0), (12549600,97986077171,1), (12587400,43445071421,1), (12719700,48525887546,1), (12757500,91972049921,0), 
  (12843275,94393454503,0), (12881075,34460562253,1), (12889800,97052866046,0), (13013375,20669775628,0), (13051175,58724051503,0), (13183475,44933264878,0), 
  (13221275,82987540753,1), (13230000,96119654921,1), (13267800,41578649171,0), (13353575,69196754128,1), (13400100,46659465296,0), (13437900,90105627671,1), 
  (13570200,95186443796,0), (13608000,40645438046,1), (13693775,19736564503,0), (13731575,57790840378,1), (13740300,45726254171,0), (13863875,44000053753,1), 
  (13901675,82054329628,1), (14033975,68263543003,1), (14071775,8330650753,1), (14080500,44793043046,0), (14118300,88239205421,1), (14204075,92527032253,0), 
  (14250600,93320021546,0), (14288400,38779015796,1), (14420700,43859831921,1), (14458500,87305994296,1), (14544275,43066842628,1), (14582075,81121118503,0), 
  (14590800,92386810421,1), (14714375,67330331878,0), (14752175,7397439628,0), (14884475,91593821128,1), (14922275,31660928878,0), (14931000,91453599296,1), 
  (14968800,36912593546,1), (15054575,17870142253,1), (15101100,41993409671,1), (15138900,85439572046,0), (15271200,90520388171,0), (15309000,35979382421,1), 
  (15394775,66397120753,1), (15432575,6464228503,1), (15441300,41060198546,1), (15564875,90660610003,1), (15602675,30727717753,0), (15734975,16936931128,0), 
  (15772775,54991207003,1), (15781500,40126987421,1), (15819300,83573149796,1), (15905075,41200420378,1), (15951600,88653965921,1), (15989400,34112960171,0), 
  (16121700,39193776296,1), (16159500,82639938671,1), (16245275,89727398878,0), (16283075,29794506628,1), (16291800,87720754796,0), (16415375,16003720003,1), 
  (16453175,54057995878,0), (16585475,40267209253,1), (16623275,78321485128,0), (16632000,86787543671,0), (16669800,32246537921,1), (16755575,64530698503,0), 
  (16802100,37327354046,1), (16839900,80773516421,1), (16972200,85854332546,0), (17010000,31313326796,0), (17095775,15070508878,0), (17133575,53124784753,1), 
  (17142300,36394142921,0), (17265875,39333998128,1), (17303675,77388274003,1), (17435975,63597487378,0), (17473775,3664595128,1), (17482500,35460931796,0), 
  (17520300,78907094171,0), (17606075,87860976628,1), (17652600,83987910296,1), (17690400,29446904546,1), (17822700,34527720671,0), (17860500,77973883046,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 21804134078, [
  (37800,4902643703,0), (123575,64997688304,1), (161375,72878137804,1), (207900,75826689203,0), (340200,65665056953,0), (378000,48763566578,1), 
  (501575,45815015179,0), (548100,21700443953,1), (633875,73396588429,1), (671675,81277037929,1), (680400,11538811703,1), (803975,10871443054,1), 
  (841775,18751892554,0), (850500,82462857203,1), (888300,65561366828,0), (974075,46333465804,1), (1011875,54213915304,0), (1058400,38498244203,0), 
  (1190700,28336611953,1), (1228500,11435121578,1), (1352075,27150792679,0), (1398600,82359167078,1), (1484375,54732365929,0), (1522175,62612815429,1), 
  (1530900,72197534828,0), (1654475,90194388679,1), (1692275,87670054,0), (1701000,45134412203,1), (1738800,28232921828,1), (1824575,27669243304,1), 
  (1862375,35549692804,0), (1908900,1169799203,1), (2041200,88995335078,0), (2079000,72093844703,0), (2202575,8486570179,0), (2249100,45030722078,0), 
  (2334875,36068143429,1), (2372675,43948592929,0), (2381400,34869089828,0), (2504975,71530166179,0), (2542775,79410615679,0), (2551500,7805967203,1), 
  (2589300,88891644953,1), (2675075,9005020804,1), (2712875,16885470304,0), (2759400,61828522328,0), (2891700,51666890078,0), (2929500,34765399703,0), 
  (3053075,87809515804,1), (3099600,7702277078,1), (3185375,17403920929,1), (3223175,25284370429,0), (3231900,95527812953,1), (3355475,52865943679,0), 
  (3393275,60746393179,1), (3402000,68464690328,1), (3439800,51563199953,0), (3525575,88327966429,0), (3563375,96208415929,0), (3609900,24500077328,1), 
  (3742200,14338445078,0), (3780000,95424122828,0), (3903575,69145293304,0), (3950100,68361000203,0), (4035875,96726866554,1), (4073675,6620147929,1), 
  (4082400,58199367953,0), (4205975,34201721179,1), (4243775,42082170679,0), (4252500,31136245328,0), (4290300,14234754953,0), (4376075,69663743929,1), 
  (4413875,77544193429,0), (4460400,85158800453,0), (4592700,74997168203,0), (4630500,58095677828,0), (4754075,50481070804,1), (4800600,31032555203,1), 
  (4886375,78062644054,1), (4924175,85943093554,0), (4932900,20870922953,0), (5056475,15537498679,1), (5094275,23417948179,0), (5103000,91794968453,0), 
  (5140800,74893478078,1), (5226575,50999521429,1), (5264375,58879970929,0), (5310900,47830355453,1), (5443200,37668723203,1), (5481000,20767232828,1), 
  (5604575,31816848304,0), (5651100,91691278328,0), (5736875,59398421554,0), (5774675,67278871054,0), (5783400,81529646078,0), (5906975,94860444304,0), 
  (5944775,4753725679,1), (5953500,54466523453,1), (5991300,37565033078,1), (6077075,32335298929,1), (6114875,40215748429,0), (6161400,10501910453,1), 
  (6293700,340278203,1), (6331500,81425955953,1), (6455075,13152625804,0), (6501600,54362833328,1), (6587375,40734199054,1), (6625175,48614648554,1), 
  (6633900,44201201078,0), (6757475,76196221804,1), (6795275,84076671304,0), (6804000,17138078453,1), (6841800,236588078,0), (6927575,13671076429,1), 
  (6965375,21551525929,1), (7011900,71160633578,1), (7144200,60999001328,1), (7182000,44097510953,0), (7305575,92475571429,0), (7352100,17034388328,1), 
  (7437875,22069976554,0), (7475675,29950426054,1), (7484400,6872756078,0), (7607975,57531999304,0), (7645775,65412448804,0), (7654500,77796801578,1), 
  (7692300,60895311203,1), (7778075,92994022054,0), (7815875,2887303429,0), (7862400,33832188578,1), (7994700,23670556328,0), (8032500,6769065953,1), 
  (8156075,73811348929,1), (8202600,77693111453,0), (8288375,3405754054,1), (8326175,11286203554,0), (8334900,67531479203,1), (8458475,38867776804,1), 
  (8496275,46748226304,1), (8505000,40468356578,0), (8542800,23566866203,0), (8628575,74329799554,1), (8666375,82210249054,0), (8712900,94490911703,0), 
  (8845200,84329279453,0), (8883000,67427789078,1), (9006575,55147126429,0), (9053100,40364666453,1), (9138875,82728699679,0), (9176675,90609149179,1), 
  (9185400,30203034203,0), (9308975,20203554304,1), (9346775,28084003804,1), (9355500,3139911578,1), (9393300,84225589328,0), (9479075,55665577054,0), 
  (9516875,63546026554,0), (9563400,57162466703,1), (9695700,47000834453,1), (9733500,30099344078,1), (9857075,36482903929,0), (9903600,3036221453,1), 
  (9989375,64064477179,0), (10027175,71944926679,1), (10035900,90861757328,0), (10159475,1539331804,0), (10197275,9419781304,1), (10206000,63798634703,0), 
  (10243800,46897144328,0), (10329575,37001354554,0), (10367375,44881804054,1), (10413900,19834021703,0), (10546200,9672389453,1), (10584000,90758067203,0), 
  (10707575,17818681429,0), (10754100,63694944578,1), (10839875,45400254679,1), (10877675,53280704179,0), (10886400,53533312328,0), (11009975,80862277429,0), 
  (11047775,88742726929,0), (11056500,26470189703,0), (11094300,9568699328,1), (11180075,18337132054,0), (11217875,26217581554,1), (11264400,80492744828,0), 
  (11396700,70331112578,0), (11434500,53429622203,0), (11558075,97141627054,0), (11604600,26366499578,0), (11690375,26736032179,1), (11728175,34616481679,1), 
  (11736900,16204867328,0), (11860475,62198054929,1), (11898275,70078504429,1), (11907000,87128912828,1), (11944800,70227422453,0), (12030575,97660077679,0), 
  (12068375,7553359054,1), (12114900,43164299828,0), (12247200,33002667578,1), (12285000,16101177203,1), (12408575,78477404554,0), (12455100,87025222703,1), 
  (12540875,8071809679,0), (12578675,15952259179,0), (12587400,76863590453,1), (12710975,43533832429,0), (12748775,51414281929,1), (12757500,49800467828,0), 
  (12795300,32898977453,1), (12881075,78995855179,0), (12918875,86876304679,0), (12965400,5835854828,0), (13097700,93661390703,0), (13135500,76759900328,1), 
  (13259075,59813182054,0), (13305600,49696777703,1), (13391375,87394755304,0), (13429175,95275204804,1), (13437900,39535145453,1), (13561475,24869609929,1), 
  (13599275,32750059429,1), (13608000,12472022828,0), (13645800,93557700578,0), (13731575,60331632679,1), (13769375,68212082179,1), (13815900,66494577953,1), 
  (13948200,56332945703,0), (13986000,39431455328,0), (14109575,41148959554,1), (14156100,12368332703,1), (14241875,68730532804,1), (14279675,76610982304,1), 
  (14288400,2206700453,0), (14411975,6205387429,0), (14449775,14085836929,0), (14458500,73130745953,1), (14496300,56229255578,1), (14582075,41667410179,0), 
  (14619875,49547859679,0), (14666400,29166132953,1), (14798700,19004500703,0), (14836500,2103010328,0), (14960075,22484737054,0), (15006600,73027055828,0), 
  (15092375,50066310304,1), (15130175,57946759804,1), (15138900,62865423578,1), (15262475,85528333054,1), (15300275,93408782554,0), (15309000,35802300953,1), 
  (15346800,18900810578,0), (15432575,23003187679,1), (15470375,30883637179,1), (15516900,89824856078,1), (15649200,79663223828,0), (15687000,62761733453,1), 
  (15810575,3820514554,1), (15857100,35698610828,1), (15942875,31402087804,0), (15980675,39282537304,0), (15989400,25536978578,0), (16112975,66864110554,1), 
  (16150775,74744560054,1), (16159500,96461024078,1), (16197300,79559533703,0), (16283075,4338965179,0), (16320875,12219414679,1), (16367400,52496411078,1), 
  (16499700,42334778828,0), (16537500,25433288453,1), (16661075,83143460179,0), (16707600,96357333953,1), (16793375,12737865304,1), (16831175,20618314804,1), 
  (16839900,86195701703,0), (16963475,48199888054,1), (17001275,56080337554,0), (17010000,59132579078,0), (17047800,42231088703,1), (17133575,83661910804,1), 
  (17171375,91542360304,1), (17217900,15167966078,0), (17350200,5006333828,0), (17388000,86092011578,1), (17511575,64479237679,1), (17558100,59028888953,0), 
  (17643875,92060810929,0), (17681675,1954092304,0), (17690400,48867256703,0), (17813975,29535665554,0), (17851775,37416115054,0), (17860500,21804134078,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 8082088726, [
  (10175,23211188993,1), (18900,67392840226,0), (29075,52866564743,1), (37800,126703591726,0), (85775,295671368,0), (94500,21561804976,0), 
  (104675,29951047118,0), (113400,80872556476,0), (123575,59606422868,1), (132300,140183307976,1), (180275,7035529493,0), (189000,35041521226,1), 
  (199175,36690905243,1), (207900,94352272726,1), (218075,66346280993,0), (226800,12126003601,0), (274775,13775387618,1), (283500,48521237476,0), 
  (293675,43430763368,1), (302400,107831988976,1), (312575,73086139118,0), (321300,25605719851,0), (369275,20515245743,0), (378000,62000953726,0), 
  (388175,50170621493,0), (396900,121311705226,0), (407075,79825997243,0), (415800,39085436101,0), (463775,27255103868,1), (472500,75480669976,1), 
  (482675,56910479618,0), (491400,134791421476,0), (501575,86565855368,1), (510300,52565152351,1), (558275,33994961993,1), (567000,88960386226,1), 
  (577175,63650337743,0), (585900,6734117101,1), (596075,93305713493,1), (604800,66044868601,1), (652775,40734820118,0), (661500,102440102476,0), 
  (671675,70390195868,1), (680400,20213833351,1), (690575,100045571618,1), (699300,79524584851,1), (747275,47474678243,1), (756000,115919818726,0), 
  (766175,77130053993,0), (774900,33693549601,0), (785075,106785429743,0), (793800,93004301101,0), (841775,54214536368,1), (850500,129399534976,0), 
  (860675,83869912118,1), (869400,47173265851,0), (879575,113525287868,0), (888300,106484017351,0), (936275,60954394493,1), (945000,1342230601,1), 
  (955175,90609770243,1), (963900,60652982101,1), (974075,120265145993,1), (982800,119963733601,0), (1030775,67694252618,1), (1039500,14821946851,0), 
  (1049675,97349628368,1), (1058400,74132698351,1), (1068575,127005004118,1), (1077300,133443449851,1), (1125275,74434110743,1), (1134000,28301663101,1), 
  (1144175,104089486493,0), (1152900,87612414601,0), (1163075,133744862243,0), (1171800,5386145476,1), (1219775,81173968868,0), (1228500,41781379351,0), 
  (1238675,110829344618,1), (1247400,101092130851,1), (1257575,140484720368,0), (1266300,18865861726,1), (1314275,87913826993,1), (1323000,55261095601,0), 
  (1333175,117569202743,0), (1341900,114571847101,1), (1352075,5687557868,1), (1360800,32345577976,1), (1408775,94653685118,0), (1417500,68740811851,1), 
  (1427675,124309060868,1), (1436400,128051563351,0), (1446575,12427415993,0), (1455300,45825294226,0), (1503275,101393543243,1), (1512000,82220528101,1), 
  (1522175,131048918993,0), (1530900,141531279601,0), (1541075,19167274118,0), (1549800,59305010476,1), (1597775,108133401368,1), (1606500,95700244351,1), 
  (1616675,137788777118,0), (1625400,13473975226,0), (1635575,25907132243,1), (1644300,72784726726,0), (1692275,114873259493,0), (1701000,109179960601,0), 
  (1711175,2991614618,1), (1719900,26953691476,1), (1730075,32646990368,0), (1738800,86264442976,1), (1786775,121613117618,1), (1795500,122659676851,0), 
  (1805675,9731472743,0), (1814400,40433407726,0), (1824575,39386848493,1), (1833300,99744159226,0), (1881275,128352975743,1), (1890000,136139393101,0), 
  (1900175,16471330868,0), (1908900,53913123976,0), (1919075,46126706618,0), (1927800,113223875476,1), (1975775,135092833868,1), (1984500,8082088726,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (141537020625, 43279125601, [
  (29075,46875579743,0), (37800,20363607976,0), (47975,76530955493,1), (56700,79674359476,0), (66875,106186331243,1), (75600,138985110976,1), 
  (85775,135841706993,1), (94500,56758841851,1), (123575,53615437868,0), (132300,33843324226,0), (142475,83270813618,1), (151200,93154075726,1), 
  (161375,112926189368,0), (170100,10927806601,1), (180275,1044544493,1), (189000,70238558101,0), (218075,60355295993,0), (226800,47323040476,1), 
  (236975,90010671743,1), (245700,106633791976,0), (255875,119666047493,0), (264600,24407522851,1), (274775,7784402618,0), (283500,83718274351,1), 
  (312575,67095154118,1), (321300,60802756726,1), (331475,96750529868,0), (340200,120113508226,0), (350375,126405905618,0), (359100,37887239101,1), 
  (369275,14524260743,1), (378000,97197990601,0), (407075,73835012243,0), (415800,74282472976,1), (425975,103490387993,1), (434700,133593224476,1), 
  (444875,133145763743,0), (453600,51366955351,1), (463775,21264118868,0), (472500,110677706851,0), (501575,80574870368,0), (510300,87762189226,1), 
  (520475,110230246118,0), (529200,5535920101,0), (539375,139885621868,0), (548100,64846671601,1), (558275,28003976993,1), (567000,124157423101,1), 
  (596075,87314728493,0), (604800,101241905476,1), (614975,116970104243,0), (623700,19015636351,1), (633875,5088459368,1), (642600,78326387851,1), 
  (652775,34743835118,0), (661500,137637139351,0), (690575,94054586618,1), (699300,114721621726,0), (709475,123709962368,1), (718200,32495352601,0), 
  (728375,11828317493,1), (737100,91806104101,1), (747275,41483693243,0), (756000,9579834976,1), (785075,100794444743,1), (793800,128201337976,1), 
  (803975,130449820493,0), (812700,45975068851,1), (822875,18568175618,0), (831600,105285820351,0), (841775,48223551368,1), (850500,23059551226,1), 
  (879575,107534302868,1), (888300,144033601,1), (898475,137189678618,1), (907200,59454785101,1), (917375,25308033743,0), (926100,118765536601,1), 
  (936275,54963409493,1), (945000,36539267476,1), (974075,114274160993,0), (982800,13623749851,1), (992975,2392516118,0), (1001700,72934501351,0), 
  (1011875,32047891868,1), (1020600,132245252851,1), (1030775,61703267618,1), (1039500,50018983726,1), (1068575,121014019118,0), (1077300,27103466101,1), 
  (1087475,9132374243,1), (1096200,86414217601,1), (1106375,38787749993,0), (1115100,4187948476,0), (1125275,68443125743,1), (1134000,63498699976,0), 
  (1163075,127753877243,1), (1171800,40583182351,1), (1181975,15872232368,0), (1190700,99893933851,0), (1200875,45527608118,1), (1209600,17667664726,1), 
  (1219775,75182983868,0), (1228500,76978416226,0), (1257575,134493735368,1), (1266300,54062898601,1), (1276475,22612090493,0), (1285200,113373650101,0), 
  (1295375,52267466243,0), (1304100,31147380976,1), (1314275,81922841993,0), (1323000,90458132476,1), (1352075,141233593493,1), (1360800,67542614851,1), 
  (1370975,29351948618,0), (1379700,126853366351,1), (1389875,59007324368,0), (1398600,44627097226,0), (1408775,88662700118,1), (1417500,103937848726,1), 
  (1446575,6436430993,0), (1455300,81022331101,1), (1465475,36091806743,1), (1474200,140333082601,1), (1484375,65747182493,1), (1493100,58106813476,0), 
  (1503275,95402558243,0), (1512000,117417564976,0), (1541075,13176289118,0), (1549800,94502047351,0), (1559975,42831664868,1), (1568700,12275778226,0), 
  (1578875,72487040618,1), (1587600,71586529726,0), (1597775,102142416368,0), (1606500,130897281226,0), (1635575,19916147243,0), (1644300,107981763601,1), 
  (1654475,49571522993,0), (1663200,25755494476,0), (1673375,79226898743,1), (1682100,85066245976,1), (1692275,108882274493,1), (1701000,2839976851,0), 
  (1730075,26656005368,1), (1738800,121461479851,0), (1748975,56311381118,1), (1757700,39235210726,0), (1767875,85966756868,0), (1776600,98545962226,0), 
  (1786775,115622132618,1), (1795500,16319693101,1), (1824575,33395863493,1), (1833300,134941196101,0), (1843475,63051239243,0), (1852200,52714926976,0), 
  (1862375,92706614993,0), (1871100,112025678476,0), (1881275,122361990743,1), (1890000,29799409351,0), (1919075,40135721618,0), (1927800,6883891726,0), 
  (1937975,69791097368,1), (1946700,66194643226,1), (1956875,99446473118,1), (1965600,125505394726,1), (1975775,129101848868,0), (1984500,43279125601,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 38217681517, [
  (123575,230685362156,1), (236975,76394456156,1), (1257575,157583824031,0), (1654475,205488661781,1), (1767875,51197755781,1), (2164775,99102593531,0), 
  (2278175,238773191906,0), (2675075,286678029656,0), (2788475,132387123656,1), (3809075,213576491531,1), (4205975,261481329281,1), (4319375,107190423281,1), 
  (4716275,155095261031,0), (4829675,804355031,1), (5226575,48709192781,1), (5339975,188379791156,1), (6360575,269569159031,1), (6757475,23512492406,1), 
  (6870875,163183090781,0), (7267775,211087928531,1), (7381175,56797022531,0), (7778075,104701860281,0), (7891475,244372458656,0), (7938000,288629333392,1), 
  (8912075,31600322156,1), (9308975,79505159906,1), (9422375,219175758281,1), (9819275,267080596031,0), (9932675,112789690031,1), (10329575,160694527781,0), 
  (10442975,6403621781,1), (11463575,87592989656,0), (11860475,135497827406,1), (11973875,275168425781,1), (12370775,29111759156,1), (12484175,168782357531,0), 
  (12881075,216687195281,0), (12994475,62396289281,1), (14015075,143585657156,0), (14411975,191490494906,1), (14525375,37199588906,1), (14922275,85104426656,0), 
  (15035675,224775025031,0), (15432575,272679862781,0), (15545975,118388956781,0), (16566575,199578324656,1), (16963475,247483162406,0), (17076875,93192256406,1), 
  (17473775,141097094156,1), (17587175,280767692531,0), (17860500,234192017767,1), (17984075,34711025906,1), (18097475,174381624281,1), (19118075,255570992156,1), 
  (19514975,9514325531,0), (19628375,149184923906,0), (20025275,197089761656,0), (20138675,42798855656,1), (20535575,90703693406,1), (20648975,230374291781,1), 
  (21669575,17602155281,0), (22066475,65506993031,0), (22179875,205177591406,1), (22576775,253082429156,1), (22690175,98791523156,0), (23087075,146696360906,0), 
  (23200475,286366959281,1), (24221075,73594822781,1), (24617975,121499660531,0), (24731375,261170258906,1), (25128275,15113592281,1), (25241675,154784190656,0), 
  (25638575,202689028406,0), (25751975,48398122406,1), (25798500,190642165267,0), (26772575,129587490281,1), (27169475,177492328031,1), (27282875,23201422031,1), 
  (27679775,71106259781,0), (27793175,210776858156,0), (28190075,258681695906,1), (28303475,104390789906,1), (29324075,185580157781,0), (29720975,233484995531,1), 
  (29834375,79194089531,0), (30231275,127098927281,0), (30344675,266769525656,0), (30741575,20712859031,0), (30854975,160383457406,0), (31875575,241572825281,1), 
  (32272475,289477663031,1), (32385875,135186757031,1), (32782775,183091594781,1), (32896175,28800688781,1), (33293075,76705526531,1), (33406475,216376124906,1), 
  (34427075,3603988406,0), (34823975,51508826156,0), (34937375,191179424531,1), (35334275,239084262281,1), (35447675,84793356281,1), (35721000,136204849642,1), 
  (35844575,132698194031,1), (35957975,272368792406,1), (36978575,59596655906,1), (37375475,107501493656,0), (37488875,247172092031,1), (37885775,1115425406,0), 
  (37999175,140786023781,0), (38396075,188690861531,1), (38509475,34399955531,1), (39530075,115589323406,0), (39926975,163494161156,0), (40040375,9203255156,1), 
  (40437275,57108092906,1), (40550675,196778691281,0), (40947575,244683529031,1), (41060975,90392623031,0), (42081575,171581990906,1), (42478475,219486828656,1), 
  (42591875,65195922656,0), (42988775,113100760406,0), (43102175,252771358781,0), (43499075,6714692156,1), (43612475,146385290531,1), (43659000,92654997142,1), 
  (44633075,227574658406,1), (45029975,275479496156,1), (45143375,121188590156,0), (45540275,169093427906,0), (45653675,14802521906,0), (46050575,62707359656,0), 
  (46163975,202377958031,0), (47184575,283567325906,1), (47581475,37510659281,0), (47694875,177181257656,1), (48091775,225086095406,1), (48205175,70795189406,0), 
  (48602075,118700027156,1), (48715475,258370625531,0), (49736075,45598489031,1), (50132975,93503326781,1), (50246375,233173925156,1), (50643275,281078762906,0), 
  (50756675,126787856906,0), (51153575,174692694656,1), (51266975,20401788656,0), (52287575,101591156531,1), (52684475,149495994281,0), (52797875,289166592656,1), 
  (53194775,43109926031,1), (53308175,182780524406,1), (53581500,38217681517,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 87109685336, [
  (123575,264367597348,1), (283500,79332925961,1), (510300,190696120211,1), (1020600,321050711,1), (1304100,286505795711,0), (1814400,96130726211,1), 
  (2324700,199717161086,0), (2551500,17118850961,1), (2835000,9342091586,0), (3061800,120705285836,1), (3572100,224291720711,0), (3855600,216514961336,0), 
  (4365900,26139891836,1), (4876200,129726326711,0), (5103000,241089520961,1), (5386500,233312761586,0), (5613300,50714451461,1), (6123600,154300886336,1), 
  (6407100,146524126961,0), (6917400,250110561836,1), (7427700,59735492336,1), (7654500,171098686586,0), (7938000,163321927211,1), (8164800,274685121461,1), 
  (8675100,84310051961,1), (8958600,76533292586,1), (9468900,180119727461,1), (9979200,283706162336,1), (10206000,101107852211,0), (10489500,93331092836,0), 
  (10716300,204694287086,0), (11226600,14319217586,0), (11510100,6542458211,1), (12020400,110128893086,1), (12530700,213715327961,1), (12757500,31117017836,0), 
  (13041000,23340258461,0), (13267800,134703452711,0), (13778100,238289887586,1), (14015075,122830576723,0), (14061600,230513128211,1), (14571900,40138058711,0), 
  (15082200,143724493586,0), (15309000,255087687836,0), (15592500,247310928461,1), (15819300,64712618336,1), (16329600,168299053211,1), (16613100,160522293836,1), 
  (17123400,264108728711,0), (17633700,73733659211,0), (17860500,185096853461,1), (17984075,166380429223,0), (18144000,177320094086,0), (18370800,288683288336,1), 
  (18881100,98308218836,0), (19164600,90531459461,0), (19674900,194117894336,1), (20185200,3742824836,1), (20412000,115106019086,0), (20695500,107329259711,1), 
  (20922300,218692453961,1), (21432600,28317384461,0), (21716100,20540625086,0), (22226400,124127059961,1), (22736700,227713494836,0), (22963500,45115184711,0), 
  (23247000,37338425336,1), (23473800,148701619586,1), (23984100,252288054461,0), (24267600,244511295086,0), (24777900,54136225586,0), (25288200,157722660461,0), 
  (25515000,269085854711,1), (25798500,261309095336,0), (26025300,78710785211,1), (26535600,182297220086,1), (26819100,174520460711,1), (27329400,278106895586,1), 
  (27839700,87731826086,0), (28066500,199095020336,0), (28350000,191318260961,0), (28576800,8719950836,0), (29087100,112306385711,1), (29370600,104529626336,1), 
  (29880900,208116061211,1), (30391200,17740991711,1), (30618000,129104185961,0), (30901500,121327426586,0), (31128300,232690620836,1), (31638600,42315551336,0), 
  (31875575,24843408598,0), (31922100,34538791961,0), (32432400,138125226836,0), (32942700,241711661711,1), (33169500,59113351586,1), (33453000,51336592211,1), 
  (33679800,162699786461,1), (34190100,266286221336,0), (34473600,258509461961,0), (34983900,68134392461,0), (35494200,171720827336,1), (35721000,283084021586,1), 
  (35844575,68393261098,0), (36004500,275307262211,0), (36231300,92708952086,0), (36741600,196295386961,0), (37025100,188518627586,0), (37535400,292105062461,0), 
  (38045700,101729992961,0), (38272500,213093187211,1), (38556000,205316427836,1), (38782800,22718117711,1), (39293100,126304552586,0), (39576600,118527793211,1), 
  (40086900,222114228086,1), (40597200,31739158586,1), (40824000,143102352836,1), (41107500,135325593461,0), (41334300,246688787711,0), (41844600,56313718211,0), 
  (42128100,48536958836,0), (42638400,152123393711,0), (43148700,255709828586,1), (43375500,73111518461,1), (43659000,65334759086,0), (43885800,176697953336,1), 
  (44396100,280284388211,0), (44679600,272507628836,0), (45189900,82132559336,0), (45700200,185718994211,1), (45927000,3120684086,1), (46210500,289305429086,1), 
  (46437300,106707118961,0), (46947600,210293553836,0), (47231100,202516794461,0), (47741400,12141724961,0), (48251700,115728159836,0), (48478500,227091354086,0), 
  (48762000,219314594711,1), (48988800,36716284586,1), (49499100,140302719461,1), (49736075,220817744848,0), (49782600,132525960086,1), (50292900,236112394961,0), 
  (50803200,45737325461,0), (51030000,157100519711,0), (51313500,149323760336,1), (51540300,260686954586,0), (52050600,70311885086,0), (52334100,62535125711,0), 
  (52844400,166121560586,0), (53354700,269707995461,0), (53581500,87109685336,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 819305149171, [
  (123575,281192142503,0), (974075,341850865628,0), (1654475,37624038878,0), (2504975,98282762003,0), (4035875,736599171503,1), (4716275,432372344753,1), 
  (7097675,249462964253,0), (7654500,147393139171,0), (7778075,827120650628,1), (8628575,5894860628,0), (9308975,583552547003,0), (10159475,644211270128,1), 
  (11690375,400643166503,1), (12370775,96416339753,1), (14752175,795391472378,0), (15432575,491164645628,1), (16283075,551823368753,0), (16963475,247596542003,1), 
  (17813975,308255265128,1), (19344875,64687161503,1), (20025275,642344847878,0), (22406675,459435467378,0), (22963500,567338145421,1), (23087075,155208640628,1), 
  (23937575,215867363753,0), (24617975,793525050128,1), (25468475,854183773253,0), (26999375,610615669628,0), (27679775,306388842878,1), (30061175,123479462378,1), 
  (30618000,777310648546,0), (30741575,701137148753,0), (31592075,761795871878,0), (32272475,457569045128,1), (33122975,518227768253,0), (34653875,274659664628,1), 
  (35334275,852317351003,1), (37715675,669407970503,1), (38396075,365181143753,0), (39246575,425839866878,0), (39926975,121613040128,1), (40777475,182271763253,1), 
  (42308375,820588172753,1), (42988775,516361346003,0), (45370175,333451965503,0), (45927000,315371141671,0), (46050575,29225138753,0), (46901075,89883861878,1), 
  (47581475,667541548253,0), (48431975,728200271378,1), (49962875,484632167753,1), (50643275,180405341003,1), (53024675,879380473628,0), (53581500,525343644796,1), 
  (53705075,575153646878,0), (54555575,635812370003,1), (55235975,331585543253,0), (56086475,392244266378,0), (57617375,148676162753,0), (58297775,726333849128,1), 
  (60679175,543424468628,0), (61359575,239197641878,1), (62210075,299856365003,0), (62890475,877514051378,1), (63740975,56288261378,1), (65271875,694604670878,0), 
  (65952275,390377844128,1), (68333675,207468463628,1), (68890500,63404137921,0), (69014075,785126150003,0), (69864575,845784873128,0), (70544975,541558046378,1), 
  (71395475,602216769503,1), (72926375,358648665878,0), (73606775,54421839128,1), (75988175,753396971753,0), (76545000,273376641046,1), (76668575,449170145003,1), 
  (77519075,509828868128,1), (78199475,205602041378,0), (79049975,266260764503,0), (80580875,22692660878,0), (81261275,600350347253,1), (83642675,417440966753,0), 
  (84323075,113214140003,1), (85173575,173872863128,0), (85853975,751530549503,1), (86704475,812189272628,1), (88235375,568621169003,1), (88915775,264394342253,0), 
  (91297175,81484961753,0), (91854000,693321647296,0), (91977575,659142648128,0), (92828075,719801371253,1), (93508475,415574544503,0), (94358975,476233267628,1), 
  (95889875,232665164003,1), (96570275,810322850378,1), (98951675,627413469878,1), (99508500,21409637296,1), (99632075,323186643128,0), (100482575,383845366253,0), 
  (101162975,79618539503,1), (102013475,140277262628,0), (103544375,778593672128,1), (104224775,474366845378,1), (106606175,291457464878,0), (107286575,869115151253,0), 
  (108137075,47889361253,1), (108817475,625547047628,0), (109667975,686205770753,1), (111198875,442637667128,1), (111879275,138410840378,1), (114260675,837385973003,0), 
  (114817500,441354643546,0), (114941075,533159146253,0), (115791575,593817869378,0), (116471975,289591042628,1), (117322475,350249765753,0), (118853375,106681662128,0), 
  (119533775,684339348503,1), (121915175,501429968003,0), (122472000,651327146671,1), (122595575,197203141253,0), (123446075,257861864378,0), (124126475,835519550753,0), 
  (124976975,14293760753,0), (126507875,652610170253,1), (127188275,348383343503,1), (129569675,165473963003,0), (130250075,743131649378,1), (131100575,803790372503,0), 
  (131780975,499563545753,0), (132631475,560222268878,0), (134162375,316654165253,1), (134842775,12427338503,1), (137224175,711402471128,1), (137781000,189387639796,1), 
  (137904575,407175644378,1), (138755075,467834367503,0), (139435475,163607540753,0), (140285975,224266263878,0), (141816875,862582673378,0), (142497275,558355846628,1), 
  (144878675,375446466128,0), (145435500,399360142921,0), (145559075,71219639378,0), (146409575,131878362503,1), (147089975,709536048878,0), (147940475,770194772003,1), 
  (149471375,526626668378,1), (150151775,222399841628,0), (152533175,39490461128,1), (153213575,617148147503,1), (154064075,677806870628,0), (154744475,373580043878,0), 
  (155594975,434238767003,0), (157125875,190670663378,0), (157806275,768328349753,1), (160187675,585418969253,1), (160744500,819305149171,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 970512204094, [
  (123575,1078311717017,0), (170100,558032886844,0), (510300,1006907437969,1), (680400,594428120719,0), (1020600,1043302671844,0), (1190700,630823354594,0), 
  (1701000,667218588469,1), (2551500,1152488373469,0), (2675075,532383208892,1), (2721600,740009056219,1), (3061800,1188883607344,0), (3231900,776404290094,1), 
  (3572100,1225278841219,1), (3742200,812799523969,1), (4252500,849194757844,1), (5103000,60631357219,0), (5226575,1260287886392,1), (5273100,921985225594,0), 
  (5613300,97026591094,1), (5783400,958380459469,0), (6123600,133421824969,0), (6293700,994775693344,0), (6804000,1031170927219,1), (7654500,242607526594,0), 
  (7778075,714359378267,0), (7824600,1103961394969,1), (8164800,279002760469,0), (8334900,1140356628844,1), (8675100,315397994344,1), (8845200,1176751862719,1), 
  (9355500,1213147096594,0), (10206000,424583695969,1), (10329575,168430870142,1), (10376100,12104378719,0), (10716300,460978929844,1), (10886400,48499612594,1), 
  (11226600,497374163719,1), (11396700,84894846469,1), (11907000,121290080344,0), (12757500,606559865344,1), (12881075,896335547642,0), (12927600,194080548094,1), 
  (13267800,642955099219,0), (13437900,230475781969,1), (13778100,679350333094,0), (13948200,266871015844,0), (14458500,303266249719,0), (15309000,788536034719,1), 
  (15432575,350407039517,0), (15479100,376056717469,0), (15819300,824931268594,0), (15989400,412451951344,0), (16329600,861326502469,1), (16499700,448847185219,0), 
  (17010000,485242419094,1), (17860500,970512204094,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 981820166542, [
  (123575,251137157606,1), (463775,530167283981,0), (510300,545077360042,0), (633875,32765754356,1), (974075,311795880731,1), (1020600,108334553542,1), 
  (1144175,1088227536731,1), (1530900,945424932667,0), (1994675,1148886259856,0), (2041200,508682126167,1), (2504975,930514856606,0), (2551500,71939319667,0), 
  (2675075,433113326981,1), (3015275,712143453356,1), (3061800,909029698792,1), (3185375,214741923731,0), (3525575,493772050106,0), (3572100,472286892292,1), 
  (3695675,1270203706106,0), (4082400,35544085792,1), (4546175,57029243606,1), (4592700,872634464917,1), (5056475,1112491025981,0), (5103000,435891658417,0), 
  (5226575,615089496356,1), (5566775,894119622731,0), (5613300,1272982037542,1), (5736875,396718093106,0), (6077075,675748219481,1), (6123600,836239231042,0), 
  (6247175,178346689856,1), (6633900,399496424542,1), (7097675,239005412981,1), (7144200,1236586803667,0), (7607975,20634009731,1), (7654500,799843997167,0), 
  (7778075,797065665731,0), (8118275,1076095792106,0), (8164800,363101190667,1), (8288375,578694262481,0), (8628575,857724388856,0), (8675100,1200191569792,0), 
  (8798675,360322859231,1), (9185400,763448763292,0), (9649175,420981582356,1), (9695700,326705956792,0), (10159475,202610179106,1), (10206000,1163796335917,0), 
  (10329575,979041835106,0), (10669775,1258071961481,1), (10716300,727053529417,0), (10839875,760670431856,0), (11180075,1039700558231,0), (11226600,290310722917,0), 
  (11350175,542299028606,1), (11736900,1127401102042,0), (12200675,602957751731,1), (12247200,690658295542,0), (12710975,384586348481,1), (12757500,253915489042,1), 
  (12881075,1161018004481,1), (13221275,166214945231,0), (13267800,1091005868167,0), (13391375,942646601231,0), (13731575,1221676727606,1), (13778100,654263061667,0), 
  (13901675,724275197981,0), (14288400,217520255167,0), (14752175,784933921106,0), (14798700,1054610634292,1), (15262475,566562517856,1), (15309000,617867827792,0), 
  (15432575,69160988231,1), (15772775,348191114606,0), (15819300,181125021292,0), (15942875,1124622770606,1), (16283075,129819711356,0), (16329600,1018215400417,1), 
  (16453175,906251367356,0), (16839900,581472593917,0), (17303675,966910090481,1), (17350200,144729787417,0), (17813975,748538687231,0), (17860500,981820166542,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (1273833185625, 99549067448, [
  (47975,599010233464,1), (94500,348923818073,1), (123575,1123371195589,0), (170100,548423618573,1), (218075,186530916214,1), (293675,710891878339,0), 
  (340200,997298169698,1), (388175,1047884784589,1), (434700,1246672920323,0), (558275,635405467339,1), (604800,421714285823,1), (633875,1159766429464,0), 
  (774900,870588836948,1), (850500,1070088637448,1), (898475,1084280018464,0), (945000,45630202448,1), (974075,334807794964,1), (1020600,245130002948,0), 
  (1068575,671800701214,1), (1144175,1196161663339,0), (1190700,694004554073,0), (1238675,259321383964,0), (1285200,943379304698,0), (1408775,1120675252339,0), 
  (1455300,118420670198,0), (1484375,371203028839,1), (1625400,567295221323,1), (1701000,766795021823,0), (1748975,295716617839,0), (1795500,1016169772448,0), 
  (1824575,820077579964,0), (1871100,1215669572948,0), (1919075,1157070486214,0), (1994675,407598262714,1), (2041200,390710938448,0), (2089175,744591168964,0), 
  (2135700,640085689073,0), (2259275,332111851714,1), (2305800,1088960240198,1), (2334875,856472813839,1), (2475900,264001605698,1), (2551500,463501406198,0), 
  (2599475,780986402839,1), (2646000,712876156823,1), (2675075,31514179339,1), (2721600,912375957323,0), (2769575,368507085589,0), (2845175,892868047714,1), 
  (2891700,87417322823,0), (2939675,1229860953964,1), (2986200,336792073448,1), (3109775,817381636714,1), (3156300,785666624573,1), (3185375,67909413214,0), 
  (3326400,1234541175698,1), (3402000,160207790573,1), (3449975,1266256187839,1), (3496500,409582541198,1), (3525575,516783964339,0), (3572100,609082341698,1), 
  (3620075,853776870589,1), (3695675,104304647089,1), (3742200,1057956892823,1), (3790175,441297553339,1), (3836700,33498457823,1), (3960275,28818236089,0), 
  (4006800,482373008948,0), (4035875,553179198214,1), (4176900,931247560073,0), (4252500,1130747360573,0), (4300475,477692787214,1), (4347000,106288925573,0), 
  (4376075,1002053749339,1), (4422600,305788726073,1), (4470575,65213469964,1), (4546175,589574432089,0), (4592700,754663277198,1), (4640675,926567338339,0), 
  (4687200,1004038027823,0), (4810775,514088021089,1), (4857300,179079393323,1), (4886375,1038448983214,0), (5027400,627953944448,1), (5103000,827453744948,0), 
  (5150975,962962572214,0), (5197500,1076828495573,0), (5226575,213490348714,0), (5273100,2495110448,1), (5321075,550483254964,1), (5396675,1074844217089,0), 
  (5443200,451369661573,1), (5491175,138003937714,1), (5537700,700744412198,1), (5661275,999357806089,0), (5707800,1149618963323,1), (5736875,249885582589,0), 
  (5877900,324660328823,0), (5953500,524160129323,0), (6001475,174399171589,0), (6048000,773534879948,1), (6077075,698760133714,0), (6123600,973034680448,1), 
  (6171575,1035753039964,1), (6247175,286280816464,1), (6293700,148076045948,0), (6341675,623273722714,0), (6388200,397450796573,1), (6511775,210794405464,0), 
  (6558300,846325347698,0), (6587375,735155367589,1), (6728400,21366713198,0), (6804000,220866513698,0), (6851975,659668956589,1), (6898500,470241264323,1), 
  (6927575,1184029918714,1), (6974100,669741064823,0), (7022075,247189639339,0), (7097675,771550601464,0), (7144200,1118615615948,1), (7192175,1108543507714,1), 
  (7238700,94157180948,0), (7362275,696064190464,1), (7408800,543031732073,1), (7437875,1220425152589,1), (7578900,991906283198,1), (7654500,1191406083698,0), 
  (7702475,1144938741589,1), (7749000,166947648698,0), (7778075,395466518089,0), (7824600,366447449198,1), (7872575,732459424339,1), (7948175,1256820386464,1), 
  (7994700,815322000323,1), (8042675,319980107089,0), (8089200,1064696750948,1), (8212775,1181333975464,0), (8259300,239738116448,1), (8288375,431861751964,0), 
  (8429400,688612667573,0), (8505000,888112468073,0), (8552975,356375340964,0), (8599500,1137487218698,0), (8628575,880736303089,1), (8675100,63153833573,0), 
  (8723075,1217729209339,1), (8798675,468256985839,1), (8845200,512028384698,1), (8893175,805249892089,0), (8939700,761403135323,1), (9063275,392770574839,0), 
  (9109800,1210277686448,0), (9138875,917131536964,0), (9279900,385319051948,1), (9355500,584818852448,0), (9403475,841645125964,0), (9450000,834193603073,1), 
  (9479075,92172902464,0), (9525600,1033693403573,0), (9573575,429165808714,0), (9649175,953526770839,0), (9695700,208734769073,0), (9743675,16686491464,1), 
  (9790200,458109519698,0), (9913775,878040359839,0), (9960300,906984070823,1), (9989375,128568136339,0), (10130400,82025436323,0), (10206000,281525236823,1), 
  (10253975,53081725339,0), (10300500,530899987448,1), (10329575,577442687464,1), (10376100,730399787948,0), (10424075,914435593714,1), (10499675,164963370214,1), 
  (10546200,1179274339073,1), (10594175,501956276464,1), (10640700,154815904073,1), (10764275,89476959214,1), (10810800,603690455198,0), (10839875,613837921339,0), 
  (10980900,1052565006323,0), (11056500,1252064806823,1), (11104475,538351510339,0), (11151000,227606371823,1), (11180075,1062712472464,1), (11226600,427106172323,1), 
  (11274575,125872193089,1), (11350175,650233155214,1), (11396700,875980723448,1), (11444675,987226061464,0), (11491200,1125355474073,1), (11614775,574746744214,0), 
  (11661300,300396839573,1), (11690375,1099107706339,1), (11831400,749271390698,1), (11907000,948771191198,1), (11954975,1023621295339,0), (12001500,1198145941823,0), 
  (12030575,274149071839,1), (12077100,123812556698,0), (12125075,611141978089,0), (12200675,1135502940214,0), (12247200,572687107823,0), (12295175,198662660839,0), 
  (12341700,822061858448,0), (12465275,1060016529214,1), (12511800,1270936409573,0), (12540875,310544305714,0), (12681900,445977775073,1), (12757500,645477575573,0), 
  (12805475,235057894714,0), (12852000,894852326198,1), (12881075,759418856839,0), (12927600,1094352126698,1), (12975575,1096411763089,1), (13051175,346939539589,0), 
  (13097700,269393492198,1), (13145675,683932445839,1), (13192200,518768242823,0), (13315775,271453128589,1), (13362300,967642793948,0), (13391375,795814090714,1), 
  (13532400,142684159448,0), (13608000,342183959948,1), (13655975,720327679714,0), (13702500,591558710573,1), (13731575,1244688641839,0), (13778100,791058511073,0), 
  (13826075,307848362464,0), (13901675,832209324589,1), (13948200,1239933062198,0), (13996175,1169202230839,0), (14042700,215474627198,0), (14166275,756722913589,0), 
  (14212800,664349178323,0), (14241875,7250690089,1), (14382900,1113223729448,0), (14458500,38890344323,0), (14506475,1205597464714,0), (14553000,288265094948,0), 
  (14582075,456125241214,0), (14628600,487764895448,1), (14676575,793118147464,1), (14752175,43645923964,1), (14798700,936639446573,1), (14846675,380638830214,1), 
  (14893200,1186014197198,1), (15016775,1241992698589,1), (15063300,361055562698,0), (15092375,492520475089,0), (15233400,809930113823,1), (15309000,1009429914323,1), 
  (15356975,417034064089,1), (15403500,1258804664948,1), (15432575,941395026214,0), (15479100,184471279823,0), (15527075,4554746839,1), (15602675,528915708964,0), 
  (15649200,633345830948,1), (15697175,865908615214,0), (15743700,882720581573,0), (15867275,453429297964,0), (15913800,57761947073,0), (15942875,977790260089,0), 
  (16083900,506636498198,1), (16159500,706136298698,1), (16207475,902303849089,1), (16254000,955511049323,1), (16283075,152831625589,1), (16329600,1155010849823,1), 
  (16377575,489824531839,0), (16453175,1014185493964,1), (16499700,330052215323,0), (16547675,77345214589,1), (16594200,579426965948,0), (16717775,938699082964,0), 
  (16764300,1028301517073,1), (16793375,189226859464,0), (16934400,203342882573,0), (17010000,402842683073,1), (17057975,113740448464,1), (17104500,652217433698,0), 
  (17133575,638101410589,1), (17180100,851717234198,0), (17228075,975094316839,1), (17303675,225622093339,1), (17350200,26758599698,1), (17398175,562614999589,1), 
  (17444700,276133350323,0), (17568275,150135682339,0), (17614800,725007901448,1), (17643875,674496644464,0), (17784900,1173882452573,1), (17860500,99549067448,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3821499556875, 1564597823933, [
  (123575,17327602819,0), (236975,1076833300069,0), (283500,1766793567683,0), (633875,963603683569,0), (747275,2023109380819,1), (793800,3659345729183,0), 
  (1020600,1528202590058,1), (1144175,1909879764319,0), (1257575,2969385461569,1), (1814400,3622950495308,1), (2041200,1491807356183,1), (2278175,1040438066194,0), 
  (2324700,1694003099933,1), (2551500,3384359517683,1), (2675075,927208449694,1), (2788475,1986714146944,1), (2835000,3586555261433,1), (3185375,1873484530444,0), 
  (3298775,2932990227694,1), (3345300,1657607866058,1), (3572100,3347964283808,1), (3695675,2819760611194,1), (3809075,57766751569,1), (4365900,1621212632183,1), 
  (4592700,3311569049933,0), (4829675,1950318913069,0), (4876200,3513764793683,1), (5103000,1382621654558,1), (5226575,1837089296569,0), (5339975,2896594993819,1), 
  (5386500,1584817398308,1), (5736875,2783365377319,1), (5850275,21371517694,1), (5896800,3477369559808,1), (6123600,1346226420683,1), (6247175,3729641458069,0), 
  (6360575,967647598444,1), (6917400,3440974325933,1), (7144200,1309831186808,0), (7381175,2860199759944,0), (7427700,1512026930558,1), (7654500,3202383348308,1), 
  (7778075,2746970143444,1), (7891475,3806475840694,1), (7938000,3404579092058,1), (8288375,3693246224194,1), (8401775,931252364569,0), (8448300,1475631696683,1), 
  (8675100,3165988114433,0), (8798675,818022748069,0), (8912075,1877528445319,0), (9468900,1439236462808,1), (9695700,3129592880558,0), (9932675,3770080606819,1), 
  (9979200,3331788624308,0), (10206000,1200645485183,1), (10329575,3656850990319,1), (10442975,894857130694,1), (10489500,1402841228933,1), (10839875,781627514194,0), 
  (10953275,1841133211444,0), (10999800,3295393390433,0), (11226600,1164250251308,1), (11350175,1727903594944,0), (11463575,2787409292194,1), (12020400,3258998156558,1), 
  (12247200,1127855017433,1), (12484175,858461896819,1), (12530700,1330050761183,1), (12757500,3020407178933,1), (12881075,745232280319,1), (12994475,1804737977569,0), 
  (13041000,3222602922683,1), (13391375,1691508361069,0), (13504775,2751014058319,0), (13551300,1293655527308,1), (13778100,2984011945058,1), (13901675,2637784441819,0), 
  (14015075,3697290139069,0), (14571900,1257260293433,0), (14798700,2947616711183,0), (15035675,1768342743694,0), (15082200,3149812454933,1), (15309000,1018669315808,0), 
  (15432575,1655113127194,1), (15545975,2714618824444,1), (15592500,1220865059558,0), (15942875,2601389207944,0), (16056275,3660894905194,1), (16102800,3113417221058,0), 
  (16329600,982274081933,0), (16453175,3547665288694,0), (16566575,785671429069,0), (17123400,3077021987183,0), (17350200,945878848058,0), (17587175,2678223590569,0), 
  (17633700,1148074591808,1), (17860500,2838431009558,1), (17984075,2564993974069,0), (18097475,3624499671319,0), (18144000,3040626753308,1), (18494375,3511270054819,1), 
  (18607775,749276195194,0), (18654300,1111679357933,0), (18881100,2802035775683,0), (19004675,636046578694,0), (19118075,1695552275944,1), (19674900,1075284124058,0), 
  (19901700,2765640541808,1), (20138675,3588104437444,1), (20185200,2967836285558,1), (20412000,836693146433,0), (20535575,3474874820944,1), (20648975,712880961319,1), 
  (20695500,1038888890183,1), (21045875,599651344819,1), (21159275,1659157042069,0), (21205800,2931441051683,1), (21432600,800297912558,0), (21556175,1545927425569,0), 
  (21669575,2605433122819,0), (22226400,2895045817808,1), (22453200,763902678683,1), (22690175,676485727444,0), (22736700,966098422433,1), (22963500,2656454840183,1), 
  (23087075,563256110944,0), (23200475,1622761808194,0), (23247000,2858650583933,1), (23597375,1509532191694,0), (23710775,2569037888944,0), (23757300,929703188558,1), 
  (23984100,2620059606308,0), (24107675,2455808272444,0), (24221075,3515313969694,0), (24777900,893307954683,0), (25004700,2583664372433,0), (25241675,1586366574319,0), 
  (25288200,2785860116183,0), (25515000,654716977058,0), (25638575,1473136957819,1), (25751975,2532642655069,0), (25798500,856912720808,1), (26148875,2419413038569,1), 
  (26262275,3478918735819,0), (26308800,2749464882308,1), (26535600,618321743183,1), (26659175,3365689119319,0), (26772575,603695259694,1), (27329400,2713069648433,0), 
  (27556200,581926509308,1), (27793175,2496247421194,1), (27839700,784122253058,0), (28066500,2474478670808,0), (28190075,2383017804694,1), (28303475,3442523501944,1), 
  (28350000,2676674414558,0), (28700375,3329293885444,0), (28813775,567300025819,0), (28860300,747727019183,0), (29087100,2438083436933,1), (29210675,454070409319,0), 
  (29324075,1513576106569,0), (29880900,711331785308,0), (30107700,2401688203058,1), (30344675,3406128268069,1), (30391200,2603883946808,1), (30618000,472740807683,1), 
  (30741575,3292898651569,1), (30854975,530904791944,1), (30901500,674936551433,1), (31251875,417675175444,1), (31365275,1477180872694,1), (31411800,2567488712933,0), 
  (31638600,436345573808,1), (31762175,1363951256194,0), (31875575,2423456953444,0), (32432400,2531093479058,1), (32659200,399950339933,0), (32896175,494509558069,1), 
  (32942700,602146083683,0), (33169500,2292502501433,0), (33293075,381279941569,1), (33406475,1440785638819,1), (33453000,2494698245183,1), (33803375,1327556022319,1), 
  (33916775,2387061719569,1), (33963300,565750849808,0), (34190100,2256107267558,1), (34313675,2273832103069,1), (34427075,3333337800319,1), (34983900,529355615933,1), 
  (35210700,2219712033683,0), (35447675,1404390404944,0), (35494200,2421907777433,0), (35721000,290764638308,0), (35844575,1291160788444,0), (35957975,2350666485694,1), 
  (36004500,492960382058,0), (36354875,2237436869194,0), (36468275,3296942566444,1), (36514800,2385512543558,1), (36741600,254369404433,0), (36865175,3183712949944,0), 
  (36978575,421719090319,1), (37535400,2349117309683,1), (37762200,217974170558,0), (37999175,2314271251819,1), (38045700,420169914308,0), (38272500,2110526332058,0), 
  (38396075,2201041635319,1), (38509475,3260547332569,0), (38556000,2312722075808,1), (38906375,3147317716069,0), (39019775,385323856444,1), (39066300,383774680433,1), 
  (39293100,2074131098183,0), (39416675,272094239944,0), (39530075,1331599937194,1), (40086900,347379446558,1), (40313700,2037735864308,1), (40550675,3224152098694,1), 
  (40597200,2239931608058,0), (40824000,108788468933,0), (40947575,3110922482194,1), (41060975,348928622569,1), (41107500,310984212683,0), (41457875,235699006069,1), 
  (41571275,1295204703319,1), (41617800,2203536374183,0), (41844600,72393235058,0), (41968175,1181975086819,0), (42081575,2241480784069,0), (42638400,2167141140308,0), 
  (42865200,35998001183,0), (43102175,312533388694,0), (43148700,238193744933,1), (43375500,1928550162683,1), (43499075,199303772194,0), (43612475,1258809469444,0), 
  (43659000,2130745906433,1), (44009375,1145579852944,1), (44122775,2205085550194,1), (44169300,201798511058,1), (44396100,1892154928808,1), (44519675,2091855933694,1), 
  (44633075,3151361630944,0), (45189900,165403277183,1), (45416700,1855759694933,0), (45653675,1222414235569,0), (45700200,2057955438683,1), (45927000,3748311856433,0), 
  (46050575,1109184619069,0), (46163975,2168690316319,0), (46210500,129008043308,1), (46560875,2055460699819,0), (46674275,3114966397069,1), (46720800,2021560204808,0), 
  (46947600,3711916622558,1), (47071175,3001736780569,0), (47184575,239742920944,1), (47741400,1985164970933,1), (47968200,3675521388683,1), (48205175,2132295082444,1), 
  (48251700,56217575558,1), (48478500,1746573993308,1), (48602075,2019065465944,0), (48715475,3078571163194,1), (48762000,1948769737058,0), (49112375,2965341546694,0), 
  (49225775,203347687069,1), (49272300,19822341683,1), (49499100,1710178759433,0), (49622675,90118070569,0), (49736075,1149623767819,0), (50292900,3804926664683,1), 
  (50519700,1673783525558,1), (50756675,3042175929319,1), (50803200,1875979269308,1), (51030000,3566335687058,1), (51153575,2928946312819,0), (51266975,166952453194,0), 
  (51313500,3768531430808,0), (51663875,53722836694,0), (51777275,1113228533944,0), (51823800,1839584035433,0), (52050600,3529940453183,1), (52174175,999998917444,1), 
  (52287575,2059504614694,0), (52844400,1803188801558,0), (53071200,3493545219308,0), (53308175,130557219319,1), (53354700,3695740963058,1), (53581500,1564597823933,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 4457801513164, [
  (123575,5276903363777,0), (1530900,745487657914,0), (2211300,6738569502664,0), (3061800,8497672473289,1), (3742200,3026255647414,0), (4716275,11172931251527,0), 
  (5273100,10778440462789,1), (6804000,7066126607539,1), (7654500,8825229578164,1), (9185400,5112915722914,1), (9308975,5604460468652,0), (9865800,11105997567664,1), 
  (10716300,1400601867664,0), (11396700,7393683712414,1), (12927600,3681369857164,0), (13901675,35989685777,0), (14458500,11433554672539,0), (15309000,1728158972539,0), 
  (16839900,9480343787914,0), (17520300,4008926962039,1), (18370800,5768029932664,1), (18494375,5932017573527,1), (19051200,296613106789,1), (20582100,8048797922164,1), 
  (22113000,4336484066914,1), (22963500,6095587037539,0), (23087075,363546790652,1), (24494400,2383273182289,1), (25174800,8376355027039,0), (26025300,10135457997664,1), 
  (26705700,4664041171789,0), (27679775,6259574678402,0), (28236600,951727316539,1), (29767500,8703912131914,1), (30618000,10463015102539,1), (32148900,6750701247289,0), 
  (32272475,691103895527,0), (32829300,1279284421414,0), (33679800,3038387392039,1), (34360200,9031469236789,0), (35891100,5319155381539,0), (36865175,6587131783277,0), 
  (37422000,1606841526289,0), (38272500,3365944496914,1), (39803400,11118129312289,0), (40483800,5646712486414,1), (41334300,7405815457039,1), (41457875,1018661000402,0), 
  (42014700,1934398631164,1), (43545600,9686583446539,1), (45076500,5974269591289,0), (45927000,7733372561914,0), (46050575,6914688888152,0), (47457900,4021058706664,0), 
  (48138300,10014140551414,0), (48988800,308744851414,1), (49669200,6301826696164,0), (50643275,1346218105277,1), (51200100,2589512840914,1), (52731000,10341697656289,1), 
  (53581500,636301956289,0), (55112400,8388486771664,0), (55235975,7242245993027,0), (55792800,2917069945789,1), (56643300,4676172916414,1), (57323700,10669254761164,0), 
  (58854600,6956940905914,1), (59828675,1673775210152,0), (60385500,3244627050664,1), (61236000,5003730021289,1), (62766900,1291416166039,1), (63447300,7284498010789,0), 
  (64297800,9043600981414,0), (64421375,7569803097902,0), (64978200,3572184155539,0), (66509100,11324368970914,1), (68040000,7612055115664,0), (68890500,9371158086289,1), 
  (69014075,2001332315027,0), (70421400,5658844231039,1), (71101800,187427405164,0), (71952300,1946530375789,1), (72632700,7939612220539,1), (73606775,7897360202777,1), 
  (74163600,4227298365289,1), (75694500,514984510039,0), (76545000,2274087480664,0), (78075900,10026272296039,0), (78199475,2328889419902,0), (78756300,4554855470164,1), 
  (79606800,6313958440789,0), (80287200,842541614914,0), (81818100,8594726430289,1), (82792175,8224917307652,0), (83349000,4882412575039,0), (84199500,6641515545664,0), 
  (85730400,2929201690414,0), (86410800,8922283535164,0), (87261300,10681386505789,1), (87384875,2656446524777,1), (87941700,5209969679914,1), (89472600,1497655824664,0), 
  (91003500,9249840640039,0), (91854000,11008943610664,1), (91977575,8552474412527,1), (93384900,7296629755414,0), (94065300,1825212929539,1), (94915800,3584315900164,1), 
  (95596200,9577397744914,1), (96570275,2984003629652,0), (97127100,5865083889664,1), (98658000,2152770034414,1), (99508500,3911873005039,0), (101039400,199559149789,0), 
  (101162975,8880031517402,1), (101719800,6192640994539,1), (102570300,7951743965164,0), (103250700,2480327139289,1), (104781600,10232511954664,1), (105755675,3311560734527,0), 
  (106312500,6520198099414,1), (107163000,8279301070039,1), (108693900,4566987214789,0), (109374300,10560069059539,0), (110224800,854673359539,0), (110348375,9207588622277,0), 
  (110905200,6847755204289,0), (112436100,3135441349039,0), (113967000,10887626164414,0), (114817500,1182230464414,0), (114941075,3639117839402,1), (116348400,8934415279789,1), 
  (117028800,3462998453914,1), (117879300,5222101424539,1), (118559700,11215183269289,0), (119533775,9535145727152,1), (120090600,7502869414039,0), (121621500,3790555558789,1), 
  (122472000,5549658529414,1), (124002900,1837344674164,0), (124126475,3966674944277,1), (124683300,7830426518914,1), (125533800,9589529489539,1), (126214200,4118112663664,0), 
  (127745100,405798808414,1), (128719175,9862702832027,1), (129276000,8157983623789,1), (130126500,9917086594414,1), (131657400,6204772739164,1), (132337800,733355913289,0), 
  (133188300,2492458883914,1), (133311875,4294232049152,0), (133868700,8485540728664,0), (135399600,4773226873414,1), (136930500,1060913018164,0), (137781000,2820015988789,1), 
  (137904575,10190259936902,1), (139311900,10572200804164,1), (139992300,5100783978289,1), (140842800,6859886948914,0), (141523200,1388470123039,0), (142497275,4621789154027,0), 
  (143054100,9140654938414,0), (144585000,5428341083164,1), (145435500,7187444053789,0), (146966400,3475130198539,1), (147089975,10517817041777,0), (147646800,9468212043289,0), 
  (148497300,11227315013914,0), (149177700,5755898188039,1), (150708600,2043584332789,1), (151682675,4949346258902,1), (152239500,9795769148164,1), (153090000,90373448164,0), 
  (154620900,7842558263539,1), (155301300,2371141437664,1), (156151800,4130244408289,1), (156275375,10845374146652,1), (156832200,10123326253039,0), (158363100,6411012397789,1), 
  (159894000,2698698542539,1), (160744500,4457801513164,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 2307928603412, [
  (123575,8543836612891,0), (1314275,2089748472391,1), (1530900,8640699297662,0), (1654475,245723289391,1), (1871100,1131149374787,1), (2845175,5256133819516,1), 
  (3185375,3412108636516,0), (3402000,7463920069037,0), (4376075,8422519166641,1), (4592700,9841742015537,0), (4932900,2332192092662,1), (6463800,8664962786912,1), 
  (7437875,3290791190266,1), (7654500,11042784733412,1), (7778075,1446766007266,0), (8968775,6457176537391,0), (9185400,5911056757037,0), (9308975,4613151354391,1), 
  (9525600,9866005504787,0), (10499675,9623561884516,0), (10839875,7779536701516,1), (11056500,4734277528412,1), (12030575,1325448561016,1), (12247200,7112099474912,1), 
  (12587400,11067048222662,0), (14118300,5935320246287,1), (15092375,7658219255266,0), (15309000,8313142192787,0), (15432575,5814194072266,0), (16623275,10824604602391,0), 
  (16839900,3181414216412,1), (16963475,8980579419391,1), (17180100,7136362964162,0), (18154175,2526491278891,0), (18494375,682466095891,0), (18711000,2004634987787,1), 
  (19685075,5692876626016,1), (19901700,4382456934287,0), (20241900,8337405682037,1), (21772800,3205677705662,0), (22746875,561148649641,1), (22963500,5583499652162,1), 
  (23087075,10181622137266,1), (24277775,3727533996766,1), (24494400,451771675787,1), (24617975,1883508813766,1), (24834600,4406720423537,1), (25808675,6893919343891,1), 
  (26148875,5049894160891,0), (26365500,10739491117787,0), (27339575,10060304691016,1), (27556200,1652814393662,1), (27896400,5607763141412,0), (29427300,476035165037,1), 
  (30401375,4928576714641,1), (30618000,2853857111537,0), (30741575,3084551531641,1), (31932275,8094962061766,1), (32148900,9186627805787,1), (32272475,6250936878766,1), 
  (32489100,1677077882912,1), (33463175,11261347408891,1), (33803375,9417322225891,0), (34020000,8009848577162,1), (34994075,2963234085391,1), (35210700,10387670523662,1), 
  (35550900,2878120600787,0), (37081800,9210891295037,1), (38055875,9296004779641,1), (38272500,124214570912,0), (38396075,7451979596641,0), (39586775,997891456141,0), 
  (39803400,6456985265162,0), (39926975,10618364943766,1), (40143600,10411934012912,0), (41117675,4164276803266,0), (41457875,2320251620266,0), (41674500,5280206036537,1), 
  (42648575,7330662150391,0), (42865200,7658027983037,1), (43205400,148478060162,1), (44736300,6481248754412,0), (45710375,2198934174016,1), (45927000,8859070700912,0), 
  (46050575,354908991016,1), (47241275,5365319521141,0), (47457900,3727342724537,0), (47581475,3521294338141,1), (47798100,7682291472287,1), (48772175,8531704868266,0), 
  (49112375,6687679685266,0), (49329000,2550563495912,0), (50303075,233591544766,0), (50519700,4928385442412,0), (50859900,8883334190162,1), (52390800,3751606213787,1), 
  (53364875,6566362239016,0), (53581500,6129428160287,1), (53705075,4722337056016,0), (54895775,9732747586141,1), (55112400,997700183912,0), (55235975,7888722403141,1), 
  (55452600,4952648931662,1), (56426675,1434634262641,1), (56766875,11055107750266,1), (56983500,11285419625912,1), (57957575,4601019609766,1), (58174200,2198742901787,1), 
  (58514400,6153691649537,1), (60045300,1021963673162,0), (61019375,10933790304016,1), (61236000,3399785619662,1), (61359575,9089765121016,1), (62550275,2635676980516,0), 
  (62766900,9732556313912,0), (62890475,791651797516,0), (63107100,2223006391037,0), (64081175,5802062327641,0), (64421375,3958037144641,1), (64638000,8555777085287,1), 
  (65612075,8968447674766,1), (65828700,10933599031787,0), (66168900,3424049108912,1), (67699800,9756819803162,0), (68673875,3836719698391,0), (68890500,670143079037,0), 
  (69014075,1992694515391,0), (70204775,7003105045516,1), (70421400,7002913773287,0), (70544975,5159079862516,0), (70761600,10957862521037,0), (71735675,10169490392641,0), 
  (72075875,8325465209641,0), (72292500,5826134544662,0), (73266575,1871377069141,1), (73483200,8203956491162,0), (73823400,694406568287,0), (75354300,7027177262537,1), 
  (76328375,8204147763391,0), (76545000,9404999209037,1), (76668575,6360122580391,0), (77859275,11370533110516,1), (78075900,4273271232662,1), (78199475,9526507927516,1), 
  (78416100,8228219980412,1), (79390175,3072419787016,1), (79730375,1228394604016,1), (79947000,3096492004037,1), (80921075,6238805134141,0), (81137700,5474313950537,0), 
  (81477900,9429262698287,0), (83008800,4297534721912,0), (83982875,1107077157766,0), (84199500,6675356668412,0), (84323075,10727550645391,1), (85513775,4273462504891,0), 
  (85730400,1543628692037,0), (85853975,2429437321891,0), (86070600,5498577439787,1), (87044675,7439847852016,0), (87384875,5595822669016,1), (87601500,366849463412,0), 
  (88575575,10606233199141,1), (88792200,2744671409912,1), (89132400,6699620157662,1), (90663300,1567892181287,0), (91637375,5474505222766,0), (91854000,3945714127787,1), 
  (91977575,3630480039766,0), (93168275,8640890569891,1), (93384900,10278484822037,0), (93508475,6796865386891,0), (93725100,2768934899162,1), (94699175,342777246391,1), 
  (95039375,9963250734016,1), (95256000,9101705593412,1), (96230075,3509162593516,1), (96446700,15028869287,0), (96786900,3969977617037,1), (98317800,10302748311287,0), 
  (99291875,9841933287766,1), (99508500,1216071587162,1), (99632075,7997908104766,1), (100822775,1543819964266,0), (101039400,7548842281412,1), (101162975,11164293451891,1), 
  (101379600,39292358537,0), (102353675,4710205311391,0), (102693875,2866180128391,1), (102910500,6372063052787,0), (103884575,7876590658516,1), (104101200,8749884999287,1), 
  (104441400,1240335076412,0), (105972300,7573105770662,0), (106946375,2744862682141,0), (107163000,9950927717162,1), (107286575,900837499141,0), (108477275,5911248029266,1), 
  (108693900,4819199740787,1), (108817475,4067222846266,0), (109034100,8774148488537,0), (110008175,9077633376391,1), (110348375,7233608193391,0), (110565000,3642420512162,1), 
  (111539075,779520052891,1), (111755700,6020242458662,0), (112095900,9975191206412,1), (113626800,4843463230037,0), (114600875,7112290747141,0), (114817500,7221285176537,0), 
  (114941075,5268265564141,0), (116131775,10278676094266,1), (116348400,2089557200162,1), (116471975,8434650911266,1), (116688600,6044505947912,0), (117662675,1980562770766,1), 
  (118002875,136537587766,1), (118219500,912777971537,1), (119193575,5146948117891,1), (119410200,3290599918037,0), (119750400,7245548665787,0), (121281300,2113820689412,0), 
  (122255375,15220141516,1), (122472000,4491642635912,1), (122595575,9635693629141,0), (123786275,3181605488641,1), (124002900,10824413330162,0), (124126475,1337580305641,0), 
  (124343100,3314863407287,0), (125317175,6347990835766,0), (125657375,4503965652766,1), (125874000,9647634101537,1), (126848075,9514376182891,1), (127064700,560957377412,0), 
  (127404900,4515906125162,1), (128935800,10848676819412,1), (129909875,4382648206516,0), (130126500,1762000095287,0), (130250075,2538623023516,1), (131440775,7549033553641,0), 
  (131657400,8094770789537,0), (131780975,5705008370641,0), (131997600,585220866662,1), (132971675,10715418900766,1), (133311875,8871393717766,1), (133528500,6917991560912,1), 
  (134502575,2417305577266,0), (134719200,9295813507412,1), (135059400,1786263584537,0), (136590300,8119034278787,0), (137564375,8750076271516,0), (137781000,10496856225287,0), 
  (137904575,6906051088516,0), (139095275,451962948016,0), (139311900,5365128248912,0), (139435475,10072436435641,1), (139652100,9320076996662,0), (140626175,3618348295141,0), 
  (140966375,1774323112141,0), (141183000,4188349020287,1), (142157075,6784733642266,0), (142373700,6566170966787,0), (142713900,10521119714537,1), (144244800,5389391738162,1), 
  (145218875,1653005665891,0), (145435500,7767213684662,1), (145559075,11273479153516,1), (146749775,4819391013016,1), (146966400,2635485708287,0), (147089975,2975365830016,1), 
  (147306600,6590434456037,1), (148280675,7985776360141,1), (148620875,6141751177141,1), (148837500,1458706479662,0), (149811575,11152161707266,1), (150028200,3836528426162,1), 
  (150368400,7791477173912,1), (151899300,2659749197537,0), (152873375,6020433730891,0), (153090000,5037571144037,1), (153213575,4176408547891,1), (154404275,9186819078016,1), 
  (154620900,11370341838287,1), (154744475,7342793895016,0), (154961100,3860791915412,1), (155935175,888705754516,1), (156275375,10509179242141,0), (156492000,10193562609662,1), 
  (157466075,4055091101641,0), (157682700,1106885885537,0), (158022900,5061834633287,1), (159553800,11394605327537,0), (160527875,10387861795891,0), (160744500,2307928603412,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (11464498670625, 1785428789939, [
  (123575,4556717256352,0), (680400,7111264680314,0), (3061800,8554942290689,1), (3742200,2416279510439,0), (5273100,5801036260814,0), (6123600,3859957120814,1), 
  (6804000,9185793011189,0), (7654500,7244713871189,0), (7778075,7286359796977,0), (8334900,1106051090939,0), (10716300,2549728701314,0), (11396700,7875564591689,0), 
  (12927600,11260321342064,1), (13778100,9319242202064,1), (14458500,3180579421814,1), (15309000,1239500281814,1), (15989400,6565336172189,0), (18370800,8009013782564,1), 
  (19051200,1870351002314,1), (20582100,5255107752689,1), (21432600,3314028612689,1), (22113000,8639864503064,1), (22963500,6698785363064,1), (23087075,1281146207602,0), 
  (23643900,560122582814,0), (26025300,2003800193189,0), (26705700,7329636083564,1), (28236600,10714392833939,1), (29087100,8773313693939,1), (29767500,2634650913689,0), 
  (30618000,693571773689,1), (30741575,4010788748227,1), (31298400,6019407664064,0), (33679800,7463085274439,1), (34360200,1324422494189,0), (35891100,4709179244564,1), 
  (36741600,2768100104564,0), (37422000,8093935994939,1), (38272500,6152856854939,0), (38952900,14194074689,1), (41334300,1457871685064,1), (42014700,6783707575439,0), 
  (43545600,10168464325814,0), (44396100,8227385185814,0), (45076500,2088722405564,1), (45927000,147643265564,1), (46050575,9470073829477,1), (46607400,5473479155939,1), 
  (48988800,6917156766314,1), (49669200,778493986064,1), (51200100,4163250736439,0), (52050600,2222171596439,1), (52731000,7548007486814,1), (53581500,5606928346814,1), 
  (53705075,735217699477,1), (54261900,10932764237189,0), (56643300,911943176939,1), (57323700,6237779067314,1), (58854600,9622535817689,1), (59705100,7681456677689,1), 
  (60385500,1542793897439,1), (61236000,11066213428064,0), (61916400,4927550647814,1), (64297800,6371228258189,0), (64978200,232565477939,0), (66509100,3617322228314,0), 
  (67359600,1676243088314,0), (68040000,7002078978689,0), (68890500,5060999838689,1), (69014075,6194502780727,0), (69570900,10386835729064,0), (71952300,366014668814,0), 
  (72632700,5691850559189,1), (74163600,9076607309564,0), (75014100,7135528169564,1), (75694500,996865389314,1), (76545000,10520284919939,1), (76668575,8924145321352,0), 
  (77225400,4381622139689,0), (79606800,5825299750064,1), (80287200,11151135640439,0), (81818100,3071393720189,1), (82668600,1130314580189,0), (83349000,6456150470564,0), 
  (84199500,4515071330564,1), (84879900,9840907220939,1), (87261300,11284584831314,0), (87941700,5145922051064,0), (89472600,8530678801439,0), (90323100,6589599661439,1), 
  (91003500,450936881189,0), (91854000,9974356411814,1), (91977575,2918931731977,1), (92534400,3835693631564,0), (94915800,5279371241939,0), (95596200,10605207132314,0), 
  (97127100,2525465212064,0), (97977600,584386072064,0), (98658000,5910221962439,0), (99508500,3969142822439,0), (99632075,5648574272602,1), (100188900,9294978712814,0), 
  (102570300,10738656323189,0), (103250700,4599993542939,1), (104781600,7984750293314,1), (105632100,6043671153314,1), (106312500,11369507043689,1), (107163000,9428427903689,0), 
  (107843400,3289765123439,0), (110224800,4733442733814,1), (110905200,10059278624189,1), (112436100,1979536703939,1), (113286600,38457563939,0), (113967000,5364293454314,0), 
  (114817500,3423214314314,0), (114941075,11107859353852,1), (115497900,8749050204689,0), (117879300,10192727815064,0), (118559700,4054065034814,0), (120090600,7438821785189,1), 
  (120941100,5497742645189,1), (121621500,10823578535564,1), (122472000,8882499395564,0), (122595575,2373003223852,1), (123152400,2743836615314,0), (125533800,4187514225689,1), 
  (126214200,9513350116064,0), (127745100,1433608195814,0), (128595600,10957027726439,1), (129276000,4818364946189,0), (130126500,2877285806189,1), (130806900,8203121696564,0), 
  (133188300,9646799306939,0), (133868700,3508136526689,0), (135399600,6892893277064,1), (136250100,4951814137064,0), (136930500,10277650027439,1), (137781000,8336570887439,1), 
  (137904575,7832288305102,1), (138461400,2197908107189,0), (140842800,3641585717564,1), (141523200,8967421607939,0), (143054100,887679687689,1), (143904600,10411099218314,1), 
  (144585000,4272436438064,0), (145435500,2331357298064,1), (145559075,10561930845727,0), (146115900,7657193188439,0), (148497300,9100870798814,0), (149177700,2962208018564,1), 
  (150708600,6346964768939,1), (151559100,4405885628939,1), (152239500,9731721519314,1), (153090000,7790642379314,1), (153770400,1651979599064,0), (156151800,3095657209439,0), 
  (156832200,8421493099814,1), (158363100,341751179564,1), (159213600,9865170710189,1), (159894000,3726507929939,1), (160744500,1785428789939,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (64965492466875, 8201611397948, [
  (123575,1305634730839,1), (453600,23532092689073,1), (917375,28254283457839,1), (1144175,26673112741714,0), (1474200,9301556243948,1), (1937975,53621761468714,0), 
  (2164775,52040590752589,1), (2494800,60036512265698,1), (2958575,14023747012714,1), (3061800,30475494529448,1), (4082400,16244958084323,0), (4536000,31575439375448,1), 
  (4999775,64758703034464,0), (5103000,2014421639198,0), (5226575,63177532318339,0), (5556600,17344902930323,1), (6020375,25160688578464,1), (6247175,23579517862339,1), 
  (6577200,3114366485198,1), (7040975,50528166589339,1), (7267775,48946995873214,1), (7597800,53849322506948,1), (8061575,10930152133339,1), (8164800,24288304770698,1), 
  (9185400,10057768325573,0), (9639000,25388249616698,1), (10102775,61665108155089,1), (10206000,60792724347323,1), (10329575,60083937438964,0), (10659600,11157713171573,1), 
  (11123375,22067093699089,0), (11350175,20485922982964,0), (11680200,61892669193323,1), (12143975,47434571709964,1), (12370775,45853400993839,0), (12700800,47662132748198,0), 
  (13164575,7836557253964,0), (13267800,18101115011948,0), (14288400,3870578566823,1), (14742000,19201059857948,0), (15205775,58571513275714,1), (15309000,54605534588573,0), 
  (15432575,56990342559589,0), (15762600,4970523412823,0), (16226375,18973498819714,0), (16453175,17392328103589,0), (16783200,55705479434573,0), (17246975,44340976830589,0), 
  (17473775,42759806114464,0), (17803800,41474942989448,1), (18267575,4742962374589,0), (18370800,11913925253198,1), (19391400,62648881274948,1), (19845000,13013870099198,1), 
  (20308775,55477918396339,0), (20412000,48418344829823,0), (20535575,53896747680214,1), (20865600,63748826120948,0), (21329375,15879903940339,0), (21556175,14298733224214,1), 
  (21886200,49518289675823,0), (22349975,41247381951214,0), (22576775,39666211235089,0), (22906800,35287753230698,0), (23370575,1649367495214,0), (23473800,5726735494448,1), 
  (24494400,56461691516198,1), (24948000,6826680340448,0), (25411775,52384323516964,1), (25515000,42231155071073,0), (25638575,50803152800839,1), (25968600,57561636362198,0), 
  (26432375,12786309060964,0), (26659175,11205138344839,0), (26989200,43331099917073,0), (27452975,38153787071839,0), (27679775,36572616355714,0), (28009800,29100563471948,1), 
  (28473575,63521265082714,0), (28576800,64505038202573,0), (29597400,50274501757448,1), (30051000,639490581698,0), (30514775,49290728637589,1), (30618000,36043965312323,0), 
  (30741575,47709557921464,1), (31071600,51374446603448,1), (31535375,9692714181589,1), (31762175,8111543465464,1), (32092200,37143910158323,0), (32555975,35060192192464,1), 
  (32782775,33479021476339,1), (33112800,22913373713198,0), (33576575,60427670203339,0), (33679800,58317848443823,0), (34700400,44087311998698,0), (35154000,59417793289823,1), 
  (35617775,46197133758214,0), (35721000,29856775553573,1), (35844575,44615963042089,1), (36174600,45187256844698,0), (36638375,6599119302214,0), (36865175,5017948586089,0), 
  (37195200,30956720399573,0), (37658975,31966597313089,1), (37885775,30385426596964,1), (38215800,16726183954448,1), (38679575,57334075323964,1), (38782800,52130658685073,0), 
  (39803400,37900122239948,0), (40257000,53230603531073,0), (40720775,43103538878839,1), (40824000,23669585794823,0), (40947575,41522368162714,0), (41277600,39000067085948,0), 
  (41741375,3505524422839,0), (41968175,1924353706714,0), (42298200,24769530640823,0), (42761975,28873002433714,1), (42988775,27291831717589,1), (43318800,10538994195698,0), 
  (43782575,54240480444589,1), (43885800,45943468926323,1), (44906400,31712932481198,1), (45360000,47043413772323,1), (45823775,40009943999464,0), (45927000,17482396036073,0), 
  (46050575,38428773283339,0), (46380600,32812877327198,1), (46844375,411929543464,0), (47071175,63796251294214,1), (47401200,18582340882073,0), (47864975,25779407554339,1), 
  (48091775,24198236838214,1), (48421800,4351804436948,0), (48885575,51146885565214,1), (48988800,39756279167573,1), (50009400,25525742722448,1), (50463000,40856224013573,0), 
  (50926775,36916349120089,1), (51030000,11295206277323,0), (51153575,35335178403964,0), (51483600,26625687568448,0), (51947375,62283827130964,1), (52174175,60702656414839,0), 
  (52504200,12395151123323,1), (52967975,22685812674964,1), (53194775,21104641958839,0), (53524800,63130107145073,1), (53988575,48053290685839,0), (54091800,33569089408823,1), 
  (55112400,19338552963698,1), (55566000,34669034254823,0), (56029775,33822754240714,1), (56133000,5108016518573,1), (56256575,32241583524589,1), (56586600,20438497809698,1), 
  (57050375,59190232251589,0), (57277175,57609061535464,0), (57607200,6207961364573,0), (58070975,19592217795589,1), (58297775,18011047079464,1), (58627800,56942917386323,0), 
  (59091575,44959695806464,0), (59194800,27381899650073,0), (60215400,13151363204948,1), (60669000,28481844496073,1), (61132775,30729159361339,1), (61236000,63886319226698,0), 
  (61359575,29147988645214,0), (61689600,14251308050948,0), (62153375,56096637372214,0), (62380175,54515466656089,1), (62710200,20771605823,1), (63173975,16498622916214,1), 
  (63400775,14917452200089,1), (63730800,50755727627573,0), (64194575,41866100927089,1), (64297800,21194709891323,0), (65318400,6964173446198,1), (65772000,22294654737323,0), 
  (66235775,27635564481964,0), (66339000,57699129467948,0), (66462575,26054393765839,1), (66792600,8064118292198,0), (67256375,53003042492839,0), (67483175,51421871776714,1), 
  (67813200,58799074313948,0), (68276975,13405028036839,0), (68503775,11823857320714,1), (68833800,44568537868823,0), (69297575,38772506047714,1), (69400800,15007520132573,1), 
  (70421400,776983687448,0), (70875000,16107464978573,1), (71338775,24541969602589,0), (71442000,51511939709198,0), (71565575,22960798886464,0), (71895600,1876928533448,1), 
  (72359375,49909447613464,0), (72586175,48328276897339,1), (72916200,52611884555198,1), (73379975,10311433157464,0), (73606775,8730262441339,1), (73936800,38381348110073,0), 
  (74400575,35678911168339,0), (74503800,8820330373823,1), (75524400,59555286395573,0), (75978000,9920275219823,1), (76441775,21448374723214,0), (76545000,45324749950448,0), 
  (76668575,19867204007089,0), (76998600,60655231241573,0), (77462375,46815852734089,1), (77689175,45234682017964,0), (78019200,46424694796448,0), (78482975,7217838278089,1), 
  (78709775,5636667561964,0), (79039800,32194158351323,0), (79503575,32585316288964,1), (79606800,2633140615073,1), (80627400,53368096636823,1), (81081000,3733085461073,1), 
  (81544775,18354779843839,0), (81648000,39137560191698,1), (81771575,16773609127714,0), (82101600,54468041482823,1), (82565375,43722257854714,1), (82792175,42141087138589,0), 
  (83122200,40237505037698,1), (83585975,4124243398714,0), (83812775,2543072682589,0), (84142800,26006968592573,0), (84606575,29491721409589,0), (84709800,61411443323198,1), 
  (85730400,47180906878073,1), (86184000,62511388169198,1), (86647775,15261184964464,1), (86751000,32950370432948,1), (86874575,13680014248339,1), (87204600,48280851724073,1), 
  (87668375,40628662975339,1), (87895175,39047492259214,1), (88225200,34050315278948,0), (88688975,1030648519339,0), (88915775,64414970270089,1), (89245800,19819778833823,1), 
  (89709575,26398126530214,0), (89812800,55224253564448,0), (90833400,40993717119323,0), (91287000,56324198410448,1), (91750775,12167590085089,0), (91854000,26763180674198,1), 
  (91977575,10586419368964,0), (92307600,42093661965323,1), (92771375,37535068095964,0), (92998175,35953897379839,0), (93328200,27863125520198,0), (93791975,62902546106839,0), 
  (94018775,61321375390714,0), (94348800,13632589075073,0), (94812575,23304531650839,1), (94915800,49037063805698,1), (95936400,34806527360573,1), (96390000,50137008651698,1), 
  (96853775,9073995205714,0), (96957000,20575990915448,0), (97080575,7492824489589,1), (97410600,35906472206573,0), (97874375,34441473216589,1), (98101175,32860302500464,1), 
  (98431200,21675935761448,0), (98894975,59808951227464,1), (99121775,58227780511339,1), (99451800,7445399316323,0), (99915575,20210936771464,1), (100018800,42849874046948,0), 
  (101039400,28619337601823,1), (101493000,43949818892948,0), (101956775,5980400326339,0), (102060000,14388801156698,1), (102183575,4399229610214,1), (102513600,29719282447823,0), 
  (102977375,31347878337214,0), (103204175,29766707621089,1), (103534200,15488746002698,0), (103997975,56715356348089,0), (104224775,55134185631964,0), (104554800,1258209557573,1), 
  (105018575,17117341892089,0), (105121800,36662684288198,1), (106142400,22432147843073,0), (106596000,37762629134198,0), (107059775,2886805446964,0), (107163000,8201611397948,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 130760834779397, [
  (123575,114723063073621,1), (1360800,27022286491022,0), (3185375,168551613974746,0), (3865775,28927365085621,1), (4422600,134679388293272,1), (6927575,82755915986746,1), 
  (7484400,47440012694897,1), (9185400,63939185384897,0), (9308975,81312238376371,0), (9989375,136584466887871,0), (12247200,171596287187147,0), (13051175,190413017788996,0), 
  (13608000,67857738898772,0), (15309000,84356911588772,1), (15432575,188969340178621,1), (16669800,175514840701022,1), (18494375,47901413679121,1), (19174775,103173642190621,0), 
  (19731600,88275465102647,1), (22236575,157002193091746,1), (22793400,1036089504272,0), (24494400,17535262194272,0), (24617975,155558515481371,1), (25298375,15934266592246,1), 
  (27556200,125192363996522,0), (28360175,69762817493371,1), (28917000,21453815708147,0), (30618000,37952988398147,1), (30741575,68319139882996,0), (31978800,129110917510397,0), 
  (33803375,122147690784121,0), (34483775,177419919295621,1), (35040600,41871541912022,0), (37545575,36351992796121,0), (38102400,149528643714272,1), (39803400,166027816404272,0), 
  (39926975,34908315185746,1), (40607375,90180543697246,0), (42865200,78788440805897,0), (43669175,144009094598371,1), (44226000,169946369918147,1), (45927000,186445542608147,1), 
  (46050575,142565416987996,0), (47287800,82706994319772,0), (49112375,1497490488496,1), (49792775,56769718999996,0), (50349600,190364096122022,1), (52854575,110598269901121,0), 
  (53411400,103124720523647,1), (55112400,119623893213647,0), (55235975,109154592290746,1), (55916375,164426820802246,0), (58174200,32384517615272,0), (58978175,23358894302746,0), 
  (59535000,123542446727522,1), (61236000,140041619417522,1), (61359575,21915216692371,1), (62596800,36303071129147,1), (64421375,75743767593496,1), (65101775,131015996104996,0), 
  (65658600,143960172931397,1), (68163575,184844547006121,0), (68720400,56720797333022,0), (70421400,73219970023022,0), (70544975,183400869395746,0), (71225375,43776620506621,0), 
  (73483200,180877071825272,1), (74287175,97605171407746,0), (74844000,77138523536897,1), (76545000,93637696226897,0), (76668575,96161493797371,0), (77905800,184795625339147,1), 
  (79730375,149990044698496,1), (80410775,10365795809371,0), (80967600,97556249740772,1), (83472575,64194346710496,0), (84029400,10316874142397,1), (85730400,26816046832397,0), 
  (85853975,62750669100121,0), (86534375,118022897611621,0), (88792200,134473148634647,1), (89596175,171851448512746,1), (90153000,30734600346272,1), (91854000,47233773036272,1), 
  (91977575,170407770902371,1), (93214800,138391702148522,1), (95039375,29339844402871,0), (95719775,84612072914371,0), (96276600,51152326550147,0), (98781575,138440623815496,0), 
  (99338400,158809428352397,1), (101039400,175308601042397,0), (101162975,136996946205121,1), (101843375,192269174716621,1), (104101200,88069225444022,0), (104905175,51201248217121,0), 
  (105462000,179227154556272,1), (107163000,829849845647,0), (107286575,49757570606746,0), (108523800,91987778957897,1), (110348375,103586121507871,0), (111028775,158858350019371,1), 
  (111585600,4748403359522,1), (114090575,17790423519871,1), (114647400,112405505161772,1), (116348400,128904677851772,0), (116471975,16346745909496,0), (117152375,71618974420996,0), 
  (119410200,41665302253397,1), (120214175,125447525322121,0), (120771000,132823231365647,1), (122472000,149322404055647,1), (122595575,124003847711746,1), (123832800,45583855767272,0), 
  (125657375,177832398612871,1), (126337775,38208149723746,0), (126894600,153240957569522,0), (129399575,92036700624871,1), (129956400,66001581971147,0), (131657400,82500754661147,0), 
  (131780975,90593023014496,0), (132461375,145865251525996,1), (134719200,190157856463397,0), (135523175,4797325026496,0), (136080000,86419308175022,0), (137781000,102918480865022,1), 
  (137904575,3353647416121,0), (139141800,194076409977272,1), (140966375,57182198317246,1), (141646775,112454426828746,0), (142203600,106837034378897,1), (144708575,166282977729871,1), 
  (145265400,19597658780522,1), (146966400,36096831470522,1), (147089975,164839300119496,1), (147770375,25215051230371,1), (150028200,143753933272772,0), (150832175,79043602131496,0), 
  (151389000,40015384984397,0), (153090000,56514557674397,0), (153213575,77599924521121,0), (154450800,147672486786647,0), (156275375,131428475422246,0), (156955775,186700703933746,0), 
  (157512600,60433111188272,1), (160017575,45632777434246,1), (160574400,168090212990522,0), (162275400,184589385680522,0), (162398975,44189099823871,1), (163079375,99461328335371,1), 
  (165337200,97350010082147,0), (166141175,153289879236496,1), (166698000,188507939194397,1), (168399000,10110634483772,0), (168522575,151846201626121,1), (169759800,101268563596022,1), 
  (171584375,10778275126621,1), (172264775,66050503638121,1), (172821600,14029187997647,0), (175326575,119879054539246,1), (175883400,121686289799897,1), (177584400,138185462489897,1), 
  (177707975,118435376928871,0), (178388375,173707605440371,1), (180646200,50946086891522,0), (181450175,32639678940871,1), (182007000,142104016003772,0), (183708000,158603188693772,1), 
  (183831575,31196001330496,0), (185068800,54864640405397,1), (186893375,85024552231621,0), (187573775,140296780743121,1), (188130600,162521742207647,0), (190635575,194125331644246,0), 
  (191192400,75282366609272,0), (192893400,91781539299272,0), (193016975,192681654033871,1), (193697375,53057405144746,1), (195955200,4542163700897,1), (196759175,106885956045871,0), 
  (197316000,95700092813147,1), (199017000,112199265503147,0), (199140575,105442278435496,0), (200377800,8460717214772,0), (202202375,159270829336621,0), (202882775,19646580447496,1), 
  (203439600,116117819017022,1), (205944575,73475131348621,1), (206501400,28878443418647,0), (208202400,45377616108647,1), (208325975,72031453738246,0), (209006375,127303682249746,0), 
  (211264200,153034717910897,1), (212068175,181132233150871,0), (212625000,49296169622522,0), (214326000,65795342312522,0), (214449575,179688555540496,0), (215686800,156953271424772,0), 
  (217511375,38620629040996,0), (218191775,93892857552496,1), (218748600,69713895826397,0), (221253575,147721408453621,0), (221810400,177370997628647,0), (223511400,193870170318647,1), 
  (223634975,146277730843246,0), (224315375,6653481954121,1), (226573200,106630794720272,0), (227377175,60482032855246,1), (227934000,2892246431897,0), (229635000,19391419121897,0), 
  (229758575,59038355244871,0), (230995800,110549348234147,1), (232820375,112866906145996,0), (233500775,168139134657496,0), (234057600,23309972635772,0), (236562575,27071208157996,0), 
  (237119400,130967074438022,1), (238820400,147466247128022,1), (238943975,25627530547621,1), (239624375,80899759059121,1), (241882200,60226871529647,0), (242686175,134728309960246,0), 
  (243243000,151384800641897,0), (244944000,167883973331897,0), (245067575,133284632349871,0), (246304800,64145425043522,1), (248129375,187113183250996,0), (248809775,47488934361871,0), 
  (249366600,171802526845772,1), (251871575,101317485262996,1), (252428400,84563151247397,1), (254129400,101062323937397,1), (254252975,99873807652621,0), (254933375,155146036164121,1), 
  (257191200,13822948339022,0), (257995175,14078109664621,1), (258552000,104980877451272,1), (260253000,121480050141272,1), (260376575,12634432054246,0), (261613800,17741501852897,0), 
  (263438375,66462982955371,1), (264118775,121735211466871,1), (264675600,125398603655147,1), (267180575,175563762367996,0), (267737400,38159228056772,1), (269438400,54658400746772,0), 
  (269561975,174120084757621,0), (270242375,34495835868496,0), (272500200,162315502549022,0), (273304175,88324386769621,1), (273861000,58576954260647,1), (275562000,75076126950647,1), 
  (275685575,86880709159246,0), (276922800,166234056062897,1), (278747375,140709260060371,1), (279427775,1085011171246,1), (279984600,78994680464522,1), (282489575,54913562072371,0), 
  (283046400,186651782266772,1), (284747400,8254477556147,0), (284870975,53469884461996,1), (285551375,108742112973496,1), (287809200,115911579358397,0), (288613175,162570663874621,0), 
  (289170000,12173031070022,0), (290871000,28672203760022,1), (290994575,161126986264246,0), (292231800,119830132872272,0), (294056375,20059059764746,1), (294736775,75331288276246,0), 
  (295293600,32590757273897,0), (297798575,129159839177371,1), (298355400,140247859076147,0), (300056400,156747031766147,1), (300179975,127716161566996,1), (300860375,182988390078496,1), 
  (303118200,69507656167772,1), (303922175,41920463578996,0), (304479000,160665585280022,1), (306180000,177164757970022,1), (306303575,40476785968621,1), (307540800,73426209681647,0), 
  (309365375,94305336869746,1), (310045775,149577565381246,1), (310602600,181083311483897,0), (313107575,8509638881746,0), (313664400,93843935885522,1), (315365400,110343108575522,1), 
  (315488975,7065961271371,1), (316169375,62338189782871,1), (318427200,23103732977147,0), (319231175,116166740683996,1), (319788000,114261662089397,1), (321489000,130760834779397,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (194896477400625, 1, [
  (123575,193691772387068,0), (2504975,30556202414693,0), (8628575,167911815058943,1), (9308975,9932236552193,0), (11690375,41693143980443,0), (12370775,78610042874318,1), 
  (14752175,110370950302568,0), (15432575,147287849196443,0), (17813975,179048756624693,0), (23937575,121507891868318,0), (24617975,158424790762193,0), (26999375,190185698190443,0), 
  (27679775,32206119683693,1), (30061175,63967027111943,0), (30741575,100883926005818,0), (33122975,132644833434068,0), (39246575,75103968677693,0), (39926975,112020867571568,1), 
  (42308375,143781774999818,1), (42988775,180698673893693,0), (45370175,17563103921318,1), (46050575,54480002815193,0), (48431975,86240910243443,0), (54555575,28700045487068,1), 
  (55235975,65616944380943,1), (57617375,97377851809193,1), (58297775,134294750703068,0), (60679175,166055658131318,0), (61359575,8076079624568,1), (63740975,39836987052818,0), 
  (69864575,177192599697068,1), (70544975,19213021190318,0), (72926375,50973928618568,1), (73606775,87890827512443,1), (75988175,119651734940693,1), (76668575,156568633834568,1), 
  (79049975,188329541262818,0), (85173575,130788676506443,0), (85853975,167705575400318,1), (88235375,4570005427943,0), (88915775,41486904321818,0), (91297175,73247811750068,0), 
  (91977575,110164710643943,0), (94358975,141925618072193,0), (100482575,84384753315818,1), (101162975,121301652209693,1), (103544375,153062559637943,0), (104224775,189979458531818,0), 
  (106606175,26843888559443,1), (107286575,63760787453318,0), (109667975,95521694881568,0), (115791575,37980830125193,0), (116471975,74897729019068,1), (118853375,106658636447318,0), 
  (119533775,143575535341193,0), (121915175,175336442769443,0), (122595575,17356864262693,1), (124976975,49117771690943,1), (131100575,186473384335193,0), (131780975,28493805828443,1), 
  (134162375,60254713256693,1), (134842775,97171612150568,1), (137224175,128932519578818,1), (137904575,165849418472693,1), (140285975,2713848500318,0), (146409575,140069461144568,0), 
  (147089975,176986360038443,0), (149471375,13850790066068,0), (150151775,50767688959943,1), (152533175,82528596388193,0), (153213575,119445495282068,1), (155594975,151206402710318,0), 
  (161718575,93665537953943,1), (162398975,130582436847818,1), (164780375,162343344276068,0), (165460775,4363765769318,0), (167842175,36124673197568,0), (168522575,73041572091443,1), 
  (170903975,104802479519693,0), (177027575,47261614763318,1), (177707975,84178513657193,1), (180089375,115939421085443,0), (180769775,152856319979318,0), (183151175,184617227407568,1), 
  (183831575,26637648900818,1), (186212975,58398556329068,0), (192336575,857691572693,0), (193016975,37774590466568,0), (195398375,69535497894818,0), (196078775,106452396788693,1), 
  (198460175,138213304216943,0), (199140575,175130203110818,1), (201521975,11994633138443,0), (207645575,149350245782693,0), (208325975,186267144676568,0), (210707375,23131574704193,1), 
  (211387775,60048473598068,0), (213769175,91809381026318,0), (214449575,128726279920193,1), (216830975,160487187348443,0), (222954575,102946322592068,0), (223634975,139863221485943,0), 
  (226016375,171624128914193,1), (226696775,13644550407443,0), (229078175,45405457835693,1), (229758575,82322356729568,1), (232139975,114083264157818,0), (238263575,56542399401443,0), 
  (238943975,93459298295318,1), (241325375,125220205723568,1), (242005775,162137104617443,0), (244387175,193898012045693,1), (245067575,35918433538943,0), (247448975,67679340967193,1), 
  (253572575,10138476210818,0), (254252975,47055375104693,0), (256634375,78816282532943,1), (257314775,115733181426818,0), (259696175,147494088855068,0), (260376575,184410987748943,0), 
  (262757975,21275417776568,0), (268881575,158631030420818,0), (269561975,651451914068,0), (271943375,32412359342318,1), (272623775,69329258236193,1), (275005175,101090165664443,1), 
  (275685575,138007064558318,0), (278066975,169767971986568,1), (284190575,112227107230193,0), (284870975,149144006124068,1), (287252375,180904913552318,0), (287932775,22925335045568,0), 
  (290314175,54686242473818,1), (290994575,91603141367693,1), (293375975,123364048795943,0), (299499575,65823184039568,0), (300179975,102740082933443,1), (302561375,134500990361693,0), 
  (303241775,171417889255568,1), (305623175,8282319283193,0), (306303575,45199218177068,0), (308684975,76960125605318,0), (314808575,19419260848943,0), (315488975,56336159742818,0), 
  (317870375,88097067171068,0), (318550775,125013966064943,0), (320932175,156774873493193,0), (321489000,1,1)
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

set_option maxRecDepth 4096 in
private def list21 : List ℕ := [38, 2663, 3608, 4553, 5498, 7388, 8333, 8543, 9278, 10223, 12113, 12323, 13058, 13268, 14213, 17048, 17993, 19673, 21563, 21773, 23453, 23663, 26288, 27233, 28178, 31958, 32903, 33113, 35738, 35948, 36683, 36893, 37628, 37838, 38573, 40463, 40673, 45188, 46133, 46343, 47288, 48023, 50123, 50858, 52013, 54848, 55793, 56528, 56738, 59363, 60308, 60518, 61253, 61463, 62198, 65033, 65978, 66923, 69023, 69758, 71648, 74483, 74693, 75638, 78473, 80153, 81098, 82988, 83198, 84878, 85088, 85823, 87713, 87923, 88658, 89813, 94328, 94538, 99053, 99998, 102098, 103043, 103988, 106823, 108713, 113228, 114173, 116063, 117008, 117953, 118163, 121733, 121943, 123623, 125723, 126668, 127613, 128348, 130238, 130448, 131393, 133073, 140633, 140843, 141578, 141788, 142523, 144623, 146303, 149138, 150293, 151028, 151973, 153863, 154808, 156698, 158798, 163313, 163523, 164468, 165413, 168038, 169193, 169928, 170138, 172763, 172973, 174653, 175598, 177488, 178433, 178643, 179588, 183158, 183368, 188093, 188828, 189773, 191663, 191873, 192608, 192818, 194498, 196388, 196598, 197333, 197543]
set_option maxRecDepth 4096 in
private def listSurvA : List ℕ := [773, 2873, 3818, 4763, 7598, 9488, 14003, 14948, 16838, 17783, 18728, 18938, 22508, 22718, 24398, 26498, 27443, 28388, 29123, 31013, 31223, 32168, 33848, 41408, 41618, 42353, 42563, 43298, 45398, 47078, 49913, 51068, 51803, 52748, 54638, 55583, 57473, 59573, 64088, 64298, 65243, 66188, 68813, 69968, 70703, 70913, 73538, 73748, 75428, 76373, 78263, 79208, 79418, 80363, 83933, 84143, 88868, 89603, 90548, 92438, 92648, 93383, 93593, 95273, 97163, 97373, 98108, 98318, 99263, 101888, 102833, 103778, 104723]
set_option maxRecDepth 4096 in
private def listSurvB : List ℕ := [106613, 107558, 107768, 108503, 109448, 111338, 111548, 112283, 112493, 113438, 116273, 117218, 118898, 120788, 120998, 122678, 122888, 125513, 126458, 127403, 131183, 132128, 132338, 134963, 135173, 135908, 136118, 136853, 137063, 137798, 139688, 139898, 144413, 145358, 145568, 146513, 147248, 149348, 150083, 151238, 154073, 155018, 155753, 155963, 158588, 159533, 159743, 160478, 160688, 161423, 164258, 165203, 166148, 168248, 168983, 170873, 173708, 173918, 174863, 177698, 179378, 180323, 182213, 182423, 184103, 184313, 185048, 186938, 187148, 187883, 189038, 193553, 193763, 198278]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,0,1),(12,0,1),(15,0,1),(16,0,1),(4,0,2),(5,0,2),(8,0,1),(9,0,1),(10,0,1),(17,0,1),(13,0,3),(6,0,9),(14,0,1),(18,0,1),(19,0,1),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,15,41),(12,36,77),(15,121,131),(16,148,163),(4,204,52),(5,20,161),(8,24,46),(9,118,142),(10,31,40),(17,22,32),(13,58,201),(7,0,57),(14,283,37),(18,166,191),(19,237,244),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,54,33),(12,80,50),(15,128,141),(16,152,174),(4,207,104),(5,169,66),(8,75,107),(9,7,40),(10,100,112),(17,88,101),(13,55,248),(7,118,99),(14,136,201),(18,86,118),(19,240,250),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,36,25),(12,39,23),(15,135,152),(16,159,184),(4,209,158),(5,22,265),(8,126,14),(9,49,91),(10,8,22),(17,155,9),(13,53,1),(7,68,141),(14,286,72),(18,5,45),(19,243,256),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,18,17),(12,82,81),(15,142,162),(16,165,195),(4,213,211),(5,172,171),(8,24,74),(9,92,142),(10,77,96),(17,59,78),(13,51,50),(7,18,15),(14,139,236),(18,218,265),(19,245,262),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,39,1),(12,0,29),(15,155,1),(16,176,219),(4,218,24),(5,174,273),(8,126,39),(9,23,91),(10,54,79),(17,30,55),(13,44,145),(7,88,97),(14,143,275),(18,54,121),(19,251,272),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,22,49),(12,44,2),(15,163,11),(16,180,230),(4,221,76),(5,29,178),(8,24,99),(9,65,142),(10,123,151),(17,96,124),(13,41,192),(7,38,139),(14,290,145),(18,268,48),(19,254,278),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,11,41),(12,54,16),(15,62,94),(16,52,102),(4,26,187),(5,159,26),(8,0,79),(9,75,1),(10,138,6),(17,110,139),(13,270,138),(6,44,37),(14,161,18),(18,151,228),(19,25,51),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,4,41),(12,3,59),(15,170,22),(16,187,240),(4,223,130),(5,176,83),(8,75,7),(9,108,40),(10,31,61),(17,2,32),(13,39,239),(7,156,13),(14,146,16),(18,187,269),(19,257,284),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,42,33),(12,46,33),(15,176,32),(16,193,251),(4,227,183),(5,32,283),(8,126,67),(9,150,91),(10,100,134),(17,66,101),(13,37,288),(7,106,55),(14,293,180),(18,106,195),(19,259,290),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,7,17),(12,48,65),(15,8,53),(16,204,275),(4,232,290),(5,34,91),(8,75,32),(9,81,40),(10,77,117),(17,38,78),(13,30,89),(7,8,137),(14,3,219),(18,236,51),(19,265,6),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,53,9),(12,58,79),(15,91,136),(16,73,147),(4,37,105),(5,165,233),(8,51,11),(9,90,52),(10,92,133),(17,52,93),(13,259,34),(6,22,35),(14,165,92),(18,122,231),(19,36,73),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,46,9),(12,8,38),(15,15,63),(16,208,286),(4,235,48),(5,183,290),(8,126,92),(9,123,91),(10,146,28),(17,104,147),(13,27,136),(7,126,11),(14,150,89),(18,156,272),(19,268,12),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,35,1),(12,18,52),(15,97,146),(16,80,158),(4,40,159),(5,19,138),(8,102,71),(9,133,103),(10,0,44),(17,118,1),(13,256,82),(6,110,67),(14,21,256),(18,39,158),(19,39,79),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,16,49),(12,60,25),(15,104,157),(16,84,169),(4,42,212),(5,168,44),(8,0,132),(9,22,1),(10,69,116),(17,23,70),(13,252,129),(6,72,99),(14,168,127),(18,252,85),(19,42,85),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,21,25),(12,22,31),(15,125,6),(16,101,203),(4,51,77),(5,25,51),(8,0,4),(9,149,1),(10,115,11),(17,60,116),(13,245,272),(6,88,65),(14,25,36),(18,10,161),(19,50,101),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,3,17),(12,66,4),(15,132,16),(16,108,214),(4,54,131),(5,173,250),(8,51,64),(9,38,52),(10,23,83),(17,126,24),(13,242,26),(6,50,97),(14,175,200),(18,221,88),(19,53,107),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,34,9),(12,58,21),(15,64,136),(16,249,69),(4,255,127),(5,46,213),(8,24,53),(9,114,142),(10,146,50),(17,82,147),(13,9,176),(7,114,135),(14,13,68),(18,176,55),(19,287,52),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,55,49),(12,60,53),(15,77,157),(16,260,93),(4,260,234),(5,48,21),(8,126,17),(9,45,91),(10,123,33),(17,53,124),(13,2,271),(7,16,49),(14,17,107),(18,12,205),(19,293,62),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,45,41),(12,70,67),(15,160,58),(16,129,259),(4,65,49),(5,179,163),(8,102,149),(9,55,103),(10,138,49),(17,67,139),(13,231,216),(6,28,95),(14,179,274),(18,192,91),(19,64,129),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,20,33),(12,63,83),(15,92,178),(16,271,114),(4,265,46),(5,50,125),(8,75,138),(9,129,40),(10,100,15),(17,25,101),(13,291,71),(7,84,133),(14,20,142),(18,145,59),(19,5,74),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,8,25),(12,72,13),(15,174,79),(16,140,281),(4,70,156),(5,182,268),(8,51,117),(9,138,52),(10,115,32),(17,39,116),(13,224,17),(6,78,33),(14,182,15),(18,28,239),(19,70,141),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,23,9),(12,24,5),(15,112,27),(16,288,149),(4,274,206),(5,202,133),(8,75,10),(9,104,40),(10,146,71),(17,61,147),(13,282,215),(7,104,89),(14,171,51),(18,194,135),(19,13,90),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,6,1),(12,68,62),(15,119,37),(16,292,160),(4,277,258),(5,57,38),(8,126,70),(9,145,91),(10,54,143),(17,127,55),(13,279,262),(7,54,131),(14,24,215),(18,114,62),(19,16,96),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,44,49),(12,27,35),(15,127,48),(16,5,170),(4,279,18),(5,204,237),(8,24,131),(9,34,142),(10,123,53),(17,33,124),(13,277,15),(7,4,5),(14,174,86),(18,33,283),(19,19,102),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,30,17),(12,32,14),(15,154,89),(16,26,216),(4,291,230),(5,211,150),(8,75,63),(9,50,40),(10,77,20),(17,134,78),(13,265,206),(7,142,3),(14,178,159),(18,2,286),(19,30,124),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,12,9),(12,75,71),(15,161,100),(16,33,226),(4,293,284),(5,64,55),(8,126,123),(9,93,91),(10,146,91),(17,40,147),(13,263,253),(7,92,45),(14,34,30),(18,215,213),(19,33,130),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,0,1),(12,0,1),(15,61,1),(16,196,99),(4,98,100),(5,196,198),(8,102,103),(9,102,103),(10,0,108),(17,54,1),(13,196,199),(6,84,93),(14,196,197),(18,98,99),(19,98,197),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,15,41),(12,36,77),(15,181,131),(16,50,261),(4,8,150),(5,216,63),(8,126,148),(9,67,91),(10,31,148),(17,76,32),(13,254,103),(7,112,1),(14,185,233),(18,264,289),(19,41,146),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,5,33),(12,46,7),(15,82,32),(16,213,133),(4,107,259),(5,53,205),(8,102,128),(9,76,103),(10,46,3),(17,90,47),(13,189,48),(6,100,59),(14,53,106),(18,150,175),(19,106,213),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,54,33),(12,80,50),(15,7,141),(16,54,272),(4,11,202),(5,71,262),(8,24,56),(9,109,142),(10,100,59),(17,142,101),(13,251,150),(7,62,43),(14,38,103),(18,184,216),(19,44,152),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,43,25),(12,6,64),(15,88,42),(16,220,144),(4,110,19),(5,201,110),(8,0,35),(9,119,1),(10,115,75),(17,156,116),(13,186,96),(6,62,91),(14,203,270),(18,67,102),(19,109,219),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,36,25),(12,39,23),(15,14,152),(16,61,282),(4,13,256),(5,218,167),(8,75,116),(9,151,40),(10,8,130),(17,48,9),(13,249,197),(7,12,85),(14,188,268),(18,103,143),(19,47,158),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,24,17),(12,48,37),(15,96,53),(16,224,155),(4,112,72),(5,56,16),(8,51,95),(9,8,52),(10,23,147),(17,62,24),(13,182,143),(6,24,123),(14,56,141),(18,280,29),(19,112,225),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,18,17),(12,82,81),(15,20,162),(16,67,293),(4,17,15),(5,74,73),(8,126,23),(9,41,91),(10,77,42),(17,112,78),(13,247,246),(7,130,127),(14,41,138),(18,22,69),(19,49,164),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,39,1),(12,0,29),(15,34,1),(16,78,23),(4,22,122),(5,76,175),(8,75,141),(9,125,40),(10,54,25),(17,84,55),(13,240,47),(7,32,41),(14,45,177),(18,152,219),(19,55,174),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,29,49),(12,10,43),(15,117,84),(16,241,189),(4,121,231),(5,207,23),(8,51,120),(9,134,52),(10,69,41),(17,98,70),(13,175,286),(6,40,89),(14,207,50),(18,38,105),(19,120,241),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,7,17),(12,48,65),(15,69,53),(16,106,79),(4,36,94),(5,230,287),(8,24,134),(9,30,142),(10,77,63),(17,91,78),(13,226,285),(7,120,81),(14,199,121),(18,40,149),(19,69,202),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,46,9),(12,8,38),(15,76,63),(16,110,90),(4,39,146),(5,85,192),(8,75,41),(9,72,40),(10,146,135),(17,157,147),(13,223,38),(7,70,123),(14,52,285),(18,254,76),(19,72,208),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,35,1),(12,18,52),(15,158,146),(16,276,256),(4,138,257),(5,215,40),(8,51,20),(9,82,52),(10,0,152),(17,11,1),(13,158,278),(6,68,25),(14,217,158),(18,137,256),(19,137,275),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,16,49),(12,60,25),(15,165,157),(16,280,267),(4,140,16),(5,70,240),(8,102,81),(9,124,103),(10,69,62),(17,77,70),(13,154,31),(6,30,57),(14,70,29),(18,56,183),(19,140,281),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,10,49),(12,10,69),(15,90,84),(16,123,111),(4,45,253),(5,88,3),(8,24,9),(9,5,142),(10,123,119),(17,128,124),(13,219,134),(7,138,39),(14,55,26),(18,92,223),(19,77,220),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,21,25),(12,22,31),(15,4,6),(16,3,7),(4,149,175),(5,221,247),(8,102,106),(9,98,103),(10,115,118),(17,113,116),(13,147,174),(6,46,23),(14,221,232),(18,108,259),(19,148,3),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,14,25),(12,56,74),(15,111,115),(16,138,146),(4,53,118),(5,239,10),(8,24,34),(9,130,142),(10,8,13),(17,4,9),(13,209,276),(7,158,163),(14,206,229),(18,142,6),(19,86,236),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,40,9),(12,24,61),(15,18,27),(16,14,29),(4,154,282),(5,224,58),(8,51,73),(9,29,52),(10,92,101),(17,85,93),(13,140,269),(6,96,87),(14,224,267),(18,238,113),(19,154,15),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,45,41),(12,70,67),(15,39,58),(16,31,63),(4,163,147),(5,81,65),(8,51,98),(9,4,52),(10,138,156),(17,121,139),(13,133,118),(6,112,53),(14,81,176),(18,290,189),(19,162,31),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,27,33),(12,30,40),(15,45,68),(16,38,74),(4,166,201),(5,229,264),(8,102,6),(9,46,103),(10,46,67),(17,26,47),(13,130,166),(6,74,85),(14,231,46),(18,207,116),(19,165,37),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,20,33),(12,63,83),(15,153,178),(16,173,212),(4,69,144),(5,246,27),(8,24,87),(9,78,142),(10,100,122),(17,79,101),(13,193,267),(7,28,77),(14,216,44),(18,243,157),(19,103,270),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,8,25),(12,72,13),(15,52,79),(16,42,85),(4,168,254),(5,84,170),(8,0,66),(9,87,1),(10,115,139),(17,92,116),(13,126,213),(6,36,117),(14,84,211),(18,126,43),(19,168,43),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,23,9),(12,24,5),(15,173,27),(16,190,247),(4,78,10),(5,104,35),(8,24,112),(9,53,142),(10,146,17),(17,114,147),(13,184,117),(7,48,33),(14,73,247),(18,292,233),(19,111,286),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,6,1),(12,68,62),(15,180,37),(16,194,258),(4,81,62),(5,253,234),(8,75,19),(9,94,40),(10,54,89),(17,19,55),(13,181,164),(7,166,75),(14,220,117),(18,212,160),(19,114,292),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,51,49),(12,78,76),(15,80,120),(16,66,130),(4,180,173),(5,89,82),(8,51,151),(9,105,52),(10,69,106),(17,34,70),(13,116,110),(6,14,115),(14,91,284),(18,95,46),(19,179,65),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,44,49),(12,27,35),(15,5,48),(16,201,268),(4,83,116),(5,106,139),(8,126,80),(9,136,91),(10,123,160),(17,86,124),(13,179,211),(7,116,117),(14,76,282),(18,131,87),(19,117,4),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,32,41),(12,36,49),(15,87,131),(16,70,141),(4,182,226),(5,238,282),(8,102,59),(9,146,103),(10,138,16),(17,100,139),(13,112,157),(6,102,21),(14,238,155),(18,14,267),(19,182,71),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,26,41),(12,70,9),(15,12,58),(16,207,279),(4,87,169),(5,256,45),(8,24,140),(9,26,142),(10,31,73),(17,151,32),(13,177,260),(7,66,159),(14,223,152),(18,50,13),(19,119,10),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,30,17),(12,32,14),(15,33,89),(16,222,20),(4,95,34),(5,113,52),(8,24,12),(9,152,142),(10,77,128),(17,27,78),(13,167,108),(7,86,115),(14,80,61),(18,100,90),(19,128,26),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,12,9),(12,75,71),(15,40,100),(16,229,30),(4,97,88),(5,260,251),(8,75,72),(9,42,40),(10,146,38),(17,94,147),(13,165,155),(7,36,157),(14,230,226),(18,19,17),(19,131,32),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,50,1),(12,34,45),(15,46,110),(16,235,41),(4,101,141),(5,116,157),(8,126,133),(9,84,91),(10,54,111),(17,158,55),(13,163,204),(7,154,31),(14,83,96),(18,232,237),(19,133,38),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,5,33),(12,46,7),(15,143,32),(16,115,231),(4,205,63),(5,249,107),(8,51,77),(9,25,52),(10,46,110),(17,144,47),(13,91,244),(6,58,17),(14,249,8),(18,248,273),(19,204,115),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,54,33),(12,80,50),(15,67,141),(16,250,76),(4,109,6),(5,267,164),(8,126,5),(9,58,91),(10,100,5),(17,35,101),(13,153,52),(7,6,155),(14,234,5),(18,282,20),(19,142,54),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,18,17),(12,82,81),(15,81,162),(16,263,97),(4,115,113),(5,270,269),(8,75,125),(9,143,40),(10,77,150),(17,5,78),(13,149,148),(7,74,71),(14,237,40),(18,120,167),(19,147,66),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,22,49),(12,44,2),(15,102,11),(16,278,132),(4,123,272),(5,127,276),(8,75,150),(9,116,40),(10,123,43),(17,42,124),(13,139,290),(7,94,27),(14,94,243),(18,170,244),(19,156,82),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,11,41),(12,54,16),(15,2,94),(16,150,4),(4,222,89),(5,257,124),(8,51,130),(9,126,52),(10,138,60),(17,57,139),(13,74,236),(6,86,79),(14,259,116),(18,53,130),(19,221,149),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,48,33),(12,12,73),(15,9,105),(16,154,15),(4,224,142),(5,112,30),(8,102,37),(9,15,103),(10,46,131),(17,123,47),(13,70,283),(6,48,111),(14,112,281),(18,266,57),(19,224,155),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,53,9),(12,58,79),(15,30,136),(16,171,49),(4,233,7),(5,263,37),(8,102,62),(9,141,103),(10,92,26),(17,159,93),(13,63,132),(6,64,77),(14,263,190),(18,24,133),(19,232,171),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,28,1),(12,51,11),(15,144,74),(16,19,198),(4,139,4),(5,134,293),(8,75,50),(9,64,40),(10,54,153),(17,117,55),(13,123,281),(7,132,109),(14,104,58),(18,271,101),(19,173,116),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,10,49),(12,10,69),(15,150,84),(16,25,209),(4,143,57),(5,284,199),(8,126,111),(9,107,91),(10,123,65),(17,20,124),(13,121,36),(7,82,151),(14,251,222),(18,190,27),(19,175,122),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,31,33),(12,12,17),(15,164,105),(16,36,233),(4,148,164),(5,286,7),(8,75,76),(9,37,40),(10,100,48),(17,153,101),(13,114,131),(7,152,65),(14,255,261),(18,26,177),(19,181,132),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,21,25),(12,22,31),(15,65,6),(16,199,105),(4,247,273),(5,123,149),(8,51,55),(9,47,52),(10,115,64),(17,6,116),(13,49,76),(6,4,107),(14,123,134),(18,206,63),(19,246,199),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,52,17),(12,15,47),(15,179,126),(16,47,254),(4,153,270),(5,288,111),(8,24,43),(9,122,142),(10,77,30),(17,125,78),(13,109,225),(7,52,149),(14,258,2),(18,159,31),(19,187,144),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,40,9),(12,24,61),(15,78,27),(16,210,127),(4,252,86),(5,126,254),(8,0,22),(9,131,1),(10,92,47),(17,138,93),(13,42,171),(6,54,45),(14,126,169),(18,42,211),(19,252,211),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,34,9),(12,58,21),(15,3,136),(16,53,265),(4,157,29),(5,144,17),(8,75,104),(9,12,40),(10,146,104),(17,28,147),(13,107,274),(7,2,23),(14,111,166),(18,78,251),(19,189,150),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,55,49),(12,60,53),(15,17,157),(16,64,289),(4,162,136),(5,146,119),(8,24,68),(9,96,142),(10,123,86),(17,160,124),(13,100,75),(7,72,105),(14,115,205),(18,208,107),(19,195,160),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,45,41),(12,70,67),(15,99,58),(16,227,161),(4,261,245),(5,277,261),(8,0,47),(9,106,1),(10,138,103),(17,14,139),(13,35,20),(6,70,11),(14,277,78),(18,94,287),(19,260,227),(20,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,38,41),(12,20,26),(15,24,167),(16,68,6),(4,165,188),(5,1,24),(8,75,129),(9,137,40),(10,31,158),(17,65,32),(13,97,122),(7,22,147),(14,262,75),(18,128,34),(19,198,166),(20,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,8,25),(12,72,13),(15,113,79),(16,238,183),(4,266,58),(5,280,72),(8,102,15),(9,36,103),(10,115,85),(17,146,116),(13,28,115),(6,120,75),(14,280,113),(18,224,141),(19,266,239),(20,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,44,49),(12,27,35),(15,66,48),(16,103,72),(4,181,214),(5,8,41),(8,75,29),(9,85,40),(10,123,107),(17,140,124),(13,81,113),(7,60,61),(14,272,184),(18,229,185),(19,215,200),(20,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,32,41),(12,36,49),(15,148,131),(16,266,239),(4,280,30),(5,140,184),(8,51,8),(9,95,52),(10,138,124),(17,154,139),(13,14,59),(6,60,105),(14,140,57),(18,112,71),(19,280,267),(20,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,12,9),(12,75,71),(15,101,100),(16,131,128),(4,195,186),(5,162,153),(8,24,21),(9,144,142),(10,146,145),(17,148,147),(13,67,57),(7,148,101),(14,132,128),(18,117,115),(19,229,228),(20,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,50,1),(12,34,45),(15,107,110),(16,137,139),(4,199,239),(5,18,59),(8,75,82),(9,33,40),(10,54,58),(17,51,55),(13,65,106),(7,98,143),(14,279,292),(18,36,41),(19,231,234),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,5,33),(12,46,7),(15,21,32),(16,17,35),(4,9,161),(5,151,9),(8,0,26),(9,127,1),(10,46,57),(17,37,47),(13,287,146),(6,16,101),(14,151,204),(18,52,77),(19,8,17),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,43,25),(12,6,64),(15,28,42),(16,24,46),(4,12,215),(5,5,208),(8,51,86),(9,17,52),(10,115,129),(17,103,116),(13,284,194),(6,104,7),(14,7,74),(18,263,4),(19,11,23),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,24,17),(12,48,37),(15,35,53),(16,28,57),(4,14,268),(5,154,114),(8,102,146),(9,59,103),(10,23,39),(17,8,24),(13,280,241),(6,66,39),(14,154,239),(18,182,225),(19,14,29),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,29,49),(12,10,43),(15,56,84),(16,45,91),(4,23,133),(5,11,121),(8,102,18),(9,32,103),(10,69,95),(17,44,70),(13,273,90),(6,82,5),(14,11,148),(18,234,7),(19,22,45),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,48,33),(12,12,73),(15,70,105),(16,56,113),(4,28,240),(5,14,226),(8,51,139),(9,117,52),(10,46,78),(17,16,47),(13,266,185),(6,6,69),(14,14,183),(18,70,155),(19,28,57),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,28,1),(12,51,11),(15,23,74),(16,215,2),(4,237,102),(5,36,195),(8,24,152),(9,13,142),(10,54,99),(17,10,55),(13,25,183),(7,76,53),(14,6,254),(18,75,199),(19,271,18),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,10,49),(12,10,69),(15,29,84),(16,221,13),(4,241,155),(5,186,101),(8,75,60),(9,56,40),(10,123,12),(17,74,124),(13,23,232),(7,26,95),(14,153,124),(18,288,125),(19,273,24),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,31,33),(12,12,17),(15,43,105),(16,232,37),(4,246,262),(5,188,203),(8,24,25),(9,139,142),(10,100,155),(17,45,101),(13,16,33),(7,96,9),(14,157,163),(18,124,275),(19,279,34),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,14,25),(12,56,74),(15,50,115),(16,236,48),(4,249,20),(5,43,108),(8,75,85),(9,28,40),(10,8,66),(17,111,9),(13,13,80),(7,46,51),(14,10,33),(18,44,202),(19,282,40),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,52,17),(12,15,47),(15,57,126),(16,243,58),(4,251,74),(5,190,13),(8,126,145),(9,71,91),(10,77,137),(17,17,78),(13,11,127),(7,164,93),(14,160,198),(18,257,129),(19,285,46),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,40,9),(12,24,61),(15,139,27),(16,112,225),(4,56,184),(5,28,156),(8,102,124),(9,80,103),(10,92,154),(17,31,93),(13,238,73),(6,12,3),(14,28,71),(18,140,15),(19,56,113),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,38,41),(12,20,26),(15,85,167),(16,264,104),(4,263,286),(5,197,220),(8,24,78),(9,86,142),(10,31,105),(17,119,32),(13,293,24),(7,134,91),(14,164,271),(18,226,132),(19,2,68),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,27,33),(12,30,40),(15,166,68),(16,136,270),(4,68,103),(5,33,68),(8,0,57),(9,97,1),(10,46,121),(17,133,47),(13,228,264),(6,116,1),(14,35,144),(18,109,18),(19,67,135),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,2,25),(12,22,57),(15,98,6),(16,277,125),(4,269,99),(5,200,31),(8,126,45),(9,19,91),(10,8,88),(17,89,9),(13,289,120),(7,34,7),(14,167,12),(18,64,279),(19,7,80),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,13,1),(12,34,19),(15,13,110),(16,157,21),(4,79,21),(5,39,275),(8,51,142),(9,113,52),(10,0,87),(17,75,1),(13,217,160),(6,94,125),(14,39,218),(18,80,21),(19,78,157),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,51,49),(12,78,76),(15,19,120),(16,164,32),(4,82,75),(5,187,180),(8,102,49),(9,3,103),(10,69,159),(17,141,70),(13,214,208),(6,56,31),(14,189,88),(18,291,242),(19,81,163),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,32,41),(12,36,49),(15,26,131),(16,168,43),(4,84,128),(5,42,86),(8,0,110),(9,44,1),(10,138,70),(17,46,139),(13,210,255),(6,18,63),(14,42,253),(18,210,169),(19,84,169),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,26,41),(12,70,9),(15,133,58),(16,11,181),(4,283,71),(5,60,143),(8,75,38),(9,77,40),(10,31,127),(17,97,32),(13,275,64),(7,122,47),(14,27,250),(18,246,209),(19,21,108),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,47,25),(12,72,41),(15,147,79),(16,22,205),(4,288,178),(5,62,245),(8,24,3),(9,9,142),(10,8,109),(17,68,9),(13,268,159),(7,24,129),(14,31,289),(18,82,65),(19,27,118),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,37,17),(12,82,55),(15,47,162),(16,185,77),(4,93,287),(5,193,93),(8,0,135),(9,18,1),(10,23,126),(17,83,24),(13,203,104),(6,34,29),(14,193,162),(18,262,245),(19,92,185),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,19,9),(12,42,28),(15,54,172),(16,192,88),(4,96,47),(5,47,292),(8,51,42),(9,61,52),(10,92,37),(17,149,93),(13,200,152),(6,122,61),(14,49,32),(18,179,172),(19,95,191),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,50,1),(12,34,45),(15,168,110),(16,39,237),(4,3,43),(5,214,255),(8,24,31),(9,135,142),(10,54,4),(17,105,55),(13,261,8),(7,42,87),(14,181,194),(18,134,139),(19,35,136),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,22,49),(12,44,2),(15,41,11),(16,82,34),(4,25,174),(5,225,80),(8,126,48),(9,14,91),(10,123,97),(17,150,124),(13,237,94),(7,150,83),(14,192,47),(18,72,146),(19,58,180),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,11,41),(12,54,16),(15,123,94),(16,248,200),(4,124,285),(5,61,222),(8,102,28),(9,24,103),(10,138,113),(17,3,139),(13,172,40),(6,2,121),(14,63,214),(18,249,32),(19,123,247),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,4,41),(12,3,59),(15,49,22),(16,89,44),(4,27,228),(5,78,279),(8,24,109),(9,57,142),(10,31,7),(17,56,32),(13,235,141),(7,100,125),(14,48,212),(18,285,73),(19,61,186),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,48,33),(12,12,73),(15,130,105),(16,252,211),(4,126,44),(5,210,128),(8,0,88),(9,66,1),(10,46,24),(17,69,47),(13,168,87),(6,90,27),(14,210,85),(18,168,253),(19,126,253),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,42,33),(12,46,33),(15,55,32),(16,95,55),(4,31,281),(5,228,185),(8,75,16),(9,99,40),(10,100,81),(17,120,101),(13,233,190),(7,50,167),(14,195,82),(18,204,293),(19,63,192),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,53,9),(12,58,79),(15,151,136),(16,269,245),(4,135,203),(5,67,135),(8,0,113),(9,39,1),(10,92,80),(17,106,93),(13,161,230),(6,106,119),(14,67,288),(18,220,35),(19,134,269),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,28,1),(12,51,11),(15,83,74),(16,117,100),(4,41,200),(5,232,97),(8,126,101),(9,115,91),(10,54,45),(17,63,55),(13,221,85),(7,20,165),(14,202,156),(18,173,3),(19,75,214),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,31,33),(12,12,17),(15,103,105),(16,134,135),(4,50,66),(5,90,105),(8,126,127),(9,88,91),(10,100,102),(17,99,101),(13,212,229),(7,40,121),(14,59,65),(18,222,79),(19,83,230),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,3,17),(12,66,4),(15,10,16),(16,10,18),(4,152,229),(5,75,152),(8,0,13),(9,140,1),(10,23,29),(17,18,24),(13,144,222),(6,8,55),(14,77,102),(18,25,186),(19,151,9),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,52,17),(12,15,47),(15,118,126),(16,145,156),(4,55,172),(5,92,209),(8,75,94),(9,20,40),(10,77,84),(17,71,78),(13,207,29),(7,108,37),(14,62,100),(18,61,227),(19,89,242),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,34,9),(12,58,21),(15,124,136),(16,151,167),(4,59,225),(5,242,115),(8,126,2),(9,63,91),(10,146,157),(17,135,147),(13,205,78),(7,58,79),(14,209,264),(18,274,153),(19,91,248),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,55,49),(12,60,53),(15,138,157),(16,162,191),(4,64,38),(5,244,217),(8,75,119),(9,147,40),(10,123,140),(17,107,124),(13,198,173),(7,128,161),(14,213,9),(18,110,9),(19,97,258),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,38,41),(12,20,26),(15,145,167),(16,166,202),(4,67,90),(5,99,122),(8,126,27),(9,35,91),(10,31,51),(17,12,32),(13,195,220),(7,78,35),(14,66,173),(18,30,230),(19,100,264),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,2,25),(12,22,57),(15,159,6),(16,179,223),(4,73,197),(5,102,227),(8,75,147),(9,121,40),(10,8,35),(17,143,9),(13,191,22),(7,146,119),(14,69,208),(18,162,83),(19,105,276),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,13,1),(12,34,19),(15,73,110),(16,59,119),(4,177,119),(5,235,177),(8,0,91),(9,62,1),(10,0,34),(17,129,1),(13,119,62),(6,52,83),(14,235,120),(18,178,119),(19,176,59),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,47,25),(12,72,41),(15,25,79),(16,218,9),(4,92,276),(5,258,147),(8,126,105),(9,111,91),(10,8,56),(17,122,9),(13,170,61),(7,136,73),(14,227,191),(18,180,163),(19,125,20),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,37,17),(12,82,55),(15,108,162),(16,87,175),(4,191,91),(5,95,289),(8,102,84),(9,120,103),(10,23,72),(17,136,24),(13,105,6),(6,118,113),(14,95,64),(18,66,49),(19,190,87),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,19,9),(12,42,28),(15,114,172),(16,94,186),(4,194,145),(5,243,194),(8,0,144),(9,10,1),(10,92,144),(17,41,93),(13,102,54),(6,80,19),(14,245,228),(18,277,270),(19,193,93),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,0,1),(12,0,1),(15,122,1),(16,98,197),(4,196,198),(5,98,100),(8,51,52),(9,51,52),(10,0,55),(17,108,1),(13,98,101),(6,42,51),(14,98,99),(18,196,197),(19,196,99),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,15,41),(12,36,77),(15,60,131),(16,246,65),(4,106,248),(5,118,259),(8,75,97),(9,16,40),(10,31,94),(17,130,32),(13,156,5),(7,56,113),(14,87,135),(18,68,93),(19,139,48),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,43,25),(12,6,64),(15,149,42),(16,122,242),(4,208,117),(5,103,12),(8,102,137),(9,68,103),(10,115,21),(17,49,116),(13,88,292),(6,20,49),(14,105,172),(18,165,200),(19,207,121),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,36,25),(12,39,23),(15,75,152),(16,257,86),(4,111,60),(5,120,69),(8,24,65),(9,100,142),(10,8,76),(17,102,9),(13,151,99),(7,124,29),(14,90,170),(18,201,241),(19,145,60),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,24,17),(12,48,37),(15,156,53),(16,126,253),(4,210,170),(5,252,212),(8,0,44),(9,110,1),(10,23,93),(17,115,24),(13,84,45),(6,108,81),(14,252,43),(18,84,127),(19,210,127),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,39,1),(12,0,29),(15,95,1),(16,274,121),(4,120,220),(5,272,77),(8,24,90),(9,74,142),(10,54,132),(17,137,55),(13,142,243),(7,144,153),(14,241,79),(18,250,23),(19,153,76),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,29,49),(12,10,43),(15,177,84),(16,143,287),(4,219,35),(5,109,219),(8,0,69),(9,83,1),(10,69,149),(17,152,70),(13,77,188),(6,124,47),(14,109,246),(18,136,203),(19,218,143),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,4,41),(12,3,59),(15,109,22),(16,285,142),(4,125,32),(5,274,181),(8,126,58),(9,6,91),(10,31,114),(17,109,32),(13,137,43),(7,44,69),(14,244,114),(18,89,171),(19,159,88),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,42,33),(12,46,33),(15,116,32),(16,291,153),(4,129,85),(5,130,87),(8,24,118),(9,48,142),(10,100,27),(17,13,101),(13,135,92),(7,162,111),(14,97,278),(18,8,97),(19,161,94),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,7,17),(12,48,65),(15,129,53),(16,8,177),(4,134,192),(5,132,189),(8,126,83),(9,132,91),(10,77,10),(17,145,78),(13,128,187),(7,64,25),(14,101,23),(18,138,247),(19,167,104),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,46,9),(12,8,38),(15,137,63),(16,12,188),(4,137,244),(5,281,94),(8,24,143),(9,21,142),(10,146,82),(17,50,147),(13,125,234),(7,14,67),(14,248,187),(18,58,174),(19,170,110),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,35,1),(12,18,52),(15,36,146),(16,178,60),(4,236,61),(5,117,236),(8,0,122),(9,31,1),(10,0,98),(17,64,1),(13,60,180),(6,26,109),(14,119,60),(18,235,60),(19,235,177),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,16,49),(12,60,25),(15,44,157),(16,182,71),(4,238,114),(5,266,142),(8,51,30),(9,73,52),(10,69,9),(17,131,70),(13,56,227),(6,114,15),(14,266,225),(18,154,281),(19,238,183),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,14,25),(12,56,74),(15,171,115),(16,40,244),(4,151,216),(5,141,206),(8,126,136),(9,79,91),(10,8,120),(17,58,9),(13,111,178),(7,102,107),(14,108,131),(18,240,104),(19,184,138),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,3,17),(12,66,4),(15,71,16),(16,206,116),(4,250,33),(5,271,54),(8,102,115),(9,89,103),(10,23,136),(17,72,24),(13,46,124),(6,92,13),(14,273,4),(18,123,284),(19,249,205),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,27,33),(12,30,40),(15,106,68),(16,234,172),(4,264,5),(5,131,166),(8,51,108),(9,148,52),(10,46,14),(17,80,47),(13,32,68),(6,32,43),(14,133,242),(18,11,214),(19,263,233),(20,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,6),(2,8,5),(11,20,33),(12,63,83),(15,31,178),(16,75,16),(4,167,242),(5,148,223),(8,126,36),(9,27,91),(10,100,68),(17,132,101),(13,95,169),(7,140,21),(14,118,240),(18,47,255),(19,201,172),(20,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,2,25),(12,22,57),(15,38,6),(16,81,27),(4,171,1),(5,4,129),(8,24,96),(9,70,142),(10,8,142),(17,36,9),(13,93,218),(7,90,63),(14,265,110),(18,260,181),(19,203,178),(20,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,23,9),(12,24,5),(15,51,27),(16,92,51),(4,176,108),(5,6,231),(8,126,61),(9,2,91),(10,146,125),(17,7,147),(13,86,19),(7,160,145),(14,269,149),(18,96,37),(19,209,188),(20,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,13,1),(12,34,19),(15,134,110),(16,255,217),(4,275,217),(5,137,79),(8,102,40),(9,11,103),(10,0,141),(17,21,1),(13,21,258),(6,10,41),(14,137,22),(18,276,217),(19,274,255),(20,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,6),(2,0,1),(11,6,1),(12,68,62),(15,59,37),(16,96,62),(4,179,160),(5,155,136),(8,24,121),(9,43,142),(10,54,36),(17,73,55),(13,83,66),(7,110,19),(14,122,19),(18,16,258),(19,212,194),(20,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,6),(2,12,7),(11,51,49),(12,78,76),(15,140,120),(16,262,228),(4,278,271),(5,285,278),(8,0,100),(9,54,1),(10,69,52),(17,87,70),(13,18,12),(6,98,73),(14,287,186),(18,193,144),(19,277,261),(20,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,6),(2,10,13),(11,26,41),(12,70,9),(15,72,58),(16,109,83),(4,185,267),(5,158,241),(8,126,89),(9,128,91),(10,31,19),(17,43,32),(13,79,162),(7,10,103),(14,125,54),(18,148,111),(19,217,206),(20,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,6),(2,6,11),(11,47,25),(12,72,41),(15,86,79),(16,120,107),(4,190,80),(5,160,49),(8,75,54),(9,60,40),(10,8,2),(17,15,9),(13,72,257),(7,80,17),(14,129,93),(18,278,261),(19,223,216),(20,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,37,17),(12,82,55),(15,169,162),(16,283,273),(4,289,189),(5,291,191),(8,51,33),(9,69,52),(10,23,18),(17,29,24),(13,7,202),(6,76,71),(14,291,260),(18,164,147),(19,288,283),(20,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,6),(2,4,3),(11,30,17),(12,32,14),(15,93,89),(16,124,118),(4,193,132),(5,15,248),(8,126,114),(9,101,91),(10,77,74),(17,81,78),(13,69,10),(7,30,59),(14,276,257),(18,198,188),(19,226,222),(20,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,6),(2,2,9),(11,19,9),(12,42,28),(15,175,172),(16,290,284),(4,292,243),(5,145,96),(8,102,93),(9,112,103),(10,92,90),(17,95,93),(13,4,250),(6,38,103),(14,147,130),(18,81,74),(19,291,289),(20,0,146),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route21 (q : ℕ) (hq : q % 9450 ∈ ([38, 773, 2663, 2873, 3608, 3818, 4553, 4763, 5498, 7388, 7598, 8333, 8543, 9278] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 198450 ∈ listSurvA ∨ q % 198450 ∈ listSurvB := by
  have hfin : ∀ r0 ∈ ([38, 773, 2663, 2873, 3608, 3818, 4553, 4763, 5498, 7388, 7598, 8333, 8543, 9278] : List ℕ), ∀ j : Fin 21,
      r0 + 9450 * j.val ∈ list21 ∨ r0 + 9450 * j.val ∈ listSurvA ∨ r0 + 9450 * j.val ∈ listSurvB := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 21, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 21) = q % 198450 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([773, 2873, 3818, 4763, 7598, 9488, 14003, 14948, 16838, 17783, 18728, 18938, 22508, 22718, 24398, 26498, 27443, 28388, 29123, 31013, 31223, 32168, 33848, 41408, 41618, 42353, 42563, 43298, 45398, 47078, 49913, 51068, 51803, 52748, 54638, 55583, 57473, 59573, 64088, 64298, 65243, 66188, 68813, 69968, 70703, 70913, 73538, 73748, 75428, 76373, 78263, 79208, 79418, 80363, 83933, 84143, 88868, 89603, 90548, 92438, 92648, 93383, 93593, 95273, 97163, 97373, 98108, 98318, 99263, 101888, 102833, 103778, 104723] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([106613, 107558, 107768, 108503, 109448, 111338, 111548, 112283, 112493, 113438, 116273, 117218, 118898, 120788, 120998, 122678, 122888, 125513, 126458, 127403, 131183, 132128, 132338, 134963, 135173, 135908, 136118, 136853, 137063, 137798, 139688, 139898, 144413, 145358, 145568, 146513, 147248, 149348, 150083, 151238, 154073, 155018, 155753, 155963, 158588, 159533, 159743, 160478, 160688, 161423, 164258, 165203, 166148, 168248, 168983, 170873, 173708, 173918, 174863, 177698, 179378, 180323, 182213, 182423, 184103, 184313, 185048, 186938, 187148, 187883, 189038, 193553, 193763, 198278] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB q _ hq
  have hq' : q % 9450 ∈ ([38, 773, 2663, 2873, 3608, 3818, 4553, 4763, 5498, 7388, 7598, 8333, 8543, 9278] : List ℕ) := hq
  have bound : 21 ≤ 2 ^ (3240 * q + 545) :=
    le_trans (by decide : 21 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route21 q hq' with h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact hA q h
  · exact hB q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
