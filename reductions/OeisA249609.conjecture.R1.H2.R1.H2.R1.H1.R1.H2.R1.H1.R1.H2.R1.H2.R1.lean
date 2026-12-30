import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 545 on 12 classes mod 9450.
   Unconditionally proves 127/252 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (0 finite column-22 checks), H2 (0 finite column-23 checks), and H3 (0 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
private def orb2 : Orbit := (10693908225, 1026085999, [
  (95,5960799632,0), (2520,7136890699,1), (2615,9016201982,1), (5040,2553787174,0), (5135,1377696107,0), (7560,8664591874,0), 
  (7655,4433098457,1), (10080,4081488349,0), (10175,7488500807,0), (12600,10192293049,0), (12695,10543903157,0), (15120,5609189524,0), 
  (15215,2905397282,1), (17640,1026085999,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 7508973454, [
  (22680,18508421914,1), (45360,10258835569,0), (68040,2009249224,0), (90720,13008697684,1), (113400,4759111339,1), (136080,15758559799,0), 
  (146255,6768259307,1), (158760,7508973454,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (97987168125, 21476590271, [
  (32855,75549502453,0), (127355,23704439953,1), (202955,1825823578,1), (264600,31638222521,1), (396900,36719038646,1), (524255,80319248203,0), 
  (599855,58440631828,1), (637655,96494907703,0), (850500,68137146521,0), (864455,30859058578,1), (1053455,25156101703,0), (1115100,78298778771,0), 
  (1204655,79386037078,0), (1223555,49419590953,0), (1247400,83379594896,1), (1374755,5662358203,0), (1488155,21838017703,0), (1530900,66270724271,1), 
  (1563755,97946569453,1), (1587600,82446383771,1), (1625400,27905378021,0), (1960655,56574209578,0), (1965600,26972166896,1), (2022300,43147826396,0), 
  (2041200,15877323521,0), (2211300,64404302021,0), (2225255,28992636328,0), (2362500,42214615271,0), (2414255,23289679453,0), (2475900,74565934271,0), 
  (2532600,90741593771,1), (2551500,63471090896,1), (2678855,93695274328,0), (2754455,71816657953,0), (2811155,79904487703,0), (2905655,28059425203,1), 
  (2924555,96080147203,1), (2948400,78713539271,0), (2981255,6180808828,0), (3061800,13077690146,0), (3189155,68498573953,1), (3213000,88875171521,0), 
  (3231900,61604668646,0), (3288600,77780328146,0), (3326400,23239322396,0), (3383100,39414981896,0), (3798900,27386927396,0), (3831755,29511086953,1), 
  (3912300,59738246396,1), (3926255,75653192578,0), (4001855,53774576203,1), (4063500,37548559646,0), (4115255,69950235703,1), (4176900,69899878646,1), 
  (4233600,86075538146,1), (4252500,58805035271,1), (4285355,94213724953,0), (4455455,20490046078,1), (4517100,68966667521,0), (4606655,74719981453,1), 
  (4625555,44753535328,0), (4852355,77104854328,0), (4965755,93280513828,1), (4989600,73114272521,0), (5027400,18573266771,1), (5084100,34748926271,1), 
  (5103000,7478423396,0), (5135855,19556834953,0), (5230355,65698940578,0), (5362655,51908153953,1), (5367600,17640055646,1), (5457155,63091453,0), 
  (5627255,24326580703,0), (5702855,2447964328,1), (5740655,40502240203,0), (5764500,32882504021,1), (5840100,21787660646,0), (5877900,65233823021,0), 
  (5967455,72853559203,0), (6156455,67150602328,1), (6218100,64300611896,0), (6274800,80476271396,1), (6477755,47656858828,1), (6520500,19921238396,1), 
  (6553355,25778242453,1), (6591155,63832518328,0), (6633900,52272557396,1), (6804000,2812367771,1), (6817955,96183837328,0), (7006955,90480880453,0), 
  (7063655,581542078,0), (7144200,1879156646,1), (7158155,46723647703,0), (7177055,16757201578,1), (7314300,50406135146,1), (7328255,70987136953,1), 
  (7441655,87162796453,1), (7578900,60567767396,0), (7668455,21526947328,1), (7914155,23911820203,0), (7975800,75810215771,1), (8027555,40087479703,0), 
  (8051400,64715372396,1), (8221500,15255182771,1), (8316000,74877004646,1), (8367755,88614458203,0), (8391600,63782161271,0), (8486100,25416815021,1), 
  (8505000,96133480271,0), (8632355,61032884953,1), (8707955,39154268578,0), (8769600,8307944396,1), (8826300,24483603896,0), (8901900,13388760521,1), 
  (8934755,71505587578,0), (9015300,45740079521,0), (9029255,19660525078,0), (9072000,61915739021,1), (9104855,95769076828,1), (9142655,35836184578,1), 
  (9166500,23550392771,0), (9185400,94267058021,0), (9218255,13957568203,0), (9336600,72077371271,1), (9388355,38221057453,1), (9482855,84363163078,1), 
  (9615155,70572376453,0), (9752400,60049316771,1), (9865800,92400635771,0), (9879755,42990803203,1), (9955355,21112186828,1), (9993155,59166462703,1), 
  (10035900,42940446146,1), (10092600,59116105646,1), (10130400,4575099896,0), (10187100,20750759396,1), (10206000,91467424646,0), (10333355,9706273078,0), 
  (10408955,85814824828,0), (10465655,93902654578,0), (10470600,3641888771,1), (10527300,19817548271,1), (10546200,90534213521,1), (10602900,8722704896,1), 
  (10635755,20178975703,0), (10716300,41074023896,0), (10730255,66321081328,1), (10805855,44442464953,0), (10867500,18884337146,0), (10886400,89601002396,0), 
  (10980900,51235656146,1), (11070455,16860891703,0), (11183855,33036551203,1), (11259455,11157934828,0), (11377800,66478104521,0), (11410655,65387870203,0), 
  (11580755,89651359453,1), (11623500,5923071521,0), (11656355,67772743078,0), (11718000,65544893396,1), (11769755,83948402578,1), (11793600,54450050021,0), 
  (11888100,16084703771,0), (11920955,40191169828,0), (11939855,10224723703,1), (12034355,56366829328,1), (12166655,42576042703,0), (12171600,96963001271,1), 
  (12247200,85868157896,1), (12303900,4056649271,1), (12431255,14994469453,1), (12474000,52583627771,0), (12506855,91103021203,1), (12568500,14218281521,1), 
  (12620255,9291512578,1), (12644100,3123438146,0), (12738600,62745260021,0), (12771455,63521447953,0), (12960455,57818491078,0), (13017155,65906320828,0), 
  (13022100,45636389396,1), (13097700,34541546021,1), (13111655,14061258328,0), (13154400,50717205521,1), (13267800,83068524521,0), (13281755,38324747578,0), 
  (13419000,60878837771,1), (13437900,33608334896,0), (13470755,32621790703,1), (13494600,49783994396,0), (13532400,93230156771,0), (13608000,82135313396,1), 
  (13735355,5040217453,0), (13867655,89236598953,0), (13872600,92296945646,0), (13929300,10485437021,0), (13948200,81202102271,0), (13962155,37391536453,1), 
  (13981055,7425090328,1), (14118300,31741912646,1), (14132255,61655025703,0), (14207855,39776409328,1), (14269500,9552225896,0), (14382900,41903544896,1), 
  (14491355,80215558078,1), (14661455,6491879203,0), (14723100,40970333771,0), (14779800,57145993271,1), (14812655,60721814578,1), (14831555,30755368453,0), 
  (14855400,46051149896,0), (14968800,78402468896,1), (15025500,94578128396,0), (15058355,63106687453,1), (15096155,3173795203,0), (15120000,56212782146,1), 
  (15195600,45117938771,0), (15309000,77469257771,0), (15322955,35525114203,0), (15341855,5558668078,0), (15436355,51700773703,0), (15630300,5819381396,0), 
  (15649200,76536046646,0), (15663155,84052092703,1), (15682055,54085646578,0), (15738755,62173476328,0), (15819300,27075857021,0), (15946655,26504073328,1), 
  (15970500,4886170271,1), (15989400,75602835521,1), (16046100,91778495021,1), (16140600,53413148771,1), (16173455,58855392328,1), (16192355,28888946203,0), 
  (16286855,75031051828,1), (16419155,61240265203,1), (16499700,25209434771,0), (16513655,9395202703,1), (16556400,41385094271,1), (16797155,49834351453,1), 
  (16821000,51546726521,0), (16872755,27955735078,0), (16991100,2086536896,0), (17023955,82185670453,1), (17137355,374161828,1), (17269655,84570543328,1), 
  (17331300,1153325771,0), (17439755,10846864453,0), (17534255,56988970078,1), (17647655,73164629578,0), (17671500,220114646,1), (17747100,87112439396,0), 
  (17784900,32571433646,0), (17860500,21476590271,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 20857097603, [
  (18900,61399936478,0), (51755,61527525454,0), (189000,34336813853,0), (221855,96989548204,1), (245700,57978162353,1), (283500,41076671978,1), 
  (316355,18703503829,0), (373055,30524178079,1), (448655,46285077079,0), (562055,69926425579,1), (623700,84937594853,1), (713255,3461055454,0), 
  (788855,19221954454,1), (793800,57874472228,0), (826655,27102403954,0), (869400,24071491478,0), (902255,42863302954,1), (1020600,54452698103,1), 
  (1039500,94995536978,0), (1072355,78325325704,1), (1096200,20649717353,0), (1166855,39281329,1), (1223555,11859955579,1), (1266300,91573762853,1), 
  (1299155,27620854579,0), (1393655,47321978329,1), (1474200,47609149853,1), (1530900,71250498353,0), (1549800,13806169103,1), (1563755,82784001079,0), 
  (1644300,20546027228,0), (1719900,84730214603,0), (1752755,24199080454,1), (1890000,57667091978,1), (1922855,59661103204,0), (1946700,81308440478,1), 
  (2017355,79362226954,0), (2074055,91182901204,1), (2116800,54245317853,1), (2149655,8956632079,1), (2244155,28657755829,1), (2263055,32597980579,1), 
  (2324700,10280704853,1), (2414255,64119778579,1), (2527655,87761127079,0), (2551500,6858930728,0), (2603255,5534857954,0), (2697755,25235981704,0), 
  (2754455,37056655954,1), (2773355,40996880704,0), (2797200,43979995478,1), (3000155,88279577704,0), (3175200,70939427978,0), (3250800,37136447228,0), 
  (3378155,69096904579,1), (3402000,67517653853,0), (3572100,40454531228,1), (3591000,80997370103,0), (4101300,97795170353,0), (4115255,26791333579,0), 
  (4190855,42552232579,1), (4228655,50432682079,1), (4252500,30189208853,0), (4304255,66193581079,1), (4498200,67310273603,0), (4592700,74050131728,0), 
  (4701155,50951132704,0), (4814555,74592481204,0), (4876200,94269706103,0), (4932900,19923886478,0), (4965755,8127111079,1), (5041355,23888010079,1), 
  (5079155,31768459579,0), (5103000,90847931978,0), (5121900,33403602728,1), (5154755,47529358579,0), (5249255,67230482329,1), (5273100,63784809353,1), 
  (5305955,79051156579,1), (5419355,4705336954,0), (5443200,36721686728,0), (5476055,16526011204,0), (5518800,2918705978,0), (5646155,51988033954,0), 
  (5816255,87450056704,1), (5891855,5223787579,0), (5896800,29878138478,0), (5929655,13104237079,1), (5972400,94062325853,1), (6005255,28865136079,0), 
  (6123600,26456364353,0), (6142500,66999203228,1), (6156455,60386934079,1), (6175355,64327158829,0), (6199200,90640551728,0), (6237000,73739061353,1), 
  (6269855,84028282579,0), (6326555,95848956829,0), (6369300,63577429103,0), (6402155,13622687704,1), (6633900,43254164603,0), (6652800,83797003478,1), 
  (6666755,68785834204,1), (6780155,92427182704,1), (6804000,16191041978,0), (6855755,10200913579,1), (6974100,87115087478,0), (7025855,45662936329,1), 
  (7087500,36410616353,1), (7177055,77184734329,1), (7427700,80271539228,0), (7484400,5925719603,0), (7592855,65882510704,0), (7654500,76849765103,1), 
  (7673400,19405435853,0), (7800755,11237814829,0), (7824600,49786642478,1), (7843500,90329481353,0), (7857455,23058489079,0), (7876355,26998713829,1), 
  (7900200,15983661728,0), (7970855,46699837579,1), (7994700,22723519853,1), (8027555,58520511829,0), (8070300,86907707228,1), (8278200,42943094228,1), 
  (8353800,9140113478,0), (8556755,70859636704,0), (8694000,53001036353,1), (8750700,76642384853,0), (8788500,59740894478,1), (8821355,28035615079,0), 
  (8920800,49579262228,0), (8953655,55617188329,1), (9048155,75318312079,1), (9128700,5614649228,1), (9218255,12793166704,0), (9293855,28554065704,0), 
  (9298800,76538694728,1), (9331655,36434515204,0), (9355500,2192875103,1), (9374400,42735713978,1), (9544500,15672591353,0), (9577355,87657436954,1), 
  (9601200,39313939853,1), (9671855,9371392579,0), (9695700,46053797978,0), (9804155,36952965829,0), (10035900,89914720853,1), (10054800,32470391603,0), 
  (10206000,62851598228,0), (10395000,76331314478,0), (10451700,1985494853,0), (10489500,83071172603,1), (10522355,88694338204,0), (10546200,8725352978,1), 
  (10621800,72909540353,1), (10654655,18288743329,1), (10749155,37989867079,1), (10768055,41930091829,0), (10886400,52586275853,1), (10919255,73451889829,1), 
  (10994855,89212788829,0), (10999800,1881804728,1), (11032655,97093238329,0), (11056500,25523153228,0), (11108255,14866969204,1), (11259455,46388767204,0), 
  (11278355,50328991954,0), (11372855,70030115704,1), (11599655,19325644579,1), (11618555,23265869329,0), (11845355,70548566329,1), (11850300,62540527853,1), 
  (11925900,28737547103,0), (11958755,94189914829,0), (12096000,1674424478,1), (12109955,27724544704,0), (12247200,32055631103,1), (12322800,96239818478,1), 
  (12355655,78947466454,0), (12530700,52275205478,1), (12587400,75916553978,1), (12606300,18472224728,1), (12695855,51884343829,0), (12700800,25212082853,1), 
  (12946500,62333147603,0), (12979355,13000546954,1), (13003200,85974496103,1), (13130555,44522344954,1), (13173300,58911373478,0), (13206155,60283243954,0), 
  (13300655,79984367704,1), (13319555,83924592454,1), (13381200,14946760478,0), (13437900,38588108978,1), (13456800,79130947853,0), (13546355,33220121329,0), 
  (13551300,85870805978,1), (13659755,56861469829,1), (13797000,25004702603,1), (13924355,14037448204,0), (13948200,55385909228,1), (13981055,25858122454,0), 
  (14023800,21582928478,0), (14151155,61320145204,0), (14170055,65260369954,0), (14288400,1259663978,0), (14321255,96782167954,0), (14401800,48542360978,1), 
  (14434655,22436348329,0), (14510255,38197247329,1), (14604755,57898371079,0), (14661455,69719045329,1), (14704200,11317606103,0), (14831555,7193899954,1), 
  (14874300,82241651603,0), (15020555,46596147454,1), (15157800,4474057853,0), (15247355,93878844454,1), (15327900,75398103353,1), (15360755,19533024829,0), 
  (15479100,7792141853,0), (15498000,48334980728,0), (15625355,74696171329,1), (15649200,78716187353,0), (15757655,4290576454,1), (15932700,948593603,0), 
  (15989400,24589942103,1), (16008300,65132780978,1), (16102800,71872639103,1), (16178400,38069658353,0), (16305755,20569926079,1), (16348500,11006535728,1), 
  (16362455,32390600329,1), (16443000,17746393853,1), (16721555,9267702454,0), (16783200,61607316728,0), (16839900,85248665228,1), (16858800,27804335978,1), 
  (16948355,56550399454,1), (16953300,34544194103,0), (16986155,64430848954,0), (17061755,80191747954,0), (17156255,1905703579,1), (17180100,31122419978,0), 
  (17199000,71665258853,0), (17231855,17666602579,1), (17383055,49188400579,1), (17425800,68243484728,1), (17572055,88590648079,0), (17803800,95202917228,1), 
  (17836655,45766626454,0), (17860500,20857097603,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 14033133826, [
  (37800,132654636826,1), (50400,30658117201,1), (64355,79746117443,1), (89555,119286618443,0), (102155,139056868943,1), (107100,67053351076,0), 
  (113400,86823601576,0), (144900,44137833451,1), (146255,66715725068,1), (184055,126026476568,1), (196655,4259706443,1), (202955,14144831693,0), 
  (207900,100303317826,0), (253355,93225833693,0), (278555,132766334693,0), (283500,54472282576,0), (296100,94012783576,0), (321300,31556764951,1), 
  (333900,71097265951,1), (378000,67951998826,0), (385655,17739422693,1), (390600,107492499826,0), (391955,27624547943,1), (415800,45036481201,0), 
  (428400,84576982201,0), (442355,106705549943,0), (472500,81431715076,1), (480155,24479280818,1), (485100,120972216076,1), (491400,140742466576,0), 
  (504000,38745946951,0), (522900,98056698451,1), (524255,93675157568,1), (529200,117826948951,0), (555755,1563763193,1), (567000,94911431326,0), 
  (579600,134451932326,1), (580955,41104264193,0), (599855,70759639943,1), (604800,71995913701,1), (617400,111536414701,1), (618755,100415015693,1), 
  (631355,120185266193,0), (650255,8303621318,1), (674100,6394627951,0), (680400,26164878451,0), (693000,65705379451,0), (694355,77499498068,1), 
  (699300,85475629951,0), (713255,107154873818,1), (718200,3249360826,0), (725855,126925124318,0), (744755,15043479443,1), (751055,24928604693,0), 
  (756000,121870863826,0), (769955,54583980443,0), (774900,39644594701,0), (793800,98955346201,0), (806400,138495847201,0), (845555,31668462818,0), 
  (850500,135350580076,1), (863100,33354060451,0), (864455,61323838568,1), (883355,90979214318,1), (902255,120634590068,0), (907200,30208793326,1), 
  (940055,38408320943,0), (957600,46833776701,0), (963900,66604027201,0), (982800,125914778701,0), (996755,127374448193,0), (1009355,5607678068,0), 
  (1039500,20772991951,1), (1047155,64918429568,1), (1052100,60313492951,0), (1053455,74803554818,1), (1077300,139394494951,0), (1089900,37397975326,1), 
  (1103855,12347536193,1), (1122755,42002911943,0), (1134000,34252708201,1), (1141655,71658287693,0), (1146600,73793209201,1), (1152900,93563459701,1), 
  (1184400,50877691576,1), (1190700,70647942076,0), (1198355,19087394318,1), (1217255,48742770068,0), (1228500,47732424451,0), (1236155,78398145818,1), 
  (1241100,87272925451,1), (1242455,88283271068,1), (1261355,117938646818,0), (1278900,64357407826,1), (1330655,85138003943,0), (1336955,95023129193,1), 
  (1341900,120522892201,0), (1354500,18526372576,1), (1355855,124678504943,1), (1360800,38296623076,0), (1379700,97607374576,0), (1387355,32567110568,0), 
  (1425155,91877862068,0), (1431455,101762987318,1), (1449000,32006088826,1), (1450355,131418363068,1), (1474200,111087090826,1), (1519655,98617720193,1), 
  (1525955,108502845443,0), (1544855,138158221193,1), (1563755,26276576318,0), (1568700,124566807076,1), (1614155,105357578318,0), (1638000,58965521326,1), 
  (1656900,118276272826,1), (1663200,138046523326,0), (1670855,52786684943,0), (1696055,92327185943,0), (1713600,13134486076,1), (1714955,121982561693,1), 
  (1738800,92215488076,1), (1751400,131755989076,1), (1752755,39756292568,0), (1784255,89181918818,1), (1790555,99067044068,0), (1803155,118837294568,1), 
  (1827000,85924953826,1), (1828355,16840774943,0), (1847255,46496150693,0), (1859855,66266401193,0), (1927800,119174920576,1), (1941755,53236008818,0), 
  (1954355,73006259318,0), (1984500,14033133826,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (141537020625, 32305638076, [
  (32855,133814757068,1), (37800,9390120451,0), (44100,29160370951,1), (56700,68700871951,1), (94500,45785354326,1), (100800,65555604826,0), 
  (132300,22869836701,1), (138600,42640087201,1), (151200,82180588201,1), (152555,38558095568,0), (165155,58328346068,0), (190355,97868847068,0), 
  (195300,79035321076,1), (202955,117639097568,0), (233100,56119803451,0), (245700,95660304451,1), (247055,45297953693,1), (259655,65068204193,1), 
  (283500,72744786826,1), (284855,104608705193,0), (297455,124378955693,0), (316355,12497310818,1), (321300,49829269201,1), (327600,69599519701,1), 
  (340200,109140020701,0), (354155,71808062318,0), (391955,131118813818,0), (410855,19237168943,0), (415800,63308985451,1), (434700,122619736951,0), 
  (436055,58777669943,0), (472500,99704219326,0), (473855,118088421443,0), (486455,137858671943,0), (505355,25977027068,1), (510300,76788701701,0), 
  (530555,65517528068,1), (568355,124828279568,0), (573300,132954186076,0), (580955,3061509443,1), (611100,110038668451,0), (623700,8042148826,0), 
  (662855,131568137693,0), (667800,4896881701,0), (675455,9801367568,0), (694355,39456743318,1), (719555,78997244318,0), (732155,98767494818,1), 
  (756000,140143368076,0), (757355,138307995818,1), (769955,16541225693,0), (788855,46196601443,1), (793800,117227850451,1), (800100,136998100951,1), 
  (814055,85737102443,0), (826655,105507352943,0), (856800,31856314201,1), (883355,52936459568,1), (907200,48481297576,1), (908555,92476960568,0), 
  (921155,112247211068,1), (946355,10250691443,0), (951300,45336030451,0), (982800,2650262326,1), (1003055,99216818693,0), (1053455,36760800068,1), 
  (1072355,66416175818,1), (1077300,16129978576,0), (1096200,75440730076,0), (1097555,105956676818,0), (1134000,52525212451,0), (1135355,23730407693,1), 
  (1140300,72295462951,1), (1147955,43500658193,0), (1166855,73156033943,0), (1178100,49379945326,0), (1190700,88920446326,0), (1192055,112696534943,0), 
  (1204655,132466785443,1), (1228500,66004928701,0), (1242455,50240516318,1), (1272600,62859661576,1), (1285200,102400162576,0), (1329300,99254895451,0), 
  (1336955,56980374443,1), (1355855,86635750193,1), (1360800,56569127326,1), (1367100,76339377826,1), (1379700,115879878826,0), (1393655,4409481068,0), 
  (1417500,92964361201,1), (1418855,43949982068,1), (1423800,112734611701,1), (1461600,89819094076,1), (1512000,106444077451,1), (1513355,50689840193,1), 
  (1518300,126214327951,0), (1525955,70460090693,1), (1544855,100115466443,0), (1549800,83528559826,0), (1568700,1302290701,1), (1582655,17889197318,0), 
  (1606500,119923793701,0), (1612800,139694044201,1), (1650600,116778526576,1), (1663200,14782006951,0), (1664555,4858804943,0), (1714955,83939806943,1), 
  (1738800,110487992326,1), (1757700,28261723201,0), (1759055,11598663068,1), (1796855,70909414568,0), (1809455,90679665068,0), (1839600,2200938451,1), 
  (1891355,77649272693,1), (1896300,38596172326,1), (1903955,97419523193,0), (1946700,55221155701,0), (1960655,44848629818,0), (1984500,32305638076,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 136930680517, [
  (32855,259760073206,1), (89555,182614620206,1), (373055,90848859581,1), (1563755,234563372831,0), (3094655,209366672456,0), (3321455,194746364831,0), 
  (3604955,102980604206,1), (3969000,115155754267,1), (4115255,290556040331,1), (4455455,121644826706,0), (4682255,107024519081,1), (5135855,77783903831,0), 
  (5646155,265359339956,0), (5872955,250739032331,0), (5953500,104268291142,0), (6156455,158973271706,0), (6893555,37966895831,1), (7006955,177637494206,0), 
  (7233755,163017186581,0), (7687355,133776571331,0), (8027555,258826862081,0), (8197655,27390503081,1), (8707955,214965939206,0), (8764655,137820486206,0), 
  (9445055,93959563331,0), (9558455,233630161706,1), (9785255,219009854081,1), (10238855,189769238831,0), (10295555,112623785831,0), (10579055,20858025206,1), 
  (11769755,164572538456,0), (11996555,149952230831,0), (12109955,289622829206,0), (12336755,275002521581,0), (12620255,183236760956,1), (12847055,168616453331,1), 
  (13527455,124755530456,1), (14888255,37033684706,1), (15341855,7793069456,1), (15398555,224609120831,0), (15682055,132843360206,1), (15876000,49830975517,0), 
  (16362455,88982437331,1), (16419155,11836984331,0), (16872755,276557873456,0), (17439755,93026352206,0), (17860500,38943512392,0), (17950055,280601788331,1), 
  (18630455,236740865456,1), (19651055,23968728956,0), (19991255,149019019706,1), (20274755,57253259081,0), (20785055,244828695206,0), (20955155,13392336206,1), 
  (21181955,292733532956,1), (21522155,123822319331,0), (21829500,17168586142,1), (22202555,79961396456,1), (22542755,205011687206,1), (22826255,113245926581,1), 
  (23506655,69385003706,0), (23733455,54764696081,0), (23814000,6281123017,1), (24073655,179814986831,0), (24754055,135954063956,1), (24867455,275624662331,0), 
  (25094255,261004354706,0), (25547855,231763739456,1), (25888055,62852525831,1), (26058155,125377671206,1), (26284955,110757363581,0), (26568455,18991602956,1), 
  (26625155,235807654331,1), (27078755,206567039081,1), (27418955,37655825456,0), (28156055,210610953956,1), (28609655,181370338706,1), (28836455,166750031081,1), 
  (30197255,79028185331,1), (30480755,281223929081,0), (30707555,266603621456,0), (30991055,174837860831,1), (31387955,222742698581,1), (31671455,130976937956,1), 
  (32181755,24590869706,0), (32521955,149641160456,1), (32748755,135020852831,0), (33032255,43255092206,0), (33542555,230830528331,0), (33736500,245805311767,0), 
  (34279655,109824152456,1), (34960055,65963229581,1), (35073455,205633827956,0), (35721000,234917848642,0), (36264155,55386836831,1), (36490955,40766529206,1), 
  (36831155,165816819956,1), (37284755,136576204706,0), (37511555,121955897081,0), (38135255,155240427206,1), (38645555,48854358956,0), (38815655,111379504331,1), 
  (39690000,213142922392,1), (40063055,177948564581,0), (40176455,23657658581,0), (40403255,9037350956,0), (40856855,273758240081,1), (40913555,196612787081,1), 
  (41197055,104847026456,1), (41367155,167372171831,1), (41674500,202255459267,1), (41877455,60986103581,0), (41934155,277802154956,1), (42387755,248561539706,0), 
  (42614555,233941232081,0), (43465055,252605454581,0), (43748555,160839693956,1), (44485655,39833318081,0), (44939255,10592702831,1), (45279455,135642993581,1), 
  (45506255,121022685956,1), (46470155,279357506831,0), (46696955,264737199206,0), (47717555,51965062706,1), (48057755,177015353456,1), (48568055,70629285206,1), 
  (48851555,272825028956,0), (49248455,26768362331,1), (49531955,228964106081,1), (49588655,151818653081,1), (50042255,122578037831,0), (50382455,247628328581,0), 
  (50609255,233008020956,1), (51062855,203767405706,0), (51119555,126621952706,0), (51597000,147818143642,1), (52820555,163950397706,1), (52933955,9659491706,1), 
  (53581500,136930680517,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 232027004036, [
  (907200,89556772286,0), (1020600,145238369411,1), (1360800,18321656411,1), (1417500,193143207161,1), (2130755,125733900223,0), (2551500,162036169661,1), 
  (2608200,42896216036,0), (2891700,35119456661,1), (3912300,242292326411,0), (4115255,147508826473,0), (5103000,92045335286,1), (5159700,266866886036,0), 
  (5443200,259090126661,0), (6010200,243536607911,0), (6180300,180078251411,0), (6463800,172301492036,1), (6520500,53161538411,0), (6633900,108843135536,1), 
  (7654500,22054500911,0), (7711200,196876051661,1), (7994700,189099292286,1), (8731800,110087417036,0), (9015300,102310657661,0), (9072000,277132208411,1), 
  (10068755,212833605223,1), (11113200,103554939161,1), (11283300,40096582661,1), (11566800,32319823286,1), (11623500,207141374036,0), (12814200,56894382911,0), 
  (13267800,279620771411,0), (13608000,152704058411,0), (14037755,256383457723,0), (14175000,137150539661,1), (14288400,192832136786,1), (15195600,50361905036,0), 
  (15309000,106043502161,0), (15819300,209629937036,1), (16329600,19254867536,1), (16386300,194076418286,1), (16839900,122841302411,1), (17747100,274332575036,1), 
  (17917200,210874218536,0), (18200700,203097459161,1), (18711000,12722389661,1), (18881100,243225537536,0), (18937800,124085583911,1), (19221300,116308824536,1), 
  (19278000,291130375286,1), (19991255,27746732098,1), (20412000,260023337786,0), (20752200,133106624786,1), (21262500,236693059661,0), (21432600,173234703161,0), 
  (21942900,276821138036,1), (21975755,49521658348,0), (22850100,134350906286,0), (23020200,70892549786,1), (23870700,47562271661,1), (24324300,270288660161,1), 
  (25401600,64360071911,1), (25571700,901715411,0), (25855200,287086460411,0), (26025300,223628103911,1), (26422200,271532941661,0), (26592300,208074585161,1), 
  (26932500,81157872161,1), (27929255,114846437098,0), (27953100,288330741911,0), (28123200,224872385411,1), (28406700,217095626036,1), (28973700,201542107286,0), 
  (29087100,257223704411,1), (29484000,11167037786,0), (30618000,274021504661,1), (30674700,154881551036,1), (30958200,147104791661,1), (31468500,250691226536,1), 
  (31525200,131551272911,0), (31638600,187232870036,0), (31898255,158396289598,1), (32148900,290819304911,1), (33056100,148349073161,1), (33509700,77113957286,1), 
  (34076700,61560438536,0), (34190100,117242035661,1), (34246800,292063586411,1), (34530300,284286827036,0), (34587000,165146873411,1), (34700400,220828470536,1), 
  (35607600,78358238786,0), (35777700,14899882286,1), (36061200,7123122911,1), (36231300,237626270786,0), (36741600,47251201286,0), (36798300,222072752036,1), 
  (37138500,95156039036,0), (37851755,223721068348,1), (38159100,8367404411,0), (39123000,40718723411,0), (39349800,152081917661,0), (39690000,25165204661,1), 
  (39836255,245495994598,1), (40880700,168879717911,0), (41334300,97644602036,1), (41901300,82091083286,1), (42184800,74314323911,0), (42354900,10855967411,1), 
  (43262100,162347240036,1), (43375500,218028837161,1), (43715700,91112124161,1), (43885800,27653767661,1), (44282700,75558605411,1), (44736300,4323489536,0), 
  (44793000,179145040286,1), (45789755,16859268973,0), (45927000,148038002786,1), (45983700,28898049161,0), (46777500,124707724661,0), (46834200,5567771036,1), 
  (46947600,61249368161,1), (47004300,236070918911,0), (47287800,228294159536,1), (47344500,109154205911,0), (47457900,164835803036,0), (48478500,78047168411,0), 
  (48818700,245091959786,1), (48988800,181633603286,1), (49385700,229538441036,0), (49499100,285220038161,1), (49758755,60409121473,0), (49896000,39163371536,1), 
  (50916600,246336241286,1), (51540300,111642768911,1), (52050600,215229203786,1), (52107300,96089250161,0), (52390800,88312490786,1), (52447500,263134041536,0), 
  (53581500,232027004036,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 872498183296, [
  (2074055,52990915403,1), (2244155,417876465278,1), (2754455,630648601778,0), (3604955,691307324903,0), (3775055,174308361653,1), (4115255,22194948278,1), 
  (8367755,325488563903,1), (8707955,173375150528,0), (8878055,538260700403,0), (9728555,598919423528,1), (9898655,81920460278,0), (11259455,355351319903,1), 
  (11429555,720236869778,0), (13300655,324555352778,1), (15309000,410558676421,1), (16362455,719303658653,1), (16532555,202304695403,0), (17383055,262963418528,1), 
  (18063455,840621104903,1), (18913955,19395314903,1), (22963500,620531179546,0), (23676755,535461067028,1), (25037555,808891926653,0), (25717955,504665099903,1), 
  (26738555,48324859778,0), (28609655,534527855903,0), (29630255,78187615778,0), (31331255,199505062028,1), (31671455,47391648653,1), (32692055,472935921653,0), 
  (33202355,685708058153,1), (33372455,168709094903,0), (34222955,229367818028,0), (34733255,442139954528,1), (36264155,198571850903,1), (38272500,158591672671,0), 
  (38985755,745433570153,1), (39496055,76321193528,1), (40346555,136979916653,0), (40516655,501865466528,0), (40856855,349752053153,0), (41026955,714637603028,0), 
  (42047555,258297362903,0), (42387755,106183949528,1), (43918655,744500359028,0), (45927000,368564175796,0), (47150555,622249701653,1), (48001055,682908424778,1), 
  (48171155,165909461528,0), (48681455,378681598028,0), (49531955,439340321153,1), (50042255,652112457653,0), (51573155,408544354028,0), (55825655,711837969653,0), 
  (56335955,42725593028,1), (61236000,788509182046,1), (61949255,619450068278,0), (62289455,467336654903,1), (62459555,832222204778,1), (63310055,10996414778,1), 
  (63820355,223768551278,0), (64840955,649312824278,1), (65351255,862084960778,1), (66882155,618516857153,0), (68890500,116597172046,0), (69603755,283494063278,0), 
  (69943955,131380649903,1), (70114055,496266199778,1), (71474855,769697059403,1), (72495455,313356819278,1), (73005755,526128955778,0), (77258255,829422571403,0), 
  (77598455,677309158028,0), (77768555,160310194778,0), (78789155,585854467778,1), (79129355,433741054403,1), (80320055,342286364153,0), (84199500,536542178296,0), 
  (84912755,493466566403,0), (85252955,341353153028,0), (85423055,706238702903,1), (86273555,766897426028,1), (90866255,36193115153,0), (91854000,746514681421,1), 
  (92567255,157510561403,1), (93928055,430941421028,0), (94098155,795826970903,1), (94608455,126714594278,1), (95458955,187373317403,0), (98520755,582121623278,1), 
  (100221755,703439069528,1), (100732055,34326692903,1), (102262955,672643102403,1), (103113455,733301825528,0), (103283555,216302862278,1), (105154655,702505858403,0), 
  (106175255,246165618278,0), (107163000,284575174546,1), (107876255,367483064528,1), (108216455,215369651153,1), (109237055,640913924153,1), (109407155,123914960903,1), 
  (110767955,397345820528,0), (110938055,762231370403,0), (114817500,494547677671,1), (116041055,244299196028,1), (116891555,304957919153,0), (117401855,517730055653,1), 
  (118592555,426275365403,1), (118932755,274161952028,0), (120463655,30593848403,0), (125056355,181774050653,0), (126076955,607318323653,0), (130126500,32608170796,0), 
  (130839755,241499562653,0), (132710855,727702558778,1), (132880955,210703595528,1), (133901555,636247868528,0), (134241755,484134455153,0), (135772655,240566351528,0), 
  (136793255,666110624528,1), (137781000,242580673921,1), (138494255,787428070778,0), (139004555,118315694153,1), (140025155,543859967153,0), (140535455,756632103653,0), 
  (141556055,300291863528,1), (141896255,148178450153,1), (144447755,330154619528,0), (146148755,451472065778,0), (146659055,664244202278,0), (149040455,481334821778,0), 
  (149210555,846220371653,0), (149550755,694106958278,0), (151081655,450538854653,1), (153090000,662525680171,1), (153803255,115516060778,0), (155334155,753832470278,1), 
  (155844455,84720093653,0), (158736155,114582849653,0), (160744500,872498183296,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 920367659644, [
  (340200,95409025144,0), (510300,956762893519,1), (850500,131804259019,0), (1360800,168199492894,1), (1530900,1029553361269,0), (1563755,1260287886392,1), 
  (1871100,204594726769,1), (2041200,1065948595144,1), (2551500,1102343829019,0), (2891700,277385194519,1), (3061800,1138739062894,0), (3402000,313780428394,0), 
  (3572100,1175134296769,0), (3912300,350175662269,1), (4082400,1211529530644,0), (4115255,714359378267,0), (4422600,386570896144,1), (4592700,1247924764519,0), 
  (5103000,10486812769,0), (5443200,459361363894,1), (5613300,46882046644,0), (5953500,495756597769,1), (6123600,83277280519,1), (6463800,532151831644,1), 
  (6633900,119672514394,1), (6666755,168430870142,1), (7144200,156067748269,0), (7654500,192462982144,1), (8164800,228858216019,0), (8505000,677732767144,1), 
  (8675100,265253449894,1), (9015300,714128001019,0), (9185400,301648683769,0), (9218255,896335547642,0), (9525600,750523234894,1), (9695700,338043917644,1), 
  (10206000,374439151519,0), (10546200,823313702644,0), (10716300,410834385394,1), (11056500,859708936519,1), (11566800,896104170394,0), (11769755,350407039517,0), 
  (12077100,932499404269,1), (12247200,520020087019,0), (12757500,556415320894,0), (13097700,1005289872019,0), (13267800,592810554769,0), (13608000,1041685105894,0), 
  (13778100,629205788644,1), (14288400,665601022519,0), (14321255,1078311717017,1), (14628600,1114475573644,0), (14798700,701996256394,0), (15309000,738391490269,1), 
  (15649200,1187266041394,0), (15819300,774786724144,1), (16159500,1223661275269,0), (16329600,811181958019,0), (16669800,1260056509144,0), (16872755,532383208892,0), 
  (17180100,22618557394,0), (17350200,883972425769,0), (17860500,920367659644,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 329132305717, [
  (32855,572223998681,1), (510300,1166222684842,0), (543155,353852595431,0), (713255,1130284251431,0), (1020600,729479878342,1), (1053455,135481192181,0), 
  (1223555,911912848181,0), (1530900,292737071842,0), (1563755,1190942974556,0), (1733855,693541444931,1), (2041200,1129827450967,0), (2074055,972571571306,0), 
  (2551500,693084644467,1), (2584355,754200168056,0), (2754455,256798638431,1), (3061800,256341837967,0), (3264755,38427235181,1), (3572100,1093432217092,1), 
  (3604955,317457361556,0), (3775055,1093889017556,0), (4082400,656689410592,0), (4115255,99085958306,1), (4285355,875517614306,0), (4592700,219946604092,0), 
  (4625555,1154547740681,1), (5103000,1057036983217,1), (5305955,438774807806,0), (5613300,620294176717,0), (5646155,717804934181,1), (5816255,220403404556,0), 
  (6123600,183551370217,0), (6156455,499433530931,1), (6633900,1020641749342,1), (6666755,281062127681,0), (6836855,1057493783681,1), (7144200,583898942842,1), 
  (7177055,62690724431,1), (7654500,147156136342,0), (7687355,1118152506806,0), (7857455,620750977181,0), (8197655,899781103556,0), (8367755,402379573931,0), 
  (8675100,547503708967,0), (8707955,681409700306,1), (8878055,184008170681,0), (9185400,110760902467,0), (9218255,463038297056,1), (9388355,1239469953056,0), 
  (9728555,244666893806,0), (10206000,511108475092,1), (10238855,26295490556,0), (10408955,802727146556,1), (10716300,74365668592,1), (10749155,1081757272931,0), 
  (10919255,584355743306,1), (11226600,911456047717,1), (11259455,863385869681,1), (11429555,365984340056,0), (11736900,474713241217,0), (11769755,645014466431,0), 
  (11939855,147612936806,1), (12247200,37970434717,0), (12280055,426643063181,0), (12757500,875060813842,1), (12790355,208271659931,0), (12960455,984703315931,0), 
  (13300655,1263733442306,0), (13470755,766331912681,1), (13778100,1575200842,1), (13810955,1045362039056,0), (13981055,547960509431,0), (14288400,838665579967,1), 
  (14321255,826990635806,0), (14491355,329589106181,0), (14798700,401922773467,1), (14831555,608619232556,0), (15309000,1239013152592,0), (15511955,1166679485306,0), 
  (15819300,802270346092,0), (16022255,948308082056,0), (16329600,365527539592,1), (16362455,1227338208431,0), (16532555,729936678806,0), (16839900,1202617918717,1), 
  (16872755,1008966805181,1), (17350200,765875112217,0), (17383055,790595401931,0), (17860500,329132305717,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (1273833185625, 1165614893273, [
  (18900,1215489843398,0), (113400,191031408398,0), (283500,639905959523,1), (335255,1072328003389,1), (359100,839405760023,0), (373055,697591891639,0), 
  (391955,510223835764,1), (486455,847216742014,0), (543155,285112574389,1), (656555,434737424764,0), (675455,247369368889,0), (713255,1146466442764,1), 
  (869400,912196227773,1), (1185755,283764602764,0), (1242455,995493620764,0), (1304100,785486895023,1), (1355855,1145118471139,1), (1360800,935111745398,0), 
  (1507055,920007209764,0), (1525955,732639153889,1), (1563755,357903042139,1), (1663200,459277761773,0), (1719900,608902612148,0), (1814400,858277362773,1), 
  (1847255,95048575264,1), (1871100,1007902213148,0), (2041200,182943578648,1), (2092955,206930220139,1), (2154600,482193279398,0), (2173500,532068229523,1), 
  (2187455,543923126389,1), (2211300,631818129773,1), (2244155,1255652144389,0), (2551500,255734046398,0), (2584355,430693509889,0), (2835000,1003858298273,0), 
  (2853900,1053733248398,0), (2886755,1254304172764,0), (2891700,1153483148648,1), (2910600,1203358098773,0), (3005100,178899663773,0), (3037955,1029192911389,0), 
  (3056855,841824855514,0), (3094655,467088743764,1), (3113555,279720687889,0), (3208055,616713594139,1), (3264755,54609426514,0), (3420900,2315380898,1), 
  (3434855,915963294889,1), (3515400,251690131523,1), (3548255,1065588145264,1), (3685500,700564682648,0), (3704400,750439632773,0), (3742200,850189533023,1), 
  (3761100,900064483148,1), (3793955,1177469790139,1), (3855600,1149439233773,0), (3874500,1199314183898,1), (3912300,25230898523,1), (3964055,764990472889,0), 
  (4115255,539879211514,1), (4252500,922980000773,1), (4422600,98021366273,1), (4554900,447146017148,1), (4587755,951010557139,0), (4592700,546895917398,0), 
  (4644455,388906389514,1), (4725000,896020568273,0), (4757855,538531239889,1), (4762800,995770468523,1), (4795655,163795128139,1), (4909055,313419978514,0), 
  (4965755,1025148996514,0), (5121900,669561335273,1), (5135855,612669679264,1), (5386500,93977451398,1), (5405400,143852401523,0), (5476055,1061544230389,0), 
  (5494955,874176174514,1), (5575500,592726952648,1), (5613300,692476852898,0), (5816255,236585595889,0), (5915700,216642869273,1), (5986355,1097939464264,0), 
  (6066900,615642470273,0), (6312600,1264016821898,0), (6345455,85612773889,1), (6439955,422605680139,1), (6515555,946966642264,1), (6610055,10126362889,0), 
  (6628955,1096591492639,0), (6917400,312348854648,0), (6974100,461973705023,1), (7139255,1132986726514,1), (7144200,910848256148,1), (7195955,570882558889,1), 
  (7290455,907875465139,0), (7314300,85889621648,1), (7460555,495396147889,0), (7654500,983638723898,1), (7673400,1033513674023,1), (7687355,794645848639,0), 
  (7824600,158680089398,1), (7989755,344423325889,1), (7994700,607554640523,1), (8013600,657429590648,0), (8027555,1243520399764,0), (8108100,906804341273,1), 
  (8127000,956679291398,0), (8140955,119312064514,0), (8216555,643673026639,0), (8467200,580595208023,1), (8523900,730220058398,0), (8537855,6082448014,0), 
  (8618400,979594809023,1), (8675100,1129219659398,1), (8807400,204511124648,1), (8840255,829693110889,1), (8845200,304261024898,1), (8864100,354135975023,0), 
  (8958600,603510725648,1), (8977500,653385675773,0), (8991455,604581849514,1), (9010355,417213793639,1), (9048155,42477681889,1), (9161555,192102532264,0), 
  (9180455,4734476389,1), (9355500,377051492648,1), (9374400,426926442773,0), (9501755,640977083389,0), (9657900,1175050694648,1), (9690755,41129710264,0), 
  (9714600,50842359398,0), (9728555,940226784139,1), (9828000,350092060148,0), (9860855,902483578639,1), (9917555,340379411014,0), (10012055,677372317264,0), 
  (10030955,490004261389,1), (10168200,1247841162398,1), (10319400,373007577773,1), (10541255,526399495264,1), (10546200,971506979273,1), (10565100,1021381929398,1), 
  (10579055,151663383514,0), (10597955,1238128513264,1), (10659600,1270756680023,0), (10678500,46798444523,1), (10711355,113920178014,0), (10716300,146548344773,0), 
  (10768055,825649196014,1), (10862555,1162642102264,1), (11018700,944547546773,1), (11056500,1044297447023,1), (11089355,188058617389,1), (11226600,219338812523,0), 
  (11391755,1011669280264,1), (11415600,718088313773,0), (11510100,967463064398,1), (11529000,1017338014523,1), (11542955,786558018889,0), (11561855,599189963014,1), 
  (11618555,37085795389,0), (11713055,374078701639,0), (11769755,1085807719639,1), (11869200,641253931148,0), (11925900,790878781523,1), (11939855,673328402389,1), 
  (12020400,1040253532148,1), (12242255,223105879639,0), (12266100,414794698148,0), (12280055,1122202953514,0), (12379500,714044398898,0), (12412355,1084459748014,0), 
  (12450155,709723636264,0), (12469055,522355580389,1), (12563555,859348486639,1), (12582455,671980430764,0), (12620255,297244319014,0), (12757500,437710215773,1), 
  (12776400,487585165898,1), (12903755,34389852139,0), (13059900,1235709417773,1), (13092755,708375664639,1), (13211100,360875833148,0), (13230000,410750783273,1), 
  (13243955,483264403264,1), (13262855,295896347389,1), (13432955,1157250215764,1), (13608000,134416600148,0), (13626900,184291550273,1), (13721400,433666300898,0), 
  (13754255,519659637139,0), (13910400,932415802148,0), (13948200,1032165702398,1), (13967100,1082040652523,0), (13981055,818909337889,0), (14080500,107457167648,0), 
  (14094455,968534188264,0), (14170055,219061964764,1), (14283455,368686815139,1), (14321255,1267783889014,0), (14420700,1005206269898,1), (14491355,855304571764,0), 
  (14571900,130372685273,1), (14628600,279997535648,1), (14742000,579247236398,1), (14793755,405082049014,1), (14798700,728872086773,1), (14912100,1028121787523,0), 
  (14931000,1077996737648,0), (15133955,853956600139,1), (15271200,701912654273,1), (15309000,801662554523,1), (15341855,66741171139,0), (15611400,325828570898,0), 
  (15644255,890351834014,1), (15649200,425578471148,1), (15700955,328247666389,0), (15795455,665240572639,1), (15819300,874453022273,1), (15852155,103136405014,1), 
  (15871055,1189601534764,1), (15984455,65393199514,1), (16272900,797618639648,0), (16329600,947243490023,0), (16461900,22534955273,0), (16494755,101788433389,0), 
  (16551455,813517451389,0), (16613100,421534556273,0), (16632000,471409506398,0), (16645955,1150510357639,1), (16664855,963142301764,0), (16702655,588406190014,1), 
  (16721555,401038134139,0), (16872755,175926872764,0), (16972200,95325423023,1), (17010000,195075323273,1), (17028900,244950273398,0), (17042855,1037280741139,1), 
  (17123400,494325024023,0), (17156255,1186905591514,1), (17293500,943199575148,1), (17312400,993074525273,0), (17369100,1142699375648,0), (17383055,212322106639,1), 
  (17401955,24954050764,0), (17463600,118240940648,1), (17482500,168115890773,1), (17572055,886307919139,0), (17666555,1223300825389,1), (17685455,1035932769514,1), 
  (17822700,1065864993023,0), (17860500,1165614893273,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3821499556875, 958280187008, [
  (32855,2645602677244,0), (396900,2005654139633,1), (599855,300132049744,0), (769955,1889390595619,0), (850500,1564867418258,1), (1417500,1969258905758,0), 
  (1563755,1662931362619,1), (1587600,1326276440633,0), (1620455,2192684211244,0), (1790555,3781942757119,0), (1903955,1019948897494,0), (2074055,2609207443369,1), 
  (2924555,2912501058994,1), (3061800,849094485383,0), (3321455,2799271442494,0), (3402000,3384629112008,0), (4115255,2572812209494,0), (4422600,3348233878133,0), 
  (4455455,1929829744369,1), (4592700,2705251413008,0), (4649400,1217090739008,0), (4682255,227341581994,0), (5872955,3709152289369,1), (6010200,3716230131758,1), 
  (6520500,1787282736383,1), (6666755,3482693056369,0), (6690600,1144300271258,0), (6893555,1780204893994,0), (6974100,1346496015008,0), (7177055,607469580244,0), 
  (7200900,3036852432758,1), (7233755,1137222428869,1), (7517255,3785986671994,1), (7654500,2596065711383,0), (8027555,910763195869,1), (8051400,3643439664008,1), 
  (8197655,2500021741744,1), (8424455,797533579369,0), (8505000,3202652942633,0), (9072000,3607044430133,0), (9218255,571074346369,1), (9274955,1100827194994,0), 
  (9525600,3166257708758,0), (10035900,1237310313383,0), (10206000,594327848258,1), (10238855,2463626507869,1), (10579055,1820644042744,1), (10602900,1641701800883,1), 
  (10716300,2486880009758,0), (10805855,118155880369,0), (10975955,1707414426244,0), (11623500,1605306567008,1), (11793600,962324101883,1), (11826455,2010708041869,1), 
  (11996555,3599966587744,0), (12109955,837972728119,0), (12280055,2427231273994,0), (12303900,2854876263383,1), (12336755,2956984122619,0), (12757500,2414089542008,0), 
  (12790355,3373507354744,1), (13527455,2617295273119,1), (13608000,3020676773258,1), (13778100,2377694308133,1), (14345100,2782085795633,1), (14377955,2920588888744,0), 
  (14548055,688347877744,1), (14798700,2341299074258,1), (14855400,853138400258,0), (15138900,1055334144008,1), (15171755,2694129655744,1), (15309000,412351678883,1), 
  (15682055,3640405736494,0), (15705900,1459725631508,1), (15819300,2304903840383,0), (16216200,3352277793008,0), (16329600,375956445008,0), (16726500,1423330397633,0), 
  (16896600,780347932508,1), (16929455,8970178744,0), (17099555,1598228724619,1), (17212955,2657734421869,1), (17439755,955246259494,0), (17690400,2875095837758,0), 
  (17893355,1371769491619,1), (18233555,728787026494,1), (18257400,3279487325258,1), (18370800,303165977258,0), (18403655,2318045572369,1), (18460355,2847798420994,0), 
  (18630455,615557409994,0), (18767700,1350539929883,1), (19278000,3243092091383,0), (19448100,2600109626258,0), (19480955,918851025619,0), (19731600,2802305370008,1), 
  (19764455,3567615268744,0), (19901700,2159322904883,0), (19958400,671162230883,1), (20241900,873357974633,1), (20274755,692391792619,0), (20412000,230375509508,1), 
  (20444855,2281650338494,1), (20785055,1638667873369,0), (20808900,1277749462133,0), (20922300,2122927671008,0), (21181955,1525438256869,1), (21829500,1241354228258,1), 
  (22283100,800567506883,0), (22453200,157585041758,0), (22486055,2245255104619,1), (22793400,2693119668383,0), (22963500,2050137203258,1), (23336555,2548548720244,1), 
  (23473800,121189807883,1), (23563355,846060557869,0), (23733455,2435319103744,1), (23870700,1168563760508,1), (23984100,2013741969383,1), (24381000,3061115922008,1), 
  (24583955,2738612719369,0), (24867455,1565877405619,0), (25037555,3155135951494,0), (25061400,489186061508,1), (25094255,3684888800119,0), (25344900,691381805258,0), 
  (25547855,279912475369,1), (25888055,3458429567119,0), (26284955,3345199950619,1), (26422200,2988325454258,1), (26932500,1059378058883,0), (27078755,3118740717619,0), 
  (27102600,416395593758,0), (27135455,3648493566244,0), (27305555,1416252555244,1), (27418955,2475758252494,1), (27612900,2308947755258,1), (27645755,773270090119,0), 
  (28066500,1868161033883,0), (28099355,1189793322244,1), (28463400,2915534986508,0), (28609655,2136069402994,1), (28666355,2665822251619,1), (28836455,433581240619,1), 
  (28973700,986587591133,1), (29087100,1831765800008,0), (29484000,2879139752633,0), (29630255,207122007619,0), (29686955,736874856244,0), (29857055,2326133402119,0), 
  (29937600,2438353031258,0), (30107700,1795370566133,1), (30164400,307209892133,0), (30197255,1683150936994,0), (30447900,509405635883,0), (30618000,3687922727633,0), 
  (31161155,3045950249869,0), (31468500,473010402008,1), (31638600,3651527493758,1), (32205600,234419424383,1), (32489100,436615168133,1), (32521955,474020389369,0), 
  (32659200,3615132259883,0), (32715900,2126971585883,1), (32748755,2593031783869,0), (32999400,2329167329633,0), (33169500,1686184864508,0), (33566400,2733558817133,0), 
  (34587000,2697163583258,0), (34733255,2026883701369,0), (35300255,3502912630744,1), (35550900,327429466508,1), (35753855,97936305994,0), (36117900,731820954008,1), 
  (36264155,1044212386744,0), (36571500,291034232633,0), (36741600,3469551324383,0), (37511555,1234276385869,1), (37592100,254638998758,0), (37624955,2293782083119,1), 
  (37762200,3433156090508,0), (37851755,591293920744,1), (38102400,2147191160258,0), (38135255,3240058163869,0), (38305355,1007817152869,1), (39042455,251605071244,0), 
  (39179700,622635252383,1), (40143600,2074400692508,0), (40176455,3203662929994,1), (40313700,1431418227383,1), (40346555,971421918994,1), (40370400,3764757110258,1), 
  (40403255,1501174767619,1), (40653900,145453297133,1), (41197055,1274715534619,1), (41367155,2863974080494,0), (41423855,3393726929119,1), (41731200,2442396946133,1), 
  (41844600,3287575155008,0), (42241500,513449550758,0), (42387755,935026685119,1), (42411600,3691966642508,1), (42614555,3054038079619,1), (42695100,72662829383,0), 
  (42865200,3251179921133,1), (42954755,2411055614494,1), (43748555,2184596381494,0), (43772400,2369606478383,1), (43918655,3773854927369,1), (43975355,482108219119,1), 
  (44963100,1690228779383,1), (44995955,2374660380619,0), (45246600,1892424523133,0), (45473400,3582780940883,1), (45959855,3737459693494,1), (46300055,3094477228369,1), 
  (46437300,1213046824133,0), (46526855,1391989065994,0), (46834200,2260420776758,1), (46947600,3105598985633,0), (47344500,331473381383,0), (47490755,2754788378869,1), 
  (47514600,3509990473133,0), (47717555,1052300216494,1), (47968200,3069203751758,0), (48001055,3701064459619,1), (48024900,1581043077758,1), (48057755,409317751369,1), 
  (48341255,3058081994494,1), (48511355,825840983494,1), (48875400,2187630309008,0), (49021655,1772117064244,0), (49078355,2301869912869,0), (49896000,2151235075133,1), 
  (50042255,3664669225744,0), (50066100,1508252610008,1), (50269055,1962181063369,0), (50349600,1710448353758,0), (50382455,3021686760619,1), (50519700,1067465888633,1), 
  (50609255,1319198598244,0), (50892755,146463284494,0), (51403055,1092739365244,0), (51540300,1031070654758,1), (51629855,3211750759744,0), (51937200,2078444607383,0), 
  (52447500,149497212008,1), (52650455,1282803364369,0), (52820555,2872061910244,0), (52933955,110068050619,1), (53104055,1699326596494,1), (53160755,2229079445119,0), 
  (53411400,1601262652133,1), (53581500,958280187008,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 7688080715314, [
  (1530900,3975766860064,1), (1871100,6972307782439,1), (3061800,263453004814,0), (3402000,3259993927189,1), (3572100,10490513723689,0), (4115255,778452456827,1), 
  (4422600,785118023689,0), (5103000,6778199868439,1), (6633900,3065886013189,0), (7484400,4824988983814,0), (7654500,591010109689,0), (8707955,6674480344577,0), 
  (9185400,8343194925064,0), (9525600,11339735847439,1), (11056500,7627421992189,0), (11226600,3393443118064,0), (12077100,5152546088689,0), (13300655,1106009561702,0), 
  (15138900,9192417048814,0), (17180100,4242665241814,1), (17893355,7002037449452,1), (19731600,9519974153689,0), (19901700,5285995279564,1), (20412000,4048557327814,1), 
  (22486055,1433566666577,1), (22793400,2095346443189,0), (22963500,9325866239689,1), (26025300,1901238529189,1), (26365500,4897779451564,0), (27078755,7329594554327,1), 
  (27386100,2422903548064,0), (30618000,2228795634064,1), (32489100,1513022701189,0), (33679800,6268666594189,1), (34020000,9265207516564,1), (35040600,6790331613064,0), 
  (36264155,7657151659202,0), (37081800,1840579806064,1), (38102400,10830202573189,0), (39803400,2883909843814,0), (40143600,5880450766189,1), (40856855,2088680876327,0), 
  (41674500,2168136910939,0), (41844600,9398656707439,1), (43375500,5686342852189,0), (45449555,7984708764077,0), (45927000,10963651764064,1), (47798100,10247878831189,1), 
  (49329000,6535564975939,0), (49499100,2301586101814,1), (50042255,2416237981202,1), (52390800,10575435936064,0), (52560900,6341457061939,1), (53411400,8100560032564,0), 
  (54634955,8312265868952,1), (55112400,154267303189,1), (55452600,3150808225564,1), (56643300,7906452118564,1), (56983500,10902993040939,0), (58174200,4194138263314,1), 
  (59227655,2743795086077,0), (60215400,10708885126939,0), (63107100,7518236290564,1), (63820355,8639822973827,0), (64297800,809381512939,1), (64638000,3805922435314,1), 
  (64808100,11036442231814,1), (67699800,7845793395439,0), (67869900,3611814521314,1), (68413055,3071352190952,1), (68890500,1136938617814,0), (70421400,8889123433189,0), 
  (72292500,8173350500314,1), (73005755,8967380078702,1), (73483200,1464495722689,1), (73993500,227057770939,0), (75524400,7979242586314,1), (76374900,9738345556939,1), 
  (77598455,3398909295827,0), (78075900,1792052827564,0), (79606800,9544237642939,1), (79947000,1076279894689,0), (80117100,8306799691189,0), (80967600,10065902661814,0), 
  (81137700,5831923787689,0), (81648000,4594485835939,0), (82191155,9294937183577,0), (83178900,882171980689,1), (84029400,2641274951314,0), (84199500,9871794747814,1), 
  (86070600,9156021814939,1), (86783855,3726466400702,0), (87261300,2447167037314,0), (87771600,1209729085564,1), (90663300,9483578919814,1), (91376555,9622494288452,0), 
  (91854000,2774724142189,0), (93384900,10526908957564,0), (93725100,2058951209314,0), (95969255,4054023505577,0), (96446700,3102281247064,0), (98487900,9617028110689,1), 
  (100561955,9950051393327,1), (102570300,11182023167314,0), (102910500,2714065419064,1), (103080600,9944585215564,0), (105154655,4381580610452,1), (106142400,2519957505064,0), 
  (109747355,10277608498202,1), (110224800,4084952561689,1), (110735100,2847514609939,0), (111585600,4606617580564,1), (111755700,372638706439,1), (112266000,10599699425314,0), 
  (114340055,4709137715327,0), (114647400,8646488540689,1), (116348400,700195811314,1), (116688600,3696736733689,0), (118219500,11448921549064,0), (118932755,10605165603077,0), 
  (119240100,8974045645564,0), (119410200,4740066771439,0), (121281300,4024293838564,1), (121451400,11254813635064,0), (122301900,1549417935064,0), (123525455,5036694820202,0), 
  (126044100,117872069314,0), (126894600,1876975039939,1), (128118155,10932722707952,1), (128935800,8391721903564,0), (129956400,5916846000064,0), (132710855,5364251925077,0), 
  (133528500,8719279008439,1), (134549100,6244403104939,0), (136590300,1294651297939,0), (136760400,8525171094439,1), (140842800,10090166151064,1), (141183000,1622208402814,1), 
  (141896255,5691809029952,1), (142203600,10611831169939,1), (144244800,5662079362939,1), (145265400,3187203459439,1), (145435500,10417723255939,1), (146488955,123338247077,1), 
  (149007600,1755657593689,0), (150028200,10745280360814,1), (151081655,6019366134827,1), (151899300,10029507427939,0), (152069400,5795528553814,0), (153090000,3320652650314,0), 
  (155674355,450895351952,1), (156151800,7360523610439,0), (156492000,10357064532814,0), (156662100,6123085658689,0), (157512600,7882188629314,1), (159553800,2932436822314,1), 
  (159723900,10162956618814,0), (160574400,457560918814,1), (160744500,7688080715314,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 7355543150387, [
  (32855,8374800971116,0), (883355,3764738013616,1), (1530900,2223815174012,0), (1701000,4201289547887,0), (2551500,2624162746637,0), (3094655,3243072994741,1), 
  (3434855,1399047811741,0), (4115255,9175496116366,1), (4592700,3424857891887,1), (4762800,5402332265762,1), (5476055,1799395384366,1), (5613300,3825205464512,1), 
  (5646155,877382792866,0), (6496655,7731818505991,1), (7177055,4043768139991,1), (8537855,8132166078616,1), (9355500,1471647007262,1), (10206000,11359018876637,0), 
  (10749155,7610501059741,0), (11396700,2272342152512,1), (11769755,2078425510741,1), (13300655,5244810857866,0), (15309000,1896258069137,1), (15341855,5645158430491,1), 
  (16839900,8229028763387,1), (17723255,4201480820116,0), (18403655,513430454116,0), (18540900,5074775160887,0), (19901700,9430071481262,0), (20071800,11407545855137,0), 
  (20922300,9830419053887,0), (21805655,5002175965366,0), (22963500,10631114199137,0), (24016955,4480510946491,0), (24527255,1714473171991,0), (24664500,7476860596637,1), 
  (26058155,4880858519116,0), (27078755,10813281640741,1), (27556200,6700428940637,1), (29087100,1568700964262,0), (30107700,1969048536887,0), (30140555,5681553664366,1), 
  (30650855,2915515889866,0), (31501355,9769951602991,1), (32148900,2769743682137,0), (32181755,6081901236991,1), (32319000,4747218056012,0), (32829300,10679641177637,1), 
  (33032255,1471838279491,0), (33712655,9248286584116,1), (33849900,11079988750262,1), (34360200,5547913201262,0), (34733255,3716211035116,1), (35210700,3970786400012,0), 
  (36094055,7804608973741,1), (36741600,10303557094262,1), (37762200,10703904666887,1), (37795055,10048981729366,1), (38305355,7282943954866,0), (39803400,40101141512,0), 
  (39973500,2017575515387,1), (40483800,7949998637012,0), (40824000,440448714137,0), (41504400,8350346209637,1), (43748555,707538368116,1), (43885800,1641491432012,0), 
  (43918655,11250024447241,1), (44769155,6639961489741,0), (45927000,2442186577262,0), (48341255,10206694409491,1), (49021655,6518644043491,1), (49158900,5620703669012,1), 
  (49361855,4674618860491,1), (50042255,986568494491,1), (51403055,5074966433116,1), (51540300,10376347562012,0), (52423655,11007389554741,1), (53071200,5244619585637,0), 
  (53614355,4553301414241,1), (55112400,6045314730887,0), (55282500,8022789104762,0), (55792800,2490713555762,0), (55995755,3109623803866,1), (56133000,6445662303512,0), 
  (56676155,10886072108491,0), (57323700,8823484250012,0), (58174200,7246357448762,1), (58344300,9223831822637,1), (59057555,9442394498116,1), (59227655,8520381906616,0), 
  (59705100,2114629472387,0), (60725700,2514977045012,1), (60758555,222268583116,0), (61268855,8920729479241,0), (62289455,3388653930241,0), (62799755,622616155741,1), 
  (63447300,11225569685762,0), (64978200,6093841709387,0), (66712055,2345323892491,1), (68380200,11249833175012,0), (68413055,4589696648116,1), (70421400,586029649637,0), 
  (70591500,2563504023512,0), (71101800,8495927145137,1), (71304755,379981263241,0), (71985155,8156429567866,0), (72122400,8896274717762,1), (72632700,3364199168762,1), 
  (73005755,2624354018866,0), (73653300,3764546741387,1), (74366555,6712751957491,0), (74503800,2187419940137,0), (74536655,5790739365991,1), (75014100,8119843061762,1), 
  (76034700,8520190634387,1), (76545000,2988115085387,0), (76577855,6191086938616,0), (77428355,1581023981116,1), (77598455,659011389616,0), (78075900,9320885779637,0), 
  (78246000,11298360153512,1), (78959255,4747409328241,0), (79776900,6166632177137,0), (79979855,10679832449866,0), (80287200,634556628137,1), (81137700,10521928497512,1), 
  (81307800,1034904200762,0), (82158300,10922276070137,0), (82191155,10158167430991,1), (83041655,5548104473491,0), (83689200,5790548093762,0), (83722055,1860054107491,1), 
  (84199500,258472544762,1), (85082855,5948452046116,1), (85252955,5026439454616,1), (85900500,8568717612887,1), (86613755,9114837393241,1), (87294155,5426787027241,0), 
  (87431400,3436989636512,1), (87634355,3582761844241,0), (88314755,11359210148866,0), (90323100,2660557980512,0), (90696155,9915532538491,1), (91376555,6227482172491,1), 
  (91854000,8993328674762,0), (92737355,10315880111116,0), (93384900,3861600698387,1), (93555000,5839075072262,1), (94065300,306999523262,0), (95288855,7950189909241,0), 
  (95596200,6639770217512,0), (95969255,4262139543241,1), (96616800,7040117790137,1), (97500155,7428524890366,0), (98350655,2818461932866,1), (99541355,7828872462991,1), 
  (100561955,2296796913991,0), (101922755,6385194852616,0), (102060000,1532305730387,1), (102603155,2697144486616,0), (102943355,853119303616,0), (105121800,2733348448262,0), 
  (106652700,9066119142512,0), (106685555,3497839631866,0), (107195855,731801857366,0), (108046355,7586237570491,1), (108693900,9866814287762,1), (109374300,6312213112637,0), 
  (109577255,10752622917616,1), (110257655,7064572551616,0), (110597855,5220547368616,0), (110905200,1180485136262,1), (111925800,1580832708887,1), (112639055,5620894941241,0), 
  (112776300,3705907637,0), (113659655,88819392241,0), (114307200,6336476601887,0), (114340055,7865267696866,0), (114817500,804401052887,1), (114850355,5099229922366,1), 
  (115700855,489166964866,1), (115870955,11031653043991,1), (116381255,8265615269491,1), (117028800,3582570572012,1), (117231755,3655552311991,1), (117369000,7537519319762,0), 
  (117912155,11432000616616,0), (118049400,3982918144637,1), (118559700,9915341266262,1), (119410200,8338214465012,1), (120430800,8738562037637,0), (120463655,9066310414741,1), 
  (120941100,3206486488637,1), (121961700,3606834061262,0), (122472000,9539257182887,1), (122504855,9466657987366,1), (123355355,4856595029866,1), (123525455,3934582438366,0), 
  (124002900,4407529206512,0), (124173000,6385003580387,0), (124683300,852928031387,0), (124886255,8022980376991,1), (125703900,1253275604012,1), (125906855,2490904827991,1), 
  (126214200,7185698725637,1), (127064700,5608571924387,1), (127948055,2891252400616,1), (128595600,476843948012,0), (128968655,8823675522241,1), (129616200,877191520637,0), 
  (131009855,9224023094866,1), (131657400,1677886665887,0), (131690255,5535972728866,1), (131827500,3655361039762,0), (132337800,9587784161387,0), (132540755,925909771366,1), 
  (133358400,9988131734012,1), (133561355,6858332892991,0), (133868700,4456056185012,0), (134889300,4856403757637,1), (135739800,3279276956387,1), (136250100,9211700078012,0), 
  (136623155,1726604916616,1), (138664355,2126952489241,1), (139482000,925718499137,0), (139992300,6858141620762,0), (140195255,5293337836366,0), (141215855,11225760957991,1), 
  (141523200,1726413644387,1), (142543800,2126761217012,1), (143257055,161609859991,0), (143394300,549634415762,1), (144277655,6094032981616,1), (144958055,2405982615616,0), 
  (147136500,9660574629137,0), (147646800,4128499080137,0), (147849755,9660765901366,1), (148870355,4128690352366,1), (149550755,440639986366,1), (150198300,10861617347012,1), 
  (151932155,10461461046616,1), (153090000,10085185691012,0), (153122855,4007372906116,1), (154143455,9939796027741,0), (154653755,7173758253241,0), (154791000,6930932088512,0), 
  (155504255,2563695295741,1), (156524855,8496118417366,1), (157205255,4808068051366,0), (157852800,8131974806387,0), (158703300,6554848005137,1), (160234200,1423120028762,0), 
  (160267055,11140838745616,1), (160744500,7355543150387,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (11464498670625, 4024140064739, [
  (510300,5152392314864,1), (1871100,4339565424989,0), (2041200,8537149065239,1), (2891700,6596069925239,1), (3402000,7724322175364,1), (4115255,2955326965852,1), 
  (5103000,3842163895364,1), (6123600,6098668395614,0), (7654500,9483425145989,0), (9015300,8670598256114,1), (9525600,9798850506239,0), (9695700,2531935475864,0), 
  (10546200,590856335864,0), (11056500,1719108585989,0), (13778100,93454806239,1), (15649200,408880166489,1), (15819300,4606463806739,0), (16669800,2665384666739,0), 
  (18200700,6050141417114,0), (18370800,10247725057364,0), (18711000,7178393667239,0), (19424255,8414612047102,0), (22963500,8937496637864,1), (23303700,5868165247739,0), 
  (23473800,10065748887989,0), (26025300,4242511467989,1), (26365500,1173180077864,1), (27078755,11144254587727,0), (28066500,8755520468489,0), (30958200,11327450328989,0), 
  (32148900,6317039798864,0), (32489100,3247708408739,1), (32659200,7445292048989,0), (33679800,9701796549239,0), (34020000,6632465159114,0), (38272500,8391568129739,0), 
  (39633300,7578741239864,0), (40143600,8706993489989,1), (42387755,5139040998352,0), (45927000,2386354540364,1), (46267200,10781521820864,1), (47287800,1573527650489,0), 
  (47798100,2701779900614,1), (47968200,6899363540864,0), (48818700,4958284400864,0), (50042255,7868683538977,1), (52050600,4460882871239,0), (53921700,4776308231489,1), 
  (56473200,10417569482114,1), (56643300,3150654451739,0), (56983500,81323061614,1), (59705100,9920167952489,1), (61236000,1840426032239,1), (61746300,2968678282364,1), 
  (62766900,5225182782614,0), (63107100,2155851392489,1), (63277200,6353435032739,0), (64127700,4412355892739,1), (64638000,5540608142864,1), (65351255,1863469949602,1), 
  (67359600,3914954363114,1), (69400800,8427963363614,1), (70931700,348221443364,1), (72292500,10999893224114,1), (73005755,4593112490227,0), (76545000,1294497524114,1), 
  (77055300,2422749774239,1), (77905800,481670634239,1), (78075900,4679254274489,1), (78586200,5807506524614,1), (79606800,8064011024864,0), (84539700,3684451215239,0), 
  (84709800,7882034855489,1), (85730400,10138539355739,0), (86070600,7069207965614,1), (87091200,9325712465864,0), (87601500,10453964715989,1), (88314755,10052397571477,1), 
  (91854000,748569015989,0), (92194200,9143736296489,0), (93214800,11400240796739,1), (93384900,4133325766364,0), (93895200,5261578016489,1), (94745700,3320498876489,1), 
  (95969255,1317541441477,0), (97977600,2823097346864,1), (100018800,7336106347364,1), (100869300,5395027207364,1), (101549700,10720863097739,0), (102400200,8779783957739,0), 
  (107673300,1330892757989,0), (108523800,10854312288614,1), (108693900,3587397258239,1), (110224800,6972154008614,1), (110565000,3902822618489,1), (111278255,6776826522727,1), 
  (112266000,20664338489,1), (113286600,2277168838739,0), (116178300,4849098699239,1), (116348400,9046682339489,1), (116858700,10174934589614,1), (118219500,9362107699739,1), 
  (118932755,9506469063352,1), (120941100,7736453919989,0), (122472000,11121210670364,0), (122812200,8051879280239,0), (122982300,784964249864,0), (123832800,10308383780489,0), 
  (124343100,11436636030614,1), (125363700,2228641860239,1), (125533800,6426225500489,1), (127575000,10939234500989,1), (128595600,1731240330614,1), (130466700,2046665690864,0), 
  (131487300,4303170191114,1), (132167700,9629006081489,0), (133528500,8816179191614,1), (134241755,3501255473977,0), (135229500,4934020911614,0), (137781000,10575282162239,1), 
  (138121200,7505950772114,0), (138291300,239035741739,1), (139652100,10890707522489,1), (140672700,1682713352114,0), (141183000,2810965602239,1), (141896255,6230898014602,1), 
  (145775700,1500737182739,0), (146796300,3757241682989,0), (146966400,7954825323239,0), (147306600,4885493933114,1), (147476700,9083077573364,1), (148837500,8270250683489,0), 
  (151559100,6644596903739,1), (153600300,11157605904239,1), (155981700,1136784843989,0), (156151800,5334368484239,1), (156492000,2265037094114,1), (157205255,225684425227,0), 
  (158193000,9847377484739,1), (159213600,639383314364,0), (160744500,4024140064739,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (64965492466875, 49596202435748, [
  (226800,24778696847873,1), (599855,54052573200064,0), (1053455,50890231767814,1), (1960655,44565548903314,0), (2074055,11292217311814,0), (2268000,61283116424498,1), 
  (2381400,16391617397123,1), (2948400,51796092127748,0), (2981255,4967534447314,0), (3061800,6904593100373,1), (3288600,47052579979373,1), (4082400,57639549122123,0), 
  (4115255,62027173333564,0), (5022455,55702490469064,0), (5329800,18591507089123,1), (5702855,50958978320689,0), (7063655,41471954023939,1), (7177055,8198622432439,1), 
  (7517255,38309612591689,0), (8084255,1873939567939,0), (8164800,717403341623,0), (8391600,40865390220623,1), (8537855,63677090602564,1), (9185400,51452359363373,0), 
  (9525600,46708847214998,1), (10092600,17147829478748,0), (10125455,52608895589689,1), (10206000,37221822918248,0), (12247200,8760750027998,0), (12474000,48908736906998,1), 
  (12587400,4017237879623,0), (12620255,35216017712314,0), (13187255,63745837155439,1), (13267800,59495706049748,1), (13494600,34678200461873,1), (13608000,54752193901373,1), 
  (13640855,60583495723189,1), (13867655,59002325007064,1), (14321255,55839983574814,0), (15195600,10960639719998,0), (15228455,49515300710314,1), (15309000,31034633159498,1), 
  (15535800,6217127571623,1), (17577000,42721547148248,1), (17690400,62795540587748,0), (17723255,32122422832939,1), (18257400,33234522851498,1), (18597600,28491010703123,1), 
  (18970655,55908730127689,1), (19391400,39077979845873,0), (19424255,52746388695439,1), (19731600,34334467697498,1), (20298600,4773449961248,1), (20412000,24847443400748,0), 
  (20444855,13148374239439,0), (20638800,29937812873,0), (21805655,3661349942689,1), (22372655,32191169385814,0), (22453200,61351862977373,1), (22486055,63883330261189,0), 
  (22793400,56608350828998,1), (23700600,22303820944373,0), (23846855,54396305964439,0), (24494400,32890790087123,0), (24527255,49652793816064,0), (25401600,63551752669373,1), 
  (25434455,43328110951564,0), (25741800,58808240520998,0), (26568455,35422257370939,0), (26908655,567755063314,1), (27589055,60789735381814,0), (28496255,54465052517314,1), 
  (28917000,36190624625123,1), (31217855,35491003923814,1), (32886000,24159977871998,1), (33566400,14672953575248,1), (33599255,51371457637939,1), (33679800,34746947014748,1), 
  (34052855,48209116205689,1), (34279655,46627945489564,1), (34700400,20516410569623,1), (34733255,43465604057314,0), (35040600,15772898421248,0), (35607600,51177373151873,0), 
  (35753855,3867589601314,1), (35947800,46433861003498,0), (36320855,32397409044439,1), (36774455,29235067612189,0), (37114655,59346057771439,1), (37762200,42790293701123,0), 
  (38102400,38046781552748,0), (38669400,8485763816498,1), (38702255,48277862758564,1), (38782800,28559757255998,1), (40143600,9585708662498,0), (40856855,773994721939,1), 
  (41050800,40246671244748,1), (41423855,29303814165064,1), (41877455,26141472732814,1), (42217655,56252462892064,0), (42865200,36603103942373,1), (43092000,11785598354498,1), 
  (43885800,22372567497248,1), (44226000,17629055348873,1), (44258855,42021926446939,1), (44485655,40440755730814,0), (45246600,3398518903748,1), (45813600,38802993634373,0), 
  (45846455,30953731434064,1), (45927000,58876987073873,1), (45959855,62645892309439,1), (46526855,26210219285689,0), (46980455,23047877853439,0), (47887655,16723194988939,1), 
  (48195000,5598408595748,0), (48875400,61076876765873,1), (48908255,42090672999814,1), (48988800,16185377738498,1), (49215600,56333364617498,0), (49361855,38928331567564,1), 
  (50349600,62176821611873,1), (51062855,59552297430064,1), (51629855,23116624406314,1), (52083455,19954282974064,0), (53298000,64376711303873,1), (53978400,54889687007123,1), 
  (54464855,35834736688189,0), (54691655,34253565972064,1), (55112400,60733144001498,0), (55452600,55989631853123,1), (56019600,26428614116873,0), (56052455,24766541675314,1), 
  (56732855,20023029526939,0), (57526655,46971678253939,1), (58093655,10536005230189,0), (58401000,58189521545123,1), (58514400,13298022517748,1), (58547255,7373663797939,1), 
  (59081400,48702497248373,1), (59114255,35903483241064,0), (59421600,43958985099998,1), (59794655,31159971092689,1), (61122600,20241424358123,0), (62289455,13767093215314,1), 
  (63277200,11854344907373,0), (64217255,32809888361689,1), (64297800,62589300929123,0), (64638000,57845788780748,1), (64670855,29647546929439,0), (64897655,28066376213314,1), 
  (65351255,24904034781064,1), (65658600,43615252335623,1), (66225600,14054234599373,0), (66258455,18579351916564,0), (66339000,34128228038873,1), (66938855,13835839768189,1), 
  (67732655,40784488495189,0), (68299655,4348815471439,1), (68413055,36040976346814,1), (68607000,45815142027623,0), (68720400,923643000248,1), (69320255,29716293482314,0), 
  (69400800,56402111170373,0), (69627600,31584605582498,1), (69741000,51658599021998,0), (70000655,24972781333939,0), (70454255,21810439901689,0), (70761600,37428062576873,0), 
  (71474855,47177917912564,0), (72041855,10742244888814,1), (72495455,7579903456564,0), (72835655,37690893615814,1), (73402655,1255220592064,0), (73483200,64445457856748,0), 
  (73516055,32947381467439,0), (73710000,39627952268873,0), (74390400,30140927972123,0), (74423255,26622698602939,1), (74503800,50214921411623,0), (75524400,35984384966498,0), 
  (76545000,21753848521373,1), (76771800,61901835400373,0), (77598455,4486308577189,0), (77938655,34597298736439,1), (78586200,58258268097998,1), (78619055,29853786588064,1), 
  (78813000,33440762510123,0), (79833600,19210226064998,0), (79947000,39284219504498,0), (79979855,20366762291314,1), (80206655,18785591575189,0), (80627400,29797195207748,0), 
  (80660255,15623250142939,0), (81567455,9298567278439,0), (81680855,40990728153814,0), (82247855,4555055130064,1), (83041655,31503703857064,0), (83608655,60033523300189,0), 
  (83916000,27253572751373,0), (84029400,47327566190873,1), (84596400,17766548454623,0), (84936600,13023036306248,0), (85309655,15691996695814,0), (85763255,12529655263564,1), 
  (86637600,54270968031248,1), (86670455,6204972399064,0), (86783855,37897133274439,0), (87350855,1461460250689,0), (87804455,63264611285314,1), (88144655,28410108977689,1), 
  (88711655,56939928420814,1), (89019000,21066382992623,1), (89132400,41140376432123,1), (89165255,53777586988564,0), (89732255,17341913964814,1), (90039600,6835846547498,1), 
  (90185855,14179572532564,0), (90866255,9436060384189,1), (91173600,12679303541873,1), (91773455,3111377519689,1), (91854000,3192279245123,0), (92080800,43340266124123,0), 
  (93247655,25316514098314,1), (93814655,53846333541439,1), (93895200,39696698821748,1), (94235400,34953186673373,1), (94268255,50683992109189,0), (94802400,5392168937123,0), 
  (94835255,14248319085439,1), (95288855,11085977653189,0), (96276600,6492113783123,1), (96843600,41896588513748,1), (96957000,61970581953248,0), (98010455,57077421526564,0), 
  (98350655,22222919218939,1), (99225000,8692003475123,1), (99338400,28765996914623,1), (99905400,64170471645248,1), (99938255,11154724206064,0), (100391855,7992382773814,1), 
  (100618655,6411212057689,1), (101379600,304924024373,0), (102060000,55783392194498,1), (102286800,30965886606623,0), (104020655,47659143782689,0), (104134055,14385812191189,0), 
  (104328000,2504813716373,1), (104441400,22578807155873,0), (105008400,57983281886498,1), (105041255,8061129326689,1), (105121800,13091782859123,0), (105721655,3317617178314,0), 
  (107049600,29522208996248,1), (107163000,49596202435748,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 97872483883997, [
  (32855,99571322819971,0), (680400,143451448440122,1), (3094655,153399873721096,1), (4115255,41411739087721,0), (6804000,163869174643997,1), (7144200,89210418221747,0), 
  (7177055,95240289988846,0), (7517255,122876404244596,1), (8537855,10888269611221,1), (8845200,105709590911747,1), (9218255,66160498122721,1), (9865800,76629799045622,1), 
  (10206000,1971042623372,0), (11599655,64716820512346,1), (13267800,109628144425622,1), (13300655,8000914390471,1), (13640855,35637028646221,0), (14968800,126127317115622,1), 
  (15309000,51468560693372,0), (15341855,173817599924971,0), (15989400,97047525249497,1), (22113000,117465251453372,0), (22453200,42806495031122,0), (23846855,85134546716221,1), 
  (24527255,140406775227721,1), (25174800,30225875854997,1), (26908655,138963097617346,1), (27556200,92304013101122,1), (28576800,63224221234997,0), (34733255,189904293297721,0), 
  (36741600,25482363706622,1), (37795055,48836366798221,1), (38135255,76472481053971,1), (39155855,159380823821221,1), (39803400,133139465508872,1), (40483800,178718430064997,1), 
  (41197055,130301031955096,0), (42217655,18312897321721,0), (43918655,156493468600471,1), (44258855,184129582856221,0), (45927000,153557191712747,1), (45959855,127413676734346,0), 
  (46607400,4239678868247,0), (50042255,69254093002096,1), (52731000,24657405072122,0), (53071200,144895126050497,1), (53444255,150718758158971,1), (55112400,86735542318247,1), 
  (56133000,57655750452122,0), (56506055,9650831659471,1), (57526655,92559174426721,1), (58174200,194392644120497,0), (59194800,165312852254372,1), (59227655,35843268304846,0), 
  (59567855,63479382560596,0), (61916400,152732233078247,1), (62289455,89671819205971,0), (64330655,60592027339846,1), (68040000,173149959282122,0), (68413055,2432443607596,0), 
  (68753255,30068557863346,1), (70081200,114990375549872,1), (70421400,40331619127622,1), (71101800,85910583683747,1), (71815055,83897108764471,0), (74503800,118908929063747,1), 
  (74536655,110089545409846,1), (76204800,135408101753747,1), (76545000,60749345331497,1), (77598455,163918096310971,1), (79639655,134838304444846,1), (83349000,126746036091497,0), 
  (83689200,52087279669247,1), (83722055,76678720712596,1), (84062255,104314834968346,0), (85082855,187223177735596,1), (85763255,47598928846471,0), (86410800,39506660493122,0), 
  (88144655,46155251236096,1), (90185855,17075459369971,1), (91513800,89004178563122,0), (91854000,14345422140872,0), (91886855,155256030648721,1), (95969255,97096446916471,0), 
  (98658000,80342112900872,0), (100699200,22182529168622,1), (105121800,26101082682497,1), (106822800,42600255372497,0), (107195855,34605830353096,1), (107843400,13520463506372,1), 
  (110257655,88434381254221,0), (113967000,33938189710247,1), (114307200,154175910688622,0), (114340055,30274797521971,0), (115700855,140819254544971,0), (116008200,170675083378622,1), 
  (116381255,1195005655846,0), (118762655,194647805446096,0), (119410200,8776951357997,1), (120463655,137931899324221,1), (120803855,165568013579971,0), (122472000,116434053160247,1), 
  (123152400,162013017716372,1), (123525455,191760450225346,1), (125566655,162680658359221,0), (128595600,136851779364122,0), (129276000,182430743920247,1), (129616200,107771987497997,1), 
  (131009855,20169054249346,1), (131317200,124271160187997,0), (131657400,49612403765747,1), (133051055,185985739783846,1), (134071655,73997605150471,0), (135739800,128189713701872,1), 
  (138461400,115609094525747,1), (140875655,42030458063596,1), (144585000,136026820729622,1), (144958055,178767351731971,1), (145298255,11506988587096,1), (146318855,94415331354346,1), 
  (146626200,77867236997372,1), (147646800,48787445131247,1), (148360055,65335539488221,1), (149380655,148243882255471,1), (152749800,98284963201247,0), (153090000,23626206778997,1), 
  (153122855,62448184267471,0), (154143455,145356527034721,0), (156184655,116276735168596,1), (157205255,4288600535221,1), (159894000,89622897538997,0), (160234200,14964141116747,0), 
  (160267055,58117151436346,0), (160607255,85753265692096,1), (161627855,168661608459346,0), (161935200,31463313806747,1), (162275400,151701034785122,1), (162955800,2383521940622,1), 
  (163669055,139581816593221,0), (164689655,27593681959846,1), (165337200,64461659186747,0), (166357800,35381867320622,1), (166390655,165774253238596,1), (166730855,193410367494346,1), 
  (168058800,51881040010622,1), (168431855,136694461372471,0), (169079400,22801248144497,0), (171493655,190523012273596,0), (172514255,78534877640221,1), (175203000,43218974348372,0), 
  (175543200,163456695326747,1), (175916255,159999542797096,1), (176936855,48011408163721,0), (177244200,179955868016747,1), (177584400,105297111594497,0), (179998655,101839959064846,1), 
  (180646200,18057735996122,0), (182039855,72760167198721,1), (183367800,5477116819997,1), (183708000,125714837798372,0), (184761455,98952603844096,1), (187823255,152781154745221,1), 
  (189831600,146132564002247,1), (190885055,11713228245721,0), (191225255,39349342501471,0), (192245855,122257685268721,1), (192893400,58893188403872,1), (195955200,166550290206122,0), 
  (196975800,137470498339997,0), (197348855,147006444303721,0), (206534255,113595619606471,0), (207862200,87148021635497,0), (208235255,56879713484596,1), (212284800,91066575149372,0), 
  (212657855,26356244008096,0), (214358855,164536815286846,0), (215006400,78485955973247,1), (217420655,23468888787346,1), (220449600,53324717620997,1), (221130000,98903682177122,1), 
  (221503055,160205782455721,0), (221843255,187841896711471,1), (224191800,11664306578747,0), (224532000,131902027557122,0), (227966855,100602521113096,0), (229294800,61161824648747,0), 
  (229667855,43886614991221,1), (232729655,97715165892346,0), (233750255,180623508659596,0), (235758600,6920794430372,0), (236439000,52499758986497,0), (237152255,67191696415846,0), 
  (238820400,114577896232622,1), (238853255,10475790293971,0), (239500800,160156860788747,1), (241234655,9032112683596,1), (241882200,27338520634247,0), (242935655,147212683962346,0), 
  (244944000,134995622436497,1), (244976855,118132892096221,0), (245997455,6144757462846,0), (248038655,171961442997346,0), (249059255,59973308363971,1), (251067600,155413348640372,1), 
  (251748000,6095835795872,1), (252088200,126333556774247,0), (252121055,113801859265096,1), (253789200,142832729464247,0), (254129400,68173973041997,0), (254809800,113752937598122,1), 
  (255150000,39094181175872,1), (255523055,370047021346,0), (258211800,146751282978122,0), (258244655,26562483666721,1), (258584855,54198597922471,0), (259912800,163250455668122,0), 
  (261306455,80391034567846,0), (263347655,51311242701721,0), (267397200,79929633583622,1), (267430055,188048136370096,0), (267770255,20787773225221,1), (269098200,96428806273622,1), 
  (269438400,21770049851372,0), (270118800,67349014407497,1), (270459000,187586735385872,1), (275562000,42187776055247,0), (275594855,71728968905596,0), (276615455,154637311672846,0), 
  (281685600,62605502259122,0), (282366000,108184466815247,0), (282706200,33525710392997,0), (283079255,95034050330221,0), (284099855,177942393097471,1), (284747400,170262604061372,0), 
  (286141055,148862601231346,0), (287161655,36874466597971,0), (287809200,83023228462997,1), (288829800,53943436596872,0), (290530800,70442609286872,0), (290903855,145975246010596,0), 
  (291551400,41362817420747,0), (296994600,16201579068497,0), (298015200,182018264602997,1), (298388255,169280327435221,0), (299408855,57292192801846,0), (301450055,28212400935721,0), 
  (305839800,24038686096247,0), (310295255,162061939383346,1), (315025200,152113514102372,1), (316386000,48374965813997,0), (316759055,102458678040721,1), (319447800,156032067616247,1), 
  (321148800,172531240306247,0), (321489000,97872483883997,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (194896477400625, 1, [
  (713255,121741630148093,1), (2074055,678950535218,1), (2754455,37595849429093,1), (4115255,111429647216843,1), (8878055,174951462073343,0), (9898655,132878571713843,1), 
  (11259455,11815892100968,0), (19424255,65025724026218,0), (26568455,160308446310968,0), (31671455,144840471914093,0), (32692055,102767581554593,0), (33372455,139684480448468,0), 
  (40516655,40070725332593,1), (40856855,155977413479843,1), (43918655,29758742401343,0), (46640255,177426337976843,0), (49702055,51207666898343,1), (50042255,167114355045593,1), 
  (54805055,35739692501468,1), (55825655,188563279542593,1), (57186455,67500599929718,1), (59227655,178251296611343,0), (61949255,131022414786218,1), (62289455,52032625532843,1), 
  (63310055,9959735173343,0), (65011055,4803743707718,1), (72495455,21096676739093,1), (74536655,131847373420718,0), (79299455,472710876593,0), (80320055,153296297917718,0), 
  (80660255,74306508664343,1), (85423055,137828323520843,1), (86443655,95755433161343,1), (92567255,38214568404968,0), (93928055,112048366192718,1), (94608455,148965265086593,1), 
  (95969255,27902585473718,1), (101752655,49351509970718,0), (107876255,186707122614968,1), (109237055,65644443002093,0), (110938055,60488451536468,1), (116041055,45020477139593,1), 
  (121484255,145459190889968,1), (123185255,140303199424343,1), (123525455,61313410170968,0), (126247055,14084528345843,1), (126587255,129991216493093,0), (131350055,193513031349593,0), 
  (132710855,72450351736718,1), (135772655,141128158058843,0), (138494255,93899276233718,1), (140535455,9753495514718,1), (146659055,147109108158968,0), (147679655,105036217799468,0), 
  (149040455,178870015587218,1), (152102255,52651344508718,0), (153803255,47495353043093,1), (155164055,121329150830843,0), (155844455,158246049724718,1), (157205255,37183370111843,0), 
  (161968055,100705184968343,1), (162988655,58632294608843,1), (164349455,132466092396593,0), (166390655,48320311677593,1), (167411255,6247421318093,0), (169112255,1091429852468,0), 
  (169452455,116998117999718,1), (178297655,12228371418218,0), (179658455,86062169205968,1), (181699655,1916388486968,1), (184421255,149583984062468,0), (184761455,70594194809093,1), 
  (185782055,28521304449593,0), (187483055,23365312983968,1), (187823255,139272001131218,0), (193946855,81731136374843,0), (194967455,39658246015343,1), (197008655,150408942696968,1), 
  (199730255,103180060871843,1), (200070455,24190271618468,0), (202792055,171857867193968,1), (208915655,114317002437593,1), (213338255,61932129146843,0), (215039255,56776137681218,1), 
  (216400055,130609935468968,1), (217080455,167526834362843,1), (223204055,109985969606468,0), (224564855,183819767394218,1), (225585455,141746877034718,0), (228647255,15528205956218,0), 
  (231709055,84206012278343,0), (238513055,63582046415843,1), (239873855,137415844203593,1), (240894455,95342953844093,1), (242935655,11197173125093,0), (245997455,79874979447218,0), 
  (247018055,37802089087718,0), (247698455,74718987981593,0), (249059255,148552785769343,1), (253822055,17178123225218,0), (254842655,170001710266343,0), (255182855,91011921012968,0), 
  (258244655,159689727335093,1), (260966255,112460845509968,1), (263007455,28315064790968,1), (264028055,181138651832093,1), (271512455,2535107462843,1), (273553655,113285804144468,1), 
  (274574255,71212913784968,1), (276275255,66056922319343,0), (277636055,139890720107093,1), (278316455,176807619000968,0), (279337055,134734728641468,0), (279677255,55744939388093,1), 
  (285800855,193100552032343,0), (288862655,66881880953843,0), (291584255,19652999128718,0), (291924455,135559687275968,1), (292945055,93486796916468,1), (293625455,130403695810343,0), 
  (294646055,88330805450843,0), (299749055,72862831053968,0), (301109855,146696628841718,1), (302130455,104623738482218,1), (308934455,83999772619718,1), (309955055,41926882260218,0), 
  (315058055,26458907863343,1), (321489000,1,1)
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
private def list21 : List ℕ := [1270, 3055, 3475, 12505, 12610, 14395, 16915, 18280, 20065, 22375, 24475, 26365, 29620, 31405, 33295, 33715, 35815, 37495, 38965, 39070, 40960, 42745, 43375, 45265, 46945, 48520, 50305, 50725, 52195, 52300, 56080, 57865, 57970, 59860, 60175, 61645, 61750, 65845, 69310, 69625, 71515, 73615, 74980, 76870, 78655, 78760, 80545, 81175, 84430, 84745, 86215, 86320, 88210, 89995, 90100, 90415, 90625, 92515, 95665, 99445, 99865, 100075, 101965, 105220, 107425, 109000, 109315, 109525, 112780, 114565, 114670, 116455, 116875, 118345, 118450, 118765, 122230, 124015, 124120, 125905, 127795, 128215, 128425, 133465, 137245, 137350, 139765, 141130, 144805, 145225, 146695, 147115, 147325, 149215, 150580, 150895, 154255, 154675, 156145, 156250, 156565, 160030, 161815, 163705, 165595, 166015, 166225, 168115, 169795, 173260, 173575, 175150, 175465, 175675, 177565, 178930, 180715, 183025, 184495, 184915, 185125, 188380, 190165, 192160, 192475, 194575, 196465]
set_option maxRecDepth 4096 in
private def listSurvA : List ℕ := [1165, 3160, 4945, 5050, 5365, 5575, 7465, 8830, 9145, 10615, 10720, 12925, 14500, 14815, 15025, 18595, 20170, 21955, 22060, 23845, 23950, 24265, 27730, 28045, 29515, 31510, 31825, 33400, 33925, 37180, 40855, 41275, 42850, 43165, 46630, 48415, 50410, 52615, 52825, 54715, 56395, 59755, 62065, 62275, 64165, 65530, 67315, 67420, 69205, 71095, 71200, 71725, 75295, 76765, 79075, 80650, 80965, 83065, 88105, 88525, 93880, 94195]
set_option maxRecDepth 4096 in
private def listSurvB : List ℕ := [95770, 97555, 97660, 97975, 99550, 103330, 103645, 105115, 107005, 107110, 108895, 111415, 113095, 116560, 118975, 120865, 122545, 126010, 126325, 127900, 130315, 131680, 131995, 133570, 135355, 135460, 135775, 137665, 137875, 141445, 142915, 143020, 144910, 146800, 152365, 152470, 154360, 156775, 158665, 160345, 161920, 163810, 164125, 165700, 169480, 171265, 171370, 173155, 175045, 179245, 180820, 182605, 182710, 184600, 187015, 188695, 190270, 192055, 193945, 194050, 194365, 197830, 198145]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,0,16),(12,0,22),(15,0,6),(16,0,8),(4,0,53),(5,0,60),(8,0,9),(9,0,10),(10,0,6),(17,0,6),(13,0,61),(6,0,9),(14,0,17),(18,0,13),(19,0,4),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,61,34),(12,86,48),(15,135,144),(16,64,75),(4,82,233),(5,75,218),(8,103,130),(9,69,98),(10,114,125),(17,109,118),(13,22,162),(7,0,119),(14,187,233),(18,43,67),(19,241,246),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,39,16),(12,18,76),(15,124,132),(16,92,106),(4,5,159),(5,53,211),(8,63,93),(9,88,116),(10,0,12),(17,134,6),(13,159,72),(6,41,133),(14,213,13),(18,91,120),(19,93,105),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,52,6),(12,11,35),(15,38,79),(16,107,174),(4,101,178),(5,89,160),(8,8,118),(9,36,5),(10,15,54),(17,123,22),(13,253,69),(7,5,61),(14,198,143),(18,97,194),(19,2,37),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,15,34),(12,16,41),(15,75,115),(16,56,119),(4,25,94),(5,18,93),(8,0,107),(9,41,10),(10,21,61),(17,129,28),(13,221,44),(6,66,4),(14,14,209),(18,174,18),(19,31,70),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,12,51),(12,13,68),(15,49,100),(16,121,202),(4,105,16),(5,92,244),(8,103,87),(9,115,98),(10,136,37),(17,95,138),(13,249,142),(7,59,117),(14,200,171),(18,212,72),(19,5,47),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,1,6),(12,46,52),(15,121,18),(16,48,140),(4,112,132),(5,180,198),(8,136,137),(9,76,81),(10,15,68),(17,110,22),(13,74,87),(7,84,38),(14,124,129),(18,26,150),(19,186,233),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,23,42),(12,24,51),(15,110,12),(16,80,178),(4,40,111),(5,28,110),(8,0,13),(9,135,10),(10,105,14),(17,52,103),(13,209,35),(6,100,76),(14,20,46),(18,10,144),(19,48,94),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,20,60),(12,21,78),(15,91,147),(16,153,2),(4,124,36),(5,102,4),(8,103,135),(9,65,98),(10,78,133),(17,24,78),(13,227,139),(7,87,58),(14,208,9),(18,48,198),(19,26,80),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,21,26),(12,43,49),(15,88,151),(16,194,50),(4,47,62),(5,69,88),(8,15,66),(9,23,68),(10,84,4),(17,25,85),(13,108,126),(6,59,130),(14,238,73),(18,213,127),(19,151,202),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,32,60),(12,56,7),(15,10,92),(16,86,223),(4,135,2),(5,189,52),(8,90,14),(9,106,33),(10,78,3),(17,10,78),(13,55,163),(7,41,37),(14,133,249),(18,228,156),(19,208,14),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,55,42),(12,59,40),(15,22,107),(16,97,238),(4,141,86),(5,191,138),(8,42,124),(9,43,131),(10,56,131),(17,124,60),(13,48,247),(7,93,96),(14,137,23),(18,84,38),(19,216,24),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,37,60),(12,38,73),(15,27,120),(16,145,38),(4,67,161),(5,46,137),(8,0,114),(9,37,10),(10,122,71),(17,40,126),(13,180,21),(6,16,71),(14,34,235),(18,181,151),(19,82,162),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,35,16),(12,36,10),(15,156,103),(16,217,111),(4,155,79),(5,115,42),(8,103,91),(9,109,98),(10,98,49),(17,11,96),(13,203,124),(7,19,56),(14,219,197),(18,222,206),(19,56,139),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,57,60),(12,38,42),(15,15,120),(16,225,137),(4,160,171),(5,118,128),(8,57,59),(9,49,50),(10,78,28),(17,125,78),(13,198,208),(7,69,113),(14,221,228),(18,75,77),(19,59,152),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,36,42),(12,59,70),(15,154,107),(16,251,165),(4,77,100),(5,87,122),(8,15,21),(9,63,68),(10,105,60),(17,12,103),(13,85,110),(6,119,126),(14,253,11),(18,130,134),(19,174,1),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,46,16),(12,72,27),(15,84,37),(16,149,73),(4,168,41),(5,205,72),(8,90,115),(9,12,33),(10,98,59),(17,135,96),(13,23,146),(7,97,33),(14,153,186),(18,143,166),(19,239,76),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,19,6),(12,64,47),(15,24,139),(16,18,213),(4,84,39),(5,96,48),(8,63,100),(9,78,116),(10,65,27),(17,97,65),(13,76,25),(6,98,124),(14,5,71),(18,104,138),(19,184,25),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,1,6),(12,46,52),(15,48,18),(16,250,197),(4,177,198),(5,127,144),(8,57,108),(9,1,50),(10,15,127),(17,48,22),(13,183,201),(7,100,52),(14,231,66),(18,164,211),(19,78,175),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,28,34),(12,50,60),(15,90,51),(16,195,141),(4,88,106),(5,56,71),(8,47,98),(9,6,56),(10,21,134),(17,53,28),(13,154,179),(6,20,132),(14,45,148),(18,243,39),(19,102,203),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,50,16),(12,53,3),(15,101,70),(16,208,157),(4,92,210),(5,57,168),(8,0,68),(9,82,10),(10,0,116),(17,31,6),(13,150,9),(6,86,67),(14,49,175),(18,101,159),(19,106,217),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,48,34),(12,50,30),(15,73,51),(16,17,237),(4,187,117),(5,129,64),(8,103,46),(9,17,98),(10,114,99),(17,137,118),(13,173,104),(7,77,51),(14,234,138),(18,136,215),(19,85,192),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,14,6),(12,81,71),(15,131,109),(16,189,155),(4,191,153),(5,215,181),(8,42,128),(9,40,131),(10,15,139),(17,37,22),(13,5,223),(7,54,31),(14,160,55),(18,92,170),(19,249,113),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,38,51),(12,84,15),(15,140,129),(16,201,171),(4,195,250),(5,217,13),(8,136,99),(9,118,81),(10,136,124),(17,13,138),(13,1,56),(7,104,92),(14,164,91),(18,205,49),(19,253,120),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,9,42),(12,77,34),(15,86,74),(16,63,46),(4,104,248),(5,109,233),(8,111,88),(9,45,25),(10,105,97),(17,112,103),(13,52,182),(6,105,53),(14,16,229),(18,165,19),(19,211,77),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,19,6),(12,64,47),(15,143,139),(16,242,239),(4,109,63),(5,63,12),(8,94,85),(9,110,103),(10,65,63),(17,66,65),(13,128,82),(6,27,65),(14,60,41),(18,54,167),(19,126,248),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,17,26),(12,62,74),(15,123,126),(16,51,55),(4,208,244),(5,142,172),(8,57,64),(9,42,50),(10,36,40),(17,38,39),(13,153,188),(7,32,48),(14,246,3),(18,86,220),(19,103,235),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,56,6),(12,81,12),(15,108,109),(16,78,85),(4,114,173),(5,111,165),(8,15,26),(9,60,68),(10,65,70),(17,62,65),(13,41,90),(6,78,52),(14,18,35),(18,137,23),(19,219,91),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,40,6),(12,64,17),(15,133,139),(16,61,70),(4,216,73),(5,143,2),(8,8,34),(9,124,5),(10,15,22),(17,14,22),(13,148,14),(7,83,108),(14,247,32),(18,199,93),(19,107,244),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,2,34),(12,69,25),(15,13,21),(16,9,22),(4,122,1),(5,66,193),(8,0,23),(9,128,10),(10,21,29),(17,20,28),(13,116,246),(6,7,64),(14,64,111),(18,24,169),(19,141,16),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,49,60),(12,75,1),(15,34,55),(16,25,58),(4,129,179),(5,70,124),(8,47,102),(9,2,56),(10,122,140),(17,104,126),(13,105,155),(6,121,63),(14,68,173),(18,251,171),(19,155,32),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,46,16),(12,72,27),(15,14,37),(16,88,134),(4,232,93),(5,150,20),(8,8,81),(9,72,5),(10,98,118),(17,72,96),(13,131,11),(7,109,46),(14,2,134),(18,35,224),(19,122,17),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,9,42),(12,77,34),(15,47,74),(16,33,74),(4,137,19),(5,74,209),(8,0,74),(9,75,10),(10,105,128),(17,79,103),(13,100,236),(6,36,129),(14,72,201),(18,110,51),(19,160,44),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,33,26),(12,79,67),(15,60,96),(16,40,95),(4,143,102),(5,78,49),(8,94,39),(9,18,103),(10,84,112),(17,55,85),(13,98,71),(6,101,60),(14,75,232),(18,225,175),(19,163,57),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,47,42),(12,5,87),(15,9,42),(16,131,187),(4,144,119),(5,126,104),(8,63,10),(9,28,116),(10,105,132),(17,73,103),(13,16,251),(6,85,117),(14,29,195),(18,200,149),(19,243,148),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,30,42),(12,77,4),(15,35,74),(16,103,169),(4,241,27),(5,152,200),(8,57,19),(9,89,50),(10,56,91),(17,27,60),(13,122,170),(7,89,45),(14,6,193),(18,6,229),(19,131,33),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,56,6),(12,81,12),(15,72,109),(16,54,113),(4,150,205),(5,81,135),(8,47,7),(9,94,56),(10,65,100),(17,34,65),(13,93,145),(6,13,128),(14,77,12),(18,81,55),(19,168,67),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,54,51),(12,13,9),(15,45,100),(16,159,245),(4,158,145),(5,131,116),(8,63,60),(9,119,116),(10,46,90),(17,139,46),(13,3,242),(6,114,44),(14,39,33),(18,36,32),(19,250,173),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,25,60),(12,2,54),(15,122,25),(16,91,198),(4,169,61),(5,91,235),(8,0,28),(9,125,10),(10,122,41),(17,69,126),(13,81,222),(6,107,125),(14,88,142),(18,29,60),(19,179,104),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,39,16),(12,18,76),(15,69,132),(16,177,27),(4,170,74),(5,136,45),(8,111,138),(9,137,25),(10,0,62),(17,87,6),(13,248,152),(6,94,43),(14,43,104),(18,7,37),(19,6,188),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,62,60),(12,21,19),(15,83,147),(16,191,43),(4,176,167),(5,139,132),(8,63,109),(9,71,116),(10,122,48),(17,63,126),(13,241,232),(6,6,113),(14,44,136),(18,121,157),(19,15,200),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,10,34),(12,33,66),(15,7,87),(16,82,218),(4,12,97),(5,250,86),(8,136,58),(9,20,81),(10,114,47),(17,49,118),(13,181,15),(7,116,20),(14,192,51),(18,131,191),(19,81,9),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,31,6),(12,11,65),(15,152,79),(16,120,253),(4,185,80),(5,101,249),(8,0,77),(9,73,10),(10,65,135),(17,133,65),(13,66,215),(6,131,56),(14,98,230),(18,118,183),(19,193,133),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,54,51),(12,13,9),(15,11,100),(16,133,21),(4,192,175),(5,105,85),(8,94,45),(9,11,103),(10,46,119),(17,105,46),(13,62,47),(6,55,123),(14,102,7),(18,233,65),(19,199,149),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,52,6),(12,11,35),(15,141,79),(16,203,89),(4,24,89),(5,175,237),(8,57,24),(9,83,50),(10,15,102),(17,75,22),(13,83,149),(7,49,102),(14,24,218),(18,15,109),(19,177,123),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,15,34),(12,16,41),(15,23,115),(16,142,34),(4,197,14),(5,107,178),(8,47,12),(9,90,56),(10,21,108),(17,82,28),(13,59,125),(6,112,54),(14,106,37),(18,90,186),(19,204,161),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,12,51),(12,13,68),(15,153,100),(16,214,105),(4,28,186),(5,177,76),(8,8,133),(9,24,5),(10,136,85),(17,51,138),(13,80,228),(7,101,40),(14,25,252),(18,125,239),(19,180,134),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,41,26),(12,43,20),(15,54,151),(16,125,32),(4,30,221),(5,5,192),(8,90,78),(9,47,33),(10,36,126),(17,88,39),(13,158,89),(7,76,17),(14,202,178),(18,76,196),(19,96,51),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,23,42),(12,24,51),(15,58,12),(16,167,93),(4,212,34),(5,112,190),(8,47,61),(9,39,56),(10,105,64),(17,8,103),(13,39,114),(6,1,120),(14,110,140),(18,179,69),(19,223,181),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,37,60),(12,38,73),(15,8,120),(16,5,183),(4,213,48),(5,154,245),(8,15,35),(9,53,68),(10,122,83),(17,29,126),(13,207,51),(6,127,35),(14,63,101),(18,148,46),(19,49,11),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,20,60),(12,21,78),(15,33,147),(16,240,166),(4,46,209),(5,184,94),(8,8,40),(9,113,5),(10,78,43),(17,114,78),(13,64,224),(7,2,99),(14,36,95),(18,216,114),(19,195,170),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,45,26),(12,26,85),(15,71,30),(16,179,109),(4,218,123),(5,114,30),(8,0,31),(9,117,10),(10,84,52),(17,120,85),(13,34,202),(6,61,50),(14,113,170),(18,42,193),(19,226,189),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,5,6),(12,28,29),(15,85,46),(16,193,135),(4,223,225),(5,117,119),(8,94,1),(9,55,103),(10,65,31),(17,93,65),(13,32,33),(6,116,118),(14,115,196),(18,145,71),(19,229,201),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,3,26),(12,26,55),(15,59,30),(16,4,216),(4,52,130),(5,187,17),(8,57,121),(9,132,50),(10,36,7),(17,64,39),(13,58,132),(7,106,98),(14,40,165),(18,187,117),(19,205,182),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,29,51),(12,31,63),(15,98,64),(16,206,154),(4,230,57),(5,123,206),(8,47,112),(9,134,56),(10,46,16),(17,71,46),(13,26,107),(6,30,48),(14,119,226),(18,12,195),(19,237,214),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,44,6),(12,46,82),(15,44,18),(16,31,243),(4,231,70),(5,164,7),(8,15,82),(9,8,68),(10,65,39),(17,89,65),(13,192,42),(6,17,108),(14,70,189),(18,242,172),(19,66,42),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,32,60),(12,56,7),(15,116,92),(16,172,130),(4,54,166),(5,21,134),(8,136,62),(9,15,81),(10,78,55),(17,99,78),(13,133,250),(7,82,78),(14,211,81),(18,139,74),(19,121,98),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,55,42),(12,59,40),(15,128,107),(16,184,150),(4,59,8),(5,24,220),(8,90,32),(9,92,33),(10,56,38),(17,76,60),(13,129,79),(7,6,12),(14,214,117),(18,253,203),(19,125,109),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,10,34),(12,33,66),(15,99,87),(16,30,16),(4,66,156),(5,197,35),(8,57,29),(9,79,50),(10,114,109),(17,127,118),(13,37,127),(7,7,35),(14,48,248),(18,22,245),(19,224,215),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,57,60),(12,38,42),(15,119,120),(16,47,49),(4,76,83),(5,201,212),(8,103,106),(9,97,98),(10,78,79),(17,77,78),(13,30,38),(7,110,34),(14,52,59),(18,247,250),(19,230,232),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,36,42),(12,59,70),(15,106,107),(16,76,79),(4,252,22),(5,174,202),(8,63,69),(9,111,116),(10,105,107),(17,101,103),(13,169,199),(6,22,28),(14,84,97),(18,52,57),(19,87,89),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,24,34),(12,69,83),(15,19,21),(16,229,233),(4,78,110),(5,36,67),(8,42,49),(9,122,131),(10,114,117),(17,115,118),(13,106,151),(7,88,10),(14,223,237),(18,201,208),(19,154,156),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,46,16),(12,72,27),(15,31,37),(16,236,248),(4,81,215),(5,39,163),(8,136,17),(9,58,81),(10,98,106),(17,90,96),(13,101,229),(7,13,72),(14,227,15),(18,66,80),(19,159,166),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,28,34),(12,50,60),(15,32,51),(16,23,53),(4,9,29),(5,141,162),(8,94,4),(9,51,103),(10,21,44),(17,9,28),(13,238,12),(6,73,42),(14,139,222),(18,155,204),(19,19,30),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,2,34),(12,69,25),(15,149,21),(16,115,160),(4,15,131),(5,182,55),(8,15,86),(9,3,68),(10,21,51),(17,1,28),(13,147,19),(6,115,26),(14,96,216),(18,248,63),(19,108,129),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,11,60),(12,56,37),(15,56,92),(16,39,90),(4,18,220),(5,147,84),(8,0,84),(9,64,10),(10,122,8),(17,94,126),(13,226,172),(6,46,39),(14,146,30),(18,129,207),(19,28,54),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,27,16),(12,72,57),(15,5,37),(16,128,180),(4,20,236),(5,186,146),(8,111,53),(9,77,25),(10,0,30),(17,116,6),(13,141,97),(6,29,103),(14,100,250),(18,107,184),(19,114,146),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,14,6),(12,81,71),(15,78,109),(16,20,68),(4,98,69),(5,51,9),(8,90,37),(9,87,33),(10,15,50),(17,128,22),(13,86,60),(7,94,70),(14,236,150),(18,8,87),(19,172,196),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,58,26),(12,62,14),(15,81,126),(16,60,132),(4,26,139),(5,149,8),(8,47,22),(9,80,56),(10,84,120),(17,47,85),(13,218,84),(6,18,38),(14,152,103),(18,103,209),(19,35,74),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,55,42),(12,59,40),(15,57,107),(16,127,211),(4,108,60),(5,219,169),(8,8,2),(9,14,5),(10,56,104),(17,16,60),(13,244,189),(7,23,28),(14,74,54),(18,141,4),(19,12,55),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,19,6),(12,64,47),(15,97,139),(16,69,152),(4,32,242),(5,151,103),(8,0,131),(9,19,10),(10,65,110),(17,23,65),(13,214,165),(6,81,111),(14,156,132),(18,221,82),(19,41,84),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,17,26),(12,62,74),(15,68,126),(16,139,231),(4,113,152),(5,221,251),(8,103,113),(9,91,98),(10,36,87),(17,130,39),(13,237,17),(7,71,90),(14,76,90),(18,1,132),(19,21,65),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,56,6),(12,81,12),(15,53,109),(16,163,6),(4,38,85),(5,195,243),(8,63,75),(9,107,116),(10,65,113),(17,17,65),(13,121,177),(6,122,102),(14,109,128),(18,61,190),(19,132,178),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,40,6),(12,64,17),(15,82,139),(16,148,247),(4,121,249),(5,224,90),(8,57,79),(9,29,50),(10,15,72),(17,102,22),(13,231,94),(7,118,27),(14,78,125),(18,115,9),(19,22,75),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,2,34),(12,69,25),(15,117,21),(16,87,192),(4,43,165),(5,156,26),(8,47,72),(9,31,56),(10,21,80),(17,111,28),(13,206,78),(6,57,110),(14,159,191),(18,192,85),(19,52,100),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,18,51),(12,84,44),(15,67,129),(16,175,24),(4,44,180),(5,199,80),(8,15,41),(9,44,68),(10,46,101),(17,131,46),(13,115,8),(6,37,21),(14,112,162),(18,168,70),(19,142,187),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,49,60),(12,75,1),(15,137,55),(16,102,234),(4,49,90),(5,161,204),(8,94,5),(9,46,103),(10,122,53),(17,61,126),(13,195,240),(6,24,109),(14,163,1),(18,163,88),(19,63,118),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,46,16),(12,72,27),(15,118,37),(16,173,44),(4,136,13),(5,230,108),(8,57,126),(9,120,50),(10,98,25),(17,30,96),(13,216,91),(7,29,86),(14,87,212),(18,202,135),(19,36,101),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,9,42),(12,77,34),(15,150,74),(16,116,249),(4,56,189),(5,166,44),(8,47,119),(9,126,56),(10,105,34),(17,36,103),(13,190,73),(6,89,33),(14,167,26),(18,28,218),(19,69,130),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,7,60),(12,75,61),(15,130,55),(16,188,65),(4,142,99),(5,232,194),(8,8,97),(9,57,5),(10,78,11),(17,2,78),(13,213,174),(7,80,26),(14,92,245),(18,68,14),(19,43,112),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,30,42),(12,77,4),(15,138,74),(16,200,83),(4,149,201),(5,234,33),(8,103,67),(9,138,98),(10,56,137),(17,117,60),(13,211,4),(7,4,85),(14,93,22),(18,176,140),(19,45,119),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,8,26),(12,8,32),(15,127,61),(16,232,117),(4,64,127),(5,210,22),(8,63,30),(9,13,116),(10,84,23),(17,3,85),(13,92,161),(6,45,95),(14,126,56),(18,231,197),(19,169,240),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,59,16),(12,18,45),(15,39,132),(16,108,14),(4,151,235),(5,65,148),(8,42,6),(9,22,131),(10,98,42),(17,18,96),(13,40,111),(7,105,65),(14,8,203),(18,126,98),(19,222,38),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,38,51),(12,84,15),(15,20,129),(16,230,146),(4,163,224),(5,240,50),(8,103,116),(9,85,98),(10,136,95),(17,41,138),(13,194,252),(7,36,22),(14,105,121),(18,11,17),(19,64,158),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,22,16),(12,0,80),(15,43,6),(16,246,185),(4,174,147),(5,247,222),(8,8,51),(9,102,5),(10,98,66),(17,132,96),(13,186,157),(7,9,21),(14,108,182),(18,236,20),(19,72,171),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,47,42),(12,5,87),(15,80,42),(16,190,129),(4,87,68),(5,179,159),(8,0,43),(9,105,10),(10,105,73),(17,136,103),(13,156,134),(6,69,106),(14,177,251),(18,64,96),(19,99,198),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,10,34),(12,33,66),(15,112,87),(16,168,124),(4,181,17),(5,83,173),(8,42,104),(9,62,131),(10,114,92),(17,4,118),(13,13,96),(7,39,62),(14,21,144),(18,53,106),(19,247,95),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,31,6),(12,11,65),(15,104,79),(16,212,164),(4,95,3),(5,183,82),(8,47,122),(9,121,56),(10,65,45),(17,86,65),(13,143,49),(6,40,104),(14,181,61),(18,34,99),(19,111,220),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,52,6),(12,11,35),(15,95,79),(16,28,11),(4,196,10),(5,1,68),(8,103,73),(9,133,98),(10,15,2),(17,32,22),(13,166,233),(7,91,18),(14,118,50),(18,182,27),(19,90,212),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,29,51),(12,31,63),(15,77,64),(16,57,37),(4,103,202),(5,228,62),(8,63,33),(9,9,116),(10,46,33),(17,54,46),(13,57,138),(6,2,14),(14,151,86),(18,237,79),(19,206,71),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,12,51),(12,13,68),(15,105,100),(16,36,26),(4,203,96),(5,3,167),(8,57,38),(9,67,50),(10,136,130),(17,5,138),(13,160,65),(7,16,81),(14,120,83),(18,44,146),(19,92,221),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,53,34),(12,33,6),(15,94,87),(16,66,59),(4,107,35),(5,231,155),(8,15,3),(9,84,68),(10,21,18),(17,33,28),(13,50,220),(6,62,90),(14,155,122),(18,95,210),(19,213,83),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,41,26),(12,43,20),(15,158,151),(16,219,209),(4,204,126),(5,95,25),(8,136,123),(9,96,81),(10,36,32),(17,42,39),(13,245,176),(7,114,60),(14,27,10),(18,249,112),(19,10,140),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,1,6),(12,46,52),(15,17,18),(16,226,228),(4,207,228),(5,99,113),(8,90,92),(9,30,33),(10,15,17),(17,19,22),(13,239,7),(7,44,115),(14,31,38),(18,108,241),(19,18,153),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,23,42),(12,24,51),(15,3,12),(16,3,15),(4,116,206),(5,196,23),(8,94,110),(9,86,103),(10,105,111),(17,98,103),(13,119,204),(6,49,23),(14,190,215),(18,94,234),(19,137,7),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,37,60),(12,38,73),(15,114,120),(16,84,96),(4,118,226),(5,236,77),(8,63,80),(9,100,116),(10,122,129),(17,119,126),(13,36,130),(6,31,88),(14,158,184),(18,73,214),(19,225,97),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,43,42),(12,24,23),(15,148,12),(16,72,99),(4,222,219),(5,16,10),(8,8,56),(9,99,5),(10,56,75),(17,43,60),(13,140,136),(7,95,79),(14,130,210),(18,244,154),(19,115,251),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,21,26),(12,43,49),(15,136,151),(16,100,138),(4,128,148),(5,238,253),(8,111,18),(9,114,25),(10,84,103),(17,67,85),(13,29,46),(6,8,87),(14,161,243),(18,45,217),(19,231,116),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,3,26),(12,26,55),(15,4,30),(16,81,122),(4,229,50),(5,19,106),(8,103,27),(9,34,98),(10,36,57),(17,21,39),(13,135,217),(7,25,14),(14,131,241),(18,102,33),(19,117,8),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,29,51),(12,31,63),(15,40,64),(16,29,67),(4,133,234),(5,203,41),(8,94,16),(9,38,103),(10,46,67),(17,26,46),(13,103,197),(6,84,99),(14,199,57),(18,180,111),(19,157,39),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,44,6),(12,46,82),(15,145,18),(16,112,156),(4,134,246),(5,242,97),(8,63,127),(9,52,116),(10,65,86),(17,44,65),(13,24,123),(6,68,11),(14,166,19),(18,152,89),(19,238,127),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,13,16),(12,36,39),(15,65,103),(16,45,101),(4,146,154),(5,208,216),(8,0,95),(9,54,10),(10,0,35),(17,113,6),(13,95,102),(6,58,96),(14,205,127),(18,147,113),(19,167,60),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,10,34),(12,33,66),(15,41,87),(16,110,181),(4,243,72),(5,29,120),(8,103,76),(9,129,98),(10,114,13),(17,80,118),(13,117,212),(7,53,75),(14,141,80),(18,188,158),(19,138,40),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,35,16),(12,36,10),(15,52,103),(16,123,207),(4,247,164),(5,32,207),(8,57,44),(9,61,50),(10,98,138),(17,56,96),(13,112,43),(7,103,11),(14,145,116),(18,56,41),(19,147,50),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,57,60),(12,38,42),(15,66,120),(16,136,227),(4,251,6),(5,34,47),(8,8,11),(9,4,5),(10,78,123),(17,35,78),(13,109,118),(7,30,74),(14,147,154),(18,160,162),(19,150,61),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,36,42),(12,59,70),(15,50,107),(16,162,1),(4,162,194),(5,252,37),(8,111,117),(9,21,25),(10,105,10),(17,57,103),(13,2,31),(6,75,82),(14,172,180),(18,219,223),(19,252,176),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,24,34),(12,69,83),(15,125,21),(16,52,143),(4,253,33),(5,121,158),(8,90,96),(9,27,33),(10,114,24),(17,68,118),(13,196,235),(7,3,55),(14,53,67),(18,116,123),(19,62,236),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,46,16),(12,72,27),(15,134,37),(16,62,161),(4,4,120),(5,125,241),(8,42,65),(9,104,131),(10,98,9),(17,45,96),(13,191,67),(7,57,112),(14,58,107),(18,232,252),(19,68,245),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,19,6),(12,64,47),(15,76,139),(16,186,35),(4,172,115),(5,6,213),(8,15,52),(9,32,68),(10,65,121),(17,7,65),(13,243,193),(6,47,80),(14,176,242),(18,189,227),(19,13,194),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,50,16),(12,53,3),(15,146,70),(16,114,244),(4,182,37),(5,223,79),(8,94,20),(9,35,103),(10,0,76),(17,74,6),(13,70,175),(6,34,15),(14,217,89),(18,185,246),(19,190,128),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,7),(2,4,7),(11,2,34),(12,69,25),(15,102,21),(16,210,71),(4,184,51),(5,11,140),(8,63,132),(9,48,116),(10,21,94),(17,91,28),(13,230,99),(6,19,79),(14,179,47),(18,161,230),(19,23,218),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,11,60),(12,56,37),(15,1,92),(16,126,13),(4,188,125),(5,226,171),(8,47,129),(9,112,56),(10,122,58),(17,50,126),(13,63,6),(6,97,93),(14,220,123),(18,50,122),(19,197,143),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,27,16),(12,72,57),(15,111,37),(16,221,94),(4,190,140),(5,14,225),(8,15,101),(9,127,68),(10,0,82),(17,70,6),(13,225,187),(6,83,5),(14,183,82),(18,25,100),(19,29,227),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,14,6),(12,81,71),(15,26,109),(16,98,241),(4,21,245),(5,130,100),(8,136,83),(9,136,81),(10,15,93),(17,81,22),(13,171,137),(7,8,111),(14,65,224),(18,177,2),(19,86,27),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,38,51),(12,84,15),(15,36,129),(16,104,7),(4,23,75),(5,133,185),(8,90,50),(9,70,33),(10,136,81),(17,58,138),(13,167,219),(7,63,50),(14,69,4),(18,40,128),(19,88,34),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,58,26),(12,62,14),(15,28,126),(16,147,42),(4,200,58),(5,229,98),(8,94,70),(9,130,103),(10,84,26),(17,140,85),(13,54,168),(6,70,92),(14,225,185),(18,21,124),(19,209,164),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,55,42),(12,59,40),(15,2,107),(16,220,118),(4,31,238),(5,54,248),(8,57,48),(9,59,50),(10,56,5),(17,106,60),(13,77,20),(7,64,67),(14,168,149),(18,62,173),(19,183,144),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,56,6),(12,81,12),(15,157,109),(16,252,170),(4,211,7),(5,27,73),(8,111,120),(9,16,25),(10,65,20),(17,107,65),(13,210,10),(6,25,3),(14,188,207),(18,226,105),(19,46,3),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,7),(2,12,11),(11,40,6),(12,64,17),(15,29,139),(16,235,158),(4,42,157),(5,58,176),(8,103,125),(9,74,98),(10,15,115),(17,59,22),(13,68,184),(7,42,66),(14,169,206),(18,30,178),(19,191,165),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,7),(2,8,9),(11,18,51),(12,84,44),(15,16,129),(16,12,196),(4,217,91),(5,31,170),(8,63,89),(9,93,116),(10,46,1),(17,83,46),(13,205,88),(6,91,74),(14,194,239),(18,83,235),(19,53,20),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,4,42),(12,5,58),(15,89,42),(16,151,77),(4,45,193),(5,145,40),(8,42,71),(9,101,131),(10,56,19),(17,92,60),(13,144,45),(7,15,47),(14,79,135),(18,238,133),(19,110,79),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,49,60),(12,75,1),(15,93,55),(16,199,144),(4,227,11),(5,239,38),(8,0,54),(9,95,10),(10,122,96),(17,15,126),(13,27,75),(6,77,12),(14,240,85),(18,78,3),(19,234,207),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,46,16),(12,72,27),(15,63,37),(16,10,224),(4,55,183),(5,59,188),(8,103,36),(9,26,98),(10,98,77),(17,121,96),(13,53,178),(7,68,1),(14,174,42),(18,119,58),(19,210,185),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,7),(2,2,13),(11,33,26),(12,79,67),(15,113,96),(16,222,182),(4,237,199),(5,246,214),(8,47,134),(9,108,56),(10,84,69),(17,100,85),(13,18,234),(6,51,10),(14,244,157),(18,59,5),(19,242,228),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,7),(2,6,1),(11,47,42),(12,5,87),(15,62,42),(16,41,19),(4,239,214),(5,43,15),(8,15,105),(9,123,68),(10,105,89),(17,122,103),(13,185,164),(6,32,72),(14,204,114),(18,31,240),(19,73,58),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,7),(2,0,5),(11,59,16),(12,18,45),(15,142,132),(16,205,176),(4,65,138),(5,153,227),(8,90,55),(9,66,33),(10,98,88),(17,108,96),(13,120,200),(7,24,107),(14,94,28),(18,47,16),(19,136,124),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,7),(2,10,3),(11,20,60),(12,21,78),(15,155,147),(16,215,204),(4,71,240),(5,157,61),(8,42,25),(9,7,131),(10,78,74),(17,84,78),(13,113,28),(7,73,43),(14,99,62),(18,153,142),(19,145,135),(20,0,127),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route21 (q : ℕ) (hq : q % 9450 ∈ ([1165, 1270, 3055, 3160, 3475, 4945, 5050, 5365, 5575, 7465, 8830, 9145] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 198450 ∈ listSurvA ∨ q % 198450 ∈ listSurvB := by
  have hfin : ∀ r0 ∈ ([1165, 1270, 3055, 3160, 3475, 4945, 5050, 5365, 5575, 7465, 8830, 9145] : List ℕ), ∀ j : Fin 21,
      r0 + 9450 * j.val ∈ list21 ∨ r0 + 9450 * j.val ∈ listSurvA ∨ r0 + 9450 * j.val ∈ listSurvB := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 21, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 21) = q % 198450 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([1165, 3160, 4945, 5050, 5365, 5575, 7465, 8830, 9145, 10615, 10720, 12925, 14500, 14815, 15025, 18595, 20170, 21955, 22060, 23845, 23950, 24265, 27730, 28045, 29515, 31510, 31825, 33400, 33925, 37180, 40855, 41275, 42850, 43165, 46630, 48415, 50410, 52615, 52825, 54715, 56395, 59755, 62065, 62275, 64165, 65530, 67315, 67420, 69205, 71095, 71200, 71725, 75295, 76765, 79075, 80650, 80965, 83065, 88105, 88525, 93880, 94195] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([95770, 97555, 97660, 97975, 99550, 103330, 103645, 105115, 107005, 107110, 108895, 111415, 113095, 116560, 118975, 120865, 122545, 126010, 126325, 127900, 130315, 131680, 131995, 133570, 135355, 135460, 135775, 137665, 137875, 141445, 142915, 143020, 144910, 146800, 152365, 152470, 154360, 156775, 158665, 160345, 161920, 163810, 164125, 165700, 169480, 171265, 171370, 173155, 175045, 179245, 180820, 182605, 182710, 184600, 187015, 188695, 190270, 192055, 193945, 194050, 194365, 197830, 198145] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hA hB q _ hq
  have hq' : q % 9450 ∈ ([1165, 1270, 3055, 3160, 3475, 4945, 5050, 5365, 5575, 7465, 8830, 9145] : List ℕ) := hq
  have bound : 21 ≤ 2 ^ (3240 * q + 545) :=
    le_trans (by decide : 21 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route21 q hq' with h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact hA q h
  · exact hB q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
