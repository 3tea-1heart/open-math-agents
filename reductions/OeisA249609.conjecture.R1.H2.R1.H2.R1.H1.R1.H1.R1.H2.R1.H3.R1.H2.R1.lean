import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 209 on 4 classes mod 9450.
   Unconditionally proves 37/84 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (257 finite column-22 checks), H2 (136 finite column-23 checks), and H3 (124 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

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
    (hc : (Nat.digits 2 ((2 ^ (3240 * (q % 198450) + 209)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose 21) = true := by
  apply (periodic_column (t := 90) (l := 321489000) (d := 194896477400625) (z := 18)
    (ds := spec21) (by omega) (by decide) period21 (by decide)
    (fun e => by rw [pow_add]; exact falling21 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (3240 * q + 209 - 90) % (321489000 + 321489000) + 90 = 3240 * (q % 198450) + 209 by omega]
  exact hc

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

private def checkRows21 (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow21 orbs (3240 * r + 209 - 90) ws && checkRows21 orbs rs wss
  | _, _ => false

private theorem checkRows21_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)},
      checkRows21 orbs rs wss = true →
        ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows21, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow21_sound horbs h.1
      rwa [show 3240 * r + 209 - 90 + 90 = 3240 * r + 209 by omega] at h1
    · exact checkRows21_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (21, 19, [
  (5,20,1), (6,19,0)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (20369349, 3216121, [
  (1199,20216150,0), (2520,3216121,1)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (3564636075, 2071224013, [
  (1199,3392253794,1), (2520,543522838,0), (3719,846085169,0), (5040,2580457738,1), (6239,1864552619,0), (7560,1052756563,0), 
  (8759,2883020069,0), (10080,3089691463,1), (11279,336851444,0), (12600,1561990288,0), (13799,1355318894,0), (15120,34289113,1), 
  (16319,2373786344,1), (17640,2071224013,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 17847566719, [
  (22680,9597980374,0), (45360,1348394029,0), (68040,12347842489,1), (90720,4098256144,1), (107039,14465241782,0), (113400,15097704604,1), 
  (136080,6848118259,0), (158760,17847566719,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (26723773125, 23728970897, [
  (696719,2691163336,1), (1207019,19743475711,0), (1320419,26502186586,0), (5799719,12871648336,1), (6423419,9958898461,0), (8351219,17961890836,1), 
  (8861519,8290430086,0), (9882119,15671281711,0), (9922500,12841507772,1), (10902719,23052133336,1), (13454219,1418602711,1), (14077919,25229625961,1), 
  (16005719,6508845211,1), (17860500,14821046522,1), (19067519,1927626961,0), (19180919,8686337836,1), (21619019,7017869461,0), (21732419,13776580336,0), 
  (24170519,12108111961,0), (24283919,18866822836,1), (26211719,146042086,1), (26722019,17198354461,0), (27742619,24579206086,1), (27783000,3933583397,0), 
  (28763219,5236284586,0), (33866219,15416769586,0), (34489919,12504019711,1), (35397119,13126160461,0), (35721000,5913122147,1), (36417719,20507012086,1), 
  (36928019,10835551336,1), (37948619,18216402961,0), (38969219,25597254586,0), (39479519,15925793836,1), (39592919,22684504711,1), (45603119,6763357336,0), 
  (45643500,21749432147,1), (46623719,14144208961,0), (48154619,11853599836,1), (49175219,19234451461,1), (51726719,24324693961,0), (52350419,21411944086,1), 
  (53581500,23728970897,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (32662389375, 21551594492, [
  (88200,1712217242,1), (161219,8658353071,1), (283500,23106946367,0), (331319,5858719696,0), (371700,3267569117,0), (388019,15812971696,1), 
  (428400,23176073117,0), (485100,10422187742,0), (567000,24662298242,0), (614819,22967590321,1), (768600,11977539617,0), (898319,7414071571,0), 
  (938700,6378272867,1), (995400,26286776867,0), (1036919,13600915696,1), (1052100,13532891492,0), (1134000,27773001992,0), (1295219,11769056821,1), 
  (1320419,30709786321,1), (1417500,29328353867,0), (1465319,8969423446,0), (1562400,29397480617,0), (1603919,15156267571,1), (1619100,16643595242,0), 
  (1748819,26078294071,0), (1902600,18198947117,1), (2145719,30433279321,1), (2170919,16711619446,0), (2186100,19754298992,1), (2268000,1332020117,0), 
  (2356200,14155032242,0), (2372519,4925508571,1), (2412900,1401146867,0), (2469600,21309650867,1), (2551500,2887371992,1), (2753100,22865002742,0), 
  (2882819,29188997821,1), (2923200,17265735992,0), (3021419,2713452571,1), (3166319,13635479071,1), (3206700,18821087867,0), (3320100,25975706492,1), 
  (3402000,7553427617,1), (3449819,30744349696,1), (3588419,4268804446,1), (3733319,15190830946,0), (3830400,9177906242,0), (3846719,2436945571,0), 
  (3871919,21377675071,0), (3887100,29086410242,1), (4016819,32299701571,1), (4057200,23487143492,1), (4073519,9591564196,1), (4130219,19545816196,1), 
  (4357019,26700434821,1), (4397400,12288609992,0), (4454100,32197113992,0), (4583819,1192664071,0), (4737600,1090076492,1), (4867319,18301534696,0), 
  (4907700,28153199117,0), (5103000,16885538867,0), (5150819,2748015946,0), (5207519,12702267946,0), (5264219,22656519946,0), (5289419,8934860071,1), 
  (5304600,4200780242,0), (5434319,19856886571,1), (5491019,29811138571,1), (5547719,7103001196,0), (5588100,5756132117,0), (5831219,24211871821,0), 
  (5856419,10490211946,0), (5953500,21551594492,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (97987168125, 4034951773, [
  (451019,39759754499,0), (469919,58216596749,1), (1171800,6316134523,1), (1301519,86420310749,0), (1320419,6889984874,0), (1682100,23113934773,0), 
  (1701000,92690008648,1), (2022300,1650078898,1), (2152019,35093698874,1), (2322119,5230942874,0), (2551500,88023953023,0), (2702700,56709535273,1), 
  (2872800,94971191398,1), (3172619,51891499124,1), (3383100,13781823523,0), (3853019,30427643249,0), (4023119,564887249,0), (4233600,9115767898,1), 
  (4252500,78691841773,0), (4363319,38826543374,0), (4403700,47377424023,1), (4573800,85639080148,1), (4703519,77088199499,0), (4873619,47225443499,1), 
  (5424300,80973024523,0), (5554019,25761587624,0), (5572919,44218429874,1), (6104700,38045312773,0), (6274800,76306968898,1), (6404519,72422143874,1), 
  (6785100,93104769148,1), (6955200,33379257148,0), (7273919,39552374249,1), (7635600,88438713523,0), (7654500,60027619273,1), (8275619,37893332249,0), 
  (8505000,55361563648,0), (8956019,16429476374,1), (9336600,79106602273,0), (9466319,24828376499,1), (9806519,63090032624,1), (10187100,74440546648,0), 
  (10206000,46029452398,1), (10316819,71488932749,0), (10357200,14715034648,1), (10527300,52976690773,0), (10657019,11763420749,1), (10675919,30220262999,0), 
  (10827119,79887832874,1), (11056500,41363396773,0), (11377800,48310635148,1), (11526419,76880819249,0), (12358019,7097365124,1), (12376919,25554207374,0), 
  (12868319,15496265249,0), (13078800,38978523898,0), (13208519,53757921374,0), (13589100,55776324148,1), (13718819,62156821499,1), (13929300,34312468273,0), 
  (14077919,20888151749,1), (14779800,29646412648,0), (15630300,24980357023,1), (15930119,65889665999,1), (16270319,6164153999,0), (16310700,80039813398,0), 
  (16480800,20314301398,1), (16610519,44425810124,1), (16629419,62882652374,0), (16780619,14563054124,1), (17010000,8701007398,1), (17331300,15648245773,0), 
  (17461019,91086366374,0), (17860500,4034951773,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (115803016875, 9807456662, [
  (510300,85906582037,1), (1020600,46202690537,1), (1320419,89176719406,0), (1530900,6498799037,0), (2511119,4254507031,0), (3061800,3190141412,0), 
  (3531719,80353632406,1), (4082400,39585375287,0), (4552319,40649740906,1), (5062619,20797795156,1), (5103000,75980609162,0), (6083219,96896920531,0), 
  (6123600,112375843037,0), (6423419,6460278781,1), (6633900,72671951537,0), (7103819,57193029031,0), (7614119,37341083281,1), (7654500,109067185412,0), 
  (8164800,69363293912,1), (8974919,23003566906,0), (9185400,105758527787,0), (10165619,53884371406,0), (10716300,102449870162,0), (11186219,14180479906,0), 
  (11226600,62745978662,1), (11736900,23042087162,0), (12206819,90279605281,0), (12717119,70427659531,0), (12757500,59437321037,0), (14077919,56090143156,0), 
  (14288400,56128663412,1), (14758319,106822893406,1), (15268619,86970947656,1), (15309000,92523897287,1), (16289219,47267056156,1), (16329600,13116114287,0), 
  (16629419,72633431281,1), (16839900,89215239662,0), (17820119,103514235781,0), (17860500,9807456662,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (115803016875, 88868701214, [
  (35219,18774957757,1), (245700,42057322964,1), (850500,33724407464,0), (926100,90584301464,1), (1096200,102716046089,1), (1906319,27598044757,0), 
  (2756819,25897882,0), (3021419,60929706757,1), (3137400,16690947839,1), (3437219,24289387132,0), (3477600,40954437089,1), (3607319,88256767882,1), 
  (3947519,100388512507,0), (3987900,77349670964,0), (4252500,44753266214,1), (4287719,112520257132,1), (4457819,60684621007,1), (4722419,5785413007,1), 
  (4838400,22205377214,0), (5103000,105411989339,0), (5138219,84948110257,1), (5178600,46468866464,1), (5988719,57375963382,0), (6029100,107127589589,1), 
  (6158819,5540327257,0), (6199200,3456317339,0), (6879600,51983295839,1), (7009319,93771197257,0), (7049700,64115040464,0), (7730100,112642018964,1), 
  (7859819,66199050382,0), (8505000,637831214,1), (8580600,57497725214,0), (8710319,38626903507,1), (8750700,69629469839,0), (8974919,99530712382,1), 
  (9390719,62890392757,0), (9431100,2353431464,0), (9560819,11054756632,1), (9825419,71958565507,0), (9901019,23186501257,1), (9941400,38748665339,1), 
  (10206000,6152260589,1), (10241219,35318245882,1), (10281600,63012154589,0), (10451700,75143899214,0), (11056500,66810983714,0), (11526419,16814271757,1), 
  (12152700,80658328589,1), (12452519,56273077507,1), (12757500,72325413089,0), (12833100,13382290214,0), (12962819,16569186007,0), (13303019,28700930632,0), 
  (13683600,74041013339,1), (13813319,104800056007,0), (14077919,49900848007,0), (14193900,110436247214,1), (14458500,77839842464,1), (14534100,18896719589,1), 
  (15344219,101491398382,1), (15384600,79555442714,1), (15514319,49655762257,1), (15778919,110559571132,1), (15854519,61787506882,1), (15894900,147659714,0), 
  (16364819,22083615382,1), (16405200,36542893589,0), (16629419,82987424257,1), (16705019,34215360007,0), (17085600,85069872089,0), (17215319,110314485382,0), 
  (17479919,55415277382,1), (17860500,88868701214,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 252110903921, [
  (186419,27136987123,0), (226800,36850204421,1), (1757700,53648004671,1), (3798900,174032239796,1), (7654500,42138400796,1), (8901900,34050571046,0), 
  (9412200,137637005921,1), (10206000,266109070796,0), (10432800,50848371296,0), (11963700,67646171546,1), (12757500,196118236421,0), (14077919,146899081498,1), 
  (14515200,291616841546,1), (15309000,126127402046,0), (15535800,204828206921,1), (17066700,221626007171,1), (18046919,223111323373,1), (18087300,134837372546,1), 
  (19107900,48048737921,1), (19618200,151635172796,1), (22169700,81644338421,0), (24210900,202028573546,0), (24721200,11653504046,1), (25515000,140125568921,1), 
  (26762400,132037739171,0), (29824200,165633339671,1), (31938419,48911913373,0), (34927200,25651670921,0), (35907419,125124155248,0), (35947800,232824540671,1), 
  (36968400,146035906046,0), (42071400,6054237296,0), (43602300,22852037546,0), (44622900,230024907296,0), (45133200,39649837796,0), (45927000,168121902671,0), 
  (47684700,263620507796,0), (48478500,98131068296,0), (49798919,244886249623,1), (50236200,193629673421,0), (51030000,28140233921,1), (52787700,123638839046,1), 
  (53581500,252110903921,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 306461941546, [
  (6083219,98634750248,0), (7654500,516434444671,1), (13737719,644563258373,1), (14077919,786411349373,0), (21392219,308607253373,0), (21732419,450455344373,0), 
  (24454019,703355559248,0), (29046719,854535761498,0), (29386919,114499339373,0), (30577619,610967657873,0), (30618000,264467440921,1), (32108519,367399554248,0), 
  (36701219,518579756498,1), (38232119,275011652873,0), (44695919,324471842498,1), (45886619,820940160998,0), (47417519,577372057373,0), (52010219,728552259623,0), 
  (53581500,12500437171,0), (60004919,534444345623,0), (67319219,56640249623,1), (68890500,432445443421,1), (76504619,359000654123,1), (76545000,642417946546,0), 
  (78035519,115432550498,0), (82628219,266612752748,1), (82968419,408460843748,0), (84159119,23044649123,0), (85690019,661361058623,0), (90282719,812541260873,0), 
  (91854000,180478439671,0), (98277419,618433346873,1), (99508500,390450942796,1), (113586419,828405849998,0), (114817500,810395949046,1), (116308019,199421551748,0), 
  (120900719,350601753998,0), (122472000,138483939046,1), (128555219,14645748998,1), (128895419,156493839998,0), (137740619,317006153498,0), (137781000,558428945296,1), 
  (139271519,73438049873,0), (143864219,224618252123,0), (145435500,768401448421,1), (151518719,770546760248,0), (154580519,283410552998,1), (159173219,434590755248,1), 
  (160744500,306461941546,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 34064274859, [
  (340200,482938825984,1), (1320419,677178211517,0), (1360800,555729293734,1), (2381400,628519761484,0), (2551500,216040444234,1), (2891700,664914995359,1), 
  (3871919,131249703392,1), (3912300,737705463109,1), (4932900,810495930859,1), (5103000,398016613609,0), (5443200,846891164734,0), (6423419,859154380892,1), 
  (7994700,1028867334109,0), (8974919,313225872767,1), (9015300,1101657801859,0), (10035900,1174448269609,1), (10206000,761968952359,1), (10546200,1210843503484,0), 
  (11526419,1041130550267,0), (12587400,82591253359,1), (12757500,943945121734,1), (13097700,118986487234,0), (14077919,495202042142,1), (14118300,191776954984,0), 
  (15649200,300962656609,1), (16629419,1223106719642,1), (17860500,34064274859,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 454996462933, [
  (54119,990348932579,1), (469919,736930267079,1), (604800,682803667558,0), (774900,707067156808,1), (850500,576313909183,0), (904619,1051007655704,0), 
  (1074719,1063139400329,0), (1115100,755594135308,1), (1244819,1075271144954,1), (1455300,804121113808,1), (1625400,828384603058,0), (1701000,697631355433,1), 
  (2095319,1135929868079,0), (2551500,818948801683,1), (2605619,1172325101954,1), (3021419,918906436454,0), (3156300,1046756006308,1), (3456119,1232983825079,1), 
  (3796319,1257247314329,0), (3871919,979565159579,0), (4176900,1192336941808,0), (4517100,1240863920308,1), (5027400,39821202433,0), (5327219,92599830329,0), 
  (5877900,161138648683,1), (6007619,141126808829,1), (6423419,1161541328954,0), (6558300,258192605683,1), (6728400,282456094933,0), (6858119,201785531954,1), 
  (7028219,213917276579,1), (7068600,330983073433,1), (7408800,379510051933,1), (7578900,403773541183,1), (7708619,262444255079,0), (8048819,286707744329,1), 
  (9109800,622144944433,0), (9355500,515655186058,1), (9409619,383761701329,1), (9749819,408025190579,0), (10260119,444420424454,0), (10600319,468683913704,1), 
  (10980900,889043326183,0), (11110619,505079147579,0), (11526419,251660482079,0), (11961119,565737870704,0), (12511800,1107414729433,1), (12681900,1131678218683,1), 
  (12757500,1000924971058,0), (12811619,626396593829,0), (12981719,638528338454,1), (13022100,1180205197183,1), (13151819,650660083079,1), (13608000,1122242417308,1), 
  (13872600,27689457808,1), (14077919,433636651454,0), (14212800,76216436308,0), (14382900,100479925558,1), (14458500,1243559863558,0), (14512619,747714040079,1), 
  (14682719,759845784704,0), (14928419,494295374579,0), (15233400,221797371808,1), (15309000,91044124183,0), (15573600,270324350308,1), (15703319,832636252454,0), 
  (15778919,554954097704,1), (16083900,343114818058,1), (16213619,869031486329,1), (16383719,881163230954,0), (16934400,464432264308,1), (17479919,676271543954,0), 
  (17784900,585749710558,1), (17860500,454996462933,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 1518827215868, [
  (226800,236906200493,0), (1320419,3386461206109,1), (2227619,3370285546609,0), (2778300,2056667894243,0), (3248219,1441338151234,1), (3288600,127720498868,1), 
  (3798900,2020272660368,1), (4268819,3333890312734,1), (6350400,18534797243,1), (6423419,1384723342984,1), (6820319,422271602734,0), (7330619,1368547683484,1), 
  (7654500,3156612740243,0), (8351219,3261099844984,0), (8974919,2294604189859,0), (9882119,2278428530359,1), (10943100,1765506023243,0), (11453400,3658058184743,0), 
  (12433619,3188309377234,0), (12984300,1692715555493,0), (14077919,292866326734,0), (14474819,3151914143359,1), (14985119,276690667234,0), (16046100,1583529853868,0), 
  (16556400,3476082015368,0), (16629419,1202747173609,1), (17026319,240295433359,1), (17536619,1186571514109,1), (20088119,2096452360984,1), (20638800,3330501079868,1), 
  (21108719,167504965609,0), (21149100,1401553684493,0), (21659400,3294105845993,1), (22129319,2060057127109,1), (22963500,2610684232118,0), (24210900,1292367982868,1), 
  (25191119,94714497859,1), (26762400,3112129676618,1), (27742619,1004595344734,0), (28293300,1146787047368,1), (29313900,1110391813493,0), (30618000,426970199618,1), 
  (30844800,2966548741118,1), (31865400,2930153507243,1), (33169500,2246731893368,0), (34489919,3750413544859,0), (35947800,2784572571743,1), (36968400,2748177337868,0), 
  (37041419,838794834859,0), (38969219,2715171336859,0), (39009600,2675386870118,1), (39519900,746439474743,0), (39989819,786223941484,0), (40500119,1732500022234,0), 
  (40824000,63017860868,0), (42071400,2566201168493,0), (42144419,2658556528609,0), (43051619,2642380869109,0), (43375500,1882779554618,0), (44112600,2493410700743,1), 
  (44695919,3568437375484,0), (45603119,3552261715984,1), (48478500,1700803385243,0), (48705300,418882369868,1), (49175219,2533195167484,1), (49725900,382487135993,0), 
  (50195819,604247772109,1), (50706119,1550523852859,0), (51030000,3520565078993,0), (51726719,3443076014359,1), (52277400,2202248829743,0), (52747319,1514128618984,0), 
  (53257619,2460404699734,1), (53581500,1518827215868,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 5499384382309, [
  (299819,6460771025117,1), (1871100,8605111006309,0), (4932900,1180483295809,0), (7994700,5220354255934,1), (9525600,1508040400684,0), (12587400,5547911360809,1), 
  (14077919,1219857347117,0), (15309000,2769741841684,0), (22963500,7137169906684,1), (23263319,1547414451992,1), (24834600,10242896530684,0), (32448719,1874971556867,0), 
  (32489100,3145825925059,1), (37041419,7770999444617,1), (38272500,4407527366059,0), (40143600,7513253990059,0), (43205400,88626279559,1), (46226819,8098556549492,0), 
  (50819519,2530085766617,1), (55452600,4783611449434,1), (61576200,1398854699059,0), (63107100,9151039514434,0), (68890500,10412740955434,1), (69190319,3185199976367,1), 
  (70761600,2053968908809,1), (73783019,9081227864117,1), (76545000,3315670349809,0), (76885200,10133710829059,0), (78375719,3512757081242,0), (82968419,9408784968992,0), 
  (84539700,3036640223434,1), (91854000,586027809184,1), (92153819,9736342073867,1), (96746519,4167871290992,0), (96786900,7731625393309,0), (99508500,4953455874184,0), 
  (107503200,4674425747809,0), (109034100,962111892559,0), (115117319,4822985500742,1), (115157700,9041853812809,1), (116688600,5329539957559,1), (119710019,10719013388492,1), 
  (124302719,5150542605617,0), (128895419,11046570493367,0), (130466700,6312211272184,0), (131997600,2599897416934,1), (135059400,6639768377059,1), (138080819,11374127598242,0), 
  (138121200,10679639337184,1), (139652100,6967325481934,1), (147266219,237186032492,0), (147306600,11334753546934,0), (150368400,3910125836434,1), (151858919,6133213920242,0), 
  (153090000,1131956317309,0), (154961100,4237682941309,0), (160744500,5499384382309,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 225370567217, [
  (1660619,4598140144996,1), (4762800,5915158796342,1), (6423419,9353784037996,1), (7654500,8960226697217,0), (9315119,8965568209996,1), (14077919,2256713432371,0), 
  (15479100,4386558973592,1), (21562319,11367653645746,0), (21602700,6788644409342,0), (27726300,9190729845092,1), (29386919,10991569562371,1), (30788100,10391772562967,1), 
  (32278619,10603353734371,1), (33809519,2305240410871,0), (37041419,3894498956746,1), (38272500,9506155205342,0), (38442600,7662130022342,1), (39933119,3506283128746,1), 
  (41464019,6672668475871,0), (43035300,3731444763842,0), (45927000,6776512664717,0), (50689800,1001802223217,1), (52350419,1164856416121,0), (55242119,776640588121,0), 
  (56773019,3943025935246,1), (58344300,9736658353217,1), (59834819,10275796629496,0), (59875200,4604930376842,0), (62896619,5144068653121,0), (64427519,8310454000246,0), 
  (65998800,7007015812592,0), (72082019,1213383394621,1), (73653300,4277373271967,0), (75143819,7546154088871,0), (75184200,10610143966217,1), (76545000,7322441172842,0), 
  (79736519,5580811459621,0), (81307800,1547730731342,0), (82968419,7170070005496,0), (84369600,2748773449217,1), (87391019,9948239524621,0), (88962300,10282586861342,0), 
  (90452819,4816511548246,0), (90622919,72999399871,0), (91854000,1863156091592,0), (92024100,19130908592,0), (93514619,11149282242496,1), (95045519,2851168918996,0), 
  (98107319,9183939613246,1), (99508500,10598012221592,1), (105931919,8807855529871,1), (107333100,6024344497967,1), (110354519,121526378371,0), (111925800,2093659239467,0), 
  (113586419,1710784924246,1), (114817500,5138727140342,1), (118009019,4488954443371,0), (119580300,10828515369467,1), (121111200,5696787393092,1), (122642100,565059416717,0), 
  (125663519,8856382508371,0), (127234800,8098872828842,1), (128725319,3724654531996,0), (128765700,2967144852467,1), (130126500,11143940729717,0), (134889300,5369230288217,1), 
  (136420200,237502311842,0), (137951100,6570273006092,0), (140972519,6126739967746,0), (147096119,7327782685621,1), (148627019,10494168032746,1), (150198300,11374443877592,0), 
  (156281519,3397097427121,1), (160744500,225370567217,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 5423780073779, [
  (4932900,8687219377904,1), (14077919,10664482647352,1), (14118300,6066762538904,1), (15649200,9451519289279,1), (21732419,1929626517352,1), (21772800,61548949529,1), 
  (22963500,10337136646904,0), (23303700,3446305699904,1), (27896400,2136077280404,1), (30958200,8905590781154,1), (38272500,9791208138779,0), (38612700,2900377191779,0), 
  (44695919,10118554139227,0), (44736300,4974905522654,1), (45927000,3785994549404,0), (46267200,8359662273029,0), (61576200,7813733764904,1), (67659419,6842983090477,1), 
  (69230700,1808520175529,1), (73823400,498291756029,1), (76885200,7267805256779,0), (81477900,5957576837279,0), (82968419,837769501102,0), (84199500,8153422614404,0), 
  (84539700,1262591667404,0), (90622919,3567412041727,1), (98317800,8796405079529,1), (99508500,7607494106279,0), (105931919,9026697122977,0), (107503200,6175948240529,1), 
  (112095900,4865719821029,0), (113586419,291840992977,1), (115157700,170734651154,0), (119750400,10325004902279,0), (122812200,5630019732404,1), (127404900,4319791312904,0), 
  (128895419,5751126074227,0), (130126500,6515637090029,1), (135059400,9779076394154,0), (136549919,8480768614852,1), (137781000,510423500654,1), (138121200,5084091224279,1), 
  (144244800,7158619555154,1), (145435500,5969708581904,1), (145775700,10543376305529,1), (151858919,2475555025477,1), (151899300,1153405965779,1), (159513419,5205197566102,0), 
  (160744500,5423780073779,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 44440471167788, [
  (16319,34407668891944,1), (1587600,51177633349538,1), (3871919,58056483080944,1), (5103000,38253281409038,0), (6690600,44990443590788,1), (7160519,17083537567444,1), 
  (8974919,54962888201569,0), (9201719,2853001122319,1), (10206000,32066091650288,0), (11793600,38803253832038,1), (12263519,13989942688069,0), (14077919,51869293322194,1), 
  (15309000,25878901891538,1), (16896600,32616064073288,0), (17366519,10896347808694,0), (17917200,18385527628163,0), (19958400,54889947204788,0), (20428319,22033289374444,1), 
  (23020200,12198337869413,0), (24510719,58537708951069,1), (25531319,18939694495069,1), (33226200,64789450818788,0), (35267400,36328377928538,0), (35737319,12752504736319,0), 
  (37308600,7867305038288,0), (44695919,33307724045944,0), (44922719,46163329433569,0), (45943319,6565314977569,1), (47514600,60458417987663,1), (50025719,43069734554194,0), 
  (53087519,54206676119944,1), (53638200,40040691783788,0), (54901919,27120534287194,0), (56133000,41346876288413,0), (56149319,378125218819,1), (57720600,48084038470163,0), 
  (58741200,33853502025038,0), (61252319,62250022806319,0), (62823600,41896848711413,1), (65107919,20933344528444,0), (66355319,59156427926944,0), (67926600,35709658952663,0), 
  (68947200,21479122507538,1), (70437719,30695355036694,1), (70988400,57983542084163,1), (71458319,56062833047569,0), (73029600,29522469193913,0), (75313919,14746154769694,1), 
  (76091400,51796352325413,0), (76545000,16598117253413,1), (76561319,52969238168194,1), (78132600,23335279435163,1), (80643719,24508165277944,1), (81648000,10410927494663,0), 
  (81664319,49875643288819,0), (83235600,17148089676413,0), (85746719,21414570398569,1), (86297400,39421972807913,0), (86751000,4223737735913,0), (86767319,46782048409444,1), 
  (88338600,10960899917663,0), (88808519,32551511964319,1), (89359200,61695855939413,1), (90622919,5465370131569,0), (91854000,63002040444038,0), (91870319,43688453530069,0), 
  (93911519,29457917084944,1), (99565200,49321476421913,0), (100828919,64243672839694,0), (102076319,37501263771319,0), (103647600,57364823108288,0), (106158719,9040190881069,0), 
  (106709400,14673213772913,0), (107163000,44440471167788,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 67248504757802, [
  (3742200,90553586182427,1), (8294519,186946222254976,1), (9865800,110971312386302,1), (12927600,23731936787927,0), (14077919,137036224867726,1), (23603519,66296021959351,1), 
  (26665319,120124572860476,0), (29386919,16386024572101,0), (38912519,140542299064351,1), (40483800,18163466005052,1), (45927000,122933212586552,0), (49669200,146238294011177,0), 
  (54221519,19892098768726,1), (55792800,166656020215052,1), (57283319,73720649669851,0), (64978200,99834370820552,0), (69530519,94138375873726,1), (75654119,6899000275351,1), 
  (76545000,30125366205302,0), (84839519,168384652978726,1), (90622919,118474655591476,1), (90963119,81145277380351,1), (91854000,178617920415302,0), (104781600,135101352445427,0), 
  (105931919,192720932696476,0), (110905200,155519078649302,0), (117028800,175936804853177,0), (120090600,88697429254802,1), (121581119,34741354189726,0), (130766519,1330529492476,1), 
  (132337800,129532881662552,1), (146075519,75576806597476,0), (147646800,83128958471927,1), (149137319,129405357498601,0), (152199119,183233908399726,1), (161384519,149823083702476,0), 
  (162955800,36725035281302,0), (164446319,8755157202976,0), (167167919,99913086315226,1), (168399000,141494781862802,1), (176693519,29172883406851,0), (178264800,185217589491302,1), 
  (179755319,83001434307976,1), (181326600,97978213892927,0), (182817119,136829985209101,1), (196635600,51574290702302,0), (197785919,53509163124601,1), (199017000,48686935481552,0), 
  (207311519,177665437616851,1), (208882800,92409743110052,1), (211944600,5170367511677,1), (213094919,127755440229601,0), (218068200,25588093715552,1), (224191800,46005819919427,1), 
  (227253600,153662921721677,1), (237929519,131261514426226,0), (239500800,194498374129427,0), (243712919,81351517038976,0), (254809800,148094450938802,1), (259362119,118268415932851,0), 
  (260253000,57967720119677,1), (271609319,138686142136726,0), (274330919,34947593848351,1), (275562000,11563796929052,1), (283856519,159103868340601,0), (288489600,162943706359802,0), 
  (289980119,71864492742226,1), (290871000,160056351139052,0), (300736800,8882681366927,0), (305289119,146110769847226,1), (309922200,136957509373052,0), (314474519,112699945149976,1), 
  (316045800,157375235576927,0), (321489000,67248504757802,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (14077919,162850554153788,1), (16799519,180587164795538,0), (29046719,65505435282788,1), (38232119,76642376848538,0), (44355719,19101512092163,1), (53541119,30238453657913,0), 
  (59664719,167594066302163,1), (60004919,23638784581913,0), (62726519,41375395223663,0), (90282719,74786219920913,1), (90622919,125727415601288,1), (99468119,85923161486663,1), 
  (105591719,28382296730288,1), (105931919,79323492410663,1), (114777119,39519238296038,1), (154580519,152744810881163,1), (160704119,95203946124788,1), (166827719,37663081368413,1), 
  (169889519,106340887690538,1), (182136719,186155635578413,1), (182476919,42200353858163,1), (197445719,139751712387788,0), (212754719,93347789197163,0), (213094919,144288984877538,0), 
  (228063719,46943866006538,0), (231125519,115621672328663,0), (246434519,69217749138038,1), (258681719,149032497025913,1), (261743519,22813825947413,1), (267867119,160169438591663,0), 
  (273990719,102628573835288,1), (274330919,153569769515663,0), (277052519,171306380157413,1), (289299719,56224650644663,1), (289639919,107165846325038,1), (304608719,9820727454038,0), 
  (304948919,60761923134413,1), (321489000,1,1)
])

private def orbList_0 : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11]
private lemma orbList_0_ok : ∀ o ∈ orbList_0, OrbitValid o :=
  checkOrbitsW_sound (by decide +kernel)

private def orbList_1 : List Orbit := [orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o :=
  checkOrbitsW_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1)

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (orbList_1_ok)

set_option maxRecDepth 4096 in
private def list21 : List ℕ := [4345, 11800, 13690, 19360, 30700, 32590, 32695, 47710, 49600, 51490, 60940, 70390, 76060, 79840, 85510, 89290, 89395, 104410, 108190, 115750, 117640, 117745, 127090, 127195, 134650, 151660, 155440, 155545, 164890, 164995, 170560, 180010, 181900, 183790, 183895, 193240, 193345]
set_option maxRecDepth 4096 in
private def list22a : List ℕ := [4240, 13795, 21250, 23140, 40150, 66610, 68500, 77950, 96850, 98740, 98845, 136645, 145990, 146095, 153550, 161110, 172450, 174340, 189460, 198910, 219700, 221590, 221695, 236710, 240595, 257500, 259495, 265060, 276400, 278395, 295300, 297295, 304750, 306745, 323650, 331210, 344440, 344545, 372790, 372895, 387910, 389800, 397360, 399250, 401140, 406810, 410695, 420040, 435160, 438940, 439045, 448495, 457945, 463510, 465400, 484300, 495640, 505195, 510760, 520210, 529660, 533440, 541000, 542995, 550450, 559900, 569350, 571240, 597700, 599590, 616600, 618595, 624160, 635500, 637495, 652510, 654400, 673300, 682750, 690310, 694090, 694195, 701650, 718660, 731890, 737560, 741340, 756460, 758350, 767800, 786700, 794260, 796150, 803710, 807595, 815050, 835840, 835945, 850960, 854845, 871750, 873745, 888760, 892540, 900100, 902095, 919000, 926560, 930340, 936010, 937900, 939895, 947350, 954910, 968140, 968245, 983260, 985150, 992710, 1002160, 1015390, 1021060, 1049410, 1051300, 1058860, 1087210, 1089100, 1091095]
set_option maxRecDepth 4096 in
private def list22b : List ℕ := [1098550, 1106110, 1115560, 1128790, 1155250, 1164700, 1191160, 1193050, 1194940, 1200610, 1204495, 1213840, 1230850, 1249750, 1259200, 1268650, 1270645, 1285660, 1289440, 1289545, 1298995, 1304560, 1314010, 1315900, 1323460, 1327345, 1332910, 1334800, 1336795, 1344250, 1363150, 1365145, 1380160, 1382050, 1391500, 1393390, 1399060, 1410400, 1412290, 1417960, 1427410, 1431190, 1446310, 1467100, 1476550, 1487890, 1495450, 1497445, 1503010, 1521910, 1525690, 1531360, 1533250, 1535140, 1542700, 1561600, 1563595, 1588060, 1591840, 1616410, 1625860, 1627750, 1639195, 1644760, 1646650, 1648645, 1654210, 1656100, 1658095, 1667545, 1682560, 1684450, 1710910, 1724140, 1724245, 1729810, 1731700, 1733590, 1748710, 1786510, 1795960, 1809190, 1814860, 1826200, 1837645, 1847095, 1852660, 1854550, 1856545, 1865995, 1873450, 1881010, 1884895, 1894345, 1899910, 1909360, 1911250, 1922590, 1928260, 1930150, 1939600, 1947160, 1949050, 1958500, 1960495, 1975510, 1988740, 1998295, 2007640, 2007745, 2026540, 2036095, 2041660, 2043550, 2054995, 2062450, 2064445, 2081350, 2083240, 2117260, 2121040, 2128600, 2130490, 2130595, 2138050, 2147500, 2156950, 2158945, 2173960]
private def list22 : List ℕ := list22a ++ list22b
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [9910, 28810, 38260, 42040, 42145, 57160, 59050, 61045, 87400, 113860, 123310, 136540, 142210, 144100, 202690, 240490, 250045, 266950, 293410, 312310, 321760, 334990, 335095, 340660, 361450, 370900, 418150, 420145, 437050, 454060, 467395, 476845, 495745, 503200, 533545, 539110, 558010, 571345, 586360, 588250, 618490, 637390, 665845, 675295, 692200, 709210, 728110, 731995, 741445, 748900, 769795, 862300, 881200, 890650, 892645, 907660, 956800, 966250, 994600, 996490, 1006045, 1013500, 1015495, 1030510, 1034290, 1034395, 1053295, 1060750, 1070200, 1072195, 1090990, 1100545, 1117450, 1125010, 1134460, 1136350, 1138345, 1145800, 1153360, 1166590, 1166695, 1211950, 1219510, 1228960, 1278100, 1297000, 1351810, 1402945, 1412395, 1429300, 1457650, 1469095, 1535245, 1550260, 1552150, 1563490, 1597510, 1601395, 1608850, 1610845, 1629745, 1686340, 1686445, 1693900, 1695895, 1741150, 1750600, 1760050, 1762045, 1778950, 1790290, 1799845, 1807300, 1809295, 1824310, 1845100, 1864000, 1882900, 1884790, 1892350, 1918810, 1932145, 1977400, 2005750, 2024650, 2026645, 2045545, 2051110, 2053000, 2071900, 2092795, 2098360, 2121145, 2126710, 2145610, 2175850]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [460, 2350, 23245, 51595, 70495, 79945, 94960, 106300, 108295, 125200, 132760, 163000, 174445, 191350, 200800, 208360, 212245, 227260, 238600, 255610, 268945, 285850, 297190, 342550, 352000, 359560, 425710, 455950, 474850, 491860, 493750, 522100, 542890, 595810, 605260, 609145, 633610, 646945, 656395, 661960, 663850, 703645, 720550, 739450, 769690, 784810, 798040, 816940, 817045, 822610, 832060, 833950, 845395, 852850, 860410, 864295, 917110, 930445, 939790, 1032400, 1043845, 1062745, 1079650, 1128895, 1138240, 1181710, 1183600, 1213945, 1232740, 1232845, 1242295, 1247860, 1251745, 1257310, 1261195, 1287550, 1327240, 1336690, 1353700, 1365040, 1389610, 1431295, 1440745, 1448200, 1450195, 1455760, 1459645, 1484110, 1486000, 1487995, 1512460, 1514350, 1525795, 1578610, 1580500, 1589950, 1610740, 1629640, 1665550, 1675000, 1701460, 1712800, 1720360, 1733695, 1761940, 1777060, 1788400, 1828090, 1828195, 1843210, 1922695, 1932040, 1960390, 1984960, 1986850, 1994410, 2013310, 2022760, 2079460, 2083345, 2090800, 2107810, 2109700, 2158840]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,1),(11,0,23),(7,0,30),(14,0,7),(15,0,6),(5,0,28),(6,0,61),(4,0,12),(9,0,12),(10,0,4),(16,0,2),(12,0,56),(8,0,57),(13,0,21),(17,0,12),(18,0,5),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,11),(11,3,7),(7,2,7),(14,6,19),(15,28,49),(5,22,53),(6,32,40),(4,9,39),(9,15,1),(10,2,16),(16,43,5),(12,55,70),(8,58,70),(13,17,65),(17,49,6),(18,71,7),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,9),(11,13,26),(7,4,22),(14,11,24),(15,31,53),(5,50,10),(6,3,41),(4,37,30),(9,35,29),(10,45,8),(16,33,48),(12,34,69),(8,30,67),(13,18,3),(17,14,38),(18,73,9),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,3),(11,16,2),(7,6,27),(14,21,43),(15,40,70),(5,61,27),(6,6,49),(4,37,2),(9,25,29),(10,24,43),(16,9,26),(12,28,66),(8,26,61),(13,20,34),(17,32,8),(18,4,18),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,5),(11,24,12),(7,13,35),(14,47,26),(15,59,27),(5,14,64),(6,12,55),(4,37,32),(9,33,29),(10,33,14),(16,3,32),(12,22,61),(8,9,54),(13,24,14),(17,17,11),(18,12,34),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,3),(11,6,2),(7,15,10),(14,52,33),(15,62,32),(5,42,25),(6,62,57),(4,24,21),(9,20,17),(10,24,5),(16,45,26),(12,68,60),(8,60,53),(13,25,23),(17,42,41),(18,14,36),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,13),(11,17,14),(7,18,14),(14,9,44),(15,45,15),(5,62,49),(6,11,5),(4,0,42),(9,14,12),(10,42,27),(16,15,46),(12,49,45),(8,43,36),(13,13,10),(17,50,48),(18,23,47),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,1),(11,4,23),(7,23,9),(14,31,29),(15,7,5),(5,52,48),(6,18,64),(4,37,34),(9,32,29),(10,19,17),(16,20,18),(12,10,53),(8,68,44),(13,30,22),(17,19,44),(18,24,60),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,13),(11,15,14),(7,25,24),(14,35,34),(15,9,8),(5,7,6),(6,66,65),(4,24,23),(9,18,17),(10,11,10),(16,14,13),(12,52,51),(8,42,41),(13,32,31),(17,45,15),(18,26,62),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,11),(11,25,7),(7,26,39),(14,38,39),(15,10,14),(5,36,37),(6,46,68),(4,9,13),(9,37,1),(10,2,3),(16,4,5),(12,29,50),(8,11,39),(13,33,39),(17,10,46),(18,27,65),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,1),(11,22,23),(7,31,33),(14,5,18),(15,26,48),(5,34,44),(6,72,1),(4,24,10),(9,28,17),(10,19,30),(16,10,18),(12,43,46),(8,27,31),(13,36,12),(17,25,18),(18,33,6),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,5),(11,18,12),(7,38,28),(14,25,48),(15,42,73),(5,29,51),(6,29,9),(4,37,4),(9,21,29),(10,33,1),(16,16,32),(12,63,44),(8,45,25),(13,38,54),(17,39,51),(18,42,20),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,13),(11,20,14),(7,1,32),(14,37,12),(15,52,13),(5,41,70),(6,31,14),(4,37,19),(9,4,29),(10,11,36),(16,34,13),(12,57,42),(8,35,21),(13,40,11),(17,68,20),(18,46,29),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,9),(11,13,26),(7,4,22),(14,46,24),(15,58,25),(5,26,58),(6,56,16),(4,9,1),(9,7,1),(10,45,26),(16,17,48),(12,11,41),(8,55,17),(13,41,29),(17,61,21),(18,50,32),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,3),(11,16,2),(7,6,27),(14,4,43),(15,68,47),(5,38,2),(6,58,24),(4,9,15),(9,34,1),(10,24,12),(16,39,26),(12,3,40),(8,49,10),(13,43,53),(17,16,53),(18,55,45),(19,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,13),(11,11,14),(7,8,17),(14,13,1),(15,72,57),(5,24,63),(6,8,26),(4,24,40),(9,40,17),(10,11,48),(16,21,13),(12,25,39),(8,71,7),(13,44,73),(17,5,55),(18,57,49),(19,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,9),(11,21,26),(7,11,20),(14,23,14),(15,56,39),(5,43,19),(6,35,52),(4,0,18),(9,36,12),(10,31,20),(16,41,29),(12,14,27),(8,51,69),(13,35,61),(17,13,64),(18,64,58),(19,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,11),(11,9,7),(7,19,16),(14,45,51),(15,17,24),(5,31,18),(6,39,36),(4,37,7),(9,19,29),(10,2,7),(16,1,5),(12,37,36),(8,5,1),(13,47,72),(17,43,57),(18,66,70),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,7),(11,1,19),(7,21,5),(14,56,10),(15,22,37),(5,16,4),(6,63,38),(4,9,33),(9,23,1),(10,38,46),(16,30,40),(12,58,35),(8,24,72),(13,48,19),(17,36,60),(18,69,2),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,13),(11,15,14),(7,25,24),(14,17,34),(15,35,63),(5,56,55),(6,45,44),(4,37,36),(9,30,29),(10,11,28),(16,47,13),(12,32,31),(8,66,65),(13,51,50),(17,23,62),(18,1,15),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,11),(11,25,7),(7,26,39),(14,20,39),(15,38,69),(5,11,12),(6,22,47),(4,24,26),(9,10,17),(10,2,21),(16,35,5),(12,4,30),(8,38,63),(13,52,62),(17,56,24),(18,3,17),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,7),(11,10,19),(7,29,3),(14,32,54),(15,21,51),(5,35,39),(6,43,69),(4,0,5),(9,5,12),(10,22,40),(16,7,23),(12,64,20),(8,20,48),(13,42,49),(17,65,26),(18,11,25),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,1),(11,22,23),(7,31,33),(14,41,18),(15,54,19),(5,8,21),(6,51,53),(4,37,25),(9,42,29),(10,19,44),(16,42,18),(12,23,26),(8,52,56),(13,56,37),(17,2,66),(18,10,30),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,11),(11,5,7),(7,34,37),(14,55,30),(15,36,3),(5,30,45),(6,71,2),(4,14,3),(9,38,27),(10,35,15),(16,11,37),(12,12,16),(8,32,40),(13,45,26),(17,9,69),(18,19,39),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,7),(11,8,19),(7,36,12),(14,3,42),(15,67,43),(5,47,69),(6,28,59),(4,24,28),(9,9,17),(10,38,23),(16,6,40),(12,65,24),(8,19,50),(13,60,70),(17,58,67),(18,16,43),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,3),(11,16,2),(7,6,27),(14,40,43),(15,12,18),(5,13,54),(6,34,70),(4,24,31),(9,6,17),(10,24,29),(16,22,26),(12,47,19),(8,2,37),(13,64,8),(17,63,27),(18,28,67),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,13),(11,11,14),(7,8,17),(14,50,1),(15,20,30),(5,71,40),(6,60,73),(4,37,11),(9,13,29),(10,11,18),(16,8,13),(12,73,18),(8,22,34),(13,66,28),(17,52,28),(18,31,72),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,9),(11,21,26),(7,11,20),(14,8,14),(15,4,11),(5,20,66),(6,7,27),(4,14,35),(9,8,27),(10,31,34),(16,24,29),(12,59,2),(8,3,18),(13,55,15),(17,59,33),(18,40,8),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,3),(11,6,2),(7,15,10),(14,16,33),(15,33,61),(5,67,46),(6,13,4),(4,9,6),(9,3,1),(10,24,39),(16,12,26),(12,21,15),(8,33,28),(13,71,68),(17,71,70),(18,37,13),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,13),(11,17,14),(7,18,14),(14,27,44),(15,16,44),(5,17,73),(6,37,33),(4,29,27),(9,41,39),(10,42,9),(16,28,46),(12,5,72),(8,15,8),(13,59,57),(17,4,3),(18,48,21),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,11),(11,9,7),(7,19,16),(14,28,51),(15,46,1),(5,5,65),(6,15,10),(4,9,22),(9,31,1),(10,2,25),(16,31,5),(12,17,13),(8,29,23),(13,1,27),(17,22,30),(18,44,22),(19,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,1),(11,4,23),(7,23,9),(14,49,29),(15,60,29),(5,1,72),(6,42,17),(4,24,17),(9,22,17),(10,19,47),(16,36,18),(12,33,9),(8,46,16),(13,4,67),(17,37,72),(18,51,35),(19,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,13),(11,15,14),(7,25,24),(14,53,34),(15,64,34),(5,33,32),(6,21,20),(4,9,8),(9,2,1),(10,11,41),(16,27,13),(12,8,7),(8,14,13),(13,6,5),(17,73,31),(18,53,38),(19,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,11),(11,25,7),(7,26,39),(14,2,39),(15,66,41),(5,59,60),(6,67,23),(4,37,41),(9,26,29),(10,2,37),(16,19,5),(12,48,6),(8,62,12),(13,7,16),(17,29,1),(18,54,41),(19,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,7),(11,10,19),(7,29,3),(14,15,54),(15,50,23),(5,9,15),(6,19,48),(4,14,20),(9,24,27),(10,22,6),(16,38,23),(12,38,67),(8,47,73),(13,63,2),(17,34,7),(18,61,52),(19,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,1),(11,22,23),(7,31,33),(14,22,18),(15,2,71),(5,57,68),(6,25,30),(4,9,38),(9,16,1),(10,19,13),(16,25,18),(12,71,1),(8,4,6),(13,9,58),(17,47,35),(18,59,56),(19,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,11),(11,5,7),(7,34,37),(14,36,30),(15,65,55),(5,3,23),(6,50,54),(4,29,16),(9,11,39),(10,35,32),(16,44,37),(12,54,62),(8,59,64),(13,69,46),(17,54,40),(18,68,63),(19,0,37),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 9450 ∈ ([460, 2350, 4240, 4345] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([460, 2350, 4240, 4345] : List ℕ), ∀ j : Fin 231,
      (r0 + 9450 * j.val) % 198450 ∈ list21 ∨ r0 + 9450 * j.val ∈ list22 ∨
      r0 + 9450 * j.val ∈ list23 ∨ r0 + 9450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 231, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 231) = q % 2182950 := by omega
  have h2 : (q % 9450 + 9450 * (q / 9450 % 231)) % 198450 = q % 198450 := by omega
  rwa [h2, h1] at h

private lemma split22 (r : ℕ) (h : r ∈ list22) : r ∈ list22a ∨ r ∈ list22b :=
  List.mem_append.mp h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([4240, 13795, 21250, 23140, 40150, 66610, 68500, 77950, 96850, 98740, 98845, 136645, 145990, 146095, 153550, 161110, 172450, 174340, 189460, 198910, 219700, 221590, 221695, 236710, 240595, 257500, 259495, 265060, 276400, 278395, 295300, 297295, 304750, 306745, 323650, 331210, 344440, 344545, 372790, 372895, 387910, 389800, 397360, 399250, 401140, 406810, 410695, 420040, 435160, 438940, 439045, 448495, 457945, 463510, 465400, 484300, 495640, 505195, 510760, 520210, 529660, 533440, 541000, 542995, 550450, 559900, 569350, 571240, 597700, 599590, 616600, 618595, 624160, 635500, 637495, 652510, 654400, 673300, 682750, 690310, 694090, 694195, 701650, 718660, 731890, 737560, 741340, 756460, 758350, 767800, 786700, 794260, 796150, 803710, 807595, 815050, 835840, 835945, 850960, 854845, 871750, 873745, 888760, 892540, 900100, 902095, 919000, 926560, 930340, 936010, 937900, 939895, 947350, 954910, 968140, 968245, 983260, 985150, 992710, 1002160, 1015390, 1021060, 1049410, 1051300, 1058860, 1087210, 1089100, 1091095] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1098550, 1106110, 1115560, 1128790, 1155250, 1164700, 1191160, 1193050, 1194940, 1200610, 1204495, 1213840, 1230850, 1249750, 1259200, 1268650, 1270645, 1285660, 1289440, 1289545, 1298995, 1304560, 1314010, 1315900, 1323460, 1327345, 1332910, 1334800, 1336795, 1344250, 1363150, 1365145, 1380160, 1382050, 1391500, 1393390, 1399060, 1410400, 1412290, 1417960, 1427410, 1431190, 1446310, 1467100, 1476550, 1487890, 1495450, 1497445, 1503010, 1521910, 1525690, 1531360, 1533250, 1535140, 1542700, 1561600, 1563595, 1588060, 1591840, 1616410, 1625860, 1627750, 1639195, 1644760, 1646650, 1648645, 1654210, 1656100, 1658095, 1667545, 1682560, 1684450, 1710910, 1724140, 1724245, 1729810, 1731700, 1733590, 1748710, 1786510, 1795960, 1809190, 1814860, 1826200, 1837645, 1847095, 1852660, 1854550, 1856545, 1865995, 1873450, 1881010, 1884895, 1894345, 1899910, 1909360, 1911250, 1922590, 1928260, 1930150, 1939600, 1947160, 1949050, 1958500, 1960495, 1975510, 1988740, 1998295, 2007640, 2007745, 2026540, 2036095, 2041660, 2043550, 2054995, 2062450, 2064445, 2081350, 2083240, 2117260, 2121040, 2128600, 2130490, 2130595, 2138050, 2147500, 2156950, 2158945, 2173960] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([9910, 28810, 38260, 42040, 42145, 57160, 59050, 61045, 87400, 113860, 123310, 136540, 142210, 144100, 202690, 240490, 250045, 266950, 293410, 312310, 321760, 334990, 335095, 340660, 361450, 370900, 418150, 420145, 437050, 454060, 467395, 476845, 495745, 503200, 533545, 539110, 558010, 571345, 586360, 588250, 618490, 637390, 665845, 675295, 692200, 709210, 728110, 731995, 741445, 748900, 769795, 862300, 881200, 890650, 892645, 907660, 956800, 966250, 994600, 996490, 1006045, 1013500, 1015495, 1030510, 1034290, 1034395, 1053295, 1060750, 1070200, 1072195, 1090990, 1100545, 1117450, 1125010, 1134460, 1136350, 1138345, 1145800, 1153360, 1166590, 1166695, 1211950, 1219510, 1228960, 1278100, 1297000, 1351810, 1402945, 1412395, 1429300, 1457650, 1469095, 1535245, 1550260, 1552150, 1563490, 1597510, 1601395, 1608850, 1610845, 1629745, 1686340, 1686445, 1693900, 1695895, 1741150, 1750600, 1760050, 1762045, 1778950, 1790290, 1799845, 1807300, 1809295, 1824310, 1845100, 1864000, 1882900, 1884790, 1892350, 1918810, 1932145, 1977400, 2005750, 2024650, 2026645, 2045545, 2051110, 2053000, 2071900, 2092795, 2098360, 2121145, 2126710, 2145610, 2175850] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([460, 2350, 23245, 51595, 70495, 79945, 94960, 106300, 108295, 125200, 132760, 163000, 174445, 191350, 200800, 208360, 212245, 227260, 238600, 255610, 268945, 285850, 297190, 342550, 352000, 359560, 425710, 455950, 474850, 491860, 493750, 522100, 542890, 595810, 605260, 609145, 633610, 646945, 656395, 661960, 663850, 703645, 720550, 739450, 769690, 784810, 798040, 816940, 817045, 822610, 832060, 833950, 845395, 852850, 860410, 864295, 917110, 930445, 939790, 1032400, 1043845, 1062745, 1079650, 1128895, 1138240, 1181710, 1183600, 1213945, 1232740, 1232845, 1242295, 1247860, 1251745, 1257310, 1261195, 1287550, 1327240, 1336690, 1353700, 1365040, 1389610, 1431295, 1440745, 1448200, 1450195, 1455760, 1459645, 1484110, 1486000, 1487995, 1512460, 1514350, 1525795, 1578610, 1580500, 1589950, 1610740, 1629640, 1665550, 1675000, 1701460, 1712800, 1720360, 1733695, 1761940, 1777060, 1788400, 1828090, 1828195, 1843210, 1922695, 1932040, 1960390, 1984960, 1986850, 1994410, 2013310, 2022760, 2079460, 2083345, 2090800, 2107810, 2109700, 2158840] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h22a h22b h23 hrem q _ hq
  have hq' : q % 9450 ∈ ([460, 2350, 4240, 4345] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · rcases split22 _ h with ha | hb
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ ha))
    · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ hb))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
