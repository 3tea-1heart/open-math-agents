import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 545 on 12 classes mod 9450.
   Unconditionally proves 126/252 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (0 finite column-22 checks), H2 (0 finite column-23 checks), and H3 (0 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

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
private def orb1 : Orbit := (20369349, 890980, [
  (1895,20216150,1), (2520,890980,1)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10693908225, 2990273224, [
  (1895,8361472907,1), (2520,9101077924,1), (4415,722967032,1), (5040,4517974399,1), (6935,3778369382,1), (7560,10628779099,0), 
  (9455,6833771732,0), (10080,6045675574,0), (11975,9889174082,0), (12600,1462572049,1), (14495,2250668207,0), (15120,7573376749,1), 
  (17015,5306070557,1), (17640,2990273224,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 6330461119, [
  (22680,17329909579,0), (29615,12267983537,0), (45360,9080323234,1), (68040,830736889,0), (90720,11830185349,0), (113400,3580599004,0), 
  (136080,14580047464,0), (158760,6330461119,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (97987168125, 62590218596, [
  (10715,10981167853,1), (29615,79001889853,1), (170100,13130028971,1), (180815,35244657103,0), (199715,5278210978,1), (340200,61657007471,1), 
  (369815,29541700228,1), (491400,39467320721,1), (661500,87994299221,1), (680400,60723796346,1), (710015,78068678728,1), (850500,11263606721,1), 
  (861215,34311445978,0), (880115,4344999853,0), (1020600,59790585221,1), (1031315,58574935228,1), (1050215,28608489103,0), (1190700,10330395596,1), 
  (1220315,52871978353,1), (1341900,86127876971,0), (1512000,36667687346,0), (1530900,9397184471,1), (1560515,3411788728,0), (1701000,57924162971,0), 
  (1711715,57641724103,0), (1730615,27675277978,0), (1871100,8463973346,0), (1881815,81905213353,0), (1900715,51938767228,0), (2041200,56990951846,0), 
  (2070815,76202256478,0), (2192400,34801265096,0), (2362500,83328243596,0), (2381400,56057740721,0), (2411015,26742066853,1), (2551500,6597551096,0), 
  (2562215,80972002228,1), (2581115,51005556103,0), (2721600,55124529596,1), (2732315,7248323353,1), (2751215,75269045353,1), (2891700,5664339971,0), 
  (2921315,1545366478,0), (3042900,81461821346,0), (3213000,32001631721,1), (3231900,4731128846,0), (3261515,50072344978,1), (3402000,53258107346,1), 
  (3412715,6315112228,0), (3431615,74335834228,1), (3572100,3797917721,0), (3582815,30578601478,1), (3601715,612155353,1), (3742200,52324896221,1), 
  (3771815,24875644603,1), (3893400,30135209471,0), (4063500,78662187971,0), (4082400,51391685096,1), (4112015,73402623103,1), (4252500,1931495471,1), 
  (4263215,29645390353,0), (4282115,97666112353,1), (4422600,50458473971,1), (4433315,53908879603,1), (4452215,23942433478,0), (4592700,998284346,0), 
  (4622315,48205922728,1), (4743900,76795765721,0), (4914000,27335576096,1), (4932900,65073221,0), (4962515,96732901228,1), (5103000,48592051721,1), 
  (5113715,52975668478,1), (5132615,23009222353,0), (5273100,97119030221,1), (5283815,77239157728,1), (5302715,47272711603,0), (5443200,47658840596,1), 
  (5472815,71536200853,1), (5594400,25469153846,0), (5764500,73996132346,0), (5783400,46725629471,1), (5813015,22076011228,0), (5953500,95252607971,0), 
  (5964215,76305946603,1), (5983115,46339500478,1), (6123600,45792418346,1), (6134315,2582267728,0), (6153215,70602989728,0), (6293700,94319396846,0), 
  (6323315,94866478978,0), (6444900,72129710096,1), (6615000,22669520471,1), (6633900,93386185721,1), (6663515,45406289353,1), (6804000,43925996096,1), 
  (6814715,1649056603,1), (6833615,69669778603,0), (6974100,92452974596,1), (6984815,25912545853,1), (7003715,93933267853,0), (7144200,42992784971,1), 
  (7173815,20209588978,0), (7295400,20803098221,0), (7465500,69330076721,0), (7484400,42059573846,0), (7514015,68736567478,0), (7654500,90586552346,0), 
  (7665215,24979334728,0), (7684115,93000056728,1), (7824600,41126362721,0), (7835315,49242823978,1), (7854215,19276377853,0), (7994700,89653341221,1), 
  (8024315,43539867103,0), (8145900,67463654471,1), (8316000,18003464846,1), (8334900,88720130096,0), (8364515,92066845603,0), (8505000,39259940471,1), 
  (8515715,48309612853,1), (8534615,18343166728,0), (8675100,87786918971,0), (8685815,72573102103,1), (8704715,42606655978,1), (8845200,38326729346,1), 
  (8874815,66870145228,0), (8996400,16137042596,1), (9166500,64664021096,0), (9185400,37393518221,1), (9215015,17409955603,0), (9355500,85920496721,1), 
  (9366215,71639890978,1), (9385115,41673444853,1), (9525600,36460307096,1), (9536315,95903380228,1), (9555215,65936934103,1), (9695700,84987285596,1), 
  (9725315,90200423353,0), (9846900,62797598846,1), (10017000,13337409221,0), (10035900,84054074471,0), (10065515,40740233728,0), (10206000,34593884846,0), 
  (10216715,94970169103,1), (10235615,65003722978,0), (10376100,83120863346,0), (10386815,21246490228,0), (10405715,89267212228,0), (10546200,33660673721,0), 
  (10575815,15543533353,0), (10697400,11470986971,0), (10867500,59997965471,0), (10886400,32727462596,1), (10916015,64070511853,1), (11056500,81254441096,1), 
  (11067215,20313279103,1), (11086115,88334001103,1), (11226600,31794251471,0), (11237315,44576768353,1), (11256215,14610322228,1), (11396700,80321229971,1), 
  (11426315,38873811478,0), (11547900,58131543221,1), (11718000,8671353596,1), (11736900,79388018846,0), (11766515,87400789978,0), (11907000,29927829221,0), 
  (11917715,43643557228,1), (11936615,13677111103,0), (12077100,78454807721,0), (12087815,67907046478,0), (12106715,37940600353,0), (12247200,28994618096,1), 
  (12276815,62204089603,1), (12398400,6804931346,1), (12568500,55331909846,0), (12587400,28061406971,1), (12617015,12743899978,1), (12757500,76588385471,1), 
  (12768215,66973835353,0), (12787115,37007389228,1), (12927600,27128195846,0), (12938315,91237324603,0), (12957215,61270878478,0), (13097700,75655174346,1), 
  (13127315,85534367728,0), (13248900,53465487596,0), (13419000,4005297971,0), (13437900,74721963221,1), (13467515,36074178103,0), (13608000,25261773596,1), 
  (13618715,90304113478,0), (13637615,60337667353,0), (13778100,73788752096,0), (13788815,16580434603,0), (13807715,84601156603,0), (13948200,24328562471,0), 
  (13977815,10877477728,1), (14099400,2138875721,0), (14269500,50665854221,0), (14288400,23395351346,0), (14318015,59404456228,1), (14458500,71922329846,0), 
  (14469215,15647223478,0), (14488115,83667945478,1), (14628600,22462140221,1), (14639315,39910712728,1), (14658215,9944266603,1), (14798700,70989118721,0), 
  (14828315,34207755853,0), (14949900,48799431971,1), (15120000,97326410471,0), (15138900,70055907596,0), (15168515,82734734353,0), (15309000,20595717971,1), 
  (15319715,38977501603,1), (15338615,9011055478,0), (15479100,69122696471,1), (15489815,63240990853,1), (15508715,33274544728,0), (15649200,19662506846,1), 
  (15678815,57538033978,1), (15800400,95459988221,1), (15970500,45999798596,0), (15989400,18729295721,0), (16019015,8077844353,0), (16159500,67256274221,1), 
  (16170215,62307779728,1), (16189115,32341333603,1), (16329600,17796084596,1), (16340315,86571268978,0), (16359215,56604822853,1), (16499700,66323063096,1), 
  (16529315,80868312103,0), (16650900,44133376346,1), (16821000,92660354846,0), (16839900,65389851971,0), (16869515,31408122478,1), (17010000,15929662346,1), 
  (17020715,85638057853,1), (17039615,55671611728,1), (17180100,64456640846,0), (17190815,11914378978,0), (17209715,79935100978,1), (17350200,14996451221,0), 
  (17379815,6211422103,0), (17501400,90793932596,1), (17671500,41333742971,0), (17690400,14063240096,0), (17720015,54738400603,0), (17860500,62590218596,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 86455420778, [
  (29615,94221515629,0), (170100,59392298153,0), (189000,1947968903,0), (199715,31696370254,1), (218615,35636595004,1), (340200,32329175528,1), 
  (369815,67158393004,1), (388715,71098617754,1), (510300,5266052903,0), (529200,45808891778,0), (539915,4633247629,0), (850500,49126975778,0), 
  (880115,75557293129,0), (1020600,22063853153,0), (1039500,62606692028,0), (1050215,13032147754,1), (1069115,16972372504,1), (1190700,92987898653,1), 
  (1220315,48494170504,0), (1239215,52434395254,0), (1360800,65924776028,0), (1379700,8480446778,0), (1390415,83956193254,1), (1701000,11798530778,0), 
  (1730615,56893070629,0), (1871100,82722576278,1), (1890000,25278247028,0), (1900715,92355093379,1), (1919615,96295318129,0), (2041200,55659453653,0), 
  (2070815,29829948004,1), (2089715,33770172754,1), (2211300,28596331028,1), (2230200,69139169903,0), (2240915,65291970754,1), (2551500,72457253903,1), 
  (2581115,38228848129,0), (2721600,45394131278,1), (2740500,85936970153,1), (2751215,73690870879,1), (2770115,77631095629,0), (2891700,18331008653,1), 
  (2921315,11165725504,0), (2940215,15105950254,1), (3061800,89255054153,1), (3080700,31810724903,0), (3091415,46627748254,0), (3402000,35128808903,1), 
  (3431615,19564625629,1), (3572100,8065686278,1), (3591000,48608525153,0), (3601715,55026648379,1), (3620615,58966873129,0), (3742200,78989731778,1), 
  (3771815,90488671129,1), (3790715,94428895879,1), (3912300,51926609153,1), (3931200,92469448028,1), (3941915,27963525754,0), (4252500,95787532028,0), 
  (4282115,900403129,0), (4422600,68724409403,0), (4441500,11280080153,0), (4452215,36362425879,0), (4471115,40302650629,0), (4592700,41661286778,0), 
  (4622315,71824448629,1), (4641215,75764673379,1), (4762800,14598164153,1), (4781700,55141003028,0), (4792415,9299303254,0), (5103000,58459087028,0), 
  (5132615,80223348754,1), (5273100,31395964403,1), (5292000,71938803278,1), (5302715,17698203379,0), (5321615,21638428129,0), (5443200,4332841778,1), 
  (5472815,53160226129,1), (5491715,57100450879,1), (5613300,75256887278,0), (5632200,17812558028,1), (5642915,88622248879,0), (5953500,21130642028,1), 
  (5983115,61559126254,1), (6123600,92054687528,0), (6142500,34610358278,0), (6153215,97021149004,0), (6172115,2974205629,0), (6293700,64991564903,1), 
  (6323315,34496003629,1), (6342215,38436228379,1), (6463800,37928442278,0), (6482700,78471281153,0), (6493415,69958026379,0), (6804000,81789365153,1), 
  (6833615,42894903754,1), (6974100,54726242528,1), (6993000,95269081403,1), (7003715,78356926504,1), (7022615,82297151254,0), (7144200,27663119903,1), 
  (7173815,15831781129,0), (7192715,19772005879,0), (7314300,599997278,1), (7333200,41142836153,1), (7343915,51293803879,1), (7654500,44460920153,0), 
  (7684115,24230681254,1), (7824600,17397797528,0), (7843500,57940636403,0), (7854215,59692704004,0), (7873115,63632928754,0), (7994700,88321843028,0), 
  (8024315,95154726754,0), (8043215,1107783379,0), (8164800,61258720403,1), (8183700,3814391153,0), (8194415,32629581379,0), (8505000,7132475153,1), 
  (8534615,5566458754,1), (8675100,78056520653,0), (8694000,20612191403,0), (8704715,41028481504,0), (8723615,44968706254,1), (8845200,50993398028,1), 
  (8874815,76490504254,0), (8893715,80430729004,0), (9015300,23930275403,1), (9034200,64473114278,0), (9044915,13965358879,1), (9355500,67791198278,0), 
  (9385115,84889404379,1), (9525600,40728075653,1), (9544500,81270914528,1), (9555215,22364259004,1), (9574115,26304483754,1), (9695700,13664953028,0), 
  (9725315,57826281754,0), (9744215,61766506504,0), (9865800,84588998528,1), (9884700,27144669278,0), (9895415,93288304504,1), (10206000,30462753278,0), 
  (10235615,66225181879,1), (10376100,3399630653,1), (10395000,43942469528,0), (10405715,3700036504,1), (10424615,7640261254,0), (10546200,74323676153,1), 
  (10575815,39162059254,0), (10594715,43102284004,1), (10716300,47260553528,0), (10735200,87803392403,1), (10745915,74624082004,1), (11056500,91121476403,1), 
  (11086115,47560959379,0), (11226600,64058353778,0), (11245500,6614024528,1), (11256215,83022982129,0), (11275115,86963206879,1), (11396700,36995231153,0), 
  (11426315,20497836754,0), (11445215,24438061504,1), (11566800,9932108528,0), (11585700,50474947403,0), (11596415,55959859504,0), (11907000,53793031403,1), 
  (11936615,28896736879,1), (12077100,26729908778,0), (12096000,67272747653,1), (12106715,64358759629,1), (12125615,68298984379,0), (12247200,97653954278,0), 
  (12276815,1833614254,0), (12295715,5773839004,1), (12417300,70590831653,1), (12436200,13146502403,0), (12446915,37295637004,1), (12757500,16464586403,0), 
  (12787115,10232514379,0), (12927600,87388631903,1), (12946500,29944302653,0), (12957215,45694537129,1), (12976115,49634761879,1), (13097700,60325509278,0), 
  (13127315,81156559879,1), (13146215,85096784629,0), (13267800,33262386653,0), (13286700,73805225528,0), (13297415,18631414504,0), (13608000,77123309528,1), 
  (13637615,89555460004,1), (13778100,50060186903,0), (13797000,90603025778,0), (13807715,27030314629,0), (13826615,30970539379,0), (13948200,22997064278,1), 
  (13977815,62492337379,1), (13996715,66432562129,0), (14118300,93921109778,1), (14137200,36476780528,0), (14147915,97954360129,1), (14458500,39794864528,1), 
  (14488115,70891237504,1), (14628600,12731741903,0), (14647500,53274580778,1), (14658215,8366092129,0), (14677115,12306316879,1), (14798700,83655787403,1), 
  (14828315,43828114879,0), (14847215,47768339629,1), (14968800,56592664778,0), (14987700,97135503653,1), (14998415,79290137629,1), (15309000,2466419528,0), 
  (15338615,52227015004,1), (15479100,73390465028,0), (15498000,15946135778,1), (15508715,87689037754,0), (15527615,91629262504,0), (15649200,46327342403,0), 
  (15678815,25163892379,0), (15697715,29104117129,0), (15819300,19264219778,1), (15838200,59807058653,0), (15848915,60625915129,1), (16159500,63125142653,1), 
  (16189115,33562792504,1), (16329600,36062020028,1), (16348500,76604858903,0), (16359215,69024815254,1), (16378115,72965040004,0), (16499700,8998897403,1), 
  (16529315,6499669879,1), (16548215,10439894629,1), (16669800,79922942903,0), (16688700,22478613653,0), (16699415,41961692629,1), (17010000,25796697653,1), 
  (17039615,14898570004,1), (17180100,96720743153,0), (17199000,39276413903,0), (17209715,50360592754,1), (17228615,54300817504,0), (17350200,69657620528,1), 
  (17379815,85822615504,0), (17398715,89762840254,1), (17520300,42594497903,1), (17539200,83137336778,1), (17549915,23297470129,0), (17860500,86455420778,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 115429128526, [
  (10715,62005669718,1), (18900,33202859401,0), (29615,91661045468,1), (48515,121316421218,0), (56700,10287341776,1), (75600,69598093276,1), 
  (86315,39090152093,1), (94500,128908844776,0), (105215,68745527843,1), (113400,46682575651,1), (124115,98400903593,1), (143015,128056279343,0), 
  (151200,23767058026,0), (170100,83077809526,0), (180815,45830010218,1), (189000,851540401,0), (199715,75485385968,0), (207900,60162291901,0), 
  (218615,105140761718,1), (237515,134796137468,1), (245700,37246774276,0), (264600,96557525776,1), (275315,52569868343,0), (283500,14331256651,0), 
  (294215,82225244093,0), (302400,73642008151,1), (313115,111880619843,1), (332015,141535995593,1), (340200,50726490526,0), (359100,110037242026,1), 
  (369815,59309726468,0), (378000,27810972901,1), (388715,88965102218,1), (396900,87121724401,0), (407615,118620477968,0), (426515,6738833093,0), 
  (434700,64206206776,0), (453600,123516958276,0), (464315,66049584593,0), (472500,41290689151,0), (483215,95704960343,0), (491400,100601440651,1), 
  (502115,125360336093,1), (521015,13478691218,0), (529200,77685923026,0), (548100,136996674526,1), (558815,72789442718,1), (567000,54770405401,1), 
  (577715,102444818468,0), (585900,114081156901,1), (596615,132100194218,1), (615515,20218549343,0), (623700,91165639276,1), (642600,8939370151,1), 
  (653315,79529300843,1), (661500,68250121651,1), (672215,109184676593,0), (680400,127560873151,0), (691115,138840052343,0), (710015,26958407468,1), 
  (718200,104645355526,1), (737100,22419086401,1), (747815,86269158968,1), (756000,81729837901,1), (766715,115924534718,0), (774900,141040589401,1), 
  (785615,4042889843,1), (804515,33698265593,0), (812700,118125071776,1), (831600,35898802651,1), (842315,93009017093,1), (850500,95209554151,0), 
  (861215,122664392843,0), (869400,12983285026,1), (880115,10782747968,1), (899015,40438123718,1), (907200,131604788026,0), (926100,49378518901,0), 
  (936815,99748875218,0), (945000,108689270401,1), (955715,129404250968,0), (963900,26463001276,1), (974615,17522606093,0), (993515,47177981843,1), 
  (1001700,3547483651,1), (1020600,62858235151,1), (1031315,106488733343,1), (1039500,122168986651,1), (1050215,136144109093,1), (1058400,39942717526,0), 
  (1069115,24262464218,1), (1088015,53917839968,1), (1096200,17027199901,0), (1115100,76337951401,0), (1125815,113228591468,1), (1134000,135648702901,0), 
  (1144715,1346946593,0), (1152900,53422433776,1), (1163615,31002322343,0), (1182515,60657698093,1), (1190700,30506916151,1), (1209600,89817667651,0), 
  (1220315,119968449593,0), (1228500,7591398526,0), (1239215,8086804718,1), (1247400,66902150026,0), (1258115,37742180468,1), (1277015,67397556218,0), 
  (1285200,43986632401,1), (1304100,103297383901,1), (1314815,126708307718,0), (1323000,21071114776,1), (1333715,14826662843,0), (1341900,80381866276,1), 
  (1352615,44482038593,0), (1371515,74137414343,0), (1379700,57466348651,0), (1398600,116777100151,1), (1409315,133448165843,0), (1417500,34550831026,0), 
  (1428215,21566520968,0), (1436400,93861582526,0), (1447115,51221896718,0), (1466015,80877272468,0), (1474200,70946064901,1), (1493100,130256816401,0), 
  (1503815,140188023968,1), (1512000,48030547276,1), (1522715,28306379093,0), (1530900,107341298776,1), (1541615,57961754843,0), (1560515,87617130593,1), 
  (1568700,84425781151,0), (1587600,2199512026,0), (1598315,5390861468,0), (1606500,61510263526,0), (1617215,35046237218,0), (1625400,120821015026,1), 
  (1636115,64701612968,0), (1655015,94356988718,1), (1663200,97905497401,1), (1682100,15679228276,0), (1692815,12130719593,0), (1701000,74989979776,0), 
  (1711715,41786095343,1), (1719900,134300731276,1), (1730615,71441471093,0), (1749515,101096846843,0), (1757700,111385213651,1), (1776600,29158944526,0), 
  (1787315,18870577718,0), (1795500,88469696026,1), (1806215,48525953468,1), (1814400,6243426901,0), (1825115,78181329218,1), (1844015,107836704968,0), 
  (1852200,124864929901,0), (1871100,42638660776,0), (1881815,25610435843,0), (1890000,101949412276,1), (1900715,55265811593,1), (1908900,19723143151,0), 
  (1919615,84921187343,0), (1938515,114576563093,1), (1946700,138344646151,0), (1965600,56118377026,0), (1976315,32350293968,1), (1984500,115429128526,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (141537020625, 135049604401, [
  (67415,42834517718,0), (75600,89218569151,1), (86315,72489893468,0), (94500,6992300026,0), (161915,49574375843,0), (170100,102698285401,0), 
  (180815,79229751593,0), (189000,20472016276,1), (256415,56314233968,1), (264600,116178001651,0), (275315,85969609718,1), (283500,33951732526,0), 
  (350915,63054092093,1), (359100,129657717901,1), (369815,92709467843,1), (378000,47431448776,1), (445415,69793950218,1), (453600,1600413526,1), 
  (464315,99449325968,1), (472500,60911165026,0), (539915,76533808343,0), (548100,15080129776,1), (558815,106189184093,1), (567000,74390881276,0), 
  (634415,83273666468,1), (642600,28559846026,1), (653315,112929042218,1), (661500,87870597526,0), (728915,90013524593,1), (737100,42039562276,0), 
  (747815,119668900343,0), (756000,101350313776,1), (823415,96753382718,0), (831600,55519278526,0), (842315,126408758468,1), (850500,114830030026,1), 
  (917915,103493240843,0), (926100,68998994776,0), (936815,133148616593,0), (945000,128309746276,0), (1012415,110233098968,1), (1020600,82478711026,1), 
  (1031315,139888474718,1), (1039500,252441901,1), (1106915,116972957093,1), (1115100,95958427276,1), (1125815,5091312218,0), (1134000,13732158151,1), 
  (1201415,123712815218,1), (1209600,109438143526,1), (1220315,11831170343,1), (1228500,27211874401,0), (1295915,130452673343,1), (1304100,122917859776,1), 
  (1314815,18571028468,0), (1323000,40691590651,0), (1390415,137192531468,0), (1398600,136397576026,0), (1409315,25310886593,1), (1417500,54171306901,0), 
  (1484915,2395368968,1), (1493100,8340271651,1), (1503815,32050744718,1), (1512000,67651023151,0), (1579415,9135227093,1), (1587600,21819987901,0), 
  (1598315,38790602843,1), (1606500,81130739401,0), (1673915,15875085218,1), (1682100,35299704151,0), (1692815,45530460968,1), (1701000,94610455651,1), 
  (1768415,22614943343,0), (1776600,48779420401,1), (1787315,52270319093,0), (1795500,108090171901,0), (1862915,29354801468,1), (1871100,62259136651,0), 
  (1881815,59010177218,0), (1890000,121569888151,0), (1957415,36094659593,1), (1965600,75738852901,1), (1976315,65750035343,1), (1984500,135049604401,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 227555849767, [
  (369815,86443510556,1), (1390415,167632878431,1), (1900715,61246810181,1), (1957415,278062861556,1), (2411015,248822246306,0), (2467715,171676793306,0), 
  (2921315,142436178056,0), (3941915,223625545931,0), (3969000,205780923517,0), (4452215,117239477681,0), (4508915,40094024681,0), (4962515,10853409431,1), 
  (5019215,227669460806,1), (5472815,198428845556,0), (6493415,279618213431,1), (7003715,173232145181,0), (7060415,96086692181,1), (7514015,66846076931,0), 
  (7570715,283662128306,1), (8024315,254421513056,1), (9044915,41649376556,0), (9555215,229224812681,1), (9611915,152079359681,0), (10065515,122838744431,1), 
  (10122215,45693291431,1), (10575815,16452676181,0), (11596415,97642044056,1), (12106715,285217480181,0), (12163415,208072027181,1), (12617015,178831411931,0), 
  (12673715,101685958931,1), (13127315,72445343681,0), (14147915,153634711556,1), (14658215,47248643306,0), (14714915,264064694681,0), (15168515,234824079431,0), 
  (15225215,157678626431,0), (15678815,128438011181,0), (16699415,209627379056,1), (17209715,103241310806,1), (17266415,26095857806,0), (17720015,290816746931,1), 
  (17776715,213671293931,1), (17860500,129568681642,1), (18230315,184430678681,1), (19250915,265620046556,1), (19761215,159233978306,1), (19817915,82088525306,0), 
  (20271515,52847910056,0), (20328215,269663961431,0), (20781815,240423346181,0), (21802415,27651209681,0), (21829500,107793755392,0), (22312715,215226645806,0), 
  (22369415,138081192806,0), (22823015,108840577556,0), (22879715,31695124556,1), (23333315,2454509306,1), (24353915,83643877181,1), (24864215,271219313306,0), 
  (24920915,194073860306,1), (25374515,164833245056,1), (25431215,87687792056,0), (25884815,58447176806,0), (26905415,139636544681,0), (27415715,33250476431,0), 
  (27472415,250066527806,1), (27926015,220825912556,0), (27982715,143680459556,1), (28436315,114439844306,1), (29456915,195629212181,0), (29967215,89243143931,0), 
  (30023915,12097690931,1), (30477515,276818580056,0), (30534215,199673127056,1), (30987815,170432511806,1), (32008415,251621879681,0), (32518715,145235811431,1), 
  (32575415,68090358431,0), (33029015,38849743181,1), (33085715,255665794556,1), (33539315,226425179306,1), (34559915,13653042806,1), (35070215,201228478931,0), 
  (35126915,124083025931,0), (35580515,94842410681,1), (35637215,17696957681,1), (35721000,31581513517,1), (36090815,282417846806,1), (37111415,69645710306,0), 
  (37621715,257221146431,0), (37678415,180075693431,0), (38132015,150835078181,1), (38188715,73689625181,1), (38642315,44449009931,0), (39662915,125638377806,1), 
  (39690000,9806587267,1), (40173215,19252309556,1), (40229915,236068360931,0), (40683515,206827745681,1), (40740215,129682292681,1), (41193815,100441677431,0), 
  (42214415,181631045306,1), (42724715,75244977056,0), (42781415,292061028431,1), (43235015,262820413181,0), (43291715,185674960181,1), (43745315,156434344931,0), 
  (44765915,237623712806,0), (45276215,131237644556,0), (45332915,54092191556,1), (45786515,24851576306,1), (45843215,241667627681,1), (46296815,212427012431,0), 
  (47317415,293616380306,0), (47827715,187230312056,1), (47884415,110084859056,0), (48338015,80844243806,1), (48394715,3698790806,0), (48848315,268419679931,0), 
  (49868915,55647543431,1), (50379215,243222979556,1), (50435915,166077526556,0), (50889515,136836911306,1), (50946215,59691458306,0), (51399815,30450843056,1), 
  (52420415,111640210931,0), (52930715,5254142681,0), (52987415,222070194056,0), (53441015,192829578806,1), (53497715,115684125806,1), (53581500,227555849767,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 63980862311, [
  (510300,167567297186,0), (1417500,25097065436,0), (1530900,80778662561,1), (1927800,128683500311,0), (2041200,184365097436,0), (2551500,287951532311,0), 
  (3061800,97576462811,0), (3969000,249067735436,0), (4082400,10787828186,1), (4479300,58692665936,0), (4592700,114374263061,0), (5103000,217960697936,0), 
  (5613300,27585628436,0), (6520500,179076901061,1), (6633900,234758498186,0), (7030800,282663335936,0), (7144200,44383428686,1), (7570715,177164202223,1), 
  (7654500,147969863561,0), (8164800,251556298436,1), (9072000,109086066686,1), (9185400,164767663811,1), (9555215,198939128473,1), (9582300,212672501561,0), 
  (9695700,268354098686,1), (10206000,77979029186,1), (10716300,181565464061,1), (11623500,39095232311,1), (11736900,94776829436,0), (12133800,142681667186,0), 
  (12247200,198363264311,0), (12757500,7988194811,1), (13267800,111574629686,0), (14175000,263065902311,1), (14288400,24785995061,0), (14685300,72690832811,0), 
  (14798700,128372429936,0), (15309000,231958864811,1), (15819300,41583795311,0), (16726500,193075067936,0), (16839900,248756665061,1), (17236800,2699998436,1), 
  (17350200,58381595561,1), (17860500,161968030436,1), (18370800,265554465311,1), (19278000,123084233561,0), (19391400,178765830686,1), (19788300,226670668436,0), 
  (19901700,282352265561,0), (20412000,91977196061,0), (20922300,195563630936,0), (21829500,53093399186,1), (21942900,108774996311,1), (22339800,156679834061,1), 
  (22453200,212361431186,0), (22963500,21986361686,1), (23473800,125572796561,0), (24381000,277064069186,0), (24494400,38784161936,1), (24891300,86688999686,1), 
  (25004700,142370596811,1), (25431215,79177034098,0), (25515000,245957031686,1), (26025300,55581962186,0), (26932500,207073234811,1), (27045900,262754831936,0), 
  (27415715,100951960348,1), (27442800,16698165311,1), (27556200,72379762436,1), (28066500,175966197311,0), (28576800,279552632186,1), (29484000,137082400436,1), 
  (29597400,192763997561,1), (29994300,240668835311,0), (30107700,2388928061,1), (30618000,105975362936,1), (31128300,209561797811,1), (32035500,67091566061,1), 
  (32148900,122773163186,0), (32545800,170678000936,1), (32659200,226359598061,1), (33169500,35984528561,1), (33679800,139570963436,1), (34587000,291062236061,1), 
  (34700400,52782328811,1), (35097300,100687166561,1), (35210700,156368763686,0), (35721000,259955198561,0), (36231300,69580129061,1), (37138500,221071401686,0), 
  (37251900,276752998811,0), (37648800,30696332186,1), (37762200,86377929311,1), (38272500,189964364186,0), (38782800,293550799061,1), (39690000,151080567311,0), 
  (39803400,206762164436,1), (40200300,254667002186,0), (40313700,16387094936,0), (40824000,119973529811,1), (41334300,223559964686,0), (42241500,81089732936,0), 
  (42354900,136771330061,1), (42751800,184676167811,0), (42865200,240357764936,1), (43291715,275151370348,0), (43375500,49982695436,0), (43885800,153569130311,0), 
  (44793000,11098898561,1), (44906400,66780495686,1), (45276215,2964792223,1), (45303300,114685333436,0), (45416700,170366930561,0), (45927000,273953365436,1), 
  (46437300,83578295936,1), (47344500,235069568561,0), (47457900,290751165686,0), (47854800,44694499061,1), (47968200,100376096186,1), (48478500,203962531061,0), 
  (48988800,13587461561,0), (49896000,165078734186,0), (50009400,220760331311,0), (50406300,268665169061,0), (50519700,30385261811,0), (51030000,133971696686,1), 
  (51540300,237558131561,0), (52447500,95087899811,0), (52560900,150769496936,0), (52957800,198674334686,1), (53071200,254355931811,1), (53581500,63980862311,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 81001833421, [
  (369815,79103051453,1), (1900715,717419460953,1), (3091415,625964770703,0), (4962515,230283253703,0), (6153215,138828563453,1), (6493415,868599663203,0), 
  (8024315,625031559578,1), (9555215,381463455953,1), (10745915,290008765703,1), (12617015,776211761828,0), (13807715,684757071578,0), (14147915,532643658203,1), 
  (15309000,500946839671,1), (15678815,289075554578,0), (17209715,45507450953,0), (18400415,835937273828,0), (20271515,440255756828,1), (21462215,348801066578,0), 
  (21802415,196687653203,1), (22963500,710919342796,0), (23333315,835004062703,1), (24864215,591435959078,0), (26054915,499981268828,0), (27926015,104299751828,0), 
  (29116715,12845061578,0), (29456915,742616161328,1), (30987815,499048057703,0), (32518715,255479954078,1), (33709415,164025263828,0), (35580515,650228259953,1), 
  (36771215,558773569703,1), (37111415,406660156328,1), (38272500,248979835921,1), (38642315,163092052703,0), (40173215,801408462203,0), (41363915,709953771953,0), 
  (43235015,314272254953,1), (44425715,222817564703,1), (44765915,70704151328,0), (45927000,458952339046,1), (46296815,709020560828,0), (47827715,465452457203,0), 
  (49018415,373997766953,0), (50889515,860200763078,1), (52080215,768746072828,0), (52420415,616632659453,0), (53951315,373064555828,1), (55482215,129496452203,0), 
  (56672915,38041761953,1), (58544015,524244758078,1), (59734715,432790067828,1), (60074915,280676654453,1), (61236000,878897345296,1), (61605815,37108550828,1), 
  (63136715,675424960328,0), (64327415,583970270078,1), (66198515,188288753078,1), (67389215,96834062828,1), (67729415,826605162578,1), (68890500,206985335296,0), 
  (69260315,583037058953,0), (70791215,339468955328,0), (71981915,248014265078,0), (73853015,734217261203,1), (75043715,642762570953,1), (75383915,490649157578,1), 
  (76914815,247081053953,0), (78445715,3512950328,0), (79636415,793942773203,1), (81507515,398261256203,1), (82698215,306806565953,0), (83038415,154693152578,0), 
  (84199500,626930341546,1), (84569315,793009562078,1), (86100215,549441458453,1), (87290915,457986768203,1), (89162015,62305251203,0), (90352715,852735074078,0), 
  (90692915,700621660703,1), (91854000,836902844671,0), (92223815,457053557078,1), (93754715,213485453453,0), (94945415,122030763203,0), (96816515,608233759328,1), 
  (98007215,516779069078,1), (98347415,364665655703,0), (99878315,121097552078,0), (101409215,759413961578,0), (102599915,667959271328,1), (104471015,272277754328,0), 
  (105661715,180823064078,1), (106001915,28709650703,0), (107163000,374963337796,0), (107532815,667026060203,0), (109063715,423457956578,1), (110254415,332003266328,0), 
  (112125515,818206262453,0), (113316215,726751572203,1), (113656415,574638158828,1), (114817500,584935840921,0), (115187315,331070055203,0), (116718215,87501951578,0), 
  (117908915,877931774453,0), (119780015,482250257453,1), (120970715,390795567203,1), (121310915,238682153828,0), (122841815,876998563328,0), (124372715,633430459703,0), 
  (125563415,541975769453,1), (127434515,146294252453,1), (128625215,54839562203,0), (128965415,784610661953,1), (130126500,122996334046,1), (130496315,541042558328,0), 
  (132027215,297474454703,0), (133217915,206019764453,1), (135089015,692222760578,1), (136279715,600768070328,1), (136619915,448654656953,0), (137781000,332968837171,0), 
  (138150815,205086553328,0), (139681715,843402962828,0), (140872415,751948272578,1), (142743515,356266755578,1), (143934215,264812065328,1), (144274415,112698651953,0), 
  (145805315,751015061453,1), (147336215,507446957828,1), (148526915,415992267578,1), (150398015,20310750578,0), (151588715,810740573453,1), (151928915,658627160078,1), 
  (153090000,752913843421,1), (153459815,415059056453,0), (154990715,171490952828,1), (156181415,80036262578,0), (158052515,566239258703,1), (159243215,474784568453,0), 
  (159583415,322671155078,0), (160744500,81001833421,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 155143424869, [
  (510300,191538658744,0), (850500,640413209869,1), (1360800,676808443744,0), (1530900,264329126494,0), (1900715,584376400142,0), (2041200,300724360369,1), 
  (2551500,337119594244,1), (3061800,373514828119,0), (3402000,822389379244,0), (3912300,858784613119,0), (4082400,446305295869,0), (4452215,38447892017,0), 
  (4592700,482700529744,0), (5103000,519095763619,1), (5613300,555490997494,0), (5953500,1004365548619,1), (6463800,1040760782494,0), (6633900,628281465244,0), 
  (7003715,766352569517,0), (7144200,664676699119,1), (7654500,701071932994,1), (8164800,737467166869,1), (8505000,1186341717994,0), (9015300,1222736951869,0), 
  (9185400,810257634619,0), (9555215,220424061392,0), (9695700,846652868494,0), (10206000,883048102369,0), (10716300,919443336244,0), (11056500,94484701744,1), 
  (11566800,130879935619,0), (11736900,992233803994,1), (12106715,948328738892,1), (12247200,1028629037869,1), (12757500,1065024271744,0), (13267800,1101419505619,0), 
  (13608000,276460871119,1), (14118300,312856104994,0), (14288400,1174209973369,1), (14658215,402400230767,0), (14798700,1210605207244,1), (15309000,1247000441119,0), 
  (15819300,9562489369,1), (16159500,458437040494,1), (16669800,494832274369,0), (16839900,82352957119,0), (17209715,1130304908267,0), (17350200,118748190994,1), 
  (17860500,155143424869,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 580086108817, [
  (510300,143343302317,1), (880115,1168181510831,0), (1020600,980433681442,0), (1050215,670779981206,0), (1390415,949810107581,1), (1530900,543690874942,1), 
  (1560515,452408577956,1), (1900715,731438704331,1), (2411015,513067301081,0), (2551500,944038447567,0), (3061800,507295641067,0), (3431615,76324494581,0), 
  (3572100,70552834567,1), (3601715,852756150581,1), (3941915,1131786276956,1), (4082400,907643213692,1), (4112015,634384747331,0), (4452215,913414873706,1), 
  (4962515,695043470456,1), (5103000,34157600692,0), (5613300,871247979817,1), (5983115,258300663956,0), (6123600,434505173317,0), (6153215,1034732319956,0), 
  (6493415,39929260706,1), (6633900,1271595552442,0), (6663515,816360916706,1), (7003715,1095391043081,1), (7514015,877019639831,0), (7654500,398109939442,1), 
  (8164800,1235200318567,1), (8534615,440276833331,0), (8675100,798457512067,0), (8704715,1216708489331,1), (9044915,221905430081,0), (9185400,361714705567,1), 
  (9215015,998337086081,1), (9555215,3534026831,1), (10065515,1058995809206,0), (10206000,762062278192,0), (10716300,325319471692,1), (11086115,622253002706,0), 
  (11226600,1162409850817,0), (11256215,124851473081,1), (11596415,403881599456,1), (11736900,725667044317,1), (11766515,1180313255456,1), (12106715,185510196206,1), 
  (12617015,1240971978581,0), (12757500,1126014616942,0), (13267800,689271810442,1), (13637615,804229172081,0), (13778100,252529003942,0), (13807715,306827642456,1), 
  (14147915,585857768831,0), (14288400,1089619383067,1), (14318015,88456239206,0), (14658215,367486365581,1), (15168515,149114962331,1), (15309000,216133770067,1), 
  (15819300,1053224149192,1), (16189115,986205341456,1), (16329600,616481342692,1), (16359215,488803811831,1), (16699415,767833938206,0), (16839900,179738536192,1), 
  (16869515,270432408581,0), (17209715,549462534956,1), (17720015,331091131706,0), (17860500,580086108817,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (1273833185625, 361350832673, [
  (29615,76857377239,0), (170100,810225383798,1), (199715,938211245614,0), (332015,900468040114,1), (472500,334391400173,0), (510300,434141300423,1), 
  (539915,113252611114,0), (642600,783265951298,0), (672215,75509405614,0), (680400,883015851548,0), (710015,974606479489,1), (850500,58057217048,1), 
  (880115,562127162239,1), (1020600,506931768173,0), (1050215,149647844989,1), (1182515,111904639489,1), (1323000,31097784548,0), (1360800,130847684798,1), 
  (1390415,598522396114,0), (1493100,479972335673,0), (1522715,560779190614,0), (1530900,579722235923,0), (1560515,186043078864,1), (1701000,1028596787048,1), 
  (1730615,1047396947239,1), (1871100,203638152548,0), (1900715,634917629989,1), (2033015,597174424489,1), (2173500,1001637354548,0), (2211300,1101387254798,0), 
  (2240915,1083792181114,1), (2343600,176678720048,1), (2373215,1046048975614,1), (2381400,276428620298,1), (2411015,671312863864,1), (2551500,725303171423,0), 
  (2581115,258833546614,1), (2721600,1174177722548,0), (2751215,1120187414989,0), (2883515,1082444209489,0), (3024000,698343738923,1), (3061800,798093639173,0), 
  (3091415,295228780489,1), (3194100,1147218290048,1), (3223715,257485574989,1), (3231900,1246968190298,1), (3261515,1156582648864,1), (3402000,422009555798,1), 
  (3431615,744103331614,0), (3572100,870884106923,0), (3601715,331624014364,0), (3734015,293880808864,0), (3874500,395050123298,0), (3912300,494800023548,1), 
  (3941915,780498565489,1), (4044600,843924674423,1), (4074215,742755359989,1), (4082400,943674574673,1), (4112015,368019248239,0), (4252500,118715940173,1), 
  (4282115,1229373116614,1), (4422600,567590491298,0), (4452215,816893799364,0), (4584515,779150593864,0), (4725000,91756507673,1), (4762800,191506407923,0), 
  (4792415,1265768350489,1), (4895100,540631058798,1), (4924715,1228025144989,0), (4932900,640380959048,1), (4962515,853289033239,1), (5103000,1089255510173,0), 
  (5132615,440809715989,0), (5273100,264296875673,0), (5302715,28330398739,1), (5435015,1264420378864,0), (5575500,1062296077673,1), (5613300,1162045977923,1), 
  (5642915,477204949864,1), (5745600,237337443173,1), (5775215,439461744364,1), (5783400,337087343423,0), (5813015,64725632614,1), (5953500,785961894548,1), 
  (5983115,926079500989,0), (6123600,1234836445673,0), (6153215,513600183739,0), (6285515,475856978239,0), (6426000,759002462048,0), (6463800,858752362298,1), 
  (6493415,962474734864,1), (6596100,1207877013173,1), (6625715,924731529364,0), (6633900,33793727798,1), (6663515,549995417614,0), (6804000,482668278923,0), 
  (6833615,137516100364,1), (6974100,931542830048,1), (7003715,998869968739,0), (7136015,961126763239,1), (7276500,455708846423,1), (7314300,555458746673,1), 
  (7343915,173911334239,0), (7446600,904583397548,0), (7476215,136168128739,1), (7484400,1004333297798,1), (7514015,1035265202614,1), (7654500,179374663298,1), 
  (7684115,622785885364,0), (7824600,628249214423,0), (7854215,210306568114,1), (7986515,172563362614,1), (8127000,152415230798,1), (8164800,252165131048,0), 
  (8194415,659181119239,1), (8297100,601289781923,1), (8326715,621437913739,0), (8334900,701039682173,0), (8364515,246701801989,0), (8505000,1149914233298,0), 
  (8534615,1108055670364,1), (8675100,324955598798,0), (8704715,695576353114,0), (8837015,657833147614,0), (8977500,1122954800798,1), (9015300,1222704701048,0), 
  (9044915,1144450904239,1), (9147600,297996166298,1), (9177215,1106707698739,0), (9185400,397746066548,1), (9215015,731971586989,1), (9355500,846620617673,1), 
  (9385115,319492269739,0), (9525600,21661983173,0), (9555215,1180846138114,1), (9687515,1143102932614,1), (9828000,819661185173,0), (9865800,919411085423,1), 
  (9895415,355887503614,1), (9998100,1268535736298,1), (10027715,318144298114,0), (10035900,94452450923,0), (10065515,1217241371989,0), (10206000,543327002048,1), 
  (10235615,804762054739,1), (10376100,992201553173,1), (10405715,392282737489,0), (10538015,354539531989,0), (10678500,516367569548,1), (10716300,616117469798,0), 
  (10745915,841157288614,0), (10848600,965242120673,0), (10878215,803414083114,0), (10886400,1064992020923,1), (10916015,428677971364,1), (11056500,240033386423,1), 
  (11086115,16198654114,0), (11226600,688907937548,1), (11256215,877552522489,1), (11388515,839809316989,1), (11529000,213073953923,1), (11566800,312823854173,1), 
  (11596415,52593887989,0), (11699100,661948505048,1), (11728715,14850682489,0), (11736900,761698405298,1), (11766515,913947756364,0), (11907000,1210572956423,1), 
  (11936615,501468439114,0), (12077100,385614321923,0), (12106715,88989121864,0), (12239015,51245916364,1), (12379500,1183613523923,1), (12417300,9530238548,1), 
  (12446915,537863672989,1), (12549600,358654889423,1), (12579215,500120467489,1), (12587400,458404789673,1), (12617015,125384355739,0), (12757500,907279340798,0), 
  (12787115,986738224114,0), (12927600,82320706298,0), (12957215,574258906864,1), (13089515,536515701364,0), (13230000,880319908298,1), (13267800,980069808548,0), 
  (13297415,1023133457989,1), (13400100,55361273798,1), (13429715,985390252489,0), (13437900,155111174048,1), (13467515,610654140739,1), (13608000,603985725173,1), 
  (13637615,198174823489,0), (13778100,1052860276298,1), (13807715,1059528691864,1), (13940015,1021785486364,0), (14080500,577026292673,1), (14118300,676776192923,1), 
  (14147915,234570057364,0), (14250600,1025900843798,1), (14280215,196826851864,1), (14288400,1125650744048,0), (14318015,1095923925739,0), (14458500,300692109548,0), 
  (14488115,683444608489,1), (14628600,749566660673,0), (14658215,270965291239,0), (14790515,233222085739,1), (14931000,273732677048,1), (14968800,373482577298,1), 
  (14998415,719839842364,1), (15101100,722607228173,0), (15130715,682096636864,0), (15138900,822357128423,0), (15168515,307360525114,0), (15309000,1271231679548,0), 
  (15338615,1168714393489,1), (15479100,446273045048,0), (15508715,756235076239,1), (15641015,718491870739,0), (15781500,1244272247048,1), (15819300,70188961673,0), 
  (15848915,1205109627364,0), (15951600,419313612548,0), (15981215,1167366421864,0), (15989400,519063512798,0), (16019015,792630310114,0), (16159500,967938063923,0), 
  (16189115,380150992864,0), (16329600,142979429423,1), (16359215,1241504861239,1), (16491515,1203761655739,1), (16632000,940978631423,1), (16669800,1040728531673,0), 
  (16699415,416546226739,0), (16802100,116019996923,1), (16831715,378803021239,1), (16839900,215769897173,1), (16869515,4066909489,1), (17010000,664644448298,1), 
  (17039615,865420777864,0), (17180100,1113518999423,0), (17209715,452941460614,0), (17342015,415198255114,1), (17482500,637685015798,1), (17520300,737434916048,0), 
  (17549915,901816011739,0), (17652600,1086559566923,1), (17682215,864072806239,0), (17690400,1186309467173,1), (17720015,489336694489,0), (17860500,361350832673,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3821499556875, 3286573804658, [
  (426515,2461401469,0), (510300,1357626409283,1), (880115,418984633594,0), (1020600,3250178570783,1), (1390415,1365260714344,1), (1417500,476052966533,0), 
  (1530900,1321231175408,0), (1900715,2311536795094,1), (2411015,3257812875844,0), (2438100,439657732658,1), (2467715,3787565724469,0), (2551500,1284835941533,0), 
  (2978015,912342248344,1), (3061800,3177388103033,1), (3431615,1328865480469,1), (3572100,1248440707658,0), (3941915,2275141561219,0), (3969000,2295814660283,0), 
  (4082400,3140992869158,1), (4452215,3221417641969,0), (4962515,346194165844,0), (4989600,2259419426408,0), (5019215,875947014469,1), (5103000,3104597635283,1), 
  (5529515,1822223095219,0), (5613300,1175650239908,1), (5983115,2238746327344,1), (6123600,3068202401408,0), (6493415,3185022408094,0), (6520500,294076797158,1), 
  (6633900,1139255006033,1), (7003715,309798931969,0), (7514015,1256075012719,1), (7541100,257681563283,1), (7570715,1785827861344,1), (7654500,1102859772158,1), 
  (8081015,2732103942094,0), (8164800,2995411933658,1), (8534615,3148627174219,1), (8675100,1066464538283,1), (9044915,273403698094,0), (9072000,2113838490908,0), 
  (9185400,2959016699783,0), (9555215,1219679778844,0), (10065515,2165955859594,0), (10092600,2077443257033,1), (10122215,2695708708219,0), (10206000,2922621465908,0), 
  (10632515,3641984788969,1), (10716300,993674070533,1), (11086115,237008464219,0), (11226600,2886226232033,0), (11596415,1183284544969,0), (11623500,112100627783,1), 
  (11736900,957278836658,0), (12106715,2129560625719,0), (12617015,3075836706469,0), (12644100,75705393908,0), (12673715,3605589555094,1), (12757500,920883602783,1), 
  (13184015,730366078969,0), (13267800,2813435764283,0), (13637615,1146889311094,1), (13778100,884488368908,1), (14147915,2093165391844,0), (14175000,1931862321533,1), 
  (14288400,2777040530408,0), (14658215,3039441472594,0), (15168515,164217996469,1), (15195600,1895467087658,0), (15225215,693970845094,0), (15309000,2740645296533,0), 
  (15735515,1640246925844,0), (15819300,811697901158,0), (16189115,2056770157969,1), (16329600,2704250062658,1), (16699415,3003046238719,1), (16726500,3751624015283,1), 
  (16839900,775302667283,1), (17209715,127822762594,1), (17720015,1074098843344,0), (17747100,3715228781408,1), (17776715,1603851691969,1), (17860500,738907433408,0), 
  (18287015,2550127772719,0), (18370800,2631459594908,1), (18740615,2966651004844,1), (18881100,702512199533,1), (19250915,91427528719,0), (19278000,1749886152158,1), 
  (19391400,2595064361033,1), (19761215,1037703609469,0), (20271515,1983979690219,1), (20298600,1713490918283,1), (20328215,2513732538844,0), (20412000,2558669127158,1), 
  (20838515,3460008619594,0), (20922300,629721731783,0), (21292115,55032294844,1), (21432600,2522273893283,1), (21802415,1001308375594,0), (21829500,3569647845908,1), 
  (21942900,593326497908,0), (22312715,1947584456344,0), (22823015,2893860537094,1), (22850100,3533252612033,1), (22879715,3423613385719,1), (22963500,556931264033,0), 
  (23390015,548389909594,1), (23473800,2449483425533,1), (23843615,964913141719,0), (23984100,520536030158,0), (24353915,1911189222469,1), (24381000,1567909982783,0), 
  (24494400,2413088191658,1), (24864215,2857465303219,0), (25374515,3803741383969,1), (25401600,1531514748908,0), (25431215,511994675719,0), (25515000,2376692957783,0), 
  (25941515,1458270756469,1), (26025300,447745562408,0), (26395115,1874793988594,0), (26535600,2340297723908,0), (26905415,2821070069344,1), (26932500,3387671676533,1), 
  (27045900,411350328533,1), (27415715,3767346150094,0), (27926015,892122673969,1), (27953100,3351276442658,0), (27982715,1421875522594,1), (28066500,374955094658,0), 
  (28493015,2368151603344,1), (28576800,2267507256158,1), (28946615,2784674835469,0), (29087100,338559860783,1), (29456915,3730950916219,0), (29484000,1385933813408,1), 
  (29597400,2231112022283,1), (29967215,855727440094,1), (30477515,1802003520844,1), (30504600,1349538579533,0), (30534215,2331756369469,1), (30618000,2194716788408,0), 
  (31044515,3278032450219,0), (31128300,265769393033,1), (31498115,3694555682344,0), (31638600,2158321554533,0), (32008415,819332206219,0), (32035500,3205695507158,0), 
  (32148900,229374159158,0), (32518715,1765608286969,0), (33029015,2711884367719,1), (33056100,3169300273283,1), (33085715,3241637216344,0), (33169500,192978925283,0), 
  (33596015,366413740219,1), (33679800,2085531086783,0), (34049615,782936972344,1), (34190100,156583691408,0), (34559915,1729213053094,0), (34587000,1203957644033,1), 
  (34700400,2049135852908,1), (35070215,2675489133844,1), (35580515,3621765214594,1), (35607600,1167562410158,0), (35637215,330018506344,1), (35721000,2012740619033,1), 
  (36147515,1276294587094,1), (36231300,83793223658,1), (36601115,1692817819219,0), (36741600,1976345385158,1), (37111415,2639093899969,0), (37138500,3023719337783,1), 
  (37251900,47397989783,0), (37621715,3585369980719,1), (38132015,710146504594,1), (38159100,2987324103908,0), (38188715,1239899353219,0), (38272500,11002755908,1), 
  (38699015,2186175433969,0), (38782800,1903554917408,0), (39152615,2602698666094,0), (39293100,3796107078908,0), (39662915,3548974746844,0), (39690000,1021981474658,0), 
  (39803400,1867159683533,1), (40173215,673751270719,0), (40683515,1620027351469,0), (40710600,985586240783,0), (40740215,2149780200094,1), (40824000,1830764449658,0), 
  (41250515,3096056280844,0), (41334300,3723316611158,1), (41704115,3512579512969,1), (41844600,1794369215783,1), (42214415,637356036844,1), (42241500,2841743168408,1), 
  (42354900,3686921377283,0), (42724715,1583632117594,0), (43235015,2529908198344,1), (43262100,2805347934533,1), (43291715,3059661046969,0), (43375500,3650526143408,1), 
  (43802015,184437570844,0), (43885800,1721578748033,1), (44255615,600960802969,0), (44396100,3614130909533,0), (44765915,1547236883719,0), (44793000,840005305283,1), 
  (44906400,1685183514158,1), (45276215,2493512964469,0), (45786515,3439789045219,0), (45813600,803610071408,1), (45843215,148042336969,0), (45927000,1648788280283,0), 
  (46353515,1094318417719,1), (46437300,3541340441783,1), (46807115,1510841649844,1), (46947600,1612393046408,0), (47317415,2457117730594,0), (47344500,2659766999033,1), 
  (47457900,3504945207908,0), (47827715,3403393811344,1), (48338015,528170335219,0), (48365100,2623371765158,0), (48394715,1057923183844,1), (48478500,3468549974033,0), 
  (48905015,2004199264594,0), (48988800,1539602578658,0), (49358615,2420722496719,0), (49499100,3432154740158,1), (49868915,3366998577469,0), (49896000,658029135908,0), 
  (50009400,1503207344783,1), (50379215,491775101344,0), (50889515,1438051182094,1), (50916600,621633902033,0), (50946215,1967804030719,1), (51030000,1466812110908,0), 
  (51456515,2914080111469,0), (51540300,3359364272408,0), (51910115,3330603343594,1), (52050600,1430416877033,1), (52420415,455379867469,0), (52447500,2477790829658,0), 
  (52560900,3322969038533,1), (52930715,1401655948219,1), (53441015,2347932028969,0), (53468100,2441395595783,1), (53497715,2877684877594,1), (53581500,3286573804658,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 10955101772614, [
  (369815,3495616631552,0), (1530900,7242787917364,0), (3402000,6527014984489,1), (4592700,11282658877489,1), (4932900,2814701129239,0), (4962515,9391644519302,1), 
  (6123600,7570345022239,1), (7654500,3858031166989,0), (9185400,145717311739,0), (9555215,3823173736427,0), (11056500,10894443049489,0), (12247200,4185588271864,1), 
  (12587400,7182129194239,0), (13778100,473274416614,0), (15309000,8225459231989,1), (16839900,4513145376739,0), (18711000,3797372443864,1), (18740615,4150730841302,1), 
  (19901700,8553016336864,1), (20241900,85058588614,0), (21432600,4840702481614,0), (22963500,1128388626364,1), (23333315,10046758729052,0), (24494400,8880573441739,1), 
  (26365500,8164800508864,0), (27556200,1455945731239,0), (27896400,4452486653614,1), (27926015,4478287946177,1), (29087100,9208130546614,1), (30618000,5495816691364,0), 
  (32148900,1783502836114,1), (32518715,10374315833927,1), (34020000,1067729903239,0), (35210700,5823373796239,1), (35550900,8819914718614,1), (36741600,2111059940989,1), 
  (38272500,9863244756364,1), (39803400,6150930901114,1), (41674500,5435157968239,1), (41704115,10701872938802,0), (42865200,10190801861239,0), (43205400,1722844112989,1), 
  (44396100,6478488005989,0), (45927000,2766174150739,0), (46296815,5133402155927,1), (47457900,10518358966114,0), (49329000,9802586033239,1), (50519700,3093731255614,1), 
  (50859900,6090272177989,0), (50889515,11029430043677,1), (52050600,10845916070989,0), (53581500,7133602215739,1), (55112400,3421288360489,0), (55482215,5460959260802,1), 
  (56983500,2705515427614,1), (58174200,7461159320614,0), (58514400,10457700242989,0), (59705100,3748845465364,1), (61236000,36531610114,1), (62766900,7788716425489,0), 
  (64638000,7072943492614,0), (64667615,5788516365677,1), (65828700,364088714989,1), (66168900,3360629637364,0), (67359600,8116273530364,1), (68890500,4403959675114,1), 
  (69260315,220045582802,0), (70421400,691645819864,1), (72292500,11440371557614,0), (73483200,4731516779989,1), (73823400,7728057702364,0), (73853015,6116073470552,1), 
  (75014100,1019202924739,1), (76545000,8771387740114,1), (78075900,5059073884864,0), (78445715,547602687677,0), (79947000,4343300951989,0), (81137700,9098944844989,0), 
  (81477900,630987096739,0), (82668600,5386630989739,1), (84199500,1674317134489,0), (85730400,9426501949864,1), (87601500,8710729016989,0), (87631115,875159792552,1), 
  (88792200,2001874239364,0), (89132400,4998415161739,1), (90323100,9754059054739,1), (91854000,6041745199489,1), (92223815,6771187680302,1), (93384900,2329431344239,1), 
  (95256000,1613658411364,1), (96446700,6369302304364,0), (96786900,9365843226739,0), (96816515,1202716897427,0), (97977600,2656988449114,1), (99508500,10409173264489,0), 
  (101039400,6696859409239,1), (101409215,7098744785177,1), (102910500,5981086476364,1), (104101200,10736730369364,0), (104441400,2268772621114,1), (105632100,7024416514114,0), 
  (107163000,3312102658864,0), (108693900,11064287474239,1), (110565000,10348514541364,1), (110594615,7426301890052,0), (111755700,3639659763739,0), (112095900,6636200686114,0), 
  (113286600,11391844579114,0), (114817500,7679530723864,1), (115187315,1857831107177,1), (116348400,3967216868614,1), (118219500,3251443935739,0), (119410200,8007087828739,0), 
  (119750400,11003628751114,0), (119780015,7753858994927,1), (120941100,4294773973489,1), (122472000,582460118239,1), (124002900,8334644933614,1), (124372715,2185388212052,1), 
  (125874000,7618872000739,1), (127064700,910017223114,0), (127404900,3906558145489,1), (128595600,8662202038489,1), (130126500,4949888183239,0), (131657400,1237574327989,1), 
  (133528500,521801395114,0), (133558115,2512945316927,1), (134719200,5277445288114,1), (135059400,8273986210489,1), (136250100,1565131432864,1), (137781000,9317316248239,1), 
  (138150815,8408973204677,1), (139311900,5605002392989,0), (141183000,4889229460114,1), (142373700,9644873353114,1), (142713900,1176915604864,0), (142743515,2840502421802,0), 
  (143904600,5932559497864,0), (145435500,2220245642614,1), (146966400,9972430457989,0), (147336215,8736530309552,1), (148837500,9256657525114,0), (150028200,2547802747489,0), 
  (150368400,5544343669864,0), (151559100,10299987562864,0), (153090000,6587673707614,0), (154620900,2875359852364,0), (156492000,2159586919489,0), (156521615,9064087414427,0), 
  (157682700,6915230812489,0), (158022900,9911771734864,0), (159213600,3202916957239,1), (160744500,10955101772614,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 2016304570712, [
  (199715,1070219762191,1), (369815,148207170691,0), (1701000,10326549638837,0), (1730615,4236605109316,0), (1900715,3314592517816,0), (3061800,3217347288587,0), 
  (3431615,6480977864941,1), (4592700,9550117982837,1), (6123600,4418390006462,1), (6293700,6395864380337,1), (6493415,1349249888566,0), (7654500,10751160700712,0), 
  (7854215,5437647827191,1), (8024315,4515635235691,1), (9355500,7596907098212,0), (9385115,8604033174316,1), (9555215,7682020582816,1), (10716300,487704747962,1), 
  (11086115,10848405929941,0), (12247200,6820475442212,0), (13778100,1688747465837,1), (13948200,3666221839712,0), (14147915,5716677953566,1), (15309000,8021518160087,0), 
  (15508715,9805075892191,1), (15678815,8883063300691,0), (17010000,4867264557587,0), (17039615,1506962568691,0), (17209715,584949977191,1), (18370800,9222560877962,0), 
  (18740615,3751335324316,1), (19901700,4090832901587,0), (21432600,10423603595837,0), (21602700,936579299087,1), (21802415,10084106018566,0), (22963500,5291875619462,0), 
  (23163215,2708005286566,1), (23333315,1785992695066,1), (24664500,2137622016962,1), (24694115,5874390633691,1), (24864215,4952378042191,0), (26025300,6492918337337,1), 
  (26395115,8118763389316,0), (27556200,1361190360962,1), (29087100,7693961055212,1), (29257200,9671435429087,1), (29456915,2987035412941,0), (30618000,2562233078837,1), 
  (30817715,7075433351566,1), (30987815,6153420760066,1), (32319000,10872478146962,1), (32348615,10241818698691,0), (32518715,9319806107191,1), (33679800,3763275796712,1), 
  (34049615,1021692783691,1), (35210700,10096046490962,1), (36741600,4964318514587,0), (36911700,6941792888462,1), (37111415,7354463477941,0), (38272500,11297089208837,0), 
  (38472215,11442861416566,0), (38642315,10520848825066,0), (39973500,8142835606337,1), (40003115,3144748093066,0), (40173215,2222735501566,0), (41334300,1033633256087,1), 
  (41704115,5389120848691,1), (42865200,7366403950337,0), (44396100,2234675973962,0), (44566200,4212150347837,0), (44765915,257392872316,0), (45927000,8567446668212,0), 
  (46126715,4345790810941,0), (46296815,3423778219441,0), (47628000,5413193065712,1), (47657615,7512176158066,1), (47827715,6590163566566,0), (48988800,9768489386087,0), 
  (49358615,9756548913691,0), (50519700,4636761409712,0), (52050600,10969532103962,0), (52220700,1482507807212,0), (52420415,4624820937316,1), (53581500,5837804127587,1), 
  (53781215,8713218875941,0), (53951315,7791206284441,1), (55282500,2683550525087,0), (55312115,415105552441,1), (55482215,10957591631566,0), (56643300,7038846845462,1), 
  (57013115,2659478308066,0), (58174200,1907118869087,1), (59705100,8239889563337,0), (59875200,10217363937212,1), (60074915,8992249002316,0), (61236000,3108161586962,1), 
  (61435715,1616148270316,0), (61605815,694135678816,0), (62937000,11418406655087,1), (62966615,4782533617441,1), (63136715,3860521025941,0), (64297800,4309204304837,0), 
  (64667615,7026906373066,1), (65828700,10641974999087,0), (67359600,5510247022712,1), (67529700,7487721396587,1), (67729415,1895178396691,1), (68890500,378519046337,0), 
  (69090215,5983576335316,0), (69260315,5061563743816,0), (70591500,8688764114462,1), (70621115,9149961682441,0), (70791215,8227949090941,1), (71952300,1579561764212,1), 
  (72322115,11394334438066,0), (73483200,7912332458462,0), (75014100,2780604482087,0), (75184200,4758078855962,1), (75383915,6262606461691,0), (76545000,9113375176337,1), 
  (76744715,10351004400316,0), (76914815,9428991808816,1), (78246000,5959121573837,1), (78275615,2052891076816,0), (78445715,1130878485316,1), (79606800,10314417894212,0), 
  (79976615,4297263832441,1), (81137700,5182689917837,0), (82668600,50961941462,0), (82838700,2028436315337,0), (83038415,10630034526691,0), (84199500,6383732635712,0), 
  (84399215,3253933794691,1), (84569315,2331921203191,1), (85900500,3229479033212,0), (85930115,6420319141816,0), (86100215,5498306550316,0), (87261300,7584775353587,0), 
  (87631115,8664691897441,1), (88792200,2453047377212,0), (90323100,8785818071462,0), (90493200,10763292445337,1), (90692915,3532963921066,0), (91854000,3654090095087,1), 
  (92053715,7621361859691,1), (92223815,6699349268191,1), (93555000,499836492587,0), (93584615,10787747206816,1), (93754715,9865734615316,1), (94915800,4855132812962,1), 
  (95285615,1567621291816,1), (96446700,11187903507212,0), (97977600,6056175530837,1), (98147700,8033649904712,1), (98347415,7900391986066,1), (99508500,924447554462,0), 
  (99708215,524291254066,0), (99878315,11066777333191,0), (101209500,9234692622587,1), (101239115,3690676601191,0), (101409215,2768664009691,1), (102570300,2125490272337,0), 
  (102940115,5935049356816,0), (104101200,8458260966587,1), (105632100,3326532990212,0), (105802200,5304007364087,0), (106001915,803321380441,1), (107163000,9659303684462,0), 
  (107362715,4891719319066,0), (107532815,3969706727566,1), (108864000,6505050081962,0), (108893615,8058104666191,1), (109063715,7136092074691,1), (110224800,10860346402337,0), 
  (110594615,10302477421816,1), (111755700,5728618425962,0), (113286600,596890449587,1), (113456700,2574364823462,0), (113656415,5170749445441,1), (114817500,6929661143837,0), 
  (115017215,9259147384066,1), (115187315,8337134792566,0), (116518500,3775407541337,1), (116548115,961034060566,1), (116718215,39021469066,1), (117879300,8130703861712,1), 
  (118249115,3205406816191,1), (119410200,2998975885337,0), (120941100,9331746579587,0), (121111200,11309220953462,0), (121310915,9538177510441,1), (122472000,4200018603212,0), 
  (122671715,2162076778441,0), (122841815,1240064186941,1), (124173000,1045765000712,1), (124202615,5328462125566,0), (124372715,4406449534066,1), (125533800,5401061321087,0), 
  (125903615,7572834881191,1), (127064700,269333344712,0), (128595600,6602104038962,1), (128765700,8579578412837,0), (128965415,2441106904816,0), (130126500,1470376062587,0), 
  (130326215,6529504843441,1), (130496315,5607492251941,0), (131827500,9780621130712,1), (131857115,9695890190566,0), (132027215,8773877599066,1), (133188300,2671418780462,0), 
  (133558115,475764275566,0), (134719200,9004189474712,1), (136250100,3872461498337,1), (136420200,5849935872212,1), (136619915,6808534969816,0), (137781000,10205232192587,1), 
  (137980715,10896932908441,0), (138150815,9974920316941,1), (139482000,7050978590087,0), (139511615,2598819584941,0), (139681715,1676806993441,0), (140842800,11406274910462,0), 
  (141212615,4843192340566,1), (142373700,6274546934087,1), (143904600,1142818957712,1), (144074700,3120293331587,0), (144274415,11175963034816,1), (145435500,7475589651962,0), 
  (145635215,3799862302816,0), (145805315,2877849711316,1), (147136500,4321336049462,1), (147166115,6966247649941,0), (147336215,6044235058441,0), (148497300,8676632369837,0), 
  (148867115,9210620405566,1), (150028200,3544904393462,0), (151559100,9877675087712,0), (151729200,390650790962,0), (151928915,4078892429191,1), (153090000,4745947111337,0), 
  (153289715,8167290367816,0), (153459815,7245277776316,1), (154791000,1591693508837,1), (154820615,11333675714941,1), (154990715,10411663123441,0), (156151800,5946989829212,1), 
  (156521615,2113549799941,0), (157682700,815261852837,1), (159213600,7148032547087,1), (159383700,9125506920962,0), (159583415,8446320494191,1), (160744500,2016304570712,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (11464498670625, 9159565334714, [
  (1530900,1079823414464,0), (1900715,9917215274227,1), (3061800,4464580164839,0), (3402000,1395248774714,0), (4592700,7849336915214,1), (6463800,8164762275464,1), 
  (7654500,3154351745339,0), (9185400,6539108495714,1), (9555215,1182359144227,1), (10716300,9923865246089,1), (11056500,6854533855964,1), (12247200,1844123325839,1), 
  (14118300,2159548686089,1), (15309000,8613636826589,1), (16839900,533894906339,1), (18370800,3918651656714,1), (18711000,849320266589,0), (19901700,7303408407089,0), 
  (21772800,7618833767339,0), (22963500,2608423237214,1), (24494400,5993179987589,1), (24864215,6641644225477,0), (26025300,9377936737964,1), (26365500,6308605347839,1), 
  (27556200,1298194817714,0), (29427300,1613620177964,1), (30618000,8067708318464,1), (32148900,11452465068839,0), (32518715,9371286766102,0), (33679800,3372723148589,0), 
  (34020000,303391758464,0), (35210700,6757479898964,0), (37081800,7072905259214,0), (38272500,2062494729089,0), (39803400,5447251479464,0), (41334300,8832008229839,1), 
  (41674500,5762676839714,1), (42865200,752266309589,0), (44736300,1067691669839,0), (45927000,7521779810339,0), (47457900,10906536560714,1), (47827715,3366073176727,0), 
  (48988800,2826794640464,0), (49329000,11221961920964,1), (50519700,6211551390839,0), (52390800,6526976751089,1), (53581500,1516566220964,1), (55112400,4901322971339,1), 
  (55482215,6095715717352,1), (56643300,8286079721714,0), (56983500,5216748331589,1), (58174200,206337801464,1), (60045300,521763161714,0), (61236000,6975851302214,0), 
  (62766900,10360608052589,0), (64297800,2280866132339,1), (64638000,10676033412839,0), (65828700,5665622882714,0), (67699800,5981048242964,0), (68890500,970637712839,1), 
  (70421400,4355394463214,0), (70791215,90502127977,1), (71952300,7740151213589,1), (72292500,4670819823464,0), (73483200,11124907963964,0), (75354300,11440333324214,0), 
  (76545000,6429922794089,1), (78075900,9814679544464,1), (78445715,2820144668602,0), (79606800,1734937624214,1), (79947000,10130104904714,0), (81137700,5119694374589,1), 
  (83008800,5435119734839,0), (84199500,424709204714,1), (85730400,3809465955089,1), (87261300,7194222705464,0), (87601500,4124891315339,0), (88792200,10578979455839,1), 
  (90663300,10894404816089,0), (91854000,5883994285964,0), (93384900,9268751036339,1), (93754715,8279429749852,1), (94915800,1189009116089,0), (95256000,9584176396589,1), 
  (96446700,4573765866464,0), (98317800,4889191226714,1), (99508500,11343279367214,1), (101039400,3263537446964,1), (101409215,11009072290477,0), (102570300,6648294197339,0), 
  (102910500,3578962807214,0), (104101200,10033050947714,1), (105972300,10348476307964,1), (107163000,5338065777839,1), (108693900,8722822528214,0), (110224800,643080607964,1), 
  (110565000,9038247888464,0), (111755700,4027837358339,1), (113626800,4343262718589,1), (114817500,10797350859089,1), (116348400,2717608938839,0), (116718215,5003858701102,0), 
  (117879300,6102365689214,1), (118219500,3033034299089,0), (119410200,9487122439589,1), (121281300,9802547799839,0), (122472000,4792137269714,0), (124002900,8176894020089,1), 
  (124372715,7733501241727,0), (125533800,97152099839,0), (125874000,8492319380339,1), (127064700,3481908850214,1), (128935800,3797334210464,0), (130126500,10251422350964,0), 
  (131657400,2171680430714,1), (133188300,5556437181089,1), (133528500,2487105790964,0), (134719200,8941193931464,1), (136590300,9256619291714,0), (137781000,4246208761589,0), 
  (139311900,7630965511964,0), (139681715,1728287652352,1), (140842800,11015722262339,1), (141183000,7946390872214,1), (142373700,2935980342089,1), (144244800,3251405702339,0), 
  (145435500,9705493842839,0), (146966400,1625751922589,0), (147336215,4457930192977,0), (148497300,5010508672964,1), (148837500,1941177282839,0), (150028200,8395265423339,1), 
  (151899300,8710690783589,0), (153090000,3700280253464,1), (154620900,7085037003839,1), (156151800,10469793754214,0), (156492000,7400462364089,0), (157682700,2390051833964,0), 
  (159553800,2705477194214,0), (160744500,9159565334714,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (64965492466875, 19529733853598, [
  (369815,53100597125014,0), (1020600,5299197408473,0), (1247400,45447184287473,1), (2041200,56034153430223,0), (2268000,31216647842348,1), (2411015,38870060679889,0), 
  (3318215,32545377815389,1), (3431615,64237538690764,0), (4082400,27573080539973,1), (4338815,57912855826264,0), (4452215,24639524234764,0), (5103000,13342544094848,0), 
  (5472815,50007002245639,1), (6123600,64077500116598,1), (6350400,39259994528723,0), (7144200,49846963671473,1), (7371000,25029458083598,0), (7514015,35776465800514,0), 
  (8421215,29451782936014,1), (8534615,61143943811389,1), (9185400,21385890781223,0), (9441815,54819260946889,1), (9555215,21545929355389,0), (10206000,7155354336098,0), 
  (10575815,46913407366264,0), (11226600,57890310357848,0), (11453400,33072804769973,1), (12247200,43659773912723,0), (12474000,18842268324848,0), (12617015,32682870921139,1), 
  (13524215,26358188056639,0), (13637615,58050348932014,1), (14288400,15198701022473,1), (14544815,51725666067514,0), (14658215,18452334476014,0), (15309000,968164577348,1), 
  (15678815,43819812486889,1), (16329600,51703120599098,1), (16556400,26885615011223,1), (17350200,37472584153973,0), (17577000,12655078566098,1), (17720015,29589276041764,0), 
  (18627215,23264593177264,0), (18740615,54956754052639,1), (19391400,9011511263723,1), (19647815,48632071188139,1), (19761215,15358739596639,1), (20412000,59746467285473,0), 
  (20781815,40726217607514,0), (21432600,45515930840348,1), (21659400,20698425252473,0), (22453200,31285394395223,0), (22680000,6467888807348,1), (22823015,26495681162389,0), 
  (23730215,20170998297889,1), (23843615,51863159173264,0), (24494400,2824321504973,0), (24750815,45538476308764,1), (24864215,12265144717264,1), (25515000,53559277526723,0), 
  (25884815,37632622728139,0), (26535600,39328741081598,1), (26762400,14511235493723,0), (27556200,25098204636473,1), (27783000,280699048598,1), (27926015,23402086283014,1), 
  (28833215,17077403418514,0), (28946615,48769564293889,0), (29597400,61602624213098,1), (29853815,42444881429389,1), (29967215,9171549837889,0), (30618000,47372087767973,1), 
  (30987815,34539027848764,1), (31638600,33141551322848,1), (31865400,8324045734973,0), (32659200,18911014877723,0), (32886000,59059001756723,1), (33029015,20308491403639,0), 
  (33936215,13983808539139,0), (34049615,45675969414514,0), (34700400,55415434454348,1), (34956815,39351286550014,1), (35070215,6077954958514,1), (35721000,41184898009223,0), 
  (36090815,31445432969389,0), (36741600,26954361564098,1), (36968400,2136855976223,1), (37762200,12723825118973,1), (37989000,52871811997973,0), (38132015,17214896524264,0), 
  (39039215,10890213659764,1), (39152615,42582374535139,1), (39803400,49228244695598,1), (40059815,36257691670639,1), (40173215,2984360079139,0), (40824000,34997708250473,1), 
  (41193815,28351838090014,1), (41844600,20767171805348,1), (42071400,60915158684348,1), (42865200,6536635360223,0), (43092000,46684622239223,0), (43235015,14121301644889,1), 
  (44142215,7796618780389,1), (44255615,39488779655764,0), (44906400,43041054936848,0), (45162815,33164096791264,0), (45276215,64856257666639,0), (45927000,28810518491723,1), 
  (46296815,25258243210639,1), (46947600,14579982046598,1), (47174400,54727968925598,0), (47968200,349445601473,1), (48195000,40497432480473,0), (48338015,11027706765514,0), 
  (49245215,4703023901014,1), (49358615,36395184776389,1), (50009400,36853865178098,1), (50265815,30070501911889,0), (50379215,61762662787264,1), (51030000,22623328732973,1), 
  (51399815,22164648331264,0), (52050600,8392792287848,0), (52277400,48540779166848,1), (53071200,59127748309598,1), (53298000,34310242721723,0), (53441015,7934111886139,0), 
  (54348215,1609429021639,1), (54461615,33301589897014,1), (55112400,30666675419348,0), (55368815,26976907032514,0), (55482215,58669067907889,1), (56133000,16436138974223,1), 
  (56502815,19071053451889,1), (57153600,2205602529098,0), (57380400,42353589408098,1), (58174200,52940558550848,1), (58401000,28123052962973,1), (58544015,4840517006764,1), 
  (59451215,63481326609139,1), (59564615,30207995017639,1), (60215400,24479485660598,1), (60471815,23883312153139,0), (60585215,55575473028514,1), (61236000,10248949215473,0), 
  (61605815,15977458572514,1), (62256600,60983905237223,0), (62483400,36166399649348,0), (63277200,46753368792098,1), (63504000,21935863204223,1), (63647015,1746922127389,1), 
  (64554215,60387731729764,0), (64667615,27114400138264,1), (65318400,18292295901848,0), (65574815,20789717273764,1), (65688215,52481878149139,1), (66339000,4061759456723,1), 
  (66708815,12883863693139,0), (67359600,54796715478473,0), (67586400,29979209890598,0), (68380200,40566179033348,0), (68607000,15748673445473,1), (68750015,63618819714889,1), 
  (69657215,57294136850389,0), (69770615,24020805258889,1), (70421400,12105106143098,1), (70677815,17696122394389,0), (70791215,49388283269764,1), (71442000,62840062164848,0), 
  (71811815,9790268813764,1), (72462600,48609525719723,1), (72689400,23792020131848,0), (73483200,34378989274598,1), (73710000,9561483686723,1), (73853015,60525224835514,1), 
  (74760215,54200541971014,1), (74873615,20927210379514,1), (75524400,5917916384348,0), (75780815,14602527515014,0), (75894215,46294688390389,1), (76545000,56652872406098,1), 
  (76914815,6696673934389,0), (77565600,42422335960973,0), (77792400,17604830373098,0), (78586200,28191799515848,0), (78813000,3374293927973,0), (78956015,57431629956139,1), 
  (79863215,51106947091639,0), (79976615,17833615500139,1), (80627400,64696219092473,1), (80883815,11508932635639,0), (80997215,43201093511014,0), (81648000,50465682647348,1), 
  (82017815,3603079055014,1), (82668600,36235146202223,0), (82895400,11417640614348,1), (83689200,22004609757098,0), (83916000,62152596636098,1), (84059015,54338035076764,0), 
  (84966215,48013352212264,1), (85079615,14740020620764,0), (85730400,58509029333723,1), (85986815,8415337756264,1), (86100215,40107498631639,0), (86751000,44278492888598,1), 
  (87120815,509484175639,0), (87771600,30047956443473,1), (87998400,5230450855598,0), (88792200,15817419998348,1), (89019000,55965406877348,0), (89162015,51244440197389,0), 
  (90069215,44919757332889,0), (90182615,11646425741389,0), (90833400,52321839574973,0), (91089815,5321742876889,1), (91203215,37013903752264,1), (91854000,38091303129848,1), 
  (92223815,62381381763139,1), (92874600,23860766684723,1), (93101400,64008753563723,0), (93895200,9630230239598,1), (94122000,49778217118598,1), (94265015,48150845318014,1), 
  (95172215,41826162453514,0), (95285615,8552830862014,0), (95936400,46134649816223,1), (96192815,2228147997514,0), (96306215,33920308872889,0), (96957000,31904113371098,0), 
  (97326815,59287786883764,0), (97977600,17673576925973,1), (98204400,57821563804973,1), (98998200,3443040480848,1), (99225000,43591027359848,0), (99368015,45057250438639,0), 
  (100275215,38732567574139,1), (100388615,5459235982639,1), (101039400,39947460057473,0), (101295815,64100045585014,1), (101409215,30826713993514,0), (102060000,25716923612348,0), 
  (102429815,56194192004389,1), (103080600,11486387167223,1), (103307400,51634374046223,1), (104101200,62221343188973,1), (104328000,37403837601098,0), (104471015,41963655559264,0), 
  (105378215,35638972694764,0), (105491615,2365641103264,1), (106142400,33760270298723,0), (106398815,61006450705639,0), (106512215,27733119114139,0), (107163000,19529733853598,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 13819019964572, [
  (369815,178034709897046,0), (3061800,121476121766822,0), (3431615,36966783397546,1), (3742200,167055086322947,1), (6123600,34236746168447,1), (6493415,90795334298671,1), 
  (6804000,79815710724572,0), (6833615,118431448554421,1), (9555215,144623885199796,0), (12247200,54654472372322,1), (12957215,31192072956046,1), (15309000,162311574174572,0), 
  (15678815,57384509601421,1), (18370800,75072198576197,0), (18740615,111213060502546,1), (19051200,120651163132322,0), (21432600,182729300378447,1), (21802415,165041611403671,1), 
  (22113000,33411787533947,1), (22142615,192677725659421,1), (24864215,23973684904171,0), (27556200,8250549181697,1), (28266215,105438350061046,1), (30618000,115907650983947,1), 
  (30987815,131630786706421,1), (33679800,28668275385572,1), (34049615,185459337607546,1), (34360200,74247239941697,1), (36741600,136325377187822,1), (37111415,44391411108046,1), 
  (37422000,181904341743947,0), (37451615,72027525363796,1), (40173215,98219962009171,0), (42865200,156743103391697,0), (43575215,179684627166046,1), (45927000,69503727793322,0), 
  (46296815,10980586410796,0), (48988800,177160829595572,0), (49358615,64809137311921,0), (49669200,27843316751072,1), (52050600,89921453997197,0), (52420415,118637688213046,1), 
  (52731000,135500418553322,1), (52760615,146273802468796,0), (55482215,172466239114171,1), (58174200,110339180201072,0), (58884215,59034426870421,1), (61236000,23099804602697,1), 
  (61605815,85226863515796,1), (64297800,130756906404947,0), (64667615,139055414416921,0), (64978200,176335870961072,0), (67359600,43517530806572,0), (67729415,192883965318046,0), 
  (68040000,89096495362697,1), (68069615,25623602173171,1), (70791215,51816038818546,1), (73483200,63935257010447,1), (74193215,133280703975421,1), (76545000,171592358812697,0), 
  (76914815,159473140620796,1), (79606800,84352983214322,0), (79976615,18405214121296,0), (80287200,129931947770447,1), (82668600,192010085016572,1), (83038415,72233765022421,0), 
  (83349000,42692572172072,1), (83378615,99869879278171,1), (86100215,126062315923546,1), (88792200,17531333819822,1), (89502215,12630503679796,0), (91854000,125188435622072,0), 
  (92223815,38822940325171,1), (94915800,37949060023697,0), (95285615,92651491226296,0), (95596200,83528024579822,1), (97977600,145606161825947,1), (98347415,146480042127421,1), 
  (98658000,191185126382072,1), (98687615,174116156383171,1), (101409215,5412115627921,0), (104101200,166023888029822,0), (104811215,86876780784796,0), (107163000,78784512431447,0), 
  (107532815,113069217430171,1), (110224800,186441614233697,1), (110594615,166897768331296,0), (110905200,37124101389197,1), (113286600,99202238635322,1), (113656415,25829841831796,1), 
  (113967000,144781203191447,1), (113996615,53465956087546,1), (116718215,79658392732921,0), (119410200,119619964839197,0), (120120215,161123057889796,1), (122472000,32380589240822,0), 
  (122841815,187315494535171,0), (125533800,140037691043072,0), (125903615,46247568035671,0), (126214200,185616655599197,1), (128595600,52798315444697,0), (128965415,100076118936796,1), 
  (129276000,98377280000822,0), (129305615,127712233192546,1), (132027215,153904669837921,0), (134719200,73216041648572,1), (135429215,40472857594171,1), (137781000,180873143450822,0), 
  (138150815,66665294239546,0), (140842800,93633767852447,1), (141212615,120493845140671,0), (141523200,139212732408572,1), (143904600,6394392254072,1), (144274415,174322396041796,0), 
  (144585000,51973356810197,1), (144614615,7062032896921,1), (147336215,33254469542296,1), (150028200,26812118457947,0), (150738215,114719134699171,1), (153090000,134469220260197,1), 
  (153459815,140911571344546,1), (156151800,47229844661822,0), (156521615,194740122245671,0), (156832200,92808809217947,0), (159213600,154886946464072,0), (159583415,53672195746171,0), 
  (159894000,5569433619572,0), (159923615,81308310001921,1), (162645215,107500746647296,1), (165337200,175304672667947,0), (166047215,188965411804171,1), (168399000,88065297069572,0), 
  (168768815,20261371048921,0), (171460800,825921471197,1), (171830615,74089921950046,1), (172141200,46404886027322,1), (174522600,108483023273447,1), (174892415,127918472851171,0), 
  (175203000,154061987829572,1), (175232615,155554587106921,1), (177954215,181747023752296,0), (180646200,128900749477322,0), (181356215,68315211508546,0), (183708000,41661373878947,0), 
  (184077815,94507648153921,1), (186769800,149318475681197,1), (187139615,148336199055046,0), (187450200,962836697,0), (189831600,62079100082822,1), (190201415,7268272555546,1), 
  (190512000,107658064638947,1), (190541615,34904386811296,0), (193263215,61096823456671,1), (195955200,82496826286697,1), (196665215,142561488613546,0), (199017000,190153928088947,0), 
  (199386815,168753925258921,0), (202078800,102914552490572,0), (202448615,27685998759421,0), (202759200,148493517046697,1), (205140600,15675176892197,1), (205510415,81514549660546,1), 
  (205821000,61254141448322,0), (205850615,109150663916296,1), (208572215,135343100561671,0), (211264200,36092903096072,0), (211974215,21911288317921,0), (214326000,143750004898322,0), 
  (214695815,48103724963296,0), (217387800,56510629299947,0), (217757615,101932275864421,1), (218068200,102089593856072,0), (220449600,164167731102197,0), (220819415,155760826765546,1), 
  (221130000,14850218257697,0), (221159615,183396941021296,1), (223881215,14692900266046,1), (226573200,184585457306072,0), (227283215,96157565422921,0), (229635000,97346081707697,0), 
  (230004815,122350002068296,1), (232696800,10106706109322,1), (233066615,176178552969421,0), (233377200,55685670665447,0), (235758600,117763807911572,1), (236128415,35110626469921,0), 
  (236439000,163342772467697,0), (236468615,62746740725671,1), (239190215,88939177371046,1), (241882200,138181534115447,1), (242592215,170403842527921,0), (244944000,50942158517072,0), 
  (245313815,1699801772671,1), (248005800,158599260319322,0), (248375615,55528352673796,1), (248686200,9281747474822,1), (251067600,71359884720947,0), (251437415,109356903574921,0), 
  (251748000,116938849277072,1), (251777615,136993017830671,0), (254499215,163185454476046,0), (257191200,91777610924822,1), (257901215,49753642232296,1), (260253000,4538235326447,1), 
  (260622815,75946078877671,0), (263314800,112195337128697,0), (263684615,129774629778796,1), (263995200,157774301684822,1), (266376600,24955961530322,1), (266746415,183603180679921,1), 
  (267057000,70534926086447,0), (267086615,16342817535046,1), (269808215,42535254180421,0), (272500200,45373687734197,1), (273210215,123999919337296,1), (275562000,153030789536447,1), 
  (275931815,150192355982671,0), (278623800,65791413938072,1), (278993615,9124429483171,0), (279304200,111370378494197,1), (281685600,173448515740322,0), (282055415,62952980384296,1), 
  (282366000,24131002895822,1), (282395615,90589094640046,0), (285117215,116781531285421,0), (287809200,193866241944197,1), (288519215,3349719041671,0), (290871000,106626866345822,1), 
  (291240815,29542155687046,1), (293932800,19387490747447,0), (294302615,83370706588171,0), (294613200,64966455303572,1), (296994600,127044592549697,0), (297364415,137199257489296,1), 
  (297675000,172623557105822,1), (297704615,164835371745046,0), (300426215,191027808390421,0), (303118200,147462318753572,1), (303828215,77595996146671,0), (306180000,60222943155197,0), 
  (306549815,103788432792046,0), (309241800,167880044957447,1), (309611615,157616983693171,0), (309922200,18562532112947,0), (312303600,80640669359072,1), (312673415,16549057193671,1), 
  (312984000,126219633915197,1), (313013615,44185171449421,0), (315735215,70377608094796,1), (318427200,101058395562947,1), (319137215,151842273251671,0), (321489000,13819019964572,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (194896477400625, 1, [
  (369815,155079779918018,1), (3091415,107850898092893,0), (6153215,176528704415018,1), (6493415,97538915161643,0), (9555215,166216721483768,1), (12617015,39998050405268,0), 
  (15678815,108675856727393,0), (18400415,61446974902268,1), (21462215,130124781224393,0), (21802415,51134991971018,0), (24864215,119812798293143,1), (27926015,188490604615268,0), 
  (30987815,62271933536768,1), (33709415,15043051711643,1), (36771215,83720858033768,0), (37111415,4731068780393,1), (40173215,73408875102518,0), (43235015,142086681424643,1), 
  (46296815,15868010346143,0), (49018415,163535605921643,0), (52080215,37316934843143,1), (52420415,153223622990393,0), (55482215,27004951911893,0), (58544015,95682758234018,1), 
  (61605815,164360564556143,0), (64327415,117131682731018,1), (67389215,185809489053143,0), (67729415,106819699799768,0), (70791215,175497506121893,1), (73853015,49278835043393,0), 
  (76914815,117956641365518,0), (79636415,70727759540393,0), (82698215,139405565862518,0), (83038415,60415776609143,1), (86100215,129093582931268,1), (89162015,2874911852768,1), 
  (92223815,71552718174893,0), (94945415,24323836349768,0), (98007215,93001642671893,1), (98347415,14011853418518,0), (101409215,82689659740643,0), (104471015,151367466062768,0), 
  (107532815,25148794984268,0), (110254415,172816390559768,0), (113316215,46597719481268,0), (113656415,162504407628518,0), (116718215,36285736550018,1), (119780015,104963542872143,1), 
  (122841815,173641349194268,1), (125563415,126412467369143,1), (128625215,193796290643,0), (128965415,116100484437893,1), (132027215,184778290760018,1), (135089015,58559619681518,0), 
  (138150815,127237426003643,0), (140872415,80008544178518,1), (143934215,148686350500643,0), (144274415,69696561247268,1), (147336215,138374367569393,0), (150398015,12155696490893,0), 
  (153459815,80833502813018,0), (156181415,33604620987893,0), (159243215,102282427310018,0), (159583415,23292638056643,0), (162645215,91970444378768,1), (165707015,160648250700893,0), 
  (168768815,34429579622393,1), (171490415,182097175197893,1), (174552215,55878504119393,1), (174892415,171785192266643,1), (177954215,45566521188143,1), (181016015,114244327510268,0), 
  (184077815,182922133832393,0), (186799415,135693252007268,1), (189861215,9474580928768,1), (190201415,125381269076018,0), (193263215,194059075398143,1), (196325015,67840404319643,1), 
  (199386815,136518210641768,1), (202108415,89289328816643,1), (205170215,157967135138768,0), (205510415,78977345885393,1), (208572215,147655152207518,0), (211634015,21436481129018,1), 
  (214695815,90114287451143,1), (217417415,42885405626018,1), (220479215,111563211948143,1), (220819415,32573422694768,1), (223881215,101251229016893,0), (226943015,169929035339018,1), 
  (230004815,43710364260518,1), (232726415,191377959836018,1), (235788215,65159288757518,1), (236128415,181065976904768,1), (239190215,54847305826268,1), (242252015,123525112148393,0), 
  (245313815,192202918470518,1), (248035415,144974036645393,1), (251097215,18755365566893,1), (251437415,134662053714143,0), (254499215,8443382635643,0), (257561015,77121188957768,0), 
  (260622815,145798995279893,1), (263344415,98570113454768,1), (266406215,167247919776893,0), (266746415,88258130523518,1), (269808215,156935936845643,1), (272870015,30717265767143,0), 
  (275931815,99395072089268,1), (278653415,52166190264143,0), (281715215,120843996586268,1), (282055415,41854207332893,1), (285117215,110532013655018,1), (288179015,179209819977143,1), 
  (291240815,52991148898643,0), (293962415,5762267073518,1), (297024215,74440073395643,0), (297364415,190346761542893,1), (300426215,64128090464393,0), (303488015,132805896786518,0), 
  (306549815,6587225708018,0), (309271415,154254821283518,0), (312333215,28036150205018,1), (312673415,143942838352268,0), (315735215,17724167273768,0), (318797015,86401973595893,0), 
  (321489000,1,1)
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
private def list21 : List ℕ := [2949, 3894, 4839, 5679, 6624, 7674, 8619, 9564, 16074, 16179, 17124, 19014, 19854, 20799, 22794, 23739, 25524, 25629, 29304, 30249, 33189, 34029, 36024, 37914, 43479, 47364, 50199, 51144, 53874, 56814, 57654, 60594, 63429, 66264, 68154, 70044, 70989, 71829, 72774, 72879, 75714, 77604, 78549, 79494, 82224, 82329, 83274, 84219, 85164, 86004, 86949, 87054, 88944, 90729, 91674, 91779, 92724, 94614, 96399, 96504, 97449, 98394, 99339, 100179, 101124, 101229, 105954, 109629, 110574, 110679, 111624, 112569, 113514, 114354, 117294, 120129, 121074, 123804, 125799, 126744, 127689, 129579, 130524, 131469, 134199, 134304, 136194, 137979, 138924, 139029, 139974, 140919, 141864, 143649, 143754, 144699, 145644, 147429, 148374, 148479, 151314, 152154, 153204, 154149, 155094, 157824, 157929, 158874, 160764, 161604, 162549, 163599, 164544, 166329, 167274, 168324, 173049, 173994, 175779, 176724, 179664, 180504, 187224, 189114, 192894, 194679]
set_option maxRecDepth 4096 in
private def listSurvA : List ℕ := [114, 954, 1899, 2004, 6729, 10404, 11349, 11454, 12399, 13344, 14289, 15129, 18069, 20904, 21849, 24579, 26574, 27519, 28464, 30354, 31299, 32244, 34974, 35079, 36969, 38754, 39699, 39804, 40749, 41694, 42639, 44424, 44529, 45474, 46419, 48204, 49149, 49254, 52089, 52929, 53979, 54924, 55869, 58599, 58704, 59649, 61539, 62379, 63324, 64374, 65319, 67104, 68049, 69099, 73824, 74769, 76554, 77499, 80439, 81279, 87999, 89889, 93669]
set_option maxRecDepth 4096 in
private def listSurvB : List ℕ := [95454, 102174, 103119, 104064, 104904, 105849, 106899, 107844, 108789, 115299, 115404, 116349, 118239, 119079, 120024, 122019, 122964, 124749, 124854, 128529, 129474, 132414, 133254, 135249, 137139, 142704, 146589, 149424, 150369, 153099, 156039, 156879, 159819, 162654, 165489, 167379, 169269, 170214, 171054, 171999, 172104, 174939, 176829, 177774, 178719, 181449, 181554, 182499, 183444, 184389, 185229, 186174, 186279, 188169, 189954, 190899, 191004, 191949, 193839, 195624, 195729, 196674, 197619]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,0,26),(12,0,38),(15,0,10),(16,0,17),(4,0,137),(5,0,136),(8,0,22),(9,0,23),(10,0,8),(17,0,9),(13,0,135),(6,0,137),(14,0,44),(18,0,23),(19,0,9),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,34,19),(12,36,15),(15,7,18),(16,6,26),(4,3,182),(5,129,55),(8,44,74),(9,37,67),(10,60,70),(17,58,69),(13,250,175),(6,118,11),(14,127,185),(18,182,212),(19,2,13),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,18,12),(12,1,62),(15,12,28),(16,9,35),(4,6,227),(5,2,227),(8,88,126),(9,73,111),(10,120,134),(17,115,129),(13,246,217),(6,69,52),(14,2,75),(18,112,150),(19,5,18),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,31,33),(12,33,37),(15,137,1),(16,70,100),(4,92,100),(5,202,209),(8,9,55),(9,104,18),(10,33,49),(17,26,42),(13,20,28),(7,0,21),(14,58,145),(18,219,10),(19,232,248),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,16,26),(12,0,14),(15,143,10),(16,75,109),(4,93,145),(5,75,128),(8,53,107),(9,8,62),(10,93,111),(17,84,102),(13,17,69),(7,58,43),(14,186,35),(18,149,199),(19,235,251),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,21,40),(12,40,68),(15,30,54),(16,24,65),(4,12,113),(5,132,232),(8,88,16),(9,50,111),(10,20,42),(17,7,29),(13,240,87),(6,88,9),(14,132,248),(18,156,215),(19,12,33),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,6,33),(12,6,45),(15,36,62),(16,30,74),(4,15,158),(5,9,151),(8,0,68),(9,87,23),(10,80,104),(17,65,89),(13,238,127),(6,38,51),(14,7,137),(18,86,152),(19,14,37),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,39,26),(12,41,22),(15,41,72),(16,33,83),(4,18,203),(5,134,71),(8,44,120),(9,123,67),(10,0,27),(17,121,9),(13,234,169),(6,157,92),(14,134,27),(18,16,90),(19,17,42),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,9,5),(12,10,4),(15,47,98),(16,123,205),(4,117,97),(5,87,68),(8,97,94),(9,109,106),(10,133,38),(17,97,2),(13,245,225),(7,62,83),(14,198,191),(18,209,79),(19,7,47),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,29,26),(12,13,9),(15,82,133),(16,68,151),(4,34,19),(5,18,1),(8,88,83),(9,115,111),(10,0,46),(17,103,9),(13,218,203),(6,146,47),(14,16,9),(18,33,157),(19,34,75),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,14,19),(12,50,58),(15,88,142),(16,72,161),(4,36,65),(5,144,172),(8,0,3),(9,19,23),(10,60,108),(17,20,69),(13,216,243),(6,96,89),(14,144,152),(18,216,95),(19,36,81),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,32,5),(12,51,12),(15,100,6),(16,81,179),(4,42,155),(5,146,11),(8,88,108),(9,91,111),(10,40,94),(17,135,49),(13,210,73),(6,165,4),(14,146,183),(18,76,222),(19,41,90),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,45,26),(12,13,57),(15,71,133),(16,142,244),(4,128,28),(5,94,245),(8,9,35),(9,124,18),(10,93,9),(17,46,102),(13,236,136),(7,48,81),(14,202,1),(18,183,82),(19,16,68),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,30,19),(12,50,34),(15,77,142),(16,147,1),(4,129,73),(5,219,164),(8,53,87),(9,28,62),(10,13,71),(17,104,22),(13,233,177),(7,22,19),(14,78,143),(18,113,19),(19,19,71),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,20,26),(12,56,65),(15,124,40),(16,102,218),(4,51,86),(5,153,187),(8,0,49),(9,105,23),(10,0,64),(17,85,9),(13,202,235),(6,134,3),(14,151,245),(18,50,224),(19,50,109),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,4,19),(12,21,42),(15,129,50),(16,105,227),(4,54,131),(5,26,107),(8,44,102),(9,9,67),(10,60,127),(17,1,69),(13,198,25),(6,85,44),(14,26,135),(18,232,162),(19,53,114),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,2,33),(12,20,64),(15,105,32),(16,171,49),(4,141,49),(5,99,8),(8,9,81),(9,78,18),(10,33,105),(17,111,42),(13,221,129),(7,66,39),(14,210,95),(18,17,211),(19,31,95),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,22,5),(12,23,69),(15,141,67),(16,116,247),(4,58,223),(5,30,193),(8,0,71),(9,83,23),(10,40,112),(17,116,49),(13,194,107),(6,154,127),(14,28,165),(18,93,37),(19,58,123),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,38,5),(12,23,47),(15,130,67),(16,190,88),(4,152,232),(5,106,185),(8,53,23),(9,92,62),(10,133,76),(17,59,2),(13,212,40),(7,52,37),(14,214,157),(18,243,214),(19,40,116),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,23,47),(12,60,24),(15,135,76),(16,195,97),(4,153,25),(5,231,104),(8,97,75),(9,128,106),(10,53,138),(17,117,62),(13,209,81),(7,26,59),(14,90,47),(18,173,151),(19,43,119),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,46,47),(12,31,32),(15,34,138),(16,153,71),(4,78,83),(5,38,47),(8,88,89),(9,110,111),(10,100,54),(17,15,109),(13,174,181),(6,93,124),(14,38,39),(18,40,42),(19,77,162),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,10,19),(12,63,7),(15,5,111),(16,214,136),(4,164,208),(5,238,29),(8,9,17),(9,10,18),(10,13,109),(17,66,22),(13,200,244),(7,12,57),(14,94,109),(18,147,154),(19,52,140),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,0,26),(12,0,38),(15,52,10),(16,168,101),(4,84,221),(5,168,52),(8,88,110),(9,88,111),(10,0,102),(17,47,9),(13,168,51),(6,112,81),(14,168,212),(18,84,107),(19,84,177),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,18,12),(12,1,62),(15,63,28),(16,177,119),(4,90,59),(5,170,143),(8,44,82),(9,29,67),(10,120,87),(17,21,129),(13,162,133),(6,13,164),(14,170,243),(18,196,234),(19,89,186),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,3,47),(12,3,67),(15,64,45),(16,10,232),(4,188,160),(5,250,221),(8,53,4),(9,112,62),(10,53,36),(17,79,62),(13,176,148),(7,16,13),(14,106,13),(18,207,34),(19,76,188),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,11,40),(12,11,52),(15,122,116),(16,225,215),(4,114,11),(5,182,83),(8,88,70),(9,129,111),(10,20,14),(17,35,29),(13,138,37),(6,21,76),(14,182,147),(18,4,114),(19,113,234),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,14,19),(12,50,58),(15,140,142),(16,240,245),(4,120,149),(5,60,88),(8,88,91),(9,107,111),(10,60,62),(17,67,69),(13,132,159),(6,40,33),(14,60,68),(18,48,179),(19,120,249),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,48,12),(12,16,35),(15,146,150),(16,246,2),(4,123,194),(5,189,7),(8,0,12),(9,11,23),(10,120,124),(17,125,129),(13,130,199),(6,158,75),(14,187,209),(18,230,116),(19,122,1),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,30,19),(12,50,34),(15,127,142),(16,63,85),(4,213,157),(5,135,80),(8,9,43),(9,116,18),(10,13,25),(17,11,22),(13,149,93),(7,78,75),(14,246,59),(18,197,103),(19,103,239),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,4,19),(12,21,42),(15,26,50),(16,21,59),(4,138,215),(5,194,23),(8,0,58),(9,97,23),(10,60,81),(17,48,69),(13,114,193),(6,29,156),(14,194,51),(18,64,246),(19,137,30),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,17,40),(12,53,17),(15,152,23),(16,82,124),(4,224,88),(5,142,5),(8,53,117),(9,130,62),(10,113,136),(17,99,122),(13,140,4),(7,64,73),(14,250,121),(18,171,106),(19,112,8),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,41,40),(12,26,25),(15,51,84),(16,42,98),(4,147,146),(5,201,199),(8,44,130),(9,113,67),(10,20,50),(17,138,29),(13,106,103),(6,166,155),(14,199,113),(18,38,248),(19,146,49),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,43,19),(12,63,29),(15,68,111),(16,56,127),(4,154,31),(5,78,205),(8,44,21),(9,89,67),(10,60,99),(17,30,69),(13,98,227),(6,18,111),(14,76,33),(18,81,61),(19,154,63),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,46,47),(12,31,32),(15,85,138),(16,69,155),(4,162,167),(5,206,215),(8,44,45),(9,66,67),(10,100,7),(17,61,109),(13,90,97),(6,37,68),(14,206,207),(18,124,126),(19,161,78),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,15,33),(12,33,59),(15,97,1),(16,80,175),(4,166,7),(5,210,49),(8,0,15),(9,7,23),(10,80,132),(17,36,89),(13,86,179),(6,106,151),(14,208,237),(18,237,1),(19,166,87),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,34,19),(12,36,15),(15,109,18),(16,90,194),(4,171,98),(5,213,139),(8,88,118),(9,81,111),(10,60,117),(17,12,69),(13,82,7),(6,6,67),(14,211,17),(18,98,128),(19,170,97),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,18,12),(12,1,62),(15,114,28),(16,93,203),(4,174,143),(5,86,59),(8,0,38),(9,117,23),(10,120,41),(17,68,129),(13,78,49),(6,125,108),(14,86,159),(18,28,66),(19,173,102),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,31,33),(12,33,37),(15,86,1),(16,154,16),(4,8,16),(5,34,41),(8,53,99),(9,16,62),(10,33,96),(17,119,42),(13,104,112),(7,28,49),(14,142,229),(18,135,178),(19,148,80),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,16,26),(12,0,14),(15,91,10),(16,159,25),(4,9,61),(5,159,212),(8,97,19),(9,52,106),(10,93,18),(17,37,102),(13,101,153),(7,2,71),(14,18,119),(18,65,115),(19,151,83),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,36,47),(12,3,19),(15,126,45),(16,104,223),(4,178,235),(5,90,145),(8,88,8),(9,57,111),(10,100,26),(17,43,109),(13,74,131),(6,26,23),(14,88,189),(18,141,193),(19,178,111),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,39,26),(12,41,22),(15,144,72),(16,117,251),(4,186,119),(5,218,155),(8,88,32),(9,35,111),(10,0,74),(17,75,9),(13,66,1),(6,45,148),(14,218,111),(18,184,6),(19,185,126),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,8,12),(12,43,49),(15,2,89),(16,128,19),(4,190,211),(5,222,241),(8,44,2),(9,108,67),(10,120,59),(17,50,129),(13,62,83),(6,114,63),(14,220,141),(18,45,133),(19,190,135),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,42,5),(12,10,28),(15,8,98),(16,132,29),(4,192,5),(5,96,160),(8,88,54),(9,12,111),(10,40,122),(17,107,49),(13,60,123),(6,64,105),(14,96,32),(18,228,71),(19,192,141),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,27,47),(12,46,5),(15,14,106),(16,138,38),(4,195,50),(5,225,79),(8,0,106),(9,49,23),(10,100,44),(17,25,109),(13,58,163),(6,14,147),(14,223,173),(18,158,8),(19,194,145),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,9,5),(12,10,4),(15,149,98),(16,207,121),(4,33,13),(5,171,152),(8,9,6),(9,21,18),(10,133,85),(17,51,2),(13,77,57),(7,6,27),(14,30,23),(18,125,247),(19,175,131),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,29,26),(12,13,9),(15,31,133),(16,152,67),(4,202,187),(5,102,85),(8,0,127),(9,27,23),(10,0,92),(17,56,9),(13,50,35),(6,34,103),(14,100,93),(18,201,73),(19,202,159),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,14,19),(12,50,58),(15,37,142),(16,156,77),(4,204,233),(5,228,4),(8,44,47),(9,63,67),(10,60,15),(17,114,69),(13,48,75),(6,152,145),(14,228,236),(18,132,11),(19,204,165),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,48,12),(12,16,35),(15,43,150),(16,162,86),(4,207,26),(5,105,175),(8,88,100),(9,99,111),(10,120,77),(17,32,129),(13,46,115),(6,102,19),(14,103,125),(18,62,200),(19,206,169),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,32,5),(12,51,12),(15,48,6),(16,165,95),(4,210,71),(5,230,95),(8,0,20),(9,3,23),(10,40,1),(17,88,49),(13,42,157),(6,53,60),(14,230,15),(18,244,138),(19,209,174),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,45,26),(12,13,57),(15,20,133),(16,226,160),(4,44,196),(5,178,77),(8,53,79),(9,36,62),(10,93,56),(17,139,102),(13,68,220),(7,76,25),(14,34,85),(18,99,250),(19,184,152),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,30,19),(12,50,34),(15,25,142),(16,231,169),(4,45,241),(5,51,248),(8,97,131),(9,72,106),(10,13,118),(17,57,22),(13,65,9),(7,50,47),(14,162,227),(18,29,187),(19,187,155),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,1,40),(12,53,39),(15,60,23),(16,176,115),(4,214,163),(5,234,181),(8,88,121),(9,77,111),(10,20,126),(17,63,29),(13,38,239),(6,122,143),(14,232,45),(18,105,13),(19,214,183),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,20,26),(12,56,65),(15,73,40),(16,186,134),(4,219,2),(5,237,19),(8,44,93),(9,17,67),(10,0,110),(17,38,9),(13,34,67),(6,22,59),(14,235,77),(18,218,140),(19,218,193),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,17,40),(12,53,17),(15,49,23),(16,250,208),(4,56,172),(5,58,173),(8,9,73),(9,86,18),(10,113,89),(17,6,122),(13,56,172),(7,36,45),(14,166,37),(18,3,190),(19,196,176),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,2,33),(12,20,64),(15,55,32),(16,3,217),(4,57,217),(5,183,92),(8,53,125),(9,122,62),(10,33,11),(17,64,42),(13,53,213),(7,10,67),(14,42,179),(18,185,127),(19,199,179),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,22,5),(12,23,69),(15,90,67),(16,200,163),(4,226,139),(5,114,25),(8,44,115),(9,127,67),(10,40,19),(17,70,49),(13,26,191),(6,42,15),(14,112,249),(18,9,205),(19,226,207),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,7,47),(12,60,48),(15,96,76),(16,204,173),(4,228,185),(5,240,196),(8,88,34),(9,32,111),(10,100,82),(17,127,109),(13,24,231),(6,160,57),(14,240,140),(18,192,143),(19,228,213),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,25,33),(12,61,2),(15,107,94),(16,213,191),(4,234,23),(5,242,35),(8,44,7),(9,103,67),(10,80,67),(17,101,89),(13,18,61),(6,61,140),(14,242,171),(18,52,18),(19,233,222),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,23,47),(12,60,24),(15,83,76),(16,27,13),(4,69,193),(5,63,188),(8,9,119),(9,40,18),(10,53,45),(17,71,62),(13,41,165),(7,54,3),(14,174,131),(18,89,67),(19,211,203),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,43,19),(12,63,29),(15,119,111),(16,224,211),(4,238,115),(5,246,121),(8,0,109),(9,45,23),(10,60,52),(17,76,69),(13,14,143),(6,130,55),(14,244,201),(18,165,145),(19,238,231),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,28,12),(12,30,8),(15,125,120),(16,228,221),(4,240,161),(5,120,40),(8,44,28),(9,82,67),(10,120,115),(17,134,129),(13,12,183),(6,80,97),(14,120,92),(18,96,83),(19,240,237),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,13,5),(12,66,55),(15,131,128),(16,234,230),(4,243,206),(5,249,211),(8,88,80),(9,119,111),(10,40,37),(17,52,49),(13,10,223),(6,30,139),(14,247,233),(18,26,20),(19,242,241),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,46,47),(12,31,32),(15,136,138),(16,237,239),(4,246,251),(5,122,131),(8,0,1),(9,22,23),(10,100,101),(17,108,109),(13,6,13),(6,149,12),(14,122,123),(18,208,210),(19,245,246),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,10,19),(12,63,7),(15,108,111),(16,46,52),(4,80,124),(5,70,113),(8,53,61),(9,54,62),(10,13,16),(17,19,22),(13,32,76),(7,40,1),(14,178,193),(18,63,70),(19,220,224),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,44,12),(12,30,54),(15,113,120),(16,51,61),(4,81,169),(5,195,32),(8,97,113),(9,90,106),(10,73,78),(17,77,82),(13,29,117),(7,14,23),(14,54,83),(18,245,7),(19,223,227),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,15,33),(12,33,59),(15,148,1),(16,248,7),(4,250,91),(5,126,217),(8,88,103),(9,95,111),(10,80,86),(17,83,89),(13,2,95),(6,50,95),(14,124,153),(18,69,85),(19,250,3),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,36,47),(12,3,19),(15,24,45),(16,20,55),(4,10,67),(5,6,61),(8,44,96),(9,13,67),(10,100,119),(17,90,109),(13,242,47),(6,138,135),(14,4,105),(18,225,25),(19,10,27),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,3,47),(12,3,67),(15,13,45),(16,94,148),(4,104,76),(5,82,53),(8,97,48),(9,24,106),(10,53,83),(17,33,62),(13,8,232),(7,44,41),(14,190,97),(18,123,202),(19,244,20),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,37,40),(12,40,44),(15,17,54),(16,99,157),(4,105,121),(5,207,224),(8,9,101),(9,58,18),(10,113,5),(17,91,122),(13,5,21),(7,18,63),(14,66,239),(18,53,139),(19,247,23),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,8,12),(12,43,49),(15,53,89),(16,44,103),(4,22,43),(5,138,157),(8,0,90),(9,64,23),(10,120,12),(17,96,129),(13,230,251),(6,58,7),(14,136,57),(18,129,217),(19,22,51),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,42,5),(12,10,28),(15,59,98),(16,48,113),(4,24,89),(5,12,76),(8,44,10),(9,100,67),(10,40,75),(17,14,49),(13,228,39),(6,8,49),(14,12,200),(18,60,155),(19,24,57),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,27,47),(12,46,5),(15,65,106),(16,54,122),(4,27,134),(5,141,247),(8,88,62),(9,5,111),(10,100,137),(17,72,109),(13,226,79),(6,126,91),(14,139,89),(18,242,92),(19,26,61),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,11,40),(12,11,52),(15,70,116),(16,57,131),(4,30,179),(5,14,167),(8,0,114),(9,41,23),(10,20,61),(17,128,29),(13,222,121),(6,77,132),(14,14,231),(18,172,30),(19,29,66),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,24,12),(12,43,27),(15,42,89),(16,118,196),(4,116,52),(5,214,149),(8,53,41),(9,74,62),(10,73,116),(17,39,82),(13,248,184),(7,4,61),(14,70,49),(18,27,142),(19,4,44),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,48,12),(12,16,35),(15,95,150),(16,78,170),(4,39,110),(5,21,91),(8,44,56),(9,55,67),(10,120,30),(17,78,129),(13,214,31),(6,46,131),(14,19,41),(18,146,32),(19,38,85),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,1,40),(12,53,39),(15,112,23),(16,92,199),(4,46,247),(5,150,97),(8,44,77),(9,33,67),(10,20,79),(17,110,29),(13,206,155),(6,66,87),(14,148,213),(18,189,97),(19,46,99),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,35,33),(12,20,18),(15,118,32),(16,96,209),(4,48,41),(5,24,16),(8,88,128),(9,70,111),(10,80,2),(17,27,89),(13,204,195),(6,16,129),(14,24,104),(18,120,35),(19,48,105),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,17,40),(12,53,17),(15,101,23),(16,166,40),(4,140,4),(5,226,89),(8,97,29),(9,42,106),(10,113,43),(17,53,122),(13,224,88),(7,8,17),(14,82,205),(18,87,22),(19,28,92),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,7,47),(12,60,48),(15,147,76),(16,120,5),(4,60,17),(5,156,112),(8,44,122),(9,120,67),(10,100,35),(17,34,109),(13,192,147),(6,104,1),(14,156,56),(18,24,227),(19,60,129),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,41,40),(12,26,25),(15,153,84),(16,126,14),(4,63,62),(5,33,31),(8,88,42),(9,25,111),(10,20,97),(17,92,29),(13,190,187),(6,54,43),(14,31,197),(18,206,164),(19,62,133),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,25,33),(12,61,2),(15,4,94),(16,129,23),(4,66,107),(5,158,203),(8,0,95),(9,59,23),(10,80,21),(17,8,89),(13,186,229),(6,5,84),(14,158,87),(18,136,102),(19,65,138),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,43,19),(12,63,29),(15,16,111),(16,140,43),(4,70,199),(5,162,37),(8,88,65),(9,1,111),(10,60,6),(17,123,69),(13,182,59),(6,74,167),(14,160,117),(18,249,229),(19,70,147),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,28,12),(12,30,8),(15,22,120),(16,144,53),(4,72,245),(5,36,208),(8,0,116),(9,38,23),(10,120,68),(17,40,129),(13,180,99),(6,24,41),(14,36,8),(18,180,167),(19,72,153),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,13,5),(12,66,55),(15,29,128),(16,150,62),(4,75,38),(5,165,127),(8,44,36),(9,75,67),(10,40,130),(17,98,49),(13,178,139),(6,142,83),(14,163,149),(18,110,104),(19,74,157),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,44,12),(12,30,54),(15,11,120),(16,219,145),(4,165,1),(5,111,200),(8,53,69),(9,46,62),(10,73,31),(17,124,82),(13,197,33),(7,70,79),(14,222,251),(18,77,91),(19,55,143),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,15,33),(12,33,59),(15,46,1),(16,164,91),(4,82,175),(5,42,133),(8,44,59),(9,51,67),(10,80,39),(17,130,89),(13,170,11),(6,162,39),(14,40,69),(18,153,169),(19,82,171),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,34,19),(12,36,15),(15,58,18),(16,174,110),(4,87,14),(5,45,223),(8,0,30),(9,125,23),(10,60,24),(17,105,69),(13,166,91),(6,62,123),(14,43,101),(18,14,44),(19,86,181),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,31,33),(12,33,37),(15,35,1),(16,238,184),(4,176,184),(5,118,125),(8,97,11),(9,60,106),(10,33,3),(17,73,42),(13,188,196),(7,56,77),(14,226,61),(18,51,94),(19,64,164),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,16,26),(12,0,14),(15,39,10),(16,243,193),(4,177,229),(5,243,44),(8,9,63),(9,96,18),(10,93,65),(17,131,102),(13,185,237),(7,30,15),(14,102,203),(18,233,31),(19,67,167),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,36,47),(12,3,19),(15,75,45),(16,188,139),(4,94,151),(5,174,229),(8,0,52),(9,101,23),(10,100,72),(17,136,109),(13,158,215),(6,82,79),(14,172,21),(18,57,109),(19,94,195),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,21,40),(12,40,68),(15,81,54),(16,192,149),(4,96,197),(5,48,148),(8,44,104),(9,6,67),(10,20,135),(17,54,29),(13,156,3),(6,32,121),(14,48,164),(18,240,47),(19,96,201),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,6,33),(12,6,45),(15,87,62),(16,198,158),(4,99,242),(5,177,67),(8,88,24),(9,43,111),(10,80,57),(17,112,89),(13,154,43),(6,150,163),(14,175,53),(18,170,236),(19,98,205),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,39,26),(12,41,22),(15,92,72),(16,201,167),(4,102,35),(5,50,239),(8,0,76),(9,79,23),(10,0,121),(17,28,9),(13,150,85),(6,101,36),(14,50,195),(18,100,174),(19,101,210),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,37,40),(12,40,44),(15,69,54),(16,15,241),(4,189,205),(5,123,140),(8,97,57),(9,14,106),(10,113,98),(17,137,122),(13,173,189),(7,74,35),(14,234,155),(18,137,223),(19,79,191),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,8,12),(12,43,49),(15,104,89),(16,212,187),(4,106,127),(5,54,73),(8,88,46),(9,20,111),(10,120,106),(17,3,129),(13,146,167),(6,2,119),(14,52,225),(18,213,49),(19,106,219),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,42,5),(12,10,28),(15,110,98),(16,216,197),(4,108,173),(5,180,244),(8,0,98),(9,56,23),(10,40,28),(17,60,49),(13,144,207),(6,120,161),(14,180,116),(18,144,239),(19,108,225),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,27,47),(12,46,5),(15,117,106),(16,222,206),(4,111,218),(5,57,163),(8,44,18),(9,93,67),(10,100,90),(17,118,109),(13,142,247),(6,70,35),(14,55,5),(18,74,176),(19,110,229),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,24,12),(12,43,27),(15,93,89),(16,34,28),(4,200,136),(5,130,65),(8,9,129),(9,30,18),(10,73,69),(17,86,82),(13,164,100),(7,60,33),(14,238,217),(18,111,226),(19,88,212),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,9,5),(12,10,4),(15,99,98),(16,39,37),(4,201,181),(5,3,236),(8,53,50),(9,65,62),(10,133,131),(17,4,2),(13,161,141),(7,34,55),(14,114,107),(18,41,163),(19,91,215),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,29,26),(12,13,9),(15,134,133),(16,236,235),(4,118,103),(5,186,169),(8,44,39),(9,71,67),(10,0,139),(17,10,9),(13,134,119),(6,90,159),(14,184,177),(18,117,241),(19,118,243),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,32,5),(12,51,12),(15,151,6),(16,249,11),(4,126,239),(5,62,179),(8,44,64),(9,47,67),(10,40,47),(17,41,49),(13,126,241),(6,109,116),(14,62,99),(18,160,54),(19,125,6),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,45,26),(12,13,57),(15,123,133),(16,58,76),(4,212,112),(5,10,161),(8,97,123),(9,80,106),(10,93,103),(17,93,102),(13,152,52),(7,20,53),(14,118,169),(18,15,166),(19,100,236),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,1,40),(12,53,39),(15,9,23),(16,8,31),(4,130,79),(5,66,13),(8,0,33),(9,121,23),(10,20,32),(17,16,29),(13,122,71),(6,10,31),(14,64,129),(18,21,181),(19,130,15),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,35,33),(12,20,18),(15,15,32),(16,12,41),(4,132,125),(5,192,184),(8,44,84),(9,26,67),(10,80,95),(17,74,89),(13,120,111),(6,128,73),(14,192,20),(18,204,119),(19,132,21),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,20,26),(12,56,65),(15,21,40),(16,18,50),(4,135,170),(5,69,103),(8,88,5),(9,61,111),(10,0,17),(17,132,9),(13,118,151),(6,78,115),(14,67,161),(18,134,56),(19,134,25),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,2,33),(12,20,64),(15,3,32),(16,87,133),(4,225,133),(5,15,176),(8,97,37),(9,34,106),(10,33,58),(17,17,42),(13,137,45),(7,38,11),(14,126,11),(18,101,43),(19,115,11),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,22,5),(12,23,69),(15,38,67),(16,32,79),(4,142,55),(5,198,109),(8,88,27),(9,39,111),(10,40,66),(17,23,49),(13,110,23),(6,98,71),(14,196,81),(18,177,121),(19,142,39),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,7,47),(12,60,48),(15,44,76),(16,36,89),(4,144,101),(5,72,28),(8,0,78),(9,76,23),(10,100,128),(17,80,109),(13,108,63),(6,48,113),(14,72,224),(18,108,59),(19,144,45),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,25,33),(12,61,2),(15,56,94),(16,45,107),(4,150,191),(5,74,119),(8,88,51),(9,15,111),(10,80,114),(17,55,89),(13,102,145),(6,117,28),(14,74,3),(18,220,186),(19,149,54),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,38,5),(12,23,47),(15,27,67),(16,106,172),(4,236,64),(5,22,101),(8,9,111),(9,48,18),(10,133,29),(17,106,2),(13,128,208),(7,24,9),(14,130,73),(18,75,46),(19,124,32),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,23,47),(12,60,24),(15,33,76),(16,111,181),(4,237,109),(5,147,20),(8,53,31),(9,84,62),(10,53,91),(17,24,62),(13,125,249),(7,82,31),(14,6,215),(18,5,235),(19,127,35),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,28,12),(12,30,8),(15,74,120),(16,60,137),(4,156,77),(5,204,124),(8,88,72),(9,126,111),(10,120,22),(17,87,129),(13,96,15),(6,136,153),(14,204,176),(18,12,251),(19,156,69),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,13,5),(12,66,55),(15,80,128),(16,66,146),(4,159,122),(5,81,43),(8,0,124),(9,31,23),(10,40,84),(17,5,49),(13,94,55),(6,86,27),(14,79,65),(18,194,188),(19,158,73),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,10,19),(12,63,7),(15,57,111),(16,130,220),(4,248,40),(5,154,197),(8,97,105),(9,98,106),(10,13,63),(17,113,22),(13,116,160),(7,68,29),(14,10,25),(18,231,238),(19,136,56),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,44,12),(12,30,54),(15,61,120),(16,135,229),(4,249,85),(5,27,116),(8,9,25),(9,2,18),(10,73,125),(17,31,82),(13,113,201),(7,42,51),(14,138,167),(18,161,175),(19,139,59),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,2),(2,0,9),(11,0,26),(12,0,38),(15,103,10),(16,84,185),(4,168,53),(5,84,220),(8,44,66),(9,44,67),(10,0,55),(17,94,9),(13,84,219),(6,56,25),(14,84,128),(18,168,191),(19,168,93),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,21,40),(12,40,68),(15,132,54),(16,108,233),(4,180,29),(5,216,64),(8,0,60),(9,94,23),(10,20,88),(17,100,29),(13,72,171),(6,144,65),(14,216,80),(18,72,131),(19,180,117),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,6,33),(12,6,45),(15,139,62),(16,114,242),(4,183,74),(5,93,235),(8,44,112),(9,131,67),(10,80,10),(17,18,89),(13,70,211),(6,94,107),(14,91,221),(18,2,68),(19,182,121),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,2),(2,6,5),(11,3,47),(12,3,67),(15,115,45),(16,178,64),(4,20,244),(5,166,137),(8,9,92),(9,68,18),(10,53,129),(17,126,62),(13,92,64),(7,72,69),(14,22,181),(18,39,118),(19,160,104),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,37,40),(12,40,44),(15,121,54),(16,183,73),(4,21,37),(5,39,56),(8,53,13),(9,102,62),(10,113,51),(17,44,122),(13,89,105),(7,46,7),(14,150,71),(18,221,55),(19,163,107),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,11,40),(12,11,52),(15,19,116),(16,141,47),(4,198,95),(5,98,251),(8,44,26),(9,85,67),(10,20,107),(17,81,29),(13,54,205),(6,133,20),(14,98,63),(18,88,198),(19,197,150),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,2),(2,10,7),(11,24,12),(12,43,27),(15,145,89),(16,202,112),(4,32,220),(5,46,233),(8,97,85),(9,118,106),(10,73,23),(17,133,82),(13,80,16),(7,32,5),(14,154,133),(18,195,58),(19,172,128),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,2),(2,2,3),(11,35,33),(12,20,18),(15,66,32),(16,180,125),(4,216,209),(5,108,100),(8,0,40),(9,114,23),(10,80,48),(17,120,89),(13,36,27),(6,72,17),(14,108,188),(18,36,203),(19,216,189),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,2),(2,12,1),(11,4,19),(12,21,42),(15,78,50),(16,189,143),(4,222,47),(5,110,191),(8,88,14),(9,53,111),(10,60,34),(17,95,69),(13,30,109),(6,141,100),(14,110,219),(18,148,78),(19,221,198),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,2),(2,4,11),(11,41,40),(12,26,25),(15,102,84),(16,210,182),(4,231,230),(5,117,115),(8,0,86),(9,69,23),(10,20,4),(17,45,29),(13,22,19),(6,110,99),(14,115,29),(18,122,80),(19,230,217),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,2),(2,8,13),(11,38,5),(12,23,47),(15,79,67),(16,22,4),(4,68,148),(5,190,17),(8,97,67),(9,4,106),(10,133,123),(17,13,2),(13,44,124),(7,80,65),(14,46,241),(18,159,130),(19,208,200),(20,0,122),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route21 (q : ℕ) (hq : q % 9450 ∈ ([114, 954, 1899, 2004, 2949, 3894, 4839, 5679, 6624, 6729, 7674, 8619] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 198450 ∈ listSurvA ∨ q % 198450 ∈ listSurvB := by
  have hfin : ∀ r0 ∈ ([114, 954, 1899, 2004, 2949, 3894, 4839, 5679, 6624, 6729, 7674, 8619] : List ℕ), ∀ j : Fin 21,
      r0 + 9450 * j.val ∈ list21 ∨ r0 + 9450 * j.val ∈ listSurvA ∨ r0 + 9450 * j.val ∈ listSurvB := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 21, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 21) = q % 198450 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([114, 954, 1899, 2004, 6729, 10404, 11349, 11454, 12399, 13344, 14289, 15129, 18069, 20904, 21849, 24579, 26574, 27519, 28464, 30354, 31299, 32244, 34974, 35079, 36969, 38754, 39699, 39804, 40749, 41694, 42639, 44424, 44529, 45474, 46419, 48204, 49149, 49254, 52089, 52929, 53979, 54924, 55869, 58599, 58704, 59649, 61539, 62379, 63324, 64374, 65319, 67104, 68049, 69099, 73824, 74769, 76554, 77499, 80439, 81279, 87999, 89889, 93669] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([95454, 102174, 103119, 104064, 104904, 105849, 106899, 107844, 108789, 115299, 115404, 116349, 118239, 119079, 120024, 122019, 122964, 124749, 124854, 128529, 129474, 132414, 133254, 135249, 137139, 142704, 146589, 149424, 150369, 153099, 156039, 156879, 159819, 162654, 165489, 167379, 169269, 170214, 171054, 171999, 172104, 174939, 176829, 177774, 178719, 181449, 181554, 182499, 183444, 184389, 185229, 186174, 186279, 188169, 189954, 190899, 191004, 191949, 193839, 195624, 195729, 196674, 197619] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hA hB q _ hq
  have hq' : q % 9450 ∈ ([114, 954, 1899, 2004, 2949, 3894, 4839, 5679, 6624, 6729, 7674, 8619] : List ℕ) := hq
  have bound : 21 ≤ 2 ^ (3240 * q + 545) :=
    le_trans (by decide : 21 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route21 q hq' with h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact hA q h
  · exact hB q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
