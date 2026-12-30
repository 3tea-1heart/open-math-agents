import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 545 on 9 classes mod 9450.
   Unconditionally proves 101/189 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (0 finite column-22 checks), H2 (0 finite column-23 checks), and H3 (0 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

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
private def orb2 : Orbit := (10693908225, 4517974399, [
  (1895,3778369382,0), (2520,10628779099,1), (4415,6833771732,1), (5040,6045675574,1), (6935,9889174082,1), (7560,1462572049,0), 
  (9455,2250668207,1), (10080,7573376749,0), (11975,5306070557,0), (12600,2990273224,0), (14495,8361472907,1), (15120,9101077924,1), 
  (17015,722967032,1), (17640,4517974399,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 11830185349, [
  (22680,3580599004,0), (45360,14580047464,0), (68040,6330461119,0), (90720,17329909579,0), (97655,12267983537,0), (113400,9080323234,1), 
  (136080,830736889,0), (158760,11830185349,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (97987168125, 75330278621, [
  (37800,20789272871,1), (158135,30758331028,1), (328235,55021820278,1), (378000,19856061746,0), (498335,79285309528,1), (510300,24936877871,1), 
  (548100,68383040246,0), (630635,65494522903,1), (668435,5561630653,1), (680400,73463856371,0), (718200,18922850621,1), (850500,24003666746,0), 
  (888300,67449829121,1), (970835,16034333278,0), (1058400,17989639496,0), (1140935,40297822528,1), (1178735,78352098403,0), (1228500,66516617996,1), 
  (1348835,4628419528,0), (1360800,71597434121,0), (1398600,17056428371,1), (1518935,28891908778,1), (1701000,70664222996,1), (1738800,16123217246,0), 
  (1991435,63628100653,1), (2029235,3695208403,1), (2079000,15190006121,1), (2249100,63716984621,0), (2369435,52222186903,0), (2381400,68797800746,0), 
  (2419200,14256794996,0), (2671835,62694889528,1), (2709635,2761997278,0), (2759400,13323583871,0), (2841935,86958378778,1), (2891700,18404399996,1), 
  (2929500,61850562371,1), (3012035,13234699903,1), (3049835,51288975778,0), (3182135,37498189153,1), (3219935,75552465028,1), (3390035,1828786153,0), 
  (3522335,86025167653,1), (3560135,26092275403,1), (3730235,50355764653,0), (3900335,74619253903,1), (3912300,15604766621,1), (3950100,59050928996,1), 
  (4082400,64131745121,0), (4240535,25159064278,1), (4252500,14671555496,1), (4372835,11368277653,0), (4460400,8657528246,1), (4592700,13738344371,1), 
  (4750835,97949532028,0), (4762800,62265322871,0), (4883135,84158745403,1), (4920935,24225853153,1), (4970700,56251295621,1), (5103000,61332111746,1), 
  (5223335,34698555778,0), (5310900,55318084496,0), (5431235,97016320903,0), (5443200,60398900621,1), (5481000,5857894871,0), (5651100,54384873371,1), 
  (5771435,47556131278,1), (5941535,71819620528,1), (5953500,10005499871,0), (5991300,53451662246,0), (6073835,58028833903,1), (6161400,3991472621,1), 
  (6281735,22359430903,1), (6451835,46622920153,1), (6501600,3058261496,0), (6621935,70886409403,1), (6792035,95149898653,1), (6841800,2125050371,1), 
  (6924335,81359112028,1), (6962135,21426219778,0), (7132235,45689709028,1), (7182000,1191839246,1), (7314300,6272655371,1), (7352100,49718817746,1), 
  (7434635,56162411653,0), (7522200,258628121,1), (7642535,20493008653,0), (7774835,6702222028,1), (7812635,44756497903,0), (8032500,47852395496,0), 
  (8115035,55229200528,0), (8202600,96379373996,0), (8285135,79492689778,1), (8493035,43823286778,1), (8505000,52000000496,0), (8542800,95446162871,1), 
  (8625335,30032500153,0), (8712900,45985973246,1), (8795435,54295989403,0), (9003335,18626586403,0), (9015300,1606599746,1), (9053100,45052762121,0), 
  (9135635,4835799778,0), (9173435,42890075653,0), (9185400,50133578246,1), (9223200,93579740621,0), (9355500,673388621,0), (9393300,44119550996,0), 
  (9683735,17693375278,1), (9695700,97727345621,1), (9733500,43186339871,1), (9816035,3902588653,1), (9853835,41956864528,0), (9865800,48267155996,1), 
  (10035900,96794134496,0), (10206000,47333944871,1), (10326335,76693056403,1), (10496435,2969377528,0), (10534235,41023653403,1), (10546200,46400733746,0), 
  (10584000,89846896121,0), (10666535,27232866778,1), (10704335,65287142653,0), (10716300,94927712246,1), (10836635,51496356028,1), (10886400,45467522621,0), 
  (10924200,88913684996,1), (11044535,15826953028,1), (11056500,93994501121,1), (11094300,39453495371,1), (11264400,87980473871,0), (11396700,93061289996,0), 
  (11434500,38520284246,1), (11554835,88617420778,0), (11566800,43601100371,1), (11604600,87047262746,0), (11724935,14893741903,1), (11895035,39157231153,0), 
  (11907000,42667889246,0), (12065135,63420720403,0), (12114900,36653861996,1), (12247200,41734678121,0), (12367535,73893423028,1), (12405335,13960530778,0), 
  (12417300,90261656621,0), (12537635,169744153,1), (12587400,40801466996,1), (12625200,84247629371,1), (12745535,62487509278,0), (12877835,48696722653,1), 
  (12965400,83314418246,0), (13047935,72960211903,1), (13085735,13027319653,1), (13135500,33854228621,0), (13255835,37290808903,1), (13305600,82381207121,1), 
  (13596035,85817787403,0), (13608000,38001833621,1), (13815900,31987806371,1), (13898435,96290490028,1), (13936235,36357597778,1), (13986000,80514784871,0), 
  (14068535,22566811153,1), (14106335,60621087028,0), (14276435,84884576278,0), (14288400,36135411371,1), (14578835,95357278903,1), (14616635,35424386653,1), 
  (14666400,78648362621,0), (14836500,29188172996,1), (14919035,45897089278,0), (15006600,77715151496,0), (15089135,70160578528,1), (15138900,82795967621,0), 
  (15346800,76781940371,0), (15429335,20700388903,1), (15637235,83018154028,0), (15649200,32402566871,1), (15687000,75848729246,1), (15769535,69227367403,1), 
  (16027200,74915518121,1), (16159500,79996334246,1), (16197300,25455328496,1), (16279835,44030667028,1), (16367400,73982306996,0), (16449935,68294156278,1), 
  (16499700,79063123121,0), (16537500,24522117371,0), (16620035,92557645528,0), (16657835,32624753278,0), (16790135,18833966653,1), (16827935,56888242528,1), 
  (17010000,28669722371,0), (17168135,7428052903,0), (17300435,91624434403,0), (17338235,31691542153,0), (17350200,27736511246,0), (17470535,17900755528,1), 
  (17508335,55955031403,0), (17558100,21722483996,0), (17678435,80218520653,1), (17860500,75330278621,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (97987168125, 26951114378, [
  (120335,87737426479,0), (132300,16789482128,1), (252635,17331831604,0), (302400,87713527628,1), (340200,70812037253,1), (422735,52793854354,1), 
  (460535,60674303854,1), (592835,88255877104,1), (642600,33587282378,1), (680400,16685792003,1), (762935,25730731729,0), (850500,87609837503,1), 
  (970835,69073203979,0), (1103135,96654777229,0), (1190700,33483592253,1), (1311035,42010081354,1), (1323000,23321960003,0), (1493100,94246005503,0), 
  (1651235,14946958729,0), (1663200,67182882878,1), (1833300,40119760253,0), (2041200,94142315378,1), (2123735,15465409354,1), (2293835,50927432104,1), 
  (2343600,56917560503,1), (2381400,40016070128,0), (2513700,29854437878,1), (2551500,12952947503,1), (2671835,31744758979,1), (2683800,2791315253,1), 
  (2721600,83876993003,0), (2804135,59326332229,0), (2974235,94788354979,1), (3024000,46652238128,0), (3314435,67725232354,0), (3352235,75605681854,0), 
  (3364200,90513161003,0), (3522335,13080536479,1), (3534300,63450038378,1), (3654635,40662109729,1), (3704400,36386915753,1), (3824735,76124132479,0), 
  (3874500,9323793128,1), (4032635,21479436604,1), (4044600,80247838628,1), (4164935,49061009854,1), (4214700,53184716003,1), (4252500,36283225628,0), 
  (4335035,84523032604,1), (4505135,21997887229,0), (4592700,80144148503,0), (4675235,57459909979,1), (4845335,92921932729,0), (4932900,26017903253,1), 
  (5015435,30396787354,1), (5053235,38277236854,1), (5103000,96941948753,1), (5223335,73739259604,1), (5235300,86780316503,1), (5273100,69878826128,1), 
  (5405400,59717193878,0), (5443200,42815703503,0), (5563535,46676136979,0), (5575500,32654071253,0), (5695835,74257710229,0), (5733635,82138159729,1), 
  (5783400,86676626378,0), (5953500,59613503753,0), (6073835,55075037104,1), (6085800,49451871503,1), (6123600,32550381128,0), (6293700,5487258503,1), 
  (6376235,20131464979,1), (6414035,28011914479,1), (6426000,93312794378,0), (6584135,63473937229,1), (6804000,22285058753,0), (6924335,36410814604,1), 
  (6936300,12123426503,0), (7056635,63992387854,0), (7144200,66145981628,1), (7396835,36929265229,0), (7434635,44809714729,1), (7446600,28921226753,1), 
  (7604735,80271737479,1), (7616700,1858104128,1), (7786800,72782149628,0), (7824600,55880659253,0), (7907135,45328165354,0), (7956900,45719027003,0), 
  (8285135,26145492229,0), (8505000,45615336878,0), (8587535,89189088229,0), (8625335,97069537729,0), (8637300,35453704628,1), (8675100,18552214253,1), 
  (8977500,79314627503,1), (9097835,97587988354,0), (9185400,35350014503,0), (9267935,35062842979,0), (9317700,25188382253,0), (9355500,8286891878,1), 
  (9487800,96112427753,1), (9657900,69049305128,0), (9778235,43461743104,1), (9828000,41986182503,0), (9948335,78923765854,0), (10156235,24279069979,1), 
  (10326335,59741092729,0), (10376100,41882492378,1), (10458635,87322665979,1), (10508400,31720860128,0), (10628735,24797520604,1), (10666535,32677970104,0), 
  (10678500,4657737503,0), (10798835,60259543354,0), (10836635,68139992854,0), (10886400,58680292628,0), (10968935,95721566104,0), (11006735,5614847479,1), 
  (11018700,48518660378,0), (11056500,31617170003,1), (11176835,41076870229,1), (11226600,4554047378,1), (11517035,14013747604,0), (11529000,65316460628,0), 
  (11649335,41595320854,1), (11819435,77057343604,1), (11857235,84937793104,0), (11869200,11190215378,1), (11907000,92275893128,0), (11989535,14532198229,0), 
  (12027335,22412647729,0), (12329735,85456243729,0), (12367535,93336693229,1), (12379500,27988015628,1), (12499835,22931098354,0), (12587400,82010570753,0), 
  (12669935,58393121104,0), (12840035,93855143854,1), (12877835,3748425229,1), (13059900,17722693253,0), (13230000,88646738753,0), (13350335,4266875854,0), 
  (13388135,12147325354,1), (13437900,44682125753,1), (13520435,39728898604,1), (13608000,17619003128,0), (13690535,75190921354,1), (13728335,83071370854,0), 
  (13740300,7457370878,0), (13778100,88543048628,0), (13910400,78381416378,1), (13948200,61479926003,0), (14030735,48127798729,0), (14080500,51318293753,1), 
  (14200835,83589821479,0), (14238635,91470270979,0), (14250600,24255171128,0), (14288400,7353680753,0), (14420700,95179216628,0), (14458500,78277726253,0), 
  (14541035,56526698854,1), (14590800,68116094003,0), (14628600,51214603628,0), (14760900,41052971378,1), (14881235,29463576229,0), (14931000,13989848753,1), 
  (15051335,64925598979,1), (15101100,84913894253,1), (15138900,68012403878,0), (15221435,2400453604,1), (15259235,10280903104,0), (15271200,57850771628,1), 
  (15561635,73324499104,0), (15769535,18679803229,1), (16071935,81723399229,0), (16109735,89603848729,1), (16121700,20522326628,1), (16242035,19198253854,1), 
  (16499700,47481759128,0), (16620035,15580729,0), (16632000,37320126878,1), (16752335,27597153979,1), (16790135,35477603479,1), (16922435,63059176729,1), 
  (16972200,81181049753,0), (17010000,64279559378,0), (17092535,534031354,0), (17130335,8414480854,1), (17142300,54117927128,0), (17180100,37216436753,1), 
  (17262635,35996054104,1), (17312400,27054804503,1), (17432735,71458076854,1), (17470535,79338526354,1), (17482500,97978850003,0), (17602835,8932931479,1), 
  (17640635,16813380979,1), (17652600,70915727378,1), (17772935,44394954229,1), (17860500,26951114378,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (141537020625, 47171839426, [
  (25835,130233003893,1), (56700,83567073301,0), (94500,60651555676,0), (113400,119962307176,0), (158135,54746592893,0), (177035,84401968643,0), 
  (195935,114057344393,1), (207900,133442023426,1), (214835,2175699518,1), (226800,51215754301,0), (271535,91141826768,0), (283500,87610988176,1), 
  (302400,5384719051,1), (309335,8915557643,0), (340200,124006222051,0), (347135,68226309143,1), (366035,97881684893,1), (396900,18864435301,0), 
  (415800,78175186801,0), (434700,137485938301,1), (460535,104621543018,1), (472500,114570420676,1), (498335,22395273893,1), (536135,81706025393,1), 
  (567000,128050136926,0), (573935,141016776893,0), (592835,29135132018,1), (604800,105134619301,1), (630635,88445883518,1), (649535,118101259268,0), 
  (661500,141529853176,1), (668435,6219614393,0), (687335,35874990143,0), (699300,118614335551,0), (718200,36388066426,1), (756000,13472548801,0), 
  (793800,132094051801,0), (819635,101925599768,0), (838535,131580975518,1), (857435,19699330643,0), (888300,4036747426,1), (933035,138320833643,0), 
  (945000,40431981301,1), (951935,26439188768,1), (970835,56094564518,1), (1008635,115405316018,0), (1039500,53911697551,0), (1046435,33179046893,0), 
  (1096200,90306931426,0), (1122035,10263529268,1), (1152900,126702165301,1), (1159835,69574280768,0), (1197635,128885032268,1), (1216535,17003387393,1), 
  (1228500,80871130051,1), (1266300,57955612426,0), (1323000,94350846301,1), (1348835,83053997018,1), (1379700,130746080176,1), (1386635,827727893,0), 
  (1436400,25604293426,0), (1443335,89793855143,0), (1455300,84915044926,1), (1474200,2688775801,0), (1481135,7567586018,1), (1512000,121310278801,0), 
  (1606500,134789995051,1), (1613435,73618195643,0), (1625400,52563725926,1), (1632335,103273571393,0), (1663200,29648208301,1), (1670135,21047302268,0), 
  (1689035,50702678018,0), (1707935,80358053768,1), (1719900,66043442176,1), (1726835,110013429518,1), (1738800,125354193676,1), (1757700,43127924551,0), 
  (1814400,79523158426,1), (1821335,116753287643,0), (1833300,138833909926,0), (1890000,33692123176,1), (1896935,93837770018,0), (1915835,123493145768,1), 
  (1946700,70087357051,0), (1984500,47171839426,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (141537020625, 17366689051, [
  (6935,109264556393,1), (75600,113072674426,1), (82535,86349038768,1), (101435,116004414518,0), (113400,90157156801,0), (132300,7930887676,0), 
  (158135,63433521143,0), (170100,126552390676,1), (177035,93088896893,0), (195935,122744272643,0), (214835,10862627768,0), (252635,70173379268,0), 
  (271535,99828755018,1), (283500,57805837801,0), (302400,117116589301,0), (309335,17602485893,1), (359100,11974802551,0), (378000,71285554051,0), 
  (384935,136223988893,1), (403835,24342344018,0), (434700,107680787926,0), (453600,25454518801,1), (460535,113308471268,1), (472500,84765270301,1), 
  (479435,1426826393,0), (498335,31082202143,1), (529200,121160504176,1), (555035,120048329393,0), (567000,98244986551,1), (585900,16018717426,0), 
  (592835,37822060268,0), (611735,67477436018,0), (642600,52413951301,1), (687335,44561918393,0), (706235,74217294143,1), (725135,103872669893,1), 
  (744035,133528045643,1), (762935,21646400768,1), (774900,42978149926,1), (812700,20062632301,0), (831600,79373383801,1), (838535,140267903768,1), 
  (857435,28386258893,1), (869400,56457866176,1), (876335,58041634643,0), (888300,115768617676,0), (895235,87697010393,1), (907200,33542348551,0), 
  (914135,117352386143,1), (926100,92853100051,0), (945000,10626830926,1), (951935,35126117018,0), (982800,129248333926,1), (1027535,12210599393,0), 
  (1046435,41865975143,1), (1096200,60501781051,0), (1103135,130832102393,0), (1115100,119812532551,0), (1134000,37586263426,1), (1140935,48605833268,1), 
  (1152900,96897014926,1), (1159835,78261209018,0), (1190700,73981497301,0), (1209600,133292248801,0), (1247400,110376731176,1), (1254335,85001067143,1), 
  (1266300,28150462051,0), (1273235,114656442893,1), (1285200,87461213551,1), (1323000,64545695926,0), (1329935,62085549518,1), (1341900,123856447426,1), 
  (1348835,91740925268,0), (1360800,41630178301,0), (1386635,9514656143,0), (1417500,78025412176,1), (1455300,55109894551,0), (1462235,128136159143,0), 
  (1474200,114420646051,1), (1481135,16254514268,0), (1493100,32194376926,1), (1500035,45909890018,1), (1518935,75565265768,0), (1537835,105220641518,0), 
  (1549800,68589610801,1), (1556735,134876017268,0), (1568700,127900362301,0), (1587600,45674093176,1), (1594535,52649748143,0), (1613435,82305123893,0), 
  (1625400,22758575551,1), (1651235,78854768,1), (1663200,141380078551,0), (1670135,29734230518,1), (1682100,59153809426,1), (1701000,118464560926,0), 
  (1707935,89044982018,0), (1719900,36238291801,1), (1726835,118700357768,0), (1738800,95549043301,1), (1757700,13322774176,1), (1776600,72633525676,0), 
  (1783535,66129464393,0), (1795500,131944277176,0), (1840235,13558571018,1), (1852200,26802490426,0), (1859135,43213946768,1), (1871100,86113241926,1), 
  (1878035,72869322518,1), (1890000,3886972801,0), (1896935,102524698268,1), (1915835,132180074018,1), (1946700,40282206676,0), (1953635,49953804893,1), 
  (1965600,99592958176,0), (1984500,17366689051,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (293961504375, 215942555767, [
  (177035,290671580756,0), (290435,136380674756,0), (687335,184285512506,1), (1197635,77899444256,1), (1311035,217570042631,0), (1707935,265474880381,0), 
  (1821335,111183974381,1), (2728535,52702743881,1), (2841935,192373342256,0), (3238835,240278180006,1), (3352235,85987274006,0), (3749135,133892111756,1), 
  (4372835,167176641881,1), (5280035,108695411381,1), (5790335,2309343131,1), (5903735,141979941506,1), (6300635,189884779256,0), (6414035,35593873256,0), 
  (6924335,223169309381,0), (8852135,245877446756,1), (8965535,91586540756,0), (9475835,279161976881,1), (9922500,161505240142,1), (10893335,114294678131,0), 
  (11403635,7908609881,0), (11517035,147579208256,1), (11913935,195484046006,1), (12027335,41193140006,0), (12424235,89097977756,1), (12934535,276673413881,0), 
  (13047935,122382507881,1), (13444835,170287345631,1), (13558235,15996439631,1), (14975735,145090645256,1), (15599435,178375175381,0), (15996335,226280013131,0), 
  (16109735,71989107131,1), (16506635,119893944881,0), (17016935,13507876631,1), (17527235,201083312756,0), (17860500,117955387642,1), (18150935,234367842881,0), 
  (18547835,282272680631,0), (19681835,209171142506,0), (20589035,150689912006,0), (20702435,290360510381,1), (21099335,44303843756,1), (21609635,231879279881,1), 
  (22119935,125493211631,0), (22630235,19107143381,0), (23140535,206682579506,0), (24161135,287871947381,0), (24784835,27194973131,0), (25181735,75099810881,0), 
  (25692035,262675247006,1), (26202335,156289178756,1), (26712635,49903110506,0), (26826035,189573708881,0), (27222935,237478546631,0), (27336335,83187640631,1), 
  (27783000,63518072017,1), (28753835,212281846256,1), (29264135,105895778006,0), (29887835,139180308131,1), (30795035,80699077631,1), (31305335,268274513756,1), 
  (31929035,7597539506,1), (32439335,195172975631,1), (33459935,276362343506,1), (33970235,169976275256,0), (34877435,111495044756,1), (34990835,251165643131,1), 
  (35721000,19968219517,0), (35898035,192684412631,0), (36011435,38393506631,0), (36408335,86298344381,1), (36521735,225968942756,1), (36918635,273873780506,1), 
  (37032035,119582874506,0), (37939235,61101644006,0), (38959835,142291011881,0), (39073235,281961610256,0), (41114435,150378841631,1), (41624735,43992773381,0), 
  (42021635,91897611131,0), (42531935,279473047256,0), (42645335,125182141256,0), (43042235,173086979006,1), (43552535,66700910756,0), (44062835,254276346881,1), 
  (44176235,99985440881,0), (45196835,181174808756,0), (45593735,229079646506,0), (45643500,259492408267,1), (47124635,203882946131,1), (47238035,49592040131,0), 
  (47634935,97496877881,0), (47748335,237167476256,0), (48655535,178686245756,0), (49279235,211970775881,1), (49789535,105584707631,0), (50696735,47103477131,1), 
  (51207035,234678913256,1), (51320435,80388007256,1), (51717335,128292845006,1), (53248235,103096144631,1), (53581500,215942555767,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 208981133111, [
  (226800,26382822986,0), (1020600,122192498486,0), (1757700,43180623236,0), (2268000,146767058111,0), (2778300,250353492986,0), (3288600,59978423486,1), 
  (3798900,163564858361,0), (4819500,76776223736,1), (5103000,68999464361,1), (5613300,172585899236,1), (6633900,85797264611,0), (6924335,108936099973,1), 
  (7371000,6785389361,1), (7881300,110371824236,1), (8391600,213958259111,1), (8675100,206181499736,1), (9185400,15806430236,0), (9412200,127169624486,1), 
  (9922500,230756059361,1), (10206000,222979299986,0), (10716300,32604230486,1), (10893335,152485952473,0), (10943100,143967424736,0), (11226600,136190665361,1), 
  (11963700,57178790111,0), (12474000,160765224986,0), (12757500,152988465611,0), (13494600,73976590361,0), (14004900,177563025236,0), (14515200,281149460111,0), 
  (15309000,82997631236,1), (15819300,186584066111,1), (16556400,107572190861,0), (17577000,20783556236,0), (17860500,13006796861,1), (18087300,124369991111,0), 
  (18597600,227956425986,0), (18881100,220179666611,1), (19107900,37581356486,0), (20128500,244754226236,0), (20412000,236977466861,1), (20638800,54379156736,0), 
  (21149100,157965591611,1), (21432600,150188832236,0), (21659400,261552026486,0), (21942900,253775267111,0), (22680000,174763391861,0), (23473800,270573067361,1), 
  (23700600,87974757236,0), (24494400,183784432736,0), (24784835,10948931848,0), (25741800,208358992361,1), (26762400,121570357736,0), (27045900,113793598361,0), 
  (27272700,225156792611,0), (27783000,34781723111,1), (28753835,54498784348,0), (29313900,51579523361,0), (30618000,250975633736,1), (30844800,68377323611,0), 
  (31128300,60600564236,0), (31355100,171963758486,1), (32375700,85175123861,0), (33169500,180984799361,0), (33396300,292347993611,1), (33679800,284571234236,1), 
  (33906600,101972924111,1), (34190100,94196164736,1), (34927200,15184289486,0), (35437500,118770724361,0), (35721000,110993964986,0), (36231300,214580399861,1), 
  (37251900,127791765236,1), (37478700,239154959486,0), (37989000,48779889986,0), (39293100,248176000361,0), (39803400,57800930861,0), (40030200,169164125111,1), 
  (40824000,264973800611,0), (41050800,82375490486,1), (41561100,185961925361,1), (41844600,178185165986,1), (42354900,281771600861,1), (42645335,206923268098,0), 
  (43092000,202759725611,0), (43375500,194982966236,0), (43602300,12384656111,0), (44396100,108194331611,0), (44622900,219557525861,1), (44906400,211780766486,0), 
  (45133200,29182456361,1), (46437300,228578566736,0), (46614335,250473120598,0), (46947600,38203497236,1), (47457900,141789932111,1), (47684700,253153126361,0), 
  (48195000,62778056861,0), (48478500,55001297486,1), (48705300,166364491736,0), (48988800,158587732361,1), (50236200,183162291986,1), (50746500,286748726861,1), 
  (51030000,278971967486,1), (51256800,96373657361,0), (52787700,113171457611,0), (53298000,216757892486,1), (53581500,208981133111,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 867698811796, [
  (800735,544339904303,0), (3012035,878429487053,1), (5393435,695520106553,0), (6924335,451952002928,1), (9135635,786041585678,0), (13728335,55337274803,1), 
  (15259235,693653684303,1), (15309000,405759304921,0), (18321035,206517477053,0), (19851935,844833886553,1), (20702435,23608096553,0), (22233335,661924506053,1), 
  (22913735,357697679303,1), (22963500,615731808046,1), (25975535,752445985178,1), (26826035,813104708303,0), (27506435,508877881553,1), (29037335,265309777928,1), 
  (32099135,660058083803,1), (34480535,477148703303,1), (36011435,233580599678,0), (36691835,811238286053,1), (37542335,871897009178,0), (38272500,153792301171,0), 
  (39073235,628328905553,1), (39753635,324102078803,1), (41284535,80533975178,0), (42815435,718850384678,1), (43665935,779509107803,0), (44346335,475282281053,1), 
  (45196835,535941004178,1), (45927000,363764804296,1), (46727735,292372900553,0), (47408135,870030586928,1), (48939035,626462483303,1), (49789535,687121206428,1), 
  (54382235,838301408678,0), (56593535,290506478303,0), (58974935,107597097803,1), (59655335,685254784178,1), (60505835,745913507303,0), (61186235,441686680553,1), 
  (61236000,783709810546,1), (62036735,502345403678,0), (62717135,198118576928,0), (67309835,349298779178,0), (68160335,409957502303,0), (68890500,111797800546,0), 
  (71902535,500478981428,1), (72753035,561137704553,1), (73433435,256910877803,1), (74283935,317569600928,0), (74964335,13342774178,0), (75814835,74001497303,0), 
  (76495235,651659183678,0), (77345735,712317906803,1), (78026135,408091080053,1), (79557035,164522976428,0), (82618835,559271282303,1), (83469335,619930005428,0), 
  (84199500,531742806796,1), (88742435,466883380928,1), (89592935,527542104053,1), (91123835,283974000428,1), (91804235,861631686803,0), (91854000,741715309921,0), 
  (92654735,40405896803,1), (93335135,618063583178,0), (94866035,374495479553,0), (96396935,130927375928,0), (97927835,769243785428,1), (100309235,586334404928,1), 
  (102520535,38539474553,1), (103371035,99198197678,1), (104051435,676855884053,1), (104901935,737514607178,1), (105582335,433287780428,1), (106432835,493946503553,1), 
  (107163000,279775803046,1), (111025535,645126705803,0), (112556435,401558602178,1), (114087335,157990498553,1), (114767735,735648184928,1), (114817500,489748306171,0), 
  (115618235,796306908053,1), (116298635,492080081303,0), (117829535,248511977678,1), (119360435,4943874053,1), (122422235,399692179928,0), (123272735,460350903053,1), 
  (123953135,156124076303,0), (126334535,855099208928,0), (127865435,611531105303,1), (128545835,307304278553,1), (129396335,367963001678,0), (130126500,27808799296,0), 
  (131607635,702052584428,1), (133989035,519143203928,0), (136200335,853232786678,0), (137050835,32006996678,0), (137731235,609664683053,0), (137781000,237781302421,1), 
  (139262135,366096579428,0), (141643535,183187198928,1), (143854835,517276781678,0), (144705335,577935504803,0), (146916635,30140574428,0), (151509335,181320776678,0), 
  (153040235,819637186178,1), (153090000,657726308671,0), (154571135,576069082553,0), (156102035,332500978928,0), (159163835,727249284803,0), (160694735,483681181178,1), 
  (160744500,867698811796,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 593503797319, [
  (510300,629899031194,0), (850500,1078773582319,1), (1020600,666294265069,1), (1360800,1115168816194,1), (1530900,702689498944,0), (1821335,220424061392,0), 
  (1871100,1151564050069,0), (2551500,775479966694,0), (2891700,1224354517819,0), (3402000,1260749751694,1), (3572100,848270434444,1), (4372835,948328738892,1), 
  (4422600,59707033819,0), (4932900,96102267694,1), (5103000,957456136069,0), (5443200,132497501569,1), (5953500,168892735444,1), (6123600,1030246603819,1), 
  (6463800,205287969319,0), (6633900,1066641837694,0), (6924335,402400230767,0), (6974100,241683203194,0), (7484400,278078437069,1), (7654500,1139432305444,1), 
  (7994700,314473670944,1), (8164800,1175827539319,1), (8505000,350868904819,0), (8675100,1212222773194,0), (9015300,387264138694,0), (9185400,1248618007069,1), 
  (9475835,1130304908267,0), (9525600,423659372569,1), (10035900,460054606444,0), (10206000,47575289194,0), (10546200,496449840319,1), (10716300,83970523069,1), 
  (11056500,532845074194,1), (11226600,120365756944,0), (11566800,569240308069,0), (11736900,156760990819,1), (12027335,584376400142,1), (12077100,605635541944,1), 
  (12587400,642030775819,1), (12757500,229551458569,0), (13097700,678426009694,0), (13267800,265946692444,0), (13608000,714821243569,0), (13778100,302341926319,0), 
  (14118300,751216477444,0), (14578835,38447892017,1), (14628600,787611711319,1), (15138900,824006945194,1), (15309000,411527627944,1), (15649200,860402179069,0), 
  (15819300,447922861819,0), (16159500,896797412944,0), (16669800,933192646819,0), (16839900,520713329569,0), (17130335,766352569517,1), (17180100,969587880694,1), 
  (17690400,1005983114569,1), (17860500,593503797319,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 286497888892, [
  (290435,1089729562256,0), (460535,592328032631,0), (510300,1123588268017,1), (800735,871358159006,1), (970835,373956629381,1), (1020600,686845461517,0), 
  (1481135,155585226131,0), (1530900,250102655017,0), (1821335,434615352506,1), (1991435,1211047008506,0), (2041200,1087193034142,0), (2331635,216243949256,1), 
  (2501735,992675605256,0), (2551500,650450227642,1), (2841935,1271705731631,1), (3012035,774304202006,1), (3061800,213707421142,0), (3522335,555932798756,1), 
  (3572100,1050797800267,0), (4032635,337561395506,1), (4082400,614054993767,1), (4372835,616591521881,1), (4542935,119189992256,0), (4592700,177312187267,0), 
  (4883135,398220118631,0), (5053235,1174651774631,1), (5103000,1014402566392,0), (5563535,956280371381,1), (5613300,577659759892,1), (5903735,1235310497756,0), 
  (6073835,737908968131,0), (6123600,140916953392,0), (6584135,519537564881,0), (6633900,978007332517,1), (6924335,798567691256,0), (7094435,301166161631,0), 
  (7144200,541264526017,1), (7434635,580196288006,0), (7604735,82794758381,1), (7654500,104521719517,1), (7944935,361824884756,0), (8115035,1138256540756,1), 
  (8164800,941612098642,1), (8455235,143453481506,0), (8625335,919885137506,1), (8675100,504869292142,0), (9135635,701513734256,0), (9475835,980543860631,0), 
  (9645935,483142331006,1), (9695700,905216864767,1), (10156235,264770927756,1), (10206000,468474058267,0), (10496435,543801054131,1), (10666535,46399524506,1), 
  (11176835,1101861306881,1), (11226600,868821630892,0), (11687135,883489903631,1), (11736900,432078824392,0), (12027335,1162520030006,0), (12197435,665118500381,0), 
  (12247200,1269169203517,0), (12707735,446747097131,0), (12757500,832426397017,1), (13047935,725777223506,1), (13267800,395683590517,0), (13558235,507405820256,1), 
  (13728335,10004290631,1), (13778100,1232773969642,0), (14238635,1065466073006,0), (14288400,796031163142,0), (14578835,70663013756,1), (14748935,847094669756,0), 
  (14798700,359288356642,0), (15089135,1126124796131,0), (15309000,1196378735767,0), (15599435,907753392881,0), (15769535,410351863256,0), (15819300,759635929267,1), 
  (16109735,689381989631,1), (16279835,191980460006,1), (16329600,322893122767,0), (16839900,1159983501892,0), (17130335,252639183131,0), (17300435,1029070839131,0), 
  (17350200,723240695392,1), (17640635,34267779881,1), (17810735,810699435881,0), (17860500,286497888892,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (1273833185625, 1077303495098, [
  (25835,1080916508314,1), (120335,144076228939,1), (195935,668437191064,0), (245700,451844661098,1), (366035,255957873814,0), (510300,1150093962848,0), 
  (536135,1117311742189,0), (585900,75760577723,0), (630635,180471462814,0), (756000,524635128848,1), (800735,1041825331189,0), (850500,774009879473,1), 
  (926100,973509679973,1), (970835,629346013939,0), (1046435,1153706976064,0), (1096200,148551045473,0), (1266300,597425596598,1), (1360800,846800347223,0), 
  (1386635,328748341564,0), (1436400,1046300147723,0), (1606500,221341513223,1), (1651235,253261930564,1), (1701000,470716263848,0), (1821335,1114615798939,1), 
  (1896935,365143575439,1), (1946700,1119090615473,1), (1991435,702136481689,0), (2067035,1226497443814,1), (2211300,543506731598,0), (2237135,814018126564,0), 
  (2286900,743006532098,1), (2331635,1151011032814,0), (2501735,738531715564,0), (2577335,1262892677689,0), (2721600,616297199348,0), (2747435,850413360439,0), 
  (2917535,437934043189,1), (3257735,886808594314,0), (3307500,888587467598,1), (3477600,63628833098,1), (3522335,811322183314,0), (3572100,313003583723,1), 
  (3597935,61849959814,1), (3647700,512503384223,1), (3692435,398842866064,0), (3768035,923203828189,1), (3817800,961377935348,1), (3938135,510724510939,1), 
  (4108235,98245193689,0), (4158000,585293851973,1), (4202735,435238099939,0), (4252500,834668602598,1), (4278335,959599062064,1), (4372835,22758782689,0), 
  (4498200,209209768598,1), (4618535,134640427564,0), (4838400,1106958870848,1), (4883135,59154016564,1), (4958735,583514978689,0), (5008500,282000236348,0), 
  (5053235,920507884939,0), (5128835,171035661439,0), (5178600,730874787473,1), (5223335,508028567689,0), (5273100,980249538098,1), (5443200,155290903598,0), 
  (5469035,619910212564,1), (5613300,604165454723,1), (5859000,1252539806348,0), (5953500,228081371348,0), (5979335,656305446439,1), (6029100,427581171848,0), 
  (6073835,993298352689,0), (6149435,243826129189,1), (6243935,580819035439,0), (6293700,1125830473598,0), (6463800,300871839098,0), (6489635,692700680314,1), 
  (6539400,500371639598,0), (6584135,1029693586564,0), (6709500,949246190723,1), (6804000,1198620941348,0), (6829835,1141575231439,0), (6879600,124287556223,1), 
  (6924335,204734952064,1), (6974100,373662306848,0), (7094435,1066088820439,0), (7144200,822536857973,1), (7219800,1022036658473,0), (7314300,1271411409098,1), 
  (7604735,1102484054314,1), (7654500,895327325723,0), (7680335,353011830814,1), (7730100,1094827126223,1), (7774835,690004737064,1), (7824600,70368691223,0), 
  (7850435,1214365699189,1), (7994700,519243242348,1), (8164800,968117793473,1), (8190635,389407064689,1), (8240400,1167617593973,1), (8410500,342658959473,0), 
  (8505000,592033710098,1), (8530835,838281615814,1), (8580600,791533510598,1), (8625335,1175274522064,0), (8675100,1040908261223,1), (8750700,1240408061723,1), 
  (8845200,215949626723,0), (8871035,13322981314,1), (8920800,415449427223,0), (9041135,874676849689,1), (9211235,462197532439,0), (9261000,39365343848,1), 
  (9355500,288740094473,1), (9551435,911072083564,0), (9721535,498592766314,0), (9891635,86113449064,1), (10111500,1009904913848,0), (10156235,10627038064,0), 
  (10231835,534988000189,1), (10326335,871980906439,1), (10451700,633820830473,0), (10496435,459501589189,1), (10546200,883195581098,1), (10621800,1082695381598,0), 
  (10791900,257736747098,1), (11006735,495896823064,0), (11082335,1020257785189,1), (11132100,1155485849348,1), (11252435,607778467939,1), (11302200,330527214848,1), 
  (11422535,195299150689,0), (11592635,1056653019064,0), (11642400,1228276317098,1), (11687135,119812739689,0), (11762735,644173701814,0), (11812500,403317682598,0), 
  (11907000,652692433223,0), (11932835,231694384564,1), (12197435,156207973564,0), (12273035,680568935689,1), (12322800,476108150348,0), (12417300,725482900973,1), 
  (12492900,924982701473,0), (12663000,100024066973,1), (12757500,349398817598,1), (12783335,716964169564,1), (12877835,1053957075814,1), (13003200,997773169223,1), 
  (13097700,1247147919848,0), (13267800,422189285348,0), (13293635,753359403439,0), (13343400,621689085848,1), (13388135,1090352309689,0), (13463735,340880086189,0), 
  (13558235,677872992439,1), (13608000,46105201973,1), (13633835,1202233954564,1), (13683600,245605002473,0), (13728335,265393675189,1), (13778100,494979753098,1), 
  (13853700,694479553598,0), (13898435,1126747543564,1), (13948200,943854304223,1), (13974035,377275320064,1), (14144135,1238629188439,1), (14193900,318395470223,1), 
  (14238635,301788909064,1), (14314235,826149871189,0), (14364000,767270021348,1), (14484335,413670553939,0), (14534100,1216144572473,0), (14824535,862545105064,1), 
  (14874300,840060489098,0), (14968800,1089435239723,0), (14994635,450065787814,1), (15334835,898940338939,0), (15384600,912850956848,0), (15479100,1162225707473,0), 
  (15599435,823453927939,1), (15675035,73981704439,1), (15894900,985641424598,1), (16015235,522856255564,0), (16109735,859849161814,1), (16159500,410057540723,1), 
  (16279835,447369844564,1), (16355435,971730806689,0), (16449935,34890527314,0), (16499700,33973457348,0), (16790135,483765078439,0), (16915500,1131222360098,1), 
  (17010000,106763925098,0), (17085600,306263725598,0), (17180100,555638476223,1), (17300435,520160312314,1), (17350200,1004513027348,1), (17425800,1204012827848,0), 
  (17595900,379054193348,1), (17640635,969034863439,1), (17766000,827928744473,1), (17860500,1077303495098,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3821499556875, 1341181155458, [
  (177035,1199729798794,1), (687335,2146005879544,1), (737100,1102590177833,0), (1020600,1304785921583,1), (1197635,3092281960294,1), (1707935,217058484169,1), 
  (1821335,1276564181419,1), (2041200,1268390687708,0), (2268000,2958747105458,1), (2551500,3160942849208,1), (2841935,3169116342919,0), (3238835,3055886726419,1), 
  (3288600,2922351871583,1), (3572100,3124547615333,0), (3798900,993404476208,0), (4309200,2885956637708,1), (4372835,2186445028294,1), (4819500,957009242333,0), 
  (4883135,3132721109044,0), (5329800,2849561403833,1), (5790335,144268016419,0), (5903735,1203773713669,1), (6123600,1122809752208,0), (6300635,1090544097169,1), 
  (6350400,2813166169958,0), (6810935,2036820177919,0), (6860700,884218774583,1), (6924335,3096325875169,0), (7144200,1086414518333,1), (7434635,221102399044,0), 
  (7654500,2978966679833,0), (7881300,847823540708,1), (7944935,1167378479794,1), (8164800,1050019284458,0), (8341835,1054148863294,1), (8455235,2113654560544,0), 
  (9475835,184707165169,1), (9922500,775033072958,1), (10383035,1017753629419,0), (10432800,2667585234458,1), (10943100,738637839083,1), (11453400,2631190000583,1), 
  (12027335,1094588012044,0), (12757500,2796990510458,1), (12934535,1927634476294,0), (12984300,665847371333,0), (13494600,2558399532833,1), (13778100,2760595276583,0), 
  (13955135,3820186637794,0), (14004900,629452137458,1), (14798700,2724200042708,0), (14975735,1891239242419,1), (15025500,593056903583,0), (15089135,2950744939669,1), 
  (15309000,795252647333,0), (15599435,75521463544,0), (15819300,2687804808833,0), (15996335,3783791403919,0), (16046100,556661669708,0), (16109735,1021797544294,0), 
  (16329600,758857413458,0), (16556400,2449213831208,0), (17066700,520266435833,1), (17130335,2914349705794,1), (17350200,722462179583,1), (17527235,2801120089294,0), 
  (17577000,2412818597333,1), (17640635,39126229669,0), (17860500,2615014341083,0), (18037535,3747396170044,0), (18087300,483871201958,1), (18150935,985402310419,0), 
  (18370800,686066945708,1), (18597600,2376423363458,1), (18881100,2578619107208,0), (19058135,1818448774669,0), (20078735,3711000936169,1), (20192135,949007076544,0), 
  (20412000,613276477958,0), (20589035,835777460044,1), (21432600,576881244083,0), (21609635,2728329621544,0), (21659400,2267237661833,1), (22119935,3674605702294,1), 
  (22169700,338290266458,0), (22680000,2230842427958,0), (23473800,504090776333,0), (23650835,2691934387669,1), (23764235,3751440084919,0), (24161135,3638210468419,1), 
  (24210900,265499798708,0), (24784835,1822492689544,0), (25231500,229104564833,1), (25295135,2768768770294,1), (25515000,431300308583,1), (25692035,2655539153794,0), 
  (26025300,2323852470083,1), (26762400,2085261492458,1), (27222935,1672867839169,1), (27336335,2732373536419,0), (27556200,358509840833,0), (28066500,2251062002333,1), 
  (28243535,3565420000669,1), (28293300,119918863208,1), (28356935,803426141044,0), (28753835,690196524544,1), (28803600,2012471024708,0), (29264135,1636472605294,0), 
  (29313900,83523629333,0), (29774435,2582748686044,0), (29824200,1976075790833,1), (30795035,653801290669,1), (31128300,2141876300708,0), (31305335,1600077371419,1), 
  (31418735,2659583068669,0), (31865400,1903285323083,1), (32325935,3492629532919,0), (32659200,176533671458,0), (32836235,617406056794,0), (32886000,1866890089208,1), 
  (32949635,1676911754044,0), (33169500,2069085832958,0), (33459935,2623187834794,1), (33679800,140138437583,1), (33856835,2509958218294,1), (33906600,1830494855333,0), 
  (33970235,3569463915544,1), (34367135,3456234299044,0), (34416900,3723047016833,1), (34877435,581010822919,0), (34927200,1794099621458,0), (34990835,1640516520169,1), 
  (35437500,3686651782958,0), (35721000,67347969833,0), (36408335,3419839065169,1), (36521735,657845205544,0), (36918635,544615589044,0), (37428935,1490891669794,0), 
  (37478700,3613861315208,0), (37762200,3816057058958,1), (37989000,1684913919833,0), (38052635,3496673447794,1), (38449535,3383443831294,1), (38562935,621449971669,0), 
  (38959835,508220355169,0), (39009600,1648518685958,1), (39470135,1454496435919,1), (40093835,3460278213919,0), (40313700,1814319195833,0), (40490735,3347048597419,0), 
  (40540500,3504675613583,1), (40824000,3706871357333,1), (41334300,1777923961958,1), (41511335,1418101202044,1), (41561100,3468280379708,1), (41624735,2477606899294,1), 
  (41844600,3670476123458,0), (42645335,548659503919,1), (42865200,3634080889583,1), (43092000,1502937750458,0), (43375500,1705133494208,0), (43552535,1381705968169,0), 
  (43665935,2441211665419,1), (43885800,3597685655708,1), (44176235,3387487746169,1), (45083435,399034653544,1), (45133200,1430147282708,0), (45196835,1458540350794,1), 
  (45416700,1632343026458,0), (45593735,1345310734294,1), (45643500,3322699444208,0), (46104035,2291586815044,1), (46217435,3351092512294,1), (46614335,3237862895794,0), 
  (47174400,1357356814958,1), (47684700,3249908976458,0), (48145235,2255191581169,0), (48195000,1320961581083,0), (48655535,3201467661919,1), (48705300,3213513742583,1), 
  (48768935,439473802294,1), (49165835,326244185794,1), (49215600,1284566347208,0), (49499100,1486762090958,1), (49676135,1272520266544,0), (49725900,3177118508708,0), 
  (50186435,2218796347294,1), (50236200,1248171113333,0), (50299835,3278302044544,1), (50746500,3140723274833,0), (51030000,3342919018583,1), (51207035,289848951919,0), 
  (51256800,1211775879458,0), (51540300,1413971623208,0), (51717335,1236125032669,0), (51767100,3104328040958,1), (51830735,2295630729919,0), (52227635,2182401113419,1), 
  (52851335,366683334544,0), (53248235,253453718044,0), (53361635,1312959415294,0), (53581500,1341181155458,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 6220486236964, [
  (2331635,7666510433627,0), (2381400,4267275352339,0), (3061800,10260357197089,1), (3912300,554961497089,0), (4592700,6548043341839,1), (6924335,2098039650752,0), 
  (6974100,4594832457214,0), (7654500,10587914301964,1), (8505000,882518601964,0), (9185400,6875600446714,0), (10035900,8634703417339,0), (10716300,3163286591464,1), 
  (11517035,7994067538502,0), (14628600,8962260522214,0), (15309000,3490843696339,1), (17690400,1537632811714,1), (18370800,7530714656464,0), (19221300,9289817627089,1), 
  (20702435,8321624643377,1), (22283100,1865189916589,0), (22963500,7858271761339,1), (24494400,4145957906089,0), (25295135,2753153860502,0), (27556200,8185828866214,0), 
  (28406700,9944931836839,0), (29887835,8649181748252,1), (30618000,761201155714,1), (31468500,2520304126339,1), (32148900,8513385971089,0), (32999400,10272488941714,1), 
  (33679800,4801072115839,0), (34480535,3080710965377,0), (34530300,6560175086464,1), (35210700,1088758260589,1), (36061200,2847861231214,0), (37592100,10600046046589,0), 
  (39073235,8976738853127,0), (39123000,6887732191339,1), (39803400,1416315365464,0), (43665935,3408268070252,0), (43715700,7215289296214,0), (45927000,9496057285714,1), 
  (46777500,11255160256339,1), (48258635,9304295958002,0), (48308400,7542846401089,1), (48988800,2071429575214,0), (49839300,3830532545839,1), (52851335,3735825175127,0), 
  (53581500,2398986680089,1), (54432000,4158089650714,1), (55962900,445775795464,0), (57444035,9631853062877,0), (58174200,2726543784964,0), (60555600,773332900339,0), 
  (61236000,6766414745089,0), (62036735,4063382280002,0), (62086500,8525517715714,0), (62766900,3054100889839,1), (63617400,4813203860464,1), (64297800,10806285705214,1), 
  (66629435,9959410167752,0), (68210100,5140760965339,1), (69741000,1428447110089,0), (70421400,7421528954839,1), (72802800,5468318070214,0), (75814835,10286967272627,0), 
  (75864600,9508189030339,0), (76545000,4036772204464,1), (77395500,5795875175089,1), (78926400,2083561319839,1), (80407535,4718496489752,0), (80457300,9835746135214,1), 
  (81137700,4364329309339,1), (85000235,10614524377502,1), (85730400,4691886414214,0), (88111800,2738675529589,0), (88792200,8731757374339,0), (89592935,5046053594627,0), 
  (89642700,10490860344964,0), (91173600,6778546489714,1), (92704500,3066232634464,1), (94185635,10942081482377,1), (94915800,5347000623964,0), (95766300,7106103594589,1), 
  (98778335,5373610699502,1), (98828100,11145974554714,0), (99508500,5674557728839,0), (100359000,7433660699464,1), (101889900,3721346844214,1), (102570300,9714428688964,1), 
  (103371035,11269638587252,1), (103420800,9032988964,1), (104101200,6002114833714,1), (104951700,7761217804339,0), (107163000,10041985793839,1), (107963735,5701167804377,0), 
  (108013500,336590093839,1), (111755700,10369542898714,1), (112556435,132697021502,0), (112606200,664147198714,0), (114137100,8416332014089,0), (115668000,4704018158839,1), 
  (117149135,6028724909252,1), (117198900,991704303589,0), (118729800,8743889118964,1), (119410200,3272472293089,0), (121741835,460254126377,1), (121791600,1319261408464,0), 
  (123322500,9071446223839,1), (124853400,5359132368589,0), (125533800,11352214213339,1), (126334535,6356282014127,0), (127915200,9399003328714,0), (130126500,215272647589,0), 
  (130927235,787811231252,0), (130977000,1974375618214,1), (131657400,7967457462964,0), (132507900,9726560433589,1), (135519935,6683839119002,0), (140112635,1115368336127,1), 
  (140842800,8622571672714,0), (142373700,4910257817464,1), (144705335,7011396223877,1), (145435500,8950128777589,0), (146286000,10709231748214,0), (146966400,5237814922339,0), 
  (149298035,1442925441002,0), (150878700,11036788853089,1), (152409600,7324474997839,0), (153090000,1853058171964,0), (153890735,7338953328752,1), (158483435,1770482545877,0), 
  (160064100,227404392214,0), (160744500,6220486236964,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 2597819529737, [
  (1190700,4975641476237,0), (1530900,8930590223987,1), (4252500,6176684194112,1), (4592700,10131632941862,1), (6924335,10131824214091,0), (7314300,7377726911987,1), 
  (7654500,11332675659737,1), (9185400,6200947683362,1), (9986135,5000096237716,0), (10326335,3156071054716,1), (11517035,8166481584841,0), (11907000,3447041653487,1), 
  (12247200,7401990401237,1), (13437900,9779812347737,0), (13778100,2270262424862,1), (14578835,3034753608466,0), (14919035,1190728425466,1), (15309000,8603033119112,1), 
  (16109735,6201138955591,1), (16449935,4357113772591,0), (16839900,3471305142737,0), (17640635,9367524302716,0), (18030600,5849127089237,0), (19561500,717399112862,1), 
  (19901700,4672347860612,1), (21092400,7050169807112,1), (22233335,7402181673466,1), (22623300,1918441830737,0), (22963500,5873390578487,0), (24104435,8724541837591,0), 
  (24154200,8251212524987,0), (24494400,741662602112,1), (25295135,2270453697091,0), (25685100,3119484548612,0), (27166235,3592813861216,0), (27216000,9452255242862,0), 
  (28697135,6759199208341,1), (29087100,8275476014237,0), (29887835,305111067841,0), (30277800,10653297960737,0), (30618000,3143748037862,1), (31418735,3471496414966,1), 
  (31758935,1627471231966,1), (31808700,5521569984362,0), (32148900,9476518732112,0), (33289835,4793856579091,1), (34480535,9804267109216,0), (34820735,7960241926216,0), 
  (34870500,6722612702237,1), (35210700,10677561449987,0), (37542335,4672539132841,0), (38272500,414105497237,1), (39073235,7838924479966,1), (39413435,5994899296966,1), 
  (39463200,2791927443737,0), (40604135,11005309827091,1), (42135035,2707196503591,1), (42475235,863171320591,1), (42865200,7947918909362,0), (44006135,4029556667716,1), 
  (44396100,2816190932987,0), (46727735,741853874341,0), (47067935,10362327361966,0), (47457900,4017233650862,1), (48648600,6395055597362,0), (52050600,86548392362,1), 
  (52851335,1942896592216,0), (53191535,98871409216,0), (53241300,2464370338862,0), (53581500,6419319086612,1), (54772200,8797141033112,0), (55913135,8275667286466,1), 
  (56253335,6431642103466,1), (57784235,9598027450591,0), (57834000,9998183750987,0), (59315135,1299914127091,1), (59705100,8821404522362,0), (60505835,6310324657216,1), 
  (60846035,4466299474216,1), (60895800,11199226468862,1), (62376935,7632684821341,1), (62426700,6067498492487,0), (62766900,10022447240237,1), (63907835,10799070168466,0), 
  (65098535,4344982027966,0), (65828700,11223489958112,0), (68160335,10677752722216,1), (68500535,8833727539216,1), (69691235,2379639398716,0), (70081200,3337855951862,0), 
  (70421400,7292804699612,0), (71222135,5546024745841,1), (71562335,3701999562841,0), (71612100,9670626646112,1), (73093235,6868384909966,0), (73143000,4538898669737,0), 
  (73483200,8493847417487,1), (74624135,10034770257091,1), (76545000,9694890135362,1), (77345735,6747067463716,0), (77735700,608213411237,0), (79216835,8069427627841,1), 
  (80747735,11235812974966,0), (80797500,1809256129112,1), (82668600,632476900487,0), (83469335,7948110181591,0), (83859300,3010298846987,1), (84199500,6965247594737,0), 
  (85340435,9270470345716,0), (85390200,9343069541237,0), (85730400,1833519618362,0), (86871335,972357022216,1), (88062035,5982767552341,0), (88402235,4138742369341,1), 
  (88452000,10544112259112,1), (89982900,5412384282737,0), (91513800,280656306362,0), (91854000,4235605054112,0), (92654735,4017424923091,0), (92994935,2173399740091,1), 
  (93044700,6613427000612,1), (94525835,5339785087216,0), (95716535,10350195617341,1), (96446700,304919795612,1), (97587635,208057110841,0), (97637400,2682741742112,1), 
  (97977600,6637690489862,0), (99168300,9015512436362,0), (100649435,6540827805091,0), (101840135,86739664591,1), (102180335,9707213152216,0), (103711235,1409099828716,0), 
  (103761000,5084827177862,0), (105242135,4575485175841,1), (105291900,11417597872112,0), (106432835,9585895705966,0), (107163000,10240818643487,0), (109494635,4454167729591,1), 
  (109884600,7486912613612,0), (111025535,7620553076716,0), (111415500,2355184637237,1), (111755700,6310133384987,0), (112896635,8942913240841,1), (112946400,8687955331487,1), 
  (114087335,2488825100341,1), (114427535,644799917341,1), (114477300,3556227355112,1), (115958435,3811185264466,1), (116008200,9888998049362,1), (117489335,6977570611591,0), 
  (117539100,4757270072987,1), (118680035,523482471091,1), (119070000,11090040767237,1), (120551135,1845842635216,1), (120941100,9913261538612,1), (123612935,8178613329466,1), 
  (125143835,11344998676591,0), (126334535,4890910536091,1), (126674735,3046885353091,0), (126724500,8360398226612,1), (128205635,6213270700216,0), (129736535,9379656047341,0), 
  (129786300,9561440944487,0), (130126500,2051891021612,0), (131657400,8384661715862,0), (132458135,6091953253966,0), (132798335,4247928070966,0), (135909900,499027709612,1), 
  (136250100,4453976457362,1), (137050835,4126610624716,0), (137391035,2282585441716,1), (137440800,6831798403862,1), (138581735,7292995971841,0), (138921935,5448970788841,1), 
  (138971700,1700070427487,1), (140452835,8615356135966,1), (141983735,317242812466,0), (143514635,3483628159591,1), (143564400,9233883839612,1), (145095300,4102155863237,1), 
  (145435500,8057104610987,0), (146576435,9816398853841,1), (147767135,3362310713341,0), (148107335,1518285530341,0), (148157100,5303198581112,1), (149298035,6528696060466,0), 
  (149638235,4684670877466,1), (149688000,171470604737,1), (151218900,6504241298987,1), (151559100,10459190046737,1), (152359835,1396968084091,1), (152700035,11017441571716,1), 
  (152749800,1372513322612,1), (153090000,5327462070362,0), (153890735,4563353431216,1), (155761835,5885713595341,0), (155811600,2573556040487,0), (157292735,9052098942466,0), 
  (157342500,8906326734737,0), (158873400,3774598758362,1), (160014335,5764396149091,0), (160744500,2597819529737,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (11464498670625, 6641823933539, [
  (850500,4700744793539,0), (5443200,3390516374039,1), (6924335,2237820926602,1), (7654500,636610344164,1), (9185400,4021367094539,1), (10035900,2080287954539,0), 
  (11566800,5465044704914,0), (13097700,8849801455289,0), (14628600,770059535039,1), (15309000,6095895425414,0), (16159500,4154816285414,0), (16839900,9480652175789,1), 
  (18370800,1400910255539,1), (22233335,7697106007852,0), (22283100,6229344616289,0), (23814000,9614101366664,0), (26025300,6860195336789,1), (28406700,8303872947164,0), 
  (29887835,10426748548477,0), (31468500,3608887777289,1), (33679800,854981747414,0), (34530300,10378401278039,1), (36741600,7624495248164,1), (37592100,5683416108164,0), 
  (38272500,11009251998539,1), (40653900,988430938289,0), (43715700,7757944439039,1), (44396100,1619281658789,0), (45196835,4421534959102,1), (45246600,11142701189414,1), 
  (45927000,5004038409164,0), (46777500,3062959269164,1), (48988800,309053239289,1), (49839300,9832472769914,1), (51370200,1752730849664,0), (52851335,7151177499727,0), 
  (53581500,10463323490414,1), (54432000,8522244350414,1), (55112400,2383581570164,0), (59024700,7212015930914,1), (60555600,10596772681289,1), (62086500,2517030761039,0), 
  (62766900,7842866651414,1), (63617400,5901787511414,0), (64297800,11227623401789,1), (65148300,9286544261789,0), (66679200,1206802341539,1), (67359600,6532638231914,0), 
  (68160335,1145963910352,0), (69741000,7976315842289,1), (70421400,1837653062039,0), (71952300,5222409812414,0), (72802800,3281330672414,0), (74333700,6666087422789,1), 
  (75014100,527424642539,1), (75814835,3875606450977,1), (76545000,3912181392914,0), (77395500,1971102252914,0), (78075900,7296938143289,0), (78926400,5355859003289,0), 
  (80457300,8740615753664,1), (84199500,9371466474164,0), (91123835,9334891532227,0), (91854000,3366252884789,1), (92704500,1425173744789,1), (97297200,114945325289,0), 
  (97977600,5440781215664,0), (98778335,600035402227,0), (98828100,3499702075664,0), (99508500,8825537966039,0), (100359000,6884458826039,0), (101889900,10269215576414,0), 
  (102570300,4130552796164,1), (103420800,2189473656164,1), (106482600,8958987156914,1), (107163000,2820324376664,1), (108013500,879245236664,0), (108693900,6205081127039,1), 
  (112606200,11033515487789,1), (113286600,4894852707539,1), (114087335,6059320483477,1), (115668000,6338530317914,1), (116348400,199867537664,1), (117879300,3584624288039,1), 
  (120941100,10354137788789,1), (121741835,8788963024102,0), (121791600,8413058648789,1), (122472000,2274395868539,0), (124002900,5659152618914,1), (124853400,3718073478914,1), 
  (126384300,7102830229289,0), (127915200,10487586979664,0), (128595600,4348924199414,0), (129446100,2407845059414,1), (133188300,3038695779914,0), (134038800,1097616639914,0), 
  (136250100,9808209280664,0), (137050835,2783749434727,1), (137100600,7867130140664,0), (138631500,11251886891039,0), (140162400,3172144970789,1), (141693300,6556901721164,0), 
  (143904600,3802995691289,0), (144705335,5513391975352,1), (145435500,7187752441664,0), (149347800,551688131789,0), (150878700,3936444882164,0), (153090000,1182538852289,1), 
  (153940500,10705958382914,0), (154620900,4567295602664,0), (155471400,2626216462664,0), (157002300,6010973213039,1), (158533200,9395729963414,0), (160014335,10972677056602,1), 
  (160744500,6641823933539,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (64965492466875, 9964796796923, [
  (6935,37133064443914,1), (567000,45369271527548,1), (1587600,31138735082423,1), (2048135,22902527998789,1), (2841935,49851176725789,1), (3068735,48270006009664,1), 
  (3628800,2677662192173,0), (4089335,8671991553664,1), (4649400,53412618213923,0), (4883135,35620640280664,1), (5103000,3777607038173,1), (5109935,34039469564539,0), 
  (6130535,59406947575414,0), (6690600,24951545323673,0), (6924335,21390103835539,1), (7151135,19808933119414,1), (7944935,46757581846414,1), (8731800,61455964900298,0), 
  (8965535,7159567390414,1), (9185400,11820953724548,0), (9752400,47225428455173,1), (10206000,62555909746298,0), (11233535,56313352696039,0), (12247200,34094836856048,1), 
  (12814200,4533819119798,1), (13047935,43663986967039,0), (13267800,19864300410923,1), (13274735,42082816250914,0), (14068535,4065972511039,0), (14288400,5633763965798,1), 
  (14295335,2484801794914,1), (15089135,29433450521914,1), (15876000,26807702251298,1), (16896600,12577165806173,1), (17350200,27907647097298,1), (17357135,13621743360664,1), 
  (17917200,63312121827923,0), (18370800,13677110652173,1), (18377735,38989221371539,1), (19958400,34851048937673,0), (20412000,50181530228798,0), (22233335,12109319197414,0), 
  (22453200,21720457338548,1), (23253935,37476797208289,0), (23473800,7489920893423,0), (23480735,35895626492164,1), (24040800,42894395624048,0), (24274535,62844275219164,1), 
  (24501335,61263104503039,1), (25295135,23246260763164,0), (25515000,43994340470048,0), (26082000,14433322733798,0), (26542535,47032568057914,1), (27336335,9015724318039,1), 
  (27556200,15533267579798,0), (28123200,50937742310423,1), (28356935,34383202328914,0), (28576800,1302731134673,0), (29143800,36707205865298,0), (29604335,58169509623664,0), 
  (30164400,22476669420173,1), (30398135,20152665883789,0), (30624935,18571495167664,1), (31185000,8246132975048,0), (32439335,5922129438664,1), (32659200,9346077821048,0), 
  (33226200,44750552551673,1), (34246800,30520016106548,1), (34480535,56657085460414,1), (34700400,45850497397673,1), (34707335,55075914744289,0), (35267400,16289479661423,1), 
  (35721000,31619960952548,0), (36288000,2058943216298,0), (36748535,40845378299164,0), (37769135,1247363843164,1), (38329200,38563362792923,0), (38782800,53893844084048,1), 
  (38789735,26614841854039,0), (39583535,53563490581039,0), (39803400,39663307638923,1), (39810335,51982319864914,1), (40604135,13965476125039,0), (40824000,25432771193798,1), 
  (40830935,12384305408914,0), (42411600,46606709479298,1), (42645335,64700432146789,1), (43432200,32376173034173,0), (44452800,18145636589048,1), (44686535,50469895701664,0), 
  (44906400,33476117880173,0), (44913335,48888724985539,1), (45927000,19245581435048,1), (45933935,9290710529539,0), (46494000,54650056165673,1), (46954535,34658188540414,1), 
  (47514600,40419519720548,0), (47748335,61606837267414,0), (47975135,60025666551289,0), (48768935,22008822811414,0), (48995735,20427652095289,1), (49555800,11958446830298,1), 
  (49789535,47376300822289,0), (50810135,7778286366289,1), (51597000,48462866406923,0), (52617600,34232329961798,0), (53071200,49562811252923,1), (53078135,56932071671914,1), 
  (54098735,17334057215914,1), (54658800,5771257071548,1), (55679400,56506213093298,1), (56139935,3103520770789,1), (56700000,42275676648173,1), (57954335,55419647508664,0), 
  (58174200,43375621494173,0), (59201735,14240462336539,0), (60215400,14914548603923,1), (60222335,39607940347414,0), (61242935,9925891414,0), (61803000,36088486889423,0), 
  (63057335,52326052629289,1), (63277200,37188431735423,0), (63844200,7627413999173,1), (64077935,12728038173289,1), (64297800,22957895290298,0), (64304735,11146867457164,0), 
  (64864800,58362370020923,1), (65325335,36514345468039,0), (65885400,44131833575798,1), (66339000,59462314866923,0), (66906000,29901297130673,1), (67926600,15670760685548,1), 
  (68160335,49232457749914,1), (69400800,16770705531548,0), (69407735,8053272577789,1), (70988400,37944643817048,0), (71442000,53275125108173,0), (71448935,58788228599539,1), 
  (72009000,23714107371923,1), (72469535,19190214143539,0), (73029600,9483570926798,1), (73263335,46138862870539,0), (74283935,6540848414539,0), (74510735,4959677698414,1), 
  (75304535,31908326425414,1), (75524400,61318471794548,1), (75531335,30327155709289,1), (76091400,31757454058298,0), (76325135,57275804436289,0), (76545000,47087935349423,0), 
  (76551935,55694633720164,1), (77112000,17526917613173,0), (77572535,16096619264164,1), (78132600,3296381168048,1), (78366335,43045267991164,1), (79386935,3447253535164,1), 
  (80634335,27233560829914,1), (81194400,25570264299548,0), (81648000,40900745590673,1), (81654935,52601038840789,1), (82215000,11339727854423,1), (83235600,62074683876173,1), 
  (84709800,63174628722173,1), (85730400,48944092277048,1), (85737335,24139965950539,1), (86531135,51088614677539,1), (86751000,34713555831923,1), (87778535,9909429505414,1), 
  (88338600,55887494117423,0), (88572335,36858078232414,0), (88792200,6252482941673,0), (89359200,41656957672298,0), (89812800,56987438963423,0), (89819735,60644385527164,1), 
  (90840335,21046371071164,1), (91400400,13195884782048,0), (91634135,47995019798164,1), (91860935,46413849082039,0), (92421000,63930840803798,0), (92881535,6815834626039,1), 
  (93675335,33764483353039,0), (93895200,65293182923,1), (93902135,32183312636914,0), (95482800,21239231468423,1), (95936400,36569712759548,0), (96503400,7008695023298,1), 
  (96957000,22339176314423,1), (96963935,43320254202664,1), (98544600,43513114599923,0), (100025735,54457195768414,1), (100819535,16440352028539,1), (101046335,14859181312414,1), 
  (101840135,41807830039414,1), (102627000,51556461286298,0), (103087535,628644867289,1), (103647600,37325924841173,0), (103881335,27577293594289,1), (104108135,25996122878164,1), 
  (105121800,38425869687173,1), (105922535,13346757149164,0), (106149335,11765586433039,1), (107163000,9964796796923,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 159520464127847, [
  (1701000,176019636817847,1), (4762800,88780261219472,1), (6243935,102234760697071,1), (6924335,157506989208571,0), (7824600,1540885621097,0), (9185400,92698814733347,0), 
  (9305735,156063311598196,1), (9986135,16439062709071,1), (12247200,5459439134972,1), (13948200,21958611824972,1), (15309000,113116540937222,0), (15429335,68823935999821,0), 
  (16109735,124096164511321,0), (17010000,129615713627222,1), (21552935,176481037802071,0), (22233335,36856788912946,0), (24494400,46294891542722,1), (24614735,35413111302571,1), 
  (25295135,90685339814071,0), (30618000,66712617746597,0), (31418735,3445964215696,0), (34480535,57274515116821,1), (35380800,190868892238847,0), (37542335,111103066017946,1), 
  (39923735,109659388407571,1), (40604135,164931616919071,1), (42865200,107548070154347,1), (42985535,163487939308696,0), (44566200,124047242844347,1), (46047335,22420012809196,1), 
  (46727735,77692241320696,0), (52050600,40726420759847,1), (52851335,185349343122946,1), (53751600,57225593449847,1), (55232735,183905665512571,1), (55913135,44281416623446,0), 
  (59875200,77643319653722,1), (61356335,96666289914196,1), (62937000,185300421455972,0), (65098535,10870591926196,1), (65998800,98061045857597,1), (67479935,9426914315821,1), 
  (68160335,64699142827321,1), (70421400,101979599371472,1), (70541735,63255465216946,0), (71222135,118527693728446,1), (72122400,118478772061472,1), (73483200,14740223773097,0), 
  (75184200,31239396463097,0), (76545000,122397325575347,0), (76665335,170912567019196,1), (77345735,31288318130071,1), (79727135,29844640519696,1), (81307800,51657122666972,1), 
  (82668600,142815051779222,1), (82788935,83673191420821,1), (83469335,138945419932321,0), (85730400,55575676180847,1), (85850735,137501742321946,1), (87431400,72074848870847,1), 
  (91854000,75993402384722,1), (92654735,105534595235071,1), (93555000,92492575074722,1), (95036135,104090917624696,1), (95716535,159363146136196,1), (96616800,5253199476347,1), 
  (97977600,96411128588597,0), (98097935,157919468525821,0), (99678600,112910301278597,0), (101840135,72123770537821,1), (107163000,29589479194097,0), (107283335,124508643828571,0), 
  (108864000,46088651884097,1), (110345135,178337194729696,1), (111025535,38712945840571,0), (111925800,153745753686347,1), (114087335,92541496741696,1), (118049400,174163479890222,0), 
  (119530535,144926370032446,0), (121111200,86924104291847,1), (122592335,3858443532946,1), (125654135,57686994434071,0), (126334535,112959222945571,0), (127234800,107341830495722,1), 
  (128715935,111515545335196,1), (130296600,20102454897347,1), (131657400,111260384009597,1), (131777735,165344096236321,0), (132458135,25719847347196,0), (133358400,127759556699597,0), 
  (134839535,24276169736821,0), (137901335,78104720637946,1), (138581735,133376949149446,1), (139482000,148177282903472,0), (147767135,99966124452196,1), (153090000,85274187022847,0), 
  (153210335,152350997742946,1), (153890735,12726748853821,1), (154791000,101773359712847,0), (159333935,65111622144571,1), (160014335,120383850656071,1), (160914600,122191085916722,1), 
  (162275400,18452537628347,1), (163976400,34951710318347,0), (165337200,126109639430597,0), (167038200,142608812120597,0), (168399000,38870263832222,1), (170100000,55369436522222,1), 
  (171581135,85529348348446,0), (172261535,140801576859946,1), (173161800,163026538324472,0), (174522600,59287990036097,1), (174642935,139357899249571,1), (175323335,194630127761071,0), 
  (177584400,166945091838347,1), (177704735,193186450150696,1), (178385135,53562201261571,0), (180646200,79705716239972,1), (182347200,96204888929972,1), (183708000,187362818042222,1), 
  (186890135,159775625453446,0), (189831600,12884066845472,0), (189951935,18707698953946,1), (190632335,73979927465446,1), (191532600,29383239535472,0), (192893400,120541168647722,0), 
  (195955200,33301793049347,1), (196075535,126364800756196,1), (197656200,49800965739347,0), (199017000,140958894851597,1), (199137335,180193351657321,1), (199817735,40569102768196,0), 
  (200718000,157458067541597,1), (202199135,39125425157821,0), (202879535,94397653669321,0), (203779800,70218691943222,0), (205140600,161376621055472,1), (205260935,92953976058946,1), 
  (208202400,74137245457097,1), (211384535,5714600460571,0), (212965200,3397042548722,0), (214326000,94554971660972,1), (214446335,59543151361696,0), (216027000,111054144350972,1), 
  (217508135,113371702262821,1), (220449600,114972697864847,1), (221250335,27576004274821,1), (223511400,27733322266472,1), (223631735,26132326664446,1), (226573200,135390424068722,0), 
  (228274200,151889596758722,1), (229755335,133789428466696,1), (230435735,189061656978196,0), (231336000,64650221160347,1), (234397800,172307322962597,1), (235878935,46550052868321,1), 
  (240521400,192725049166472,0), (244944000,1747125279722,0), (245064335,13139228171071,0), (246645000,18246297969722,1), (248126135,66967779072196,0), (248806535,122240007583696,1), 
  (252768600,38664024173597,1), (255830400,146321125975847,1), (257191200,42582577687472,1), (257311535,33556954374946,0), (258892200,59081750377472,0), (260373335,87385505276071,1), 
  (261954000,166738852179722,0), (263435135,141214056177196,0), (266496935,146129677696,0), (267177335,55418358189196,1), (269558735,53974680578821,1), (270239135,109246909090321,1), 
  (272500200,191075131897472,0), (272620535,107803231479946,1), (275682335,161631782381071,1), (279424535,75836084393071,1), (280324800,33095553390722,0), (281685600,124253482502972,0), 
  (281805935,74392406782696,0), (284867735,128220957683821,0), (286448400,53513279594597,0), (290871000,57431833108472,1), (290991335,40981582085446,0), (292572000,73931005798472,0), 
  (295633800,181588107600722,0), (296994600,77849559312347,1), (297795335,9014434998571,1), (298695600,94348732002347,1), (300176735,7570757388196,0), (301757400,7109356403972,0), 
  (304819200,114766458206222,1), (306180000,11027909917847,1), (307881000,27527082607847,0), (310042535,29432161202446,1), (310942800,135184184410097,1), (312303600,31445636121722,1), 
  (313104335,83260712103571,0), (317066400,155601910613972,0), (318547535,135645585394321,1), (321489000,159520464127847,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (194896477400625, 1, [
  (1481135,26977453290743,0), (6924335,127416167041118,0), (7604735,164333065934993,0), (10666535,38114394856493,0), (16109735,138553108606868,0), (16790135,175470007500743,0), 
  (19171535,12334437528368,0), (22233335,81012243850493,1), (22913735,117929142744368,0), (29037335,60388277987993,0), (31418735,92149185416243,0), (32099135,129066084310118,0), 
  (35160935,2847413231618,0), (37542335,34608320659868,0), (44346335,13984354797368,0), (47408135,82662161119493,1), (49789535,114423068547743,1), (53531735,25121296363118,1), 
  (56593535,93799102685243,0), (58974935,125560010113493,1), (62717135,36258237928868,1), (65778935,104936044250993,1), (68840735,173613850573118,0), (74964335,116072985816743,0), 
  (77345735,147833893244993,0), (80407535,21615222166493,1), (83469335,90293028488618,1), (89592935,32752163732243,0), (90273335,69669062626118,0), (92654735,101429970054368,1), 
  (96396935,12128197869743,1), (98778335,43889105297993,0), (99458735,80806004191868,0), (102520535,149483810513993,1), (104901935,181244717942243,0), (105582335,23265139435493,1), 
  (108644135,91942945757618,1), (114087335,192381659507993,1), (117829535,103079887323368,1), (127014935,114216828889118,1), (133138535,56675964132743,0), (136200335,125353770454868,0), 
  (138581735,157114677883118,0), (139262135,194031576776993,0), (148447535,10272040942118,1), (151509335,78949847264243,0), (160014335,53169889936118,1), (163756535,158764595152118,1), 
  (166818335,32545924073618,1), (169199735,64306831501868,0), (169880135,101223730395743,1), (172261535,132984637823993,1), (175323335,6765966745493,1), (176003735,43682865639368,1), 
  (181446935,144121579389743,1), (182127335,181038478283618,0), (184508735,17902908311243,0), (187570535,86580714633368,1), (188250935,123497613527243,0), (190632335,155258520955493,1), 
  (191312735,192175419849368,1), (194374535,65956748770868,1), (196755935,97717656199118,0), (197436335,134634555092993,0), (199817735,166395462521243,1), (202879535,40176791442743,1), 
  (205941335,108854597764868,0), (212064935,51313733008493,0), (215126735,119991539330618,1), (215807135,156908438224493,0), (221250335,62450674574243,1), (221930735,99367573468118,0), 
  (227373935,4909809817868,0), (228054335,41826708711743,1), (230435735,73587616139993,1), (231116135,110504515033868,0), (233497535,142265422462118,1), (234177935,179182321355993,0), 
  (237239735,52963650277493,1), (240301535,121641456599618,1), (243363335,190319262921743,1), (246425135,64100591843243,0), (251868335,164539305593618,1), (252548735,6559727086868,1), 
  (258672335,143915339731118,0), (261734135,17696668652618,1), (264115535,49457576080868,0), (264795935,86374474974743,1), (270919535,28833610218368,0), (273981335,97511416540493,1), 
  (279424535,3053652890243,1), (288609935,14190594455993,0), (292352135,119785299671993,1), (297795335,25327536021743,1), (301537535,130922241237743,0), (303918935,162683148665993,0), 
  (310722935,142059182803493,0), (313104335,173820090231743,0), (316846535,84518318047118,1), (319227935,116279225475368,0), (319908335,153196124369243,1), (321489000,1,1)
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
private def list21 : List ℕ := [2137, 3292, 5182, 5917, 7072, 8962, 9697, 10852, 11587, 14632, 15367, 16522, 20302, 24817, 27862, 28597, 29752, 30487, 31642, 32377, 33532, 39202, 41092, 42982, 46762, 49387, 50542, 52432, 53167, 54322, 56212, 56947, 58102, 58837, 59992, 60727, 62617, 66397, 68287, 70177, 71332, 72067, 73222, 75112, 77737, 80782, 81517, 84562, 89077, 90232, 95902, 96637, 97792, 98527, 99682, 101572, 104197, 106087, 109132, 112912, 116692, 117427, 118582, 120472, 122362, 123097, 124987, 126877, 129922, 131812, 134437, 135592, 141262, 141997, 145042, 150712, 151447, 153337, 155227, 157117, 158272, 160162, 160897, 162787, 164677, 165832, 167722, 169612, 170347, 171502, 173392, 175282, 177172, 179062, 180952, 182842, 185467, 191137, 192292, 193027, 197962]
set_option maxRecDepth 4096 in
private def listSurvA : List ℕ := [247, 1402, 4027, 12742, 13477, 18412, 19147, 21037, 22192, 22927, 24082, 25972, 34267, 35422, 37312, 38047, 39937, 41827, 43717, 44872, 47497, 48652, 51277, 61882, 63772, 65662, 67552, 69442, 75847, 77002, 78892, 79627, 82672, 85297, 86452, 87187, 88342, 90967, 92122, 94012, 94747, 100417, 103462, 105352]
set_option maxRecDepth 4096 in
private def listSurvB : List ℕ := [107242, 107977, 109867, 111022, 113647, 114802, 115537, 119317, 124252, 126142, 128032, 128767, 132547, 133702, 136327, 137482, 138217, 139372, 143152, 143887, 145777, 146932, 147667, 148822, 152602, 154492, 156382, 162052, 163942, 166567, 172237, 174127, 176017, 179797, 181687, 183577, 184732, 186622, 188512, 189247, 190402, 194182, 194917, 196072]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,0,21),(12,0,35),(15,0,6),(16,0,5),(4,0,79),(5,0,78),(8,0,19),(9,0,12),(10,0,4),(17,0,3),(13,0,85),(6,0,45),(14,0,28),(18,0,15),(19,0,4),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,29,6),(12,56,20),(15,70,78),(16,121,132),(4,72,192),(5,187,105),(8,23,45),(9,36,57),(10,61,69),(17,61,63),(13,160,78),(7,0,37),(14,13,49),(18,72,94),(19,49,59),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,54,50),(12,58,54),(15,80,96),(16,128,148),(4,75,63),(5,191,177),(8,94,20),(9,96,22),(10,43,57),(17,35,49),(13,154,142),(7,40,99),(14,15,80),(18,162,190),(19,54,68),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,46,50),(12,6,12),(15,22,40),(16,13,42),(4,10,25),(5,5,19),(8,41,79),(9,10,51),(10,84,98),(17,73,86),(13,195,9),(6,69,44),(14,4,78),(18,185,17),(19,9,21),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,13,31),(12,61,84),(15,92,112),(16,135,161),(4,78,138),(5,194,50),(8,61,102),(9,49,93),(10,24,42),(17,15,29),(13,150,3),(7,91,36),(14,16,99),(18,47,96),(19,60,74),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,37,12),(12,63,31),(15,102,123),(16,141,176),(4,82,5),(5,197,116),(8,23,81),(9,106,57),(10,8,30),(17,109,14),(13,146,71),(7,22,97),(14,18,125),(18,139,192),(19,63,81),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,28,12),(12,11,76),(15,46,71),(16,32,72),(4,20,171),(5,10,158),(8,73,33),(9,24,84),(10,48,72),(17,28,56),(13,190,141),(6,56,42),(14,8,123),(18,163,19),(19,17,36),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,61,59),(12,65,62),(15,113,1),(16,151,192),(4,86,80),(5,200,189),(8,94,59),(9,58,22),(10,110,17),(17,90,114),(13,143,137),(7,67,35),(14,20,150),(18,25,99),(19,69,91),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,53,59),(12,14,22),(15,55,85),(16,41,87),(4,23,43),(5,12,29),(8,41,7),(9,79,51),(10,32,60),(17,10,36),(13,186,2),(6,3,84),(14,10,148),(18,51,121),(19,20,43),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,45,21),(12,70,42),(15,129,37),(16,163,20),(4,92,26),(5,2,128),(8,23,12),(9,69,57),(10,79,111),(17,47,81),(13,135,67),(7,48,34),(14,25,1),(18,3,101),(19,76,100),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,36,21),(12,19,86),(15,75,119),(16,59,119),(4,30,186),(5,15,173),(8,73,67),(9,92,84),(10,0,36),(17,84,3),(13,180,136),(6,75,83),(14,14,201),(18,30,124),(19,27,62),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,7,6),(12,73,72),(15,4,52),(16,168,37),(4,96,94),(5,4,3),(8,94,93),(9,23,22),(10,61,101),(17,24,63),(13,132,131),(7,98,94),(14,27,26),(18,102,195),(19,78,109),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,52,31),(12,78,51),(15,25,82),(16,185,68),(4,106,44),(5,9,140),(8,23,49),(9,33,57),(10,24,75),(17,101,29),(13,126,59),(7,74,92),(14,32,77),(18,77,198),(19,86,128),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,26,59),(12,32,74),(15,126,61),(16,97,195),(4,49,152),(5,22,120),(8,0,58),(9,66,12),(10,32,92),(17,95,36),(13,162,58),(6,79,40),(14,23,121),(18,81,26),(19,48,98),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,17,21),(12,0,5),(15,69,6),(16,12,131),(4,121,134),(5,17,24),(8,94,62),(9,56,22),(10,79,22),(17,16,81),(13,114,121),(7,33,90),(14,38,174),(18,33,201),(19,99,159),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,11,21),(12,37,53),(15,12,91),(16,111,22),(4,56,91),(5,26,66),(8,41,11),(9,76,51),(10,0,67),(17,55,3),(13,151,189),(6,63,39),(14,29,173),(18,58,29),(19,58,117),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,43,6),(12,3,39),(15,79,23),(16,23,146),(4,127,2),(5,18,93),(8,61,39),(9,7,93),(10,61,10),(17,111,63),(13,111,184),(7,77,32),(14,40,200),(18,123,108),(19,102,166),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,34,6),(12,40,83),(15,21,107),(16,118,39),(4,60,167),(5,28,133),(8,0,92),(9,31,12),(10,102,54),(17,31,104),(13,147,54),(6,12,80),(14,31,199),(18,150,133),(19,61,124),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,4,50),(12,6,69),(15,89,40),(16,31,159),(4,131,76),(5,20,167),(8,23,14),(9,65,57),(10,43,2),(17,91,49),(13,105,48),(7,14,89),(14,41,24),(18,9,1),(19,106,173),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,58,50),(12,43,30),(15,34,120),(16,127,57),(4,64,40),(5,31,7),(8,73,69),(9,90,84),(10,84,39),(17,12,86),(13,144,120),(6,49,38),(14,34,22),(18,35,32),(19,67,135),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,25,31),(12,8,16),(15,101,56),(16,40,174),(4,136,153),(5,21,35),(8,94,95),(9,18,22),(10,24,107),(17,66,29),(13,101,117),(7,56,31),(14,42,45),(18,106,109),(19,111,181),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,33,41),(12,17,26),(15,128,103),(16,65,17),(4,148,168),(5,25,49),(8,94,27),(9,89,22),(10,96,70),(17,6,98),(13,89,113),(7,85,86),(14,46,119),(18,172,4),(19,125,201),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,57,21),(12,19,57),(15,2,119),(16,71,35),(4,151,41),(5,27,113),(8,61,1),(9,42,93),(10,79,58),(17,102,81),(13,84,177),(7,18,28),(14,47,147),(18,61,112),(19,129,7),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,16,6),(12,21,2),(15,14,131),(16,80,54),(4,156,109),(5,30,186),(8,23,85),(9,101,57),(10,61,45),(17,79,63),(13,79,37),(7,63,84),(14,50,172),(18,154,6),(19,136,15),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,2,31),(12,27,67),(15,38,26),(16,96,84),(4,162,55),(5,34,127),(8,61,43),(9,4,93),(10,24,18),(17,38,29),(13,69,172),(7,41,83),(14,53,21),(18,131,8),(19,144,30),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,15,12),(12,63,59),(15,124,123),(16,194,191),(4,95,88),(5,48,38),(8,73,72),(9,86,84),(10,48,47),(17,57,56),(13,115,106),(6,22,76),(14,44,43),(18,41,142),(19,96,199),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,49,59),(12,32,47),(15,59,61),(16,110,114),(4,169,201),(5,37,73),(8,94,99),(9,14,22),(10,110,112),(17,112,114),(13,63,100),(7,24,82),(14,59,76),(18,111,12),(19,151,45),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,9,41),(12,34,77),(15,67,74),(16,117,129),(4,172,73),(5,39,139),(8,61,78),(9,74,93),(10,96,103),(17,92,98),(13,57,166),(7,69,26),(14,62,96),(18,196,116),(19,155,56),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,1,41),(12,68,38),(15,10,19),(16,4,19),(4,105,35),(5,51,178),(8,0,26),(9,100,12),(10,14,20),(17,13,19),(13,107,32),(6,4,74),(14,48,94),(18,20,143),(19,105,13),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,32,21),(12,37,23),(15,76,91),(16,126,143),(4,175,149),(5,41,14),(8,23,54),(9,28,57),(10,79,89),(17,69,81),(13,55,25),(7,5,80),(14,63,117),(18,89,13),(19,157,64),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,56,6),(12,40,55),(15,88,107),(16,133,157),(4,179,19),(5,43,82),(8,94,32),(9,85,22),(10,61,77),(17,50,63),(13,50,93),(7,50,25),(14,67,145),(18,179,118),(19,160,72),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,48,6),(12,73,15),(15,31,52),(16,21,56),(4,114,180),(5,54,117),(8,41,84),(9,2,51),(10,102,1),(17,85,104),(13,98,164),(6,77,73),(14,51,144),(18,199,145),(19,115,26),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,14,50),(12,43,87),(15,100,120),(16,139,171),(4,181,89),(5,45,149),(8,61,6),(9,39,93),(10,43,62),(17,26,49),(13,47,156),(7,100,78),(14,71,170),(18,67,16),(19,163,79),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,8,50),(12,75,48),(15,42,66),(16,29,67),(4,116,52),(5,57,190),(8,0,64),(9,59,12),(10,84,106),(17,64,86),(13,92,24),(6,25,33),(14,55,168),(18,93,42),(19,120,33),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,39,31),(12,46,33),(15,110,132),(16,149,187),(4,185,165),(5,47,23),(8,23,89),(9,99,57),(10,24,49),(17,7,29),(13,40,19),(7,29,23),(14,74,198),(18,158,119),(19,167,88),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,30,31),(12,78,79),(15,53,82),(16,38,85),(4,120,125),(5,60,63),(8,73,42),(9,11,84),(10,66,93),(17,43,68),(13,90,91),(6,59,72),(14,57,197),(18,182,149),(19,122,40),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,55,12),(12,81,25),(15,64,99),(16,50,100),(4,126,195),(5,62,129),(8,41,18),(9,72,51),(10,48,80),(17,21,56),(13,86,155),(6,8,32),(14,61,19),(18,70,44),(19,127,52),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,38,41),(12,85,1),(15,83,127),(16,64,130),(4,135,143),(5,67,76),(8,73,77),(9,82,84),(10,14,56),(17,97,19),(13,76,87),(6,81,30),(14,65,72),(18,45,48),(19,139,70),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,0,21),(12,0,35),(15,95,6),(16,70,145),(4,139,14),(5,68,141),(8,41,53),(9,35,51),(10,0,41),(17,76,3),(13,70,149),(6,31,70),(14,69,92),(18,137,155),(19,142,77),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,20,6),(12,3,66),(15,106,23),(16,77,158),(4,142,85),(5,71,16),(8,0,31),(9,95,12),(10,102,29),(17,59,104),(13,68,11),(6,64,29),(14,73,115),(18,24,50),(19,146,83),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,54,50),(12,58,54),(15,36,96),(16,193,81),(4,7,196),(5,59,46),(8,23,57),(9,25,57),(10,43,97),(17,113,49),(13,20,5),(7,79,20),(14,83,143),(18,97,126),(19,187,138),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,46,50),(12,6,12),(15,117,40),(16,86,173),(4,147,160),(5,72,85),(8,73,5),(9,48,84),(10,84,16),(17,33,86),(13,65,80),(6,13,68),(14,75,142),(18,117,156),(19,150,93),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,13,31),(12,61,84),(15,47,112),(16,200,98),(4,13,68),(5,61,111),(8,94,34),(9,81,22),(10,24,83),(17,94,29),(13,16,74),(7,15,75),(14,85,166),(18,184,23),(19,192,145),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,37,12),(12,63,31),(15,57,123),(16,3,112),(4,18,144),(5,64,184),(8,61,10),(9,34,93),(10,8,71),(17,71,14),(13,10,140),(7,58,19),(14,86,195),(18,74,128),(19,195,152),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,53,59),(12,14,22),(15,8,85),(16,108,16),(4,158,176),(5,77,94),(8,73,44),(9,9,84),(10,32,100),(17,88,36),(13,52,73),(6,36,27),(14,79,17),(18,187,54),(19,158,114),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,45,21),(12,70,42),(15,86,37),(16,28,156),(4,28,161),(5,70,201),(8,61,48),(9,105,93),(10,79,34),(17,8,81),(13,199,133),(7,87,73),(14,91,70),(18,141,28),(19,2,171),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,36,21),(12,19,86),(15,29,119),(16,124,53),(4,166,118),(5,81,36),(8,0,101),(9,21,12),(10,0,74),(17,45,3),(13,42,200),(6,18,26),(14,81,68),(18,164,57),(19,165,132),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,27,50),(12,75,18),(15,109,66),(16,49,184),(4,37,100),(5,75,137),(8,94,105),(9,8,22),(10,43,6),(17,82,49),(13,192,62),(7,64,71),(14,93,114),(18,120,31),(19,14,185),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,5,12),(12,29,44),(15,73,44),(16,155,113),(4,178,8),(5,88,114),(8,73,9),(9,46,84),(10,48,21),(17,78,56),(13,29,61),(6,71,24),(14,87,165),(18,122,62),(19,180,162),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,35,59),(12,82,28),(15,133,115),(16,69,30),(4,48,119),(5,79,147),(8,94,38),(9,78,22),(10,110,91),(17,18,114),(13,183,56),(7,93,16),(14,98,192),(18,189,135),(19,23,3),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,43,6),(12,3,39),(15,35,23),(16,94,79),(4,59,140),(5,84,163),(8,94,71),(9,45,22),(10,61,51),(17,72,63),(13,175,49),(7,6,68),(14,104,66),(18,56,36),(19,34,28),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,34,6),(12,40,83),(15,114,107),(16,181,170),(4,193,97),(5,92,1),(8,41,22),(9,64,51),(10,102,95),(17,108,104),(13,12,122),(6,43,23),(14,95,64),(18,84,65),(19,194,189),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,4,50),(12,6,69),(15,45,40),(16,101,95),(4,62,9),(5,86,33),(8,61,51),(9,104,93),(10,43,38),(17,53,49),(13,173,118),(7,51,13),(14,107,90),(18,148,138),(19,37,35),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,58,50),(12,43,30),(15,122,120),(16,190,186),(4,197,173),(5,96,74),(8,0,104),(9,17,12),(10,84,81),(17,89,86),(13,6,185),(6,78,65),(14,97,89),(18,171,166),(19,198,196),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,25,31),(12,8,16),(15,54,56),(16,107,109),(4,66,81),(5,87,100),(8,23,25),(9,55,57),(10,24,26),(17,27,29),(13,168,182),(7,101,66),(14,109,112),(18,34,39),(19,41,42),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,51,12),(12,11,49),(15,65,71),(16,116,125),(4,70,157),(5,90,175),(8,94,106),(9,6,22),(10,8,13),(17,9,14),(13,163,43),(7,30,12),(14,111,138),(18,127,140),(19,47,53),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,3,59),(12,50,41),(15,17,32),(16,8,33),(4,6,189),(5,99,83),(8,0,37),(9,88,12),(10,32,44),(17,23,36),(13,197,181),(6,10,21),(14,101,163),(18,38,69),(19,6,19),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,24,41),(12,52,71),(15,27,48),(16,18,51),(4,12,61),(5,102,150),(8,73,13),(9,41,84),(10,14,31),(17,4,19),(13,193,41),(6,47,62),(14,102,189),(18,130,170),(19,11,24),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,16,6),(12,21,2),(15,108,131),(16,147,182),(4,84,45),(5,95,55),(8,61,17),(9,30,93),(10,61,86),(17,40,63),(13,145,110),(7,106,11),(14,116,39),(18,86,144),(19,66,85),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,2,31),(12,27,67),(15,125,26),(16,160,10),(4,90,190),(5,97,198),(8,94,76),(9,40,22),(10,24,59),(17,1,29),(13,138,34),(7,81,10),(14,120,88),(18,64,147),(19,73,97),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,49,59),(12,32,47),(15,11,61),(16,175,48),(4,98,137),(5,101,134),(8,23,30),(9,52,57),(10,110,35),(17,74,114),(13,130,167),(7,59,9),(14,126,137),(18,40,151),(19,80,116),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,40,59),(12,65,4),(15,93,1),(16,66,140),(4,36,93),(5,110,176),(8,73,83),(9,73,84),(10,32,76),(17,110,36),(13,176,33),(6,85,60),(14,113,136),(18,66,177),(19,32,75),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,9,41),(12,34,77),(15,20,74),(16,180,63),(4,102,3),(5,103,11),(8,94,4),(9,3,22),(10,96,19),(17,54,98),(13,127,28),(7,113,62),(14,129,162),(18,132,46),(19,84,123),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,32,21),(12,37,23),(15,33,91),(16,189,76),(4,108,77),(5,104,80),(8,61,88),(9,62,93),(10,79,7),(17,30,81),(13,123,97),(7,39,7),(14,131,187),(18,18,153),(19,90,134),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,56,6),(12,40,55),(15,43,107),(16,199,93),(4,111,155),(5,106,144),(8,23,66),(9,13,57),(10,61,113),(17,11,63),(13,119,159),(7,88,60),(14,133,12),(18,113,49),(19,94,143),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,48,6),(12,73,15),(15,121,52),(16,91,183),(4,47,112),(5,118,185),(8,73,16),(9,38,84),(10,102,37),(17,48,104),(13,165,27),(6,19,17),(14,118,11),(18,134,80),(19,44,95),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,8,50),(12,75,48),(15,130,66),(16,99,201),(4,51,184),(5,122,58),(8,41,98),(9,98,51),(10,84,23),(17,25,86),(13,158,95),(6,55,58),(14,122,37),(18,22,181),(19,50,101),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,30,31),(12,78,79),(15,5,82),(16,105,11),(4,54,57),(5,124,125),(8,0,75),(9,50,12),(10,66,11),(17,5,68),(13,152,157),(6,2,16),(14,124,60),(18,115,83),(19,55,110),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,22,59),(12,50,10),(15,84,32),(16,26,154),(4,130,42),(5,112,32),(8,94,80),(9,37,22),(10,110,65),(17,41,114),(13,108,15),(7,44,57),(14,139,110),(18,68,53),(19,104,170),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,47,41),(12,52,45),(15,97,48),(16,36,167),(4,133,113),(5,115,98),(8,61,56),(9,97,93),(10,96,53),(17,20,98),(13,102,83),(7,95,4),(14,141,135),(18,161,157),(19,108,177),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,0,21),(12,0,35),(15,49,6),(16,137,78),(4,69,150),(5,131,13),(8,73,87),(9,71,84),(10,0,82),(17,37,3),(13,139,14),(6,57,14),(14,134,158),(18,73,87),(19,71,147),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,29,6),(12,56,20),(15,118,78),(16,55,198),(4,141,58),(5,121,42),(8,94,8),(9,1,22),(10,61,27),(17,96,63),(13,94,7),(7,70,3),(14,146,185),(18,136,160),(19,119,191),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,37,12),(12,63,31),(15,9,123),(16,75,46),(4,154,74),(5,126,53),(8,94,47),(9,70,22),(10,8,108),(17,32,14),(13,81,1),(7,102,55),(14,151,58),(18,2,60),(19,133,12),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,28,12),(12,11,76),(15,90,71),(16,165,138),(4,83,38),(5,138,91),(8,41,100),(9,94,51),(10,48,33),(17,67,56),(13,125,75),(6,28,11),(14,140,56),(18,27,90),(19,87,174),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,19,41),(12,68,7),(15,30,19),(16,90,74),(4,159,22),(5,130,195),(8,23,103),(9,80,57),(10,96,87),(17,106,98),(13,72,134),(7,76,54),(14,155,108),(18,186,63),(19,141,25),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,27,50),(12,75,18),(15,63,66),(16,115,122),(4,170,39),(5,136,8),(8,23,36),(9,47,57),(10,43,46),(17,42,49),(13,60,129),(7,108,1),(14,160,182),(18,52,165),(19,154,51),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,18,50),(12,24,64),(15,3,13),(16,2,9),(4,101,198),(5,146,44),(8,73,91),(9,68,84),(10,84,90),(17,80,86),(13,109,196),(6,34,54),(14,149,181),(18,78,191),(19,103,8),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,44,31),(12,27,9),(15,15,26),(16,7,27),(4,107,71),(5,148,109),(8,41,68),(9,20,51),(10,66,78),(17,62,68),(13,103,64),(6,66,9),(14,152,7),(18,167,98),(19,107,16),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,5,12),(12,29,44),(15,24,44),(16,15,47),(4,110,146),(5,152,182),(8,0,46),(9,77,12),(10,48,63),(17,39,56),(13,99,128),(6,15,53),(14,153,36),(18,55,193),(19,112,22),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,26,59),(12,32,74),(15,39,61),(16,25,62),(4,115,16),(5,154,56),(8,73,21),(9,32,84),(10,32,50),(17,17,36),(13,96,191),(6,51,7),(14,157,54),(18,146,100),(19,118,31),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,60,41),(12,85,60),(15,105,127),(16,144,178),(4,183,128),(5,142,89),(8,94,50),(9,67,22),(10,96,114),(17,75,98),(13,44,188),(7,61,114),(14,167,84),(18,7,168),(19,164,82),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,17,21),(12,0,5),(15,116,6),(16,153,196),(4,188,199),(5,143,157),(8,61,24),(9,19,93),(10,79,105),(17,58,81),(13,39,53),(7,115,52),(14,171,106),(18,105,71),(19,169,92),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,11,21),(12,37,53),(15,60,91),(16,45,92),(4,124,163),(5,160,199),(8,0,82),(9,44,12),(10,0,25),(17,93,3),(13,88,124),(6,37,6),(14,159,105),(18,125,103),(19,126,46),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,34,6),(12,40,83),(15,68,107),(16,52,106),(4,129,32),(5,162,69),(8,73,60),(9,103,84),(10,102,12),(17,70,104),(13,82,187),(6,67,52),(14,161,132),(18,11,197),(19,130,57),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,58,50),(12,43,30),(15,77,120),(16,61,123),(4,132,103),(5,165,135),(8,41,35),(9,54,51),(10,84,3),(17,51,86),(13,77,51),(6,20,5),(14,164,156),(18,107,104),(19,137,65),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,25,31),(12,8,16),(15,7,56),(16,172,43),(4,200,17),(5,151,172),(8,61,63),(9,91,93),(10,24,68),(17,107,29),(13,31,46),(7,21,112),(14,175,179),(18,169,174),(19,179,113),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,51,12),(12,11,49),(15,18,71),(16,179,60),(4,1,87),(5,153,40),(8,23,40),(9,43,57),(10,8,55),(17,87,14),(13,26,116),(7,65,49),(14,176,6),(18,59,75),(19,183,121),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,10,59),(12,14,80),(15,28,85),(16,188,73),(4,4,164),(5,156,107),(8,94,15),(9,102,22),(10,110,40),(17,65,114),(13,21,178),(7,2,111),(14,178,35),(18,152,175),(19,186,131),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,3,59),(12,50,41),(15,111,32),(16,83,166),(4,145,122),(5,171,145),(8,41,70),(9,16,51),(10,32,85),(17,103,36),(13,66,45),(6,41,50),(14,169,33),(18,173,200),(19,148,89),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,33,41),(12,17,26),(15,41,103),(16,197,88),(4,11,33),(5,159,180),(8,61,97),(9,53,93),(10,96,28),(17,44,98),(13,17,38),(7,46,47),(14,180,52),(18,37,76),(19,190,140),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,5),(2,0,7),(11,57,21),(12,19,57),(15,51,119),(16,1,103),(4,15,104),(5,161,52),(8,23,74),(9,5,57),(10,79,15),(17,22,81),(13,13,112),(7,96,109),(14,183,82),(18,129,178),(19,193,149),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,5),(2,10,5),(11,16,6),(12,21,2),(15,62,131),(16,6,120),(4,21,177),(5,164,119),(8,94,52),(9,63,22),(10,61,5),(17,2,63),(13,8,174),(7,27,45),(14,186,103),(18,14,79),(19,197,156),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,42,50),(12,24,36),(15,72,13),(16,14,134),(4,24,50),(5,166,193),(8,61,29),(9,15,93),(10,43,109),(17,99,49),(13,4,36),(7,72,107),(14,188,130),(18,110,180),(19,200,161),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,2,31),(12,27,67),(15,81,26),(16,24,150),(4,27,123),(5,168,65),(8,23,3),(9,75,57),(10,24,99),(17,77,29),(13,201,104),(7,8,43),(14,190,154),(18,194,82),(19,1,168),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,5),(2,12,13),(11,23,12),(12,29,13),(15,94,44),(16,34,162),(4,31,194),(5,170,132),(8,94,86),(9,29,22),(10,8,88),(17,60,14),(13,198,170),(7,53,105),(14,193,177),(18,88,183),(19,5,176),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,5),(2,8,11),(11,49,59),(12,32,47),(15,104,61),(16,44,177),(4,34,67),(5,174,6),(8,61,65),(9,87,93),(10,110,73),(17,34,114),(13,194,30),(7,104,42),(14,196,5),(18,176,85),(19,10,182),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,1,41),(12,68,38),(15,58,19),(16,142,89),(4,174,99),(5,181,108),(8,73,96),(9,61,84),(10,14,104),(17,52,19),(13,35,169),(6,61,48),(14,184,30),(18,91,5),(19,175,153),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,5),(2,6,3),(11,8,50),(12,75,48),(15,87,66),(16,164,136),(4,182,117),(5,188,123),(8,73,28),(9,27,84),(10,84,64),(17,105,86),(13,23,161),(6,82,1),(14,191,100),(18,159,114),(19,184,172),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,39,31),(12,46,33),(15,16,132),(16,82,58),(4,53,29),(5,179,155),(8,94,55),(9,60,22),(10,24,9),(17,46,29),(13,179,153),(7,110,103),(14,3,128),(18,21,188),(19,29,18),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,5),(2,2,1),(11,30,31),(12,78,79),(15,98,82),(16,169,152),(4,187,191),(5,192,196),(8,41,2),(9,83,51),(10,66,52),(17,83,68),(13,18,22),(6,35,46),(14,194,127),(18,43,10),(19,188,178),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,5),(2,4,9),(11,47,41),(12,52,45),(15,50,48),(16,104,102),(4,65,46),(5,183,169),(8,94,90),(9,26,22),(10,96,94),(17,100,98),(13,171,148),(7,17,38),(14,9,2),(18,95,92),(19,39,38),(20,0,101),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route21 (q : ℕ) (hq : q % 9450 ∈ ([247, 1402, 2137, 3292, 4027, 5182, 5917, 7072, 8962] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 198450 ∈ listSurvA ∨ q % 198450 ∈ listSurvB := by
  have hfin : ∀ r0 ∈ ([247, 1402, 2137, 3292, 4027, 5182, 5917, 7072, 8962] : List ℕ), ∀ j : Fin 21,
      r0 + 9450 * j.val ∈ list21 ∨ r0 + 9450 * j.val ∈ listSurvA ∨ r0 + 9450 * j.val ∈ listSurvB := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 21, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 21) = q % 198450 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([247, 1402, 4027, 12742, 13477, 18412, 19147, 21037, 22192, 22927, 24082, 25972, 34267, 35422, 37312, 38047, 39937, 41827, 43717, 44872, 47497, 48652, 51277, 61882, 63772, 65662, 67552, 69442, 75847, 77002, 78892, 79627, 82672, 85297, 86452, 87187, 88342, 90967, 92122, 94012, 94747, 100417, 103462, 105352] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([107242, 107977, 109867, 111022, 113647, 114802, 115537, 119317, 124252, 126142, 128032, 128767, 132547, 133702, 136327, 137482, 138217, 139372, 143152, 143887, 145777, 146932, 147667, 148822, 152602, 154492, 156382, 162052, 163942, 166567, 172237, 174127, 176017, 179797, 181687, 183577, 184732, 186622, 188512, 189247, 190402, 194182, 194917, 196072] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hA hB q _ hq
  have hq' : q % 9450 ∈ ([247, 1402, 2137, 3292, 4027, 5182, 5917, 7072, 8962] : List ℕ) := hq
  have bound : 21 ≤ 2 ^ (3240 * q + 545) :=
    le_trans (by decide : 21 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route21 q hq' with h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact hA q h
  · exact hB q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
