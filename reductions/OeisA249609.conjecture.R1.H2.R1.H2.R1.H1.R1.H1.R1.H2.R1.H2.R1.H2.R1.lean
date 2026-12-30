import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 209 on 16 classes mod 9450.
   Unconditionally proves 172/336 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (0 finite column-22 checks), H2 (0 finite column-23 checks), and H3 (0 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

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
private def orb2 : Orbit := (3564636075, 543522838, [
  (1199,846085169,0), (2520,2580457738,1), (3719,1864552619,0), (5040,1052756563,0), (6239,2883020069,0), (7560,3089691463,1), 
  (8759,336851444,0), (10080,1561990288,0), (11279,1355318894,0), (12600,34289113,1), (13799,2373786344,1), (15120,2071224013,1), 
  (16319,3392253794,0), (17640,543522838,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 1348394029, [
  (22680,12347842489,1), (45360,4098256144,1), (61679,14465241782,0), (68040,15097704604,1), (90720,6848118259,0), (113400,17847566719,0), 
  (136080,9597980374,0), (158760,1348394029,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (26723773125, 14161200272, [
  (594659,9046425361,1), (1445159,19651097236,0), (2125559,6755816236,0), (2465759,308175736,1), (3883259,17982628861,1), (4166759,21517519486,0), 
  (4506959,15069878986,1), (4677059,11846058736,0), (4903859,25363480486,0), (5697659,19226910361,1), (5953500,2283967772,0), (6434759,23072871361,0), 
  (6548159,3107809111,1), (6718259,26607761986,0), (7568759,10488660736,1), (8986259,1439340736,1), (9099659,8198051611,0), (9269759,4974231361,1), 
  (9609959,25250363986,0), (10006859,8820192361,1), (10800659,2683622236,1), (11537759,6529583236,0), (11821259,10064473861,1), (12558359,13910434861,0), 
  (14089259,11619825736,0), (14883059,5483255611,0), (15109859,19000677361,0), (15223259,25759388236,1), (15876000,18120277772,0), (17661359,24090919861,0), 
  (17860500,5253275897,0), (19192259,21800310736,1), (19475759,25335201361,1), (19815959,18887560861,1), (19986059,15663740611,0), (20212859,2457389236,1), 
  (20326259,9216100111,0), (22027259,3701670736,1), (22367459,23977803361,1), (22537559,20753983111,1), (23814000,20099816522,1), (24295259,5257022611,0), 
  (24918959,2344272736,1), (25315859,12637874236,1), (26109659,6501304111,0), (26846759,10347265111,1), (27130259,13882155736,0), (27470459,7434515236,1), 
  (27867359,17728116736,1), (28661159,11591546611,1), (29398259,15437507611,0), (29511659,22196218486,0), (30418859,22818359236,1), (31212659,16681789111,0), 
  (31949759,20527750111,1), (32743559,14391179986,0), (33736500,9212353397,0), (33764159,21772031611,0), (34614659,5652930361,0), (34784759,2429110111,1), 
  (35124959,22705242736,0), (35635259,13033781986,0), (35721000,23069124647,0), (37166159,10743172861,0), (37336259,7519352611,1), (38867159,5228743486,0), 
  (39604259,9074704486,1), (40398059,2938134361,0), (40624859,16455556111,1), (41674500,11191892147,0), (42155759,14164946986,1), (42269159,20923657861,1), 
  (42439259,17699837611,1), (42949559,8028376861,1), (43176359,21545798611,0), (43289759,1580736361,0), (44820659,26013900361,0), (44990759,22790080111,1), 
  (45330959,16342439611,0), (45501059,13118619361,1), (45727859,26636041111,0), (45841259,6670978861,1), (46521659,20499470986,1), (47258759,24345431986,1), 
  (47882459,21432682111,0), (48052559,18208861861,1), (49073159,25589713486,0), (49923659,9470612236,0), (50093759,6246791986,0), (50604059,23299104361,0), 
  (50830859,10092752986,1), (51597000,304429022,1), (52475159,14560854736,0), (52645259,11337034486,0), (53581500,14161200272,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (32662389375, 1230634217, [
  (27659,13882031146,1), (50400,781310342,1), (84359,23836283146,1), (103259,5379440896,1), (107100,20689814342,1), (113400,8385252842,1), 
  (141059,1128145771,1), (191459,28122141646,1), (245700,11288576342,1), (302400,31197080342,1), (333900,2336662217,1), (367859,8282764396,1), 
  (386759,22488311521,0), (396900,9940604717,1), (415800,5689309592,1), (474959,12568622896,0), (500159,9734426146,1), (531659,22522874896,0), 
  (556859,19688678146,1), (594659,15437383021,1), (651359,25391635021,0), (670259,6934792771,0), (708059,2683497646,1), (812700,14399280092,1), 
  (815159,6969356146,1), (840359,4135159396,0), (878159,32546253646,1), (900900,5447365967,0), (953759,24043663396,0), (957600,25355869967,1), 
  (963900,13051308467,1), (1041959,14123974771,0), (1098659,24078226771,0), (1134000,7452041717,0), (1184400,7002717842,0), (1325459,31232845396,0), 
  (1379700,17509983842,1), (1382159,8524708021,0), (1407359,5690511271,1), (1474200,28915897592,0), (1608959,15679326646,1), (1634159,12845129896,1), 
  (1665659,25633578646,1), (1690859,22799381896,0), (1701000,10562745467,0), (1719900,6311450342,1), (1728659,18548086771,0), (1751400,10113421592,0), 
  (1757700,30471249467,1), (1808100,30021925592,0), (1814400,17717364092,0), (1842059,5794201396,0), (1892459,125807896,0), (1917659,29954000521,1), 
  (2003400,7866802217,1), (2034900,11668773467,0), (2041200,32026601342,0), (2087759,27154367146,0), (2091600,31577277467,1), (2116800,15021420842,0), 
  (2125559,22903072021,1), (2175959,17234678521,0), (2257859,24354733771,0), (2268000,13673449217,1), (2295659,20103438646,1), (2318400,13224125342,0), 
  (2352359,30057690646,1), (2375100,470239967,1), (2381400,20828067842,0), (2400300,16576772717,0), (2513700,23731391342,0), (2551500,15228801092,0), 
  (2579159,4549919896,0), (2601900,14779477217,0), (2608200,2474915717,0), (2654759,28709719021,0), (2658600,2025591842,0), (2664900,22383419717,1), 
  (2692559,24458423896,0), (2742959,18790030396,0), (2768159,15955833646,0), (2797200,25286743217,1), (2799659,28744282396,0), (2853900,12532857842,0), 
  (2885400,16334829092,1), (2891700,4030267592,0), (2919359,31613042521,1), (2942100,3580943717,1), (2976059,8904905146,0), (3118500,18339504842,1), 
  (3168900,17890180967,1), (3175200,5585619467,0), (3225600,5136295592,0), (3231900,25494123467,0), (3259559,26013775771,1), (3364200,28397446967,1), 
  (3366659,30299634271,1), (3420900,15643561592,1), (3429659,23214142396,0), (3458700,7140971342,0), (3486359,506005021,1), (3515400,27049475342,1), 
  (3534300,22798180217,0), (3543059,10460257021,0), (3593459,4791863521,0), (3647700,29952798842,0), (3650159,14746115521,1), (3685500,21450208592,0), 
  (3713159,7660623646,1), (3735900,21000884717,0), (3788759,31820422771,1), (3792600,8246999342,0), (3826559,27569127646,0), (3931200,31508150717,1), 
  (3969000,23005560467,0), (3987900,18754265342,0), (3996659,24769494271,0), (4053359,2061356896,0), (4072259,16266904021,1), (4076100,9802351217,1), 
  (4082400,30160179092,1), (4101300,25908883967,0), (4160459,6347215396,1), (4214700,401113217,1), (4271400,20309617217,1), (4280159,9215975521,0), 
  (4309200,11807026967,1), (4336859,19170227521,1), (4359600,11357703092,1), (4365900,31715530967,1), (4384800,27464235842,1), (4443959,23456086021,1), 
  (4469159,20621889271,1), (4500659,747948646,0), (4525859,30576141271,0), (4592700,13362378842,1), (4677059,13570960771,0), (4727459,7902567271,1), 
  (4784159,17856819271,0), (4809359,15022622521,1), (4847159,10771327396,0), (4869900,27222292217,0), (4932900,2163845342,0), (4951800,30574939592,1), 
  (5036159,22177241146,0), (5067659,2303300521,1), (5103000,29226967967,0), (5130659,27880198021,0), (5153400,28777644092,1), (5187359,5172060646,1), 
  (5206259,19377607771,0), (5210100,16023758717,0), (5216400,3719197217,0), (5235300,32130291467,1), (5351159,19412171146,0), (5376359,16577974396,1), 
  (5386500,30782319842,0), (5443200,18028434467,1), (5493600,17579110592,0), (5659859,1024455646,0), (5670000,32337671717,1), (5697659,29435549896,1), 
  (5754359,6727412521,0), (5783400,6829900967,1), (5802300,2578605842,1), (5811059,16681664521,1), (5861459,11013271021,0), (5886659,8179074271,1), 
  (5915700,9733224467,0), (5918159,20967523021,1), (5943359,18133326271,0), (5953500,1230634217,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (97987168125, 43430286598, [
  (37800,84595266223,1), (170100,81691942723,1), (340200,21966430723,1), (396900,34720316098,1), (632459,59177458574,0), (718200,41667554473,0), 
  (737100,13256460223,1), (764759,90388186199,1), (821459,47771544824,1), (850500,38764230973,1), (972659,97439114699,0), (1020600,77025887098,0), 
  (1104959,30662674199,1), (1190700,17300375098,1), (1275059,799918199,0), (1331759,56170444949,0), (1482959,7850846699,1), (1568700,37001498848,0), 
  (1615259,39061574324,0), (1738800,75263154973,0), (1757700,46852060723,0), (1955459,77323230449,0), (2041200,12634319473,1), (2125559,47460474449,0), 
  (2333459,54511402949,1), (2352359,72968245199,0), (2419200,32335443223,1), (2522459,43105489199,0), (2551500,29432119723,1), (2589300,70597099348,0), 
  (2673659,92773059074,0), (2721600,67693775848,0), (2891700,7968263848,0), (3202859,21641633324,0), (3288600,97245461473,1), (3458700,37519949473,0), 
  (3524159,41446447199,1), (3826559,42794418824,0), (4120200,23003331973,1), (4139100,92579405848,1), (4166759,81056074949,0), (4309200,32853893848,1), 
  (4374659,88107003449,1), (4506959,21330562949,0), (4592700,96623320723,1), (4677059,89454975074,0), (4970700,18337276348,1), (4989600,87913350223,0), 
  (5073959,85099989824,0), (5273100,53695608973,0), (5443200,91957265098,0), (5499900,6723982348,1), (5527559,38128363199,0), (5735459,45179291699,1), 
  (5867759,76390019324,1), (6010200,23521782598,1), (6207959,16664507324,1), (6378059,84788919449,0), (6604859,12309522074,1), (6690600,78581238973,0), 
  (6718259,25063407449,0), (6774959,80433934199,0), (6804000,6101841598,0), (6841800,47266821223,1), (7058459,63325063574,0), (7144200,82625153848,0), 
  (7228559,33462307574,0), (7436459,40513236074,0), (7522200,4339109473,1), (7568759,71723963699,0), (7776659,78774892199,1), (7824600,39697442098,1), 
  (7994700,77959098223,1), (8135759,37506222449,1), (8286959,87173792324,1), (8391600,69249127723,1), (8419259,20397351824,1), (8505000,94756898473,1), 
  (8542800,37934709973,0), (8627159,27448280324,1), (8675100,35031386473,1), (8901900,86046927973,0), (8986259,84166778699,0), (9156359,54304022699,0), 
  (9393300,33268654348,0), (9412200,4857560098,0), (9477659,74108836574,1), (9525600,30365330848,0), (9609959,7332396074,0), (9780059,75456808199,1), 
  (10006859,2977410824,1), (10073700,88328110723,0), (10176959,71101822949,0), (10206000,85424787223,0), (10243800,28602598723,0), (10262700,191504473,1), 
  (10460459,53992952324,1), (10546200,63960931348,0), (10687259,79500723074,1), (10838459,31181124824,1), (10857359,49637967074,1), (10924200,83662055098,0), 
  (10943100,55250960848,0), (11027459,19775211074,0), (11094300,23936543098,0), (11113200,93512616973,1), (11178659,69442780949,0), (11226600,21033219598,1), 
  (11310959,2666340449,1), (11453400,72048761098,0), (11537759,28174111199,0), (11688959,77841681074,1), (11707859,96298523324,0), (11774700,78995999473,0), 
  (11907000,76092675973,1), (11944800,19270487473,0), (12029159,18116169074,1), (12161459,49326896699,1), (12303900,67382705473,1), (12388259,74834667449,1), 
  (12539459,26515069199,0), (12625200,74329943848,0), (12757500,71426620348,1), (12879659,64776725324,1), (13097700,49962764473,1), (13154400,62716649848,0), 
  (13182059,66124696949,0), (13389959,73175625449,1), (13494600,41252793973,1), (13522259,6399184949,1), (13578959,61769711699,0), (13608000,66760564723,1), 
  (13645800,9938376223,0), (13730159,13450113449,0), (13862459,44660841074,1), (14004900,58050594223,0), (14032559,14798085074,0), (14089259,70168611824,0), 
  (14326200,64997832598,1), (14345100,36586738348,0), (14458500,62094509098,0), (14496300,5272320598,1), (14580659,60110669699,1), (14628600,2368997098,0), 
  (14712959,91321397324,0), (14798700,40630653223,0), (14939759,18841999949,0), (15090959,68509569824,0), (15109859,86966412074,1), (15195600,31920682723,0), 
  (15223259,1733129324,0), (15346800,606264973,1), (15649200,35964597598,1), (15705900,48718482973,0), (15733559,10132029449,0), (16027200,55665721348,1), 
  (16281659,55444614074,0), (16329600,91024053973,1), (16413959,86655341699,0), (16640759,14175944324,0), (16791959,63843514199,1), (16810859,82300356449,0), 
  (16877700,50999665723,0), (16924259,95054241824,0), (17010000,48096342223,0), (17047800,89261321848,0), (17264459,35328729824,1), (17350200,26632486348,0), 
  (17406900,39386371723,0), (17491259,60836500574,0), (17642459,12516902324,1), (17860500,43430286598,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (115803016875, 97597172312, [
  (84359,114248991631,1), (510300,57893280812,0), (594659,94397045881,1), (764759,49178725006,0), (1020600,18189389312,0), (1104959,74545100131,1), 
  (1530900,94288514687,1), (1785359,9474833506,0), (2125559,34841208631,1), (2551500,14880731687,0), (2635859,14989262881,1), (3061800,90979857062,0), 
  (3146159,110940334006,0), (3316259,65722013131,0), (3572100,51275965562,1), (3656459,91088388256,0), (4082400,11572074062,0), (4336859,26018121631,1), 
  (4592700,87671199437,0), (4677059,51384496756,0), (5103000,47967307937,0), (5187359,31532551006,0), (5613300,8263416437,0), (5697659,11680605256,1), 
  (5867759,82265301256,0), (6123600,84362541812,0), (6207959,107631676381,0), (6633900,44658650312,1), (6888359,42561409756,1), (7144200,4954758812,0), 
  (7228559,67927784881,1), (7654500,81053884187,0), (7738859,48075839131,1), (8164800,41349992687,1), (8249159,28223893381,0), (8419259,98808589381,1), 
  (8675100,1646101187,0), (8759459,8371947631,1), (9185400,77745226562,1), (9439859,59104697881,0), (9695700,38041335062,0), (10290359,64619127256,1), 
  (10716300,74436568937,0), (10970759,115351877506,0), (11226600,34732677437,0), (11310959,24915235756,1), (11736900,110831802812,0), (11991359,75647986006,1), 
  (12247200,71127911312,1), (12331559,101014361131,1), (12757500,31424019812,0), (12841859,81162415381,0), (13267800,107523145187,0), (13352159,61310469631,1), 
  (13522259,16092148756,0), (13778100,67819253687,1), (13862459,41458523881,1), (14288400,28115362187,0), (14798700,104214487562,1), (14883059,1754632381,1), 
  (15309000,64510596062,1), (15393359,97705703506,0), (15819300,24806704562,0), (15903659,77853757756,1), (16073759,32635436881,0), (16329600,100905829937,1), 
  (16413959,58001812006,1), (16839900,61201938437,0), (17094359,108734562256,1), (17350200,21498046937,1), (17434559,18297920506,1), (17860500,97597172312,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (115803016875, 27090753164, [
  (18900,41305726664,1), (27659,98272605532,0), (84359,3792048907,1), (197759,46436969407,1), (340200,51354242414,1), (424559,15923793532,1), 
  (443459,61632285907,1), (623700,32972811164,1), (680400,75617731664,1), (783659,73764030532,0), (793800,45104555789,0), (869400,101964449789,1), 
  (1048259,18864822532,0), (1190700,112012965539,1), (1218359,82832203282,0), (1530900,20473437914,0), (1644300,105763278914,1), (2041200,56868671789,1), 
  (2068859,55260056407,0), (2125559,76582516657,0), (2295659,24746880532,1), (2381400,81132161039,1), (2484659,18619736782,0), (2494800,50618985164,0), 
  (2570400,107478879164,1), (2635859,36878625157,0), (2664900,62750729789,0), (2910600,15939351539,0), (2976059,49010369782,1), (3146159,112977750532,0), 
  (3175200,99145963664,1), (3231900,25987867289,1), (3345300,111277708289,0), (3402000,38119611914,0), (3429659,103787034907,1), (3486359,9306478282,0), 
  (3515400,7606436039,0), (3599759,51951398782,1), (3742200,62383101164,1), (3761100,76598074664,1), (3845459,67146715282,0), (4025700,44001669914,1), 
  (4082400,86646590414,1), (4252500,98778335039,1), (4271400,112993308539,1), (4592700,7238807414,1), (4695959,39574568407,1), (4847159,57833456782,0), 
  (5103000,43634041289,1), (5130659,48642741157,1), (5187359,69965201407,0), (5443200,67897530539,0), (5462100,82112504039,0), (5546459,12002421532,1), 
  (5697659,30261309907,0), (5726700,49516099289,1), (5783400,92161019789,1), (5886659,24134166157,1), (5953500,104292764414,0), (6378059,54524799157,1), 
  (6737159,112365036157,1), (6804000,49148470664,0), (6822900,63363444164,1), (6888359,14820907657,0), (6917400,18635294789,0), (7001759,57465828157,0), 
  (7163100,87626933414,0), (7247459,72661144657,0), (7398659,90920033032,0), (7427700,55030528664,1), (7587659,84792889282,1), (7673400,8219150414,0), 
  (7682159,81729317407,0), (7852259,29893681282,0), (7994700,18267666164,1), (8013600,32482639664,0), (8079059,115183522282,0), (8249159,63347886157,0), 
  (8334900,42531155414,0), (8438159,57220742407,1), (8505000,54662900039,0), (8589359,75479630782,1), (8872859,66288915157,1), (8929559,87611375407,1), 
  (9185400,103189878539,1), (9288659,29648595532,1), (9298800,72676702664,1), (9355500,115321623164,1), (9383159,26585023657,1), (9695700,23782095539,0), 
  (9798959,105747720907,0), (9950159,8203592407,0), (10149300,17532408914,0), (10206000,60177329414,0), (10224900,74392302914,1), (10565100,98655792164,1), 
  (10573859,11144621407,0), (10800659,96434462407,0), (10829700,66059387414,0), (10886400,108704307914,0), (10989659,90307318657,1), (11075400,19248009164,1), 
  (11254259,35408110657,1), (11415600,43511498414,0), (11424359,99375491407,0), (11499959,50603427157,1), (11651159,68862315532,0), (11736900,53560014164,0), 
  (11925900,79906732289,1), (12266100,104170221539,1), (12331559,93125804782,0), (12350459,23031280282,1), (12501659,41290168657,0), (12530700,71573816789,1), 
  (12690659,35163024907,0), (12700800,83705561414,0), (12776400,24762438539,1), (12870900,95837306039,0), (12955259,96066833782,1), (13116600,49025927789,1), 
  (13125359,44231197657,0), (13200959,111262150282,0), (13437900,59074443539,1), (13541159,7590878032,1), (13692359,25849766407,1), (13721400,40693012289,0), 
  (13967100,109684650914,0), (13975859,16659050782,1), (14051459,83690003407,0), (14288400,3930149789,0), (14391659,95821748032,1), (14477400,30276867914,1), 
  (14486159,92758176157,1), (14542859,114080636407,0), (14798700,40325383664,1), (14817600,54540357164,1), (14883059,10409364157,0), (14901959,56117856532,0), 
  (15053159,74376744907,1), (15242159,68249601157,1), (15252300,34075697039,1), (15309000,76720617539,0), (15393359,86508489532,1), (15422400,46207441664,1), 
  (15649200,100984106789,1), (15668100,115199080289,1), (15676859,77317773907,1), (15733559,98640234157,0), (15903659,46804598032,0), (15932700,82602675539,0), 
  (15989400,9444579164,0), (16159500,21576323789,0), (16178400,35791297289,0), (16243859,58936342657,1), (16272900,106866164789,0), (16357259,101581263157,1), 
  (16527359,49745627032,0), (16584059,71068087282,1), (16602959,973562782,0), (16783200,27458381789,1), (16953300,39590126414,0), (17028900,96450020414,1), 
  (17037659,10041735532,1), (17207759,74009116282,0), (17369100,4910492789,1), (17377859,22173480157,1), (17434559,43495940407,0), (17453459,89204432782,1), 
  (17604659,107463321157,1), (17633700,88117104914,0), (17793659,101336177407,1), (17860500,27090753164,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 129217367771, [
  (56700,75402192896,0), (510300,232803802646,0), (1077300,282575062646,1), (1530900,146015168021,1), (1871100,117085623146,1), (2125559,139640772748,1), 
  (3061800,162812968271,0), (3628800,212584228271,1), (4082400,76024333646,0), (4422600,47094788771,0), (4932900,150681223646,1), (5103000,283197203396,1), 
  (5159700,229382028521,0), (6463800,167479023896,1), (7654500,213206369021,1), (7711200,159391194146,0), (8079059,106978383373,0), (8164800,22831299521,1), 
  (9185400,230004169271,0), (10716300,246801969521,0), (11566800,27497355146,1), (11736900,160013334896,0), (12048059,183190625248,0), (12077100,131083790021,0), 
  (12587400,234670224896,0), (13834800,226582395146,1), (14118300,251468025146,0), (14288400,90022500521,1), (15309000,3233865896,1), (15365700,243380195396,1), 
  (15819300,106820300771,0), (16386300,156591560771,0), (16669800,181477190771,0), (16839900,20031666146,1), (17690400,94688556146,0), (17860500,227204535896,1), 
  (17917200,173389361021,1), (18370800,36829466396,0), (18937800,86600726396,0), (19986059,41653604623,0), (20241900,24697721771,0), (20468700,103398526646,1), 
  (21489300,16609892021,0), (22283100,145081956896,1), (22793400,248668391771,0), (22963500,87222867146,1), (23020200,33407692271,0), (23473800,190809302021,1), 
  (24040800,240580562021,0), (24324300,265466192021,1), (24494400,104020667396,0), (24834600,75091122521,1), (25344900,178677557396,0), (25939559,8991215248,1), 
  (26592300,170589727646,1), (27045900,34029833021,1), (27386100,5100288146,0), (28066500,241202702771,1), (28123200,187387527896,0), (28576800,50827633271,1), 
  (29427300,125484523271,0), (29908559,85203457123,0), (30447900,38695888646,0), (30674700,117396693521,0), (31128300,274798303271,1), (31695300,30608058896,0), 
  (32999400,262666558646,1), (33169500,101221034021,0), (33226200,47405859146,1), (33679800,204807468896,0), (34246800,254578728896,1), (35777700,271376529146,1), 
  (37846559,237627940873,0), (38329200,201385694771,0), (38782800,64825800146,0), (39349800,114597060146,1), (39633300,139482690146,1), (40143600,243069125021,1), 
  (40824000,185210035271,0), (41901300,44606225771,0), (42354900,202007835521,1), (43205400,276664725521,1), (43800059,204965551498,1), (44906400,132017001146,1), 
  (45246600,103087456271,0), (46437300,148814801396,0), (47769059,281177793373,1), (48478500,269199036521,1), (48535200,215383861646,0), (48988800,78823967021,0), 
  (50349600,257067291896,1), (50859900,66692222396,1), (51030000,199208202146,0), (52107300,58604392646,0), (53581500,129217367771,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 258868174171, [
  (594659,578989623323,0), (2125559,335421519698,0), (3146159,760965792698,1), (4336859,375549598073,1), (7654500,468840677296,0), (9269759,668577891323,1), 
  (10800659,425009787698,0), (15903659,788962126448,1), (17434559,545394022823,1), (19645859,585522101198,0), (22027259,696574225073,0), (22963500,6901170421,1), 
  (24578759,878550394448,0), (25089059,209438017823,1), (27300359,249566096198,1), (28831259,5997992573,0), (29171459,147846083573,1), (29681759,360618220073,0), 
  (30618000,216873673546,1), (32233259,542594389448,0), (32743559,755366525948,0), (33764159,299026285823,0), (34954859,795494604323,1), (36825959,693774591698,1), 
  (39887759,206638384448,1), (42609359,459538599323,1), (44140259,215970495698,0), (44990759,570590723198,0), (45927000,636818679796,1), (50263859,123582594323,1), 
  (51794759,761899003823,0), (52645259,234634718198,1), (53581500,846791182921,0), (54176159,872951127698,1), (55707059,629383024073,0), (61830659,536995122698,1), 
  (65572859,333555097448,0), (67103759,89986993823,1), (67954259,444607221323,0), (68890500,384851676046,0), (69485159,201039117698,1), (70505759,626583390698,0), 
  (71016059,839355527198,1), (72036659,383015287073,1), (73227359,879483605573,0), (74758259,635915501948,0), (76545000,594824179171,0), (77139659,746967625823,1), 
  (78670559,503399522198,0), (79691159,47059282073,0), (82412759,299959496948,0), (82752959,441807587948,1), (87345659,592987790198,0), (90067259,845888005073,0), 
  (90917759,318623719448,1), (91854000,132884672296,0), (92448659,75055615823,1), (93469259,500599888823,0), (96190859,753500103698,1), (98061959,651780091073,1), 
  (98572259,864552227573,1), (99508500,342857175421,1), (103845359,417544098698,1), (105376259,173975995073,1), (105716459,315824086073,1), (107757659,285028118948,0), 
  (111499859,81588093698,1), (113881259,192640217573,0), (114817500,762802181671,0), (116943059,587388523448,1), (117963659,131048283323,1), (120685259,383948498198,1), 
  (121025459,525796589198,0), (121535759,738568725698,1), (122472000,90890171671,0), (124087259,38660381948,0), (124597559,251432518448,0), (125618159,676976791448,1), 
  (126808859,291560596823,0), (128679959,189840584198,0), (132252059,797361026573,0), (133272659,341020786448,0), (135994259,593921001323,1), (136334459,735769092323,1), 
  (136844759,66656715698,1), (137781000,510835177921,0), (138375659,704973125198,0), (142117859,501533099948,0), (143648759,257964996323,0), (144499259,612585223823,1), 
  (145435500,720807681046,0), (148581659,550993289573,0), (151303259,803893504448,0), (152153759,276629218823,1), (153684659,33061115198,0), (155215559,671377524698,1), 
  (158957759,467937499448,1), (159297959,609785590448,0), (159808259,822557726948,0), (160744500,258868174171,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 106045959634, [
  (340200,554920510759,0), (510300,142441193509,1), (1020600,178836427384,1), (1360800,627710978509,0), (1530900,215231661259,0), (2125559,1223106719642,0), 
  (2551500,288022129009,1), (2891700,736896680134,1), (3061800,324417362884,1), (3572100,360812596759,1), (3912300,809687147884,1), (4082400,397207830634,1), 
  (4677059,677178211517,1), (5103000,469998298384,1), (5443200,918872849509,0), (5613300,506393532259,0), (6123600,542788766134,0), (6633900,579184000009,1), 
  (7228559,131249703392,0), (7994700,1100849018884,0), (8164800,688369701634,1), (9015300,1173639486634,1), (9185400,761160169384,0), (9780059,859154380892,0), 
  (10206000,833950637134,1), (10546200,8992002634,0), (10716300,870345871009,1), (11226600,906741104884,1), (11566800,81782470384,0), (11736900,943136338759,1), 
  (12331559,313225872767,0), (12757500,1015926806509,1), (13097700,190968172009,1), (13267800,1052322040384,1), (13778100,1088717274259,0), (14118300,263758639759,0), 
  (14288400,1125112508134,1), (14883059,1041130550267,1), (15309000,1197902975884,0), (15649200,372944341384,1), (15819300,1234298209759,1), (16329600,1270693443634,0), 
  (16669800,445734809134,1), (16839900,33255491884,0), (17434559,495202042142,0), (17860500,106045959634,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 103086004033, [
  (84359,1156239307229,1), (254459,1168371051854,1), (424559,1180502796479,0), (510300,175876471783,1), (651359,347456332229,1), (831600,1212466651408,0), 
  (850500,224403450283,0), (907200,1081713403783,1), (934859,1216898030354,1), (1020600,248666939533,0), (1104959,1229029774979,0), (1275059,1241161519604,0), 
  (1426259,685797210104,0), (1587600,1178767360783,0), (1682100,59950912033,1), (1701000,345720896533,0), (1871100,369984385783,1), (1927800,1227294339283,1), 
  (2012159,444510289229,1), (2125559,27987057104,1), (2192400,132741379783,0), (2211300,418511364283,0), (2438100,26251621408,0), (2446859,758587677854,1), 
  (2522459,480905523104,1), (2635859,64382290979,0), (2805959,76514035604,0), (3042900,254058826033,1), (3061800,539828810533,1), (3288600,147569067658,1), 
  (3297359,819246400979,1), (3372959,541564246229,0), (3486359,125041014104,1), (3572100,612619278283,1), (3656459,137172758729,0), (3713159,565827735479,1), 
  (3977759,867773379479,0), (4252500,709673235283,1), (4422600,733936724533,1), (4479300,317413492408,1), (4506959,197831481854,0), (4563659,626486458604,0), 
  (4743900,496693718533,1), (4828259,928432102604,1), (4989600,390203960158,0), (5073959,662881692479,1), (5084100,545220697033,0), (5159700,414467449408,0), 
  (5187359,246358460354,0), (5357459,258490204979,1), (5527559,270621949604,0), (5678759,989090825729,1), (5848859,1001222570354,1), (5924459,723540415604,1), 
  (5934600,666538143283,1), (6010200,535784895658,0), (6037859,307017183479,1), (6123600,976571617033,0), (6264659,747803904854,0), (6444900,739328611033,1), 
  (6463800,1025098595533,1), (6529259,1049749548854,1), (6604859,772067394104,0), (6699359,1061881293479,0), (6774959,784199138729,0), (6804000,1073625574033,1), 
  (6860700,657102341908,0), (6888359,367675906604,0), (6974100,1097889063283,1), (7030800,681365831158,1), (7115159,808462627979,0), (7228559,391939395854,1), 
  (7314300,1146416041783,0), (7379759,1110408271979,1), (7625459,844857861854,1), (7635600,909173035783,1), (7908959,440466374354,0), (8230259,1171066995104,0), 
  (8400359,1183198739729,0), (8486100,1030490482033,1), (8505000,42427280908,0), (8589359,488993352854,1), (8675100,66690770158,0), (8759459,501125097479,0), 
  (8816159,929780074229,1), (8929559,513256842104,1), (9250859,1243857462854,0), (9525600,188008216408,0), (9780059,573915565229,0), (9846900,1224598396033,0), 
  (9931259,18551255729,0), (10187100,1273125374533,1), (10206000,285062173408,1), (10262700,1142372126908,0), (10432800,1166635616158,1), (10517159,1051097520479,1), 
  (10697400,72082656658,1), (10781759,79209978854,1), (10857359,1075361009729,1), (10951859,91341723479,1), (11037600,120609635158,0), (11140859,670969522229,1), 
  (11283300,14119876783,0), (11310959,683101266854,1), (11481059,695233011479,1), (11547900,193400102908,0), (11632259,139868701979,1), (11707859,1136019732854,0), 
  (11793600,86910344533,1), (11802359,152000446604,1), (11888100,241927081408,1), (11907000,527697065908,1), (12077100,551960555158,1), (12398400,314717549158,0), 
  (12417300,600487533658,1), (12652859,212659169729,0), (12728459,1208810200604,0), (12738600,363244527658,1), (12757500,649014512158,0), (12814200,232491280033,0), 
  (12841859,792286968479,1), (12984300,256754769283,1), (13182059,816550457729,0), (13248900,436034995408,0), (13267800,721804979908,1), (13503359,273317892854,0), 
  (13578959,1269468923729,1), (13589100,484561973908,1), (13664700,353808726283,0), (13692359,852945691604,0), (13778100,794595447658,0), (13834800,378072215533,0), 
  (14032559,877209180854,0), (14183759,321844871354,1), (14259359,44162716604,0), (14353859,333976615979,1), (14439600,605879420158,1), (14628600,915912893908,0), 
  (14685300,499389661783,1), (14949900,678669887908,1), (15034259,382503594479,1), (15195600,572180129533,1), (15204359,394635339104,1), (15279959,116953184354,0), 
  (15309000,1012966850908,1), (15365700,596443618783,0), (15393359,974263137854,1), (15479100,1037230340158,0), (15535800,620707108033,1), (15620159,141216673604,0), 
  (15800400,799987334158,0), (15819300,1085757318658,0), (15960359,165480162854,1), (16159500,1134284297158,0), (16243859,1034921860979,1), (16470659,201875396729,1), 
  (16650900,921304780408,0), (16669800,1207074764908,1), (16735259,503821040729,1), (16896600,814815022033,1), (16905359,515952785354,0), (16980959,238270630604,1), 
  (17066700,839078511283,0), (17180100,6032047033,1), (17236800,863342000533,0), (17264459,1107712328729,1), (17434559,1119844073354,0), (17501400,1042622226658,0), 
  (17520300,54559025533,1), (17661359,286797609104,1), (17841600,1091149205158,1), (17860500,103086004033,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 1278349077968, [
  (340200,1266217333343,0), (1104959,998394675259,0), (1331759,994350760384,0), (1445159,2903078581384,0), (1955459,27855105259,1), (2097900,1840453245593,0), 
  (2125559,2890946836759,1), (2352359,2886902921884,0), (2551500,3098110771718,0), (2635859,15723360634,0), (3061800,1169163376343,1), (3486359,2866683347509,0), 
  (3572100,3061715537843,0), (3883259,1904231607259,1), (4139100,1767662777843,0), (4422600,1120636397843,1), (4649400,3660214939343,1), (4677059,3800827683634,0), 
  (4903859,3796783768759,1), (5103000,1096372908593,1), (5613300,2988925070093,1), (6037859,3776564194384,0), (6123600,1059977674718,0), (6548159,901340718259,1), 
  (6690600,3587424471593,0), (6974100,2940398091593,1), (7058459,1847616799009,1), (7200900,1658477076218,1), (7455359,885165058759,1), (7654500,2916134602343,1), 
  (8164800,987187206968,1), (8986259,3723993301009,0), (9015300,2867607623843,1), (9099659,1811221565134,0), (9752400,3478238769968,0), (10006859,1795045905634,1), 
  (10290359,2745365901259,1), (10546200,902264994593,1), (11140859,1774826331259,0), (11226600,878001505343,0), (11310959,816418505884,1), (11651159,2721102412009,1), 
  (12077100,2758421922218,0), (12161459,3667378492759,0), (12303900,1476500906843,1), (12331559,2708970667384,0), (12841859,3655246748134,0), (13097700,2722026688343,1), 
  (13778100,2697763199093,1), (14118300,2685631454468,0), (14202659,3630983258884,0), (14345100,1403710439093,0), (14712959,755759782759,1), (14883059,3618851514259,1), 
  (16413959,2636180199634,1), (16896600,3223472132843,0), (17180100,2576445752843,0), (17264459,1665640629634,0), (17434559,707232804259,0), (17661359,703188889384,1), 
  (17860500,2552182263593,1), (17944859,1653508885009,1), (18881100,2515787029718,1), (18965459,3546061046509,1), (19221300,2503655285093,0), (19958400,3114286431218,1), 
  (19986059,1617113651134,1), (20412000,550444400468,0), (20496359,2563389731884,0), (21432600,514049166593,1), (21516959,634442336509,0), (21743759,630398421634,0), 
  (21772800,501917421968,0), (21857159,2539126242634,0), (24295259,1540279268509,1), (24834600,392731720343,0), (24918959,573783613384,1), (25089059,3436875344884,1), 
  (25315859,3432831430009,1), (25515000,368468231093,1), (25599359,561651868759,0), (26025300,2261020392593,0), (26535600,332072997218,1), (27102600,2859519794093,1), 
  (27386100,2212493414093,0), (27612900,930572398718,1), (27867359,521212720009,1), (28150859,1471532715634,0), (28406700,2176098180218,0), (29171459,3364084877134,1), 
  (29398259,3360040962259,0), (30192059,1435137481759,1), (30618000,186492061718,0), (30702359,2381413562509,1), (31949759,448422252259,0), (32063159,2357150073259,0), 
  (32205600,2677543624718,0), (32715900,748596229343,1), (32970359,2340974413759,1), (33169500,2006253755468,0), (33253859,3291294409384,0), (33509700,1994122010843,1), 
  (33679800,77306360093,0), (34190100,1969858521593,0), (34757100,675805761593,0), (35124959,391807444009,1), (35267400,2568357923093,0), (35295059,3254899175509,0), 
  (35521859,3250855260634,0), (35805359,379675699384,0), (36231300,1897068053843,0), (36655859,3230635686259,0), (36825959,2272227860884,0), (37052759,2268183946009,1), 
  (37081800,3777488470718,0), (37308600,2495567455343,1), (37676459,1301688290884,1), (38073359,339236550634,0), (38272500,1824277586093,0), (38612700,1812145841468,0), 
  (39207359,319016976259,0), (39293100,1787882352218,0), (39604259,3178064792884,1), (39633300,1775750607593,1), (39860100,493829592218,0), (40143600,3668302769093,1), 
  (40227959,2211569137759,0), (40908359,2199437393134,0), (41164200,3631907535218,1), (41758859,1228897823134,0), (41844600,3607644045968,1), (41928959,270489997759,1), 
  (42155759,266446082884,1), (42184800,3595512301343,1), (42411600,2313591285968,1), (42921900,384643890593,0), (43176359,2158998244384,1), (43375500,1642301416718,1), 
  (43459859,3109318240009,0), (43885800,3534853578218,0), (44396100,1605906182843,0), (44480459,1180370844634,0), (44736300,1593774438218,0), (44963100,311853422843,0), 
  (45473400,2204405584343,1), (45727859,3068879091259,1), (46267200,3449931365843,0), (46437300,1533115715093,1), (47258759,2086207776634,0), (47372159,173436040759,1), 
  (47882459,1119712121509,0), (48024900,202667721218,1), (48052559,161304296134,0), (48562859,1107580376884,0), (48818700,1448193502718,0), (48988800,3352877408843,0), 
  (49499100,1423930013468,1), (49583459,3000132538384,0), (49810259,2996088623509,0), (49839300,1411798268843,0), (49923659,1083316887634,1), (50066100,129877253468,1), 
  (50830859,1067141228134,0), (51540300,1351139545718,1), (51964859,1046921653759,1), (52050600,3243691707218,1), (52361759,84469913509,0), (52390800,3231559962593,0), 
  (52617600,1949638947218,0), (53127900,20691551843,0), (53155559,1981065989884,0), (53581500,1278349077968,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 10814706094009, [
  (2041200,5864954287009,0), (2125559,9452459249642,1), (4592700,11142263198884,1), (6718259,3883988466767,1), (6974100,1546053200509,0), (7654500,3717635488384,0), 
  (9185400,5321633134,0), (10035900,5585924160634,0), (11310959,9780016354517,0), (14628600,5913481265509,0), (15903659,4211545571642,1), (16839900,4372749698134,0), 
  (17350200,3135311746384,0), (17690400,9953352225634,1), (20496359,10107573459392,0), (22963500,987992947759,0), (25089059,4539102676517,1), (25344900,2856281620009,1), 
  (29681759,10435130564267,0), (29937600,3183838724884,0), (32148900,1643107157509,0), (32659200,405669205759,0), (34274459,4866659781392,1), (35210700,5682978117634,1), 
  (37251900,733226310634,0), (37592100,7551266789884,0), (38782800,8485411126009,1), (38867159,10762687669142,1), (39803400,6010535222509,1), (40653900,126639079384,0), 
  (43459859,5194216886267,1), (45246600,454196184259,0), (48308400,4494067144384,0), (50519700,2953335577009,0), (52560900,9468082440634,0), (52645259,5521773991142,0), 
  (55622700,2043454730134,0), (57237959,11417801878892,1), (60215400,2371011835009,0), (60555600,9189052314259,0), (61236000,11360634602134,1), (61830659,5849331096017,0), 
  (62766900,7648320746884,0), (65828700,223693036384,1), (66423359,280860313142,0), (68210100,2091981708634,0), (69400800,3026126044759,0), (71016059,6176888200892,0), 
  (71271900,6131852668759,1), (73483200,4591121101384,1), (75524400,11105867965009,0), (76545000,8630992061509,0), (78586200,3681240254509,1), (80201459,6504445305767,1), 
  (83519100,10826837838634,0), (84794159,935974522892,0), (85730400,9286106271259,0), (86240700,8048668319509,1), (88792200,1861478560759,1), (89386859,6832002410642,1), 
  (91173600,3729767233009,0), (91854000,5901349520884,0), (92364300,4663911569134,1), (93895200,951597713884,1), (93979559,1263531627767,0), (94235400,7769638193134,1), 
  (98572259,7159559515517,0), (100018800,9031339634134,1), (101039400,6556463730634,0), (101889900,672567587509,0), (103164959,1591088732642,1), (106142400,5646582883759,0), 
  (107163000,3171706980259,1), (107673300,1934269028509,0), (107757659,7487116620392,0), (108693900,10923891795634,0), (109544400,5039995652509,0), (111755700,3499264085134,0), 
  (112350359,1918645837517,1), (113796900,10014010948759,1), (114817500,7539135045259,0), (115327800,6301697093509,1), (116943059,7814673725267,0), (117198900,9407423717509,0), 
  (121451400,2916940343134,1), (121535759,2246202942392,1), (122472000,442064439634,1), (124002900,8194249255009,0), (124513200,6956811303259,1), (126128459,8142230830142,0), 
  (129446100,2637910216759,0), (130126500,4809492504634,0), (130636800,3572054552884,0), (130721159,2573760047267,0), (131657400,1097178649384,1), (132507900,6677781176884,0), 
  (134719200,5137049609509,0), (135313859,8469787935017,0), (139311900,5464606714384,1), (139906559,2901317152142,0), (142373700,9504477674509,1), (144499259,8797345039892,1), 
  (144755100,11372766346759,0), (145945800,842412012259,0), (146966400,9832034779384,1), (147476700,8594596827634,0), (147816900,3948138636259,1), (149091959,3228874257017,0), 
  (150028200,2407407068884,1), (152409600,4275695741134,1), (153090000,6447278029009,0), (153600300,5209840077259,1), (153684659,9124902144767,1), (154620900,2734964173759,1), 
  (155131200,1497526222009,0), (155471400,8315566701259,1), (158277359,3556431361892,1), (160064100,8643123806134,0), (160744500,10814706094009,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 7595809818392, [
  (1020600,7996157391017,0), (1104959,6072551508421,0), (2125559,540475959421,1), (3996659,5684335680421,0), (4166759,940823532046,1), (4592700,3665124559892,0), 
  (6718259,10039632000796,0), (7058459,552607704046,0), (7314300,8554217643767,0), (8675100,5266514850392,1), (8759459,10439979573421,0), (8845200,3422489667392,0), 
  (9780059,4907904024421,0), (11310959,8074289371546,0), (11651159,10051763745421,0), (14712959,4920035769046,0), (14968800,5824575103142,1), (16329600,2536872309767,0), 
  (17944859,6509294314921,1), (18965459,977218765921,1), (19305659,2954693139796,1), (19391400,3737915027642,0), (19901700,9670338149267,0), (24068459,7710337032796,1), 
  (24154200,9427703256767,1), (25089059,2178261483796,0), (26960159,7322121204796,1), (27130259,2578609056421,1), (30021959,2190393228421,0), (30107700,2209315204892,0), 
  (30618000,8141738326517,1), (31808700,6698060716142,0), (34274459,9712074895921,0), (34614659,225050599171,0), (34700400,9743128617017,1), (34784759,6946037121421,1), 
  (36741600,10543823762267,1), (37336259,4580346919546,1), (37676459,6557821293421,0), (37762200,10944171334892,0), (37932300,9100146151892,0), (38272500,5412095785892,0), 
  (39293100,5812443358517,0), (39463200,3968418175517,1), (40908359,8147079839296,0), (41928959,2615004290296,1), (42439259,11313465186421,1), (42865200,1481410527392,1), 
  (44396100,7814181221642,0), (45330959,10925249358421,1), (45586800,6370503611267,1), (45927000,2682453245267,1), (46947600,3082800817892,0), (47117700,1238775634892,1), 
  (48562859,1050009233671,1), (49923659,8959906729171,1), (50009400,4283843535767,0), (50519700,10216266657392,0), (52645259,1850704378921,1), (53071200,5484886253642,0), 
  (53241300,3640861070642,1), (53581500,11417309375267,1), (54686459,2251051951546,1), (56217359,5417437298671,0), (57578159,1862836123546,0), (57663900,1554200995142,1), 
  (60639959,8195606817796,1), (60725700,2755243713017,0), (60895800,911218530017,1), (61236000,8687666834642,0), (62256600,9088014407267,1), (62340959,6618480016546,1), 
  (62426700,7243989224267,1), (63361559,1086404467546,1), (63871859,9784865363671,0), (64892459,4252789814671,0), (65232659,6230264188546,1), (65318400,10289057125142,1), 
  (65828700,4756981576142,1), (67359600,11089752270392,0), (67954259,10585560508921,0), (68294459,1098536212171,1), (68550300,9646074660017,1), (69995459,10985908081546,1), 
  (72972900,7559414584517,0), (73057259,5854180105171,1), (73483200,2027339035517,1), (75014100,8360109729767,0), (75608759,3488489903296,1), (76204800,6916432119392,1), 
  (76545000,3228381753392,1), (77565600,3628729326017,0), (77735700,1784704143017,1), (78670559,9821260597546,1), (79180859,7055222823046,0), (80541659,3500621647921,1), 
  (82668600,5630467189142,0), (83859300,4186789578767,1), (84199500,498739212767,0), (87855959,5890575339046,0), (88196159,7868049712921,0), (88792200,8032552624892,1), 
  (90917759,758847362671,1), (91257959,2736321736546,0), (91854000,9233595342767,1), (93979559,7091618056921,1), (94489859,4325580282421,1), (96020759,7491965629546,1), 
  (96446700,5302910084267,0), (97977600,171182107892,1), (98998200,571529680517,0), (99168300,10192003168142,0), (100699200,5060275191767,0), (102144359,8693008347421,0), 
  (103164959,3160932798421,0), (103505159,5138407172296,0), (103675259,394895023921,0), (105632100,8906038237892,0), (106652700,9306385810517,1), (108183600,4174657834142,0), 
  (108353700,2330632651142,1), (109288559,4361975516296,1), (110819459,7528360863421,1), (111159659,9505835237296,1), (111329759,4762323088921,1), (111755700,11308123673642,1), 
  (113286600,6176395697267,1), (113881259,2396632887046,1), (114221459,4374107260921,0), (116943059,8729403581296,0), (121875959,8741535325921,0), (123492600,10179871423517,1), 
  (124597559,1632332975671,0), (126128459,4798718322796,0), (126554400,11380914141392,1), (126638759,2032680548296,0), (129530459,1644464720296,0), (129786300,10737931676267,0), 
  (131317200,5606203699892,1), (132252059,5999761040671,1), (133782959,9166146387796,1), (134208900,8651271600767,0), (134719200,3119196051767,0), (136250100,9451966746017,0), 
  (136844759,4034418411421,1), (137184959,6011892785296,0), (137270700,9852314318642,1), (137440800,8008289135642,1), (137781000,4320238769642,0), (138971700,2876561159267,0), 
  (141437459,2069075782171,1), (141947759,10767536678296,1), (142373700,389553511142,0), (144499259,8401846476421,0), (145435500,1590596229017,0), (146540459,8802194049046,0), 
  (146626200,146918618642,0), (148071359,504080725546,0), (149091959,6436503847171,0), (149432159,8413978221046,0), (150028200,9124409641142,0), (151559100,3992681664767,0), 
  (152153759,1304775870796,1), (152493959,3282250244671,0), (152749800,2549004054392,0), (154110600,10725799931642,1), (154280700,8881774748642,0), (155215559,7637546565046,0), 
  (156746459,10803931912171,0), (157172400,462343978892,1), (157682700,6394767100517,1), (160744500,7595809818392,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 2078653689179, [
  (1530900,5463410439554,0), (2125559,5459964203227,0), (3061800,8848167189929,0), (3572100,9976419440054,0), (3912300,3085588493054,0), (9185400,10922695520804,0), 
  (9780059,8189606743852,1), (10716300,2842953600554,0), (11226600,3971205850679,1), (11566800,8544873574304,1), (13097700,465131654054,0), (14288400,10740719351429,0), 
  (15309000,1532725181054,1), (15819300,2660977431179,0), (16839900,4917481931429,1), (18370800,8302238681804,1), (19221300,2539659984929,1), (22963500,6992010262304,1), 
  (24494400,10376767012679,0), (25089059,2184393154477,1), (26025300,2297025092429,1), (30618000,986796672929,0), (31128300,2115048923054,0), (32743559,4914035695102,0), 
  (34530300,1993731476804,0), (36061200,5378488227179,1), (38272500,6446081754179,1), (41334300,1751096584304,0), (41844600,2879348834429,0), (45927000,440868164804,1), 
  (48052559,10373320776352,1), (48988800,7210381665554,1), (49839300,1447802968679,0), (51370200,4832559719054,1), (55707059,1638464646352,0), (57153600,2333420326304,1), 
  (57493800,6907088049929,0), (59024700,10291844800304,1), (61746300,1023191906804,1), (64297800,6664453157429,1), (65148300,901874460554,0), (66679200,4286631210929,1), 
  (68890500,5354224737929,1), (69400800,6482476988054,1), (70421400,8738981488304,0), (71016059,7097749727602,1), (71952300,659239568054,1), (72802800,6361159541804,0), 
  (75524400,8557005318929,0), (78670559,9827392268227,1), (80457300,355945952429,1), (83178900,2551791729554,1), (85730400,8193052980179,0), (87261300,113311059929,1), 
  (87771600,1241563310054,1), (92364300,11395833561179,0), (93979559,3822178678852,1), (94915800,5572596141179,1), (95426100,6700848391304,1), (97297200,3194774194679,0), 
  (98487900,2005863221429,0), (99508500,4262367721679,0), (101039400,7647124472054,1), (101634059,6551821219477,1), (104951700,8654059275929,0), (106142400,7465148302679,0), 
  (107163000,9721652802929,0), (111075300,10728587606804,0), (112606200,2648845686554,1), (113796900,1459934713304,0), (116348400,7101195963929,0), (116943059,546607630102,0), 
  (117879300,10485952714304,0), (122472000,9175724294804,0), (124002900,1095982374554,1), (124597559,3276250170727,1), (126044100,5608991375054,0), (126384300,10182659098679,1), 
  (127915200,2102917178429,0), (129105900,914006205179,0), (133188300,9940024206179,1), (134038800,4177445509304,1), (135569700,7562202259679,1), (136760400,6373291286429,0), 
  (138291300,9758048036804,0), (139906559,8735535251977,0), (140842800,3934810616804,0), (143224200,1556988670304,0), (146966400,6009338947679,1), (147561059,679121977,0), 
  (149007600,10522347948179,1), (150878700,7016273751554,0), (152069400,5827362778304,0), (153090000,8083867278554,1), (153600300,9212119528679,0), (156662100,4517134358804,0), 
  (157002300,9090802082429,1), (158533200,1011060162179,0), (159723900,11286647859554,0), (160744500,2078653689179,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 35920481714813, [
  (84359,45553776664744,0), (2125559,31323240219619,1), (2465759,18123902067619,0), (2948400,2028431147438,0), (5103000,29733291956063,1), (5187359,42460181785369,1), 
  (5443200,3334615652063,1), (6463800,54069571673813,1), (6548159,54628321644244,1), (7228559,28229645340244,1), (8249159,53597123351119,1), (9185400,37776638642438,1), 
  (10092600,32345660965313,1), (10206000,23546102197313,1), (10290359,39366586905994,0), (11877959,64390332152494,1), (12671759,11936712308869,0), (13352159,50503528471744,1), 
  (14288400,31589448883688,1), (16669800,41695192156313,1), (16980959,61296737273119,1), (17350200,53863332015188,1), (19022159,47066200827994,0), (20752200,49738538842688,0), 
  (22453200,47676142256438,0), (22537559,18948860702119,0), (23360400,42245164579313,1), (23558159,44316338712994,1), (23898359,31117000560994,0), (24125159,43972605948619,0), 
  (25515000,4984532921063,0), (26875800,29320812638813,1), (26960159,42253942126744,0), (27186959,55109547514369,0), (27640559,15855265822744,1), (27896400,15090276193688,1), 
  (28463400,36057974820563,1), (28661159,41222743833619,0), (29228159,40879011069244,0), (29597400,13027879607438,1), (30504600,7596901930313,0), (32289959,52015952634994,0), 
  (32743559,12761670943369,1), (34331159,37785416189869,0), (35607600,1409712171563,1), (35805359,23898612509119,0), (37392959,48922357755619,1), (38669400,23683595303063,0), 
  (39207359,21836215922869,1), (39803400,653500089938,0), (40710600,60188014879688,1), (40824000,51388456111688,1), (41164200,24989779807688,1), (42269159,32973157488619,1), 
  (42495959,45828762876244,1), (43289759,58340635499494,1), (43772400,17496405544313,0), (43970159,31941959195494,1), (44310359,18742621043494,0), (44537159,31598226431119,0), 
  (44906400,59431802798063,0), (45813600,54000825120938,1), (46011359,17711422750369,1), (46267200,18802590048938,1), (47598959,42735167996869,1), (48308400,55307009625563,0), 
  (48392759,55247040620119,0), (50009400,53244613039313,1), (50916600,47813635362188,1), (51030000,39014076594188,1), (51114359,14617827870994,1), (52390800,63350356311938,0), 
  (53071200,10553003703938,1), (53978400,5122026026813,1), (54176159,25754769436744,1), (54516359,12555431284744,1), (54743159,25411036672369,1), (56473200,6428210531438,0), 
  (57493800,57163166553188,0), (57804959,36547978238119,1), (58174200,4365813945188,0), (58258559,62259189013369,1), (58514400,42932630108063,1), (59081400,63900328734938,1), 
  (59279159,22661174557369,0), (60215400,40870233521813,0), (61122600,35439255844688,0), (61236000,26639697076688,1), (61320359,8430638112244,0), (61576200,241020772688,1), 
  (62596800,50975976794438,1), (62681159,20598777971119,0), (63361559,59165594133994,0), (64184400,57713138976188,0), (64722359,6368241525994,0), (64949159,19223846913619,0), 
  (66225600,29252066085938,1), (66679200,59019323480813,1), (67784159,17505183091744,0), (68804759,42872661102619,0), (69287400,51525949217438,1), (69485159,16473984798619,1), 
  (69825359,3274646646619,1), (70052159,16130252034244,1), (70421400,28495854004313,1), (71328600,23064876327188,0), (71442000,14265317559188,0), (71782200,52832133722063,1), 
  (72887159,14411588212369,0), (73113959,27267193599994,0), (73483200,50769737135813,0), (73567559,52978404375244,1), (73823400,24371060831813,1), (74390400,45338759458688,1), 
  (74588159,13380389919244,0), (74928359,181051767244,1), (75155159,13036657154869,0), (75524400,22308664245563,1), (76431600,16877686568438,0), (76545000,8078127800438,1), 
  (78586200,44582547377063,0), (78926400,18183871073063,1), (79493400,39151569699938,1), (80258159,9943062275494,1), (81732359,61021751061619,1), (81988200,40457754204563,0), 
  (83008800,26227217759438,0), (83093159,8224398453619,0), (83319959,21080003841244,1), (83689200,38395357618313,0), (84029400,11996681314313,1), (84113759,33591876464494,0), 
  (85730400,9934284728063,0), (88792200,32208167859563,1), (88876559,43697619737119,1), (89216759,30498281585119,0), (89897159,4099605281119,0), (90464159,3755872516744,1), 
  (90833400,3747094969313,0), (91740600,63281609759063,0), (91854000,54482050991063,1), (91938359,54834561302869,0), (93525959,14892814082494,1), (93979559,40604024857744,1), 
  (94235400,64587794263688,1), (94319759,27404686705744,0), (95000159,1006010401744,1), (95340359,52772164716619,0), (95567159,662277637369,1), (96843600,57094420000313,1), 
  (96957000,48294861232313,0), (97297200,21896184928313,1), (98317800,7665648483188,1), (98628959,11799219203119,1), (98998200,19833788342063,1), (99082559,37510429978369,1), 
  (99905400,14402810664938,0), (100103159,62877907989244,0), (100443359,49678569837244,1), (101039400,56338207918688,1), (102144359,48647371544119,1), (103420800,1478458724438,0), 
  (103731959,8705624323744,0), (104101200,13646598583313,0), (104525759,21217496946994,1), (105008400,8215620906188,1), (105206159,59784313109869,1), (105546359,46584974957869,1), 
  (105773159,59440580345494,1), (106142400,50151018159938,0), (107049600,44720040482813,0), (107163000,35920481714813,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 10793835536852, [
  (1020600,176610521071352,0), (1445159,87387464381401,0), (2125559,12728707959151,0), (4166759,178545393493651,0), (11310959,174214360662526,0), (13948200,133093953101477,1), 
  (16329600,130206597880727,1), (16754159,161633741486401,0), (19391400,42967222282352,1), (19475759,57895193198026,0), (19815959,20565814986901,1), (20071800,153511679305352,0), 
  (29257200,86690029910852,1), (30618000,112882466556227,1), (32063159,40983541190776,0), (34784759,132141470303026,1), (35380800,107107756114727,1), (36741600,133300192760102,0), 
  (40908359,44902094704651,0), (41928959,127810437471901,0), (42865200,153717918963977,0), (44566200,40286106720227,1), (45927000,66478543365602,0), (46947600,37398751499477,0), 
  (47372159,115229818295776,0), (50009400,145055853301727,0), (50433959,169058369196901,0), (50689800,60703832924102,0), (59875200,188778660930227,1), (61236000,20074620174977,1), 
  (62256600,185891305709477,1), (62340959,31908996211276,0), (62681159,189476095400776,0), (63361559,114817338978526,1), (65998800,14299909733477,0), (67359600,40492346378852,0), 
  (71526359,193394648914651,0), (73483200,60910072582727,0), (75608759,135235065182401,0), (76545000,168567174384977,0), (77649959,106155273316276,0), (78670559,189063616083526,0), 
  (80711759,159983824217401,1), (81307800,162792463943477,1), (82668600,188984900588852,1), (83689200,159905108722727,0), (87855959,155652791386276,0), (88792200,14506149392102,0), 
  (90493200,95970814548977,1), (90917759,14584864886776,1), (91854000,122163251194352,1), (92874600,93083459328227,0), (93299159,143072172210151,1), (93979559,68413415787901,0), 
  (96020759,39333623921776,1), (96360959,2004245710651,0), (97977600,142580977398227,1), (102144359,146990725724026,0), (103164959,35002591090651,0), (108267959,59751350125651,0), 
  (109288559,142659692892901,0), (111245400,154336637939852,0), (111669959,76250522815651,1), (111925800,69984617562227,0), (113286600,96177054207602,1), (114307200,67097262341477,0), 
  (117453359,26340525428401,0), (121111200,3162968167727,1), (123576959,133997627230651,0), (124597559,22009492597276,0), (126554400,107932714749227,1), (126638759,187826178131776,0), 
  (132762359,100586802533401,0), (133782959,183495145300651,0), (134719200,70190857220852,1), (136420200,151655522377727,0), (136844759,42427218801151,0), (137781000,177847959023102,0), 
  (148071359,174833079638401,0), (149091959,62844945005026,1), (150028200,23786934030227,1), (151729200,105251599187102,1), (152153759,116673495906151,1), (154535159,50264325828901,0), 
  (155215559,170502046807276,1), (157256759,141422254941151,0), (157596959,104092876730026,1), (157852800,125669325390977,0), (160234200,122781970170227,0), (165337200,172279488240227,0), 
  (167038200,58847675996477,0), (167462759,190919773011151,1), (169844159,124510602933901,1), (170524559,49851846511651,1), (172905959,178339153835026,1), (179709959,16441021814401,0), 
  (180646200,125875565049602,1), (182347200,12443752805852,1), (185833559,124098123616651,0), (187790400,117213499387352,0), (188214959,57688953539401,1), (188470800,32861479009727,1), 
  (190852200,29974123788977,1), (195018959,90687298919401,1), (198080759,144515849820526,0), (199017000,187128743661227,1), (200121959,115436057954401,1), (200462159,78106679743276,0), 
  (203523959,131935230644401,0), (203779800,181354033219727,0), (205140600,12649992464477,1), (211264200,33067718668352,0), (213389759,23865649524901,0), (214326000,140724820470602,1), 
  (215346600,111645028604477,0), (215430959,189682335059401,1), (218492759,48614408559901,1), (219088800,134950110029102,1), (225636959,44283375728776,1), (226573200,181560272878352,1), 
  (228698759,98111926629901,1), (230655600,65241105413852,1), (231080159,31702756552651,1), (233717400,172898207216102,1), (234141959,85531307453776,1), (235758600,114738623483852,1), 
  (243583200,21724537443977,0), (244944000,47916974089352,0), (246389159,105949033657651,1), (249026400,126494284025477,0), (249110759,2210485369276,0), (252088200,39254908427102,0), 
  (255234359,109867587171526,0), (257191200,88752426497102,1), (261273600,167329736433227,1), (264335400,80090360834852,0), (264759959,39127384263151,1), (266376600,21930777102602,1), 
  (267397200,187747462637102,1), (270543359,184113864276526,1), (271563959,72125729643151,0), (272500200,42348503306477,1), (274201200,123813168463352,1), (274625759,125954280544276,0), 
  (276582600,120925813242602,1), (276666959,96874488678151,1), (277687559,179782831445401,1), (279644400,33686437644227,1), (280068959,113373661368151,0), (280324800,144230894667227,1), 
  (286872959,146372006748151,1), (289510200,77409245272727,0), (291891600,74521890051977,0), (292316159,133791387572026,1), (292996559,59132631149776,0), (295377959,187619938473151,1), 
  (295633800,97826971476602,0), (296994600,124019408121977,1), (302181959,25721806452526,1), (303118200,144437134325852,0), (305243759,79550357353651,0), (306180000,57197758727477,1), 
  (307625159,13141187276401,0), (310346759,104299116388651,0), (310686959,66969738177526,0), (310942800,51423048285977,0), (312303600,77615484931352,0), (313324200,48535693065227,0), 
  (316470359,17059740790276,0), (317490959,99968083557526,1), (318427200,98033211135227,0), (321489000,10793835536852,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (2125559,62219350055363,0), (6207959,88824266017988,1), (9269759,157502072340113,1), (11991359,175238682981863,0), (21176759,186375624547613,1), (21516959,42420342827363,1), 
  (32743559,164307981074738,1), (38867159,106767116318363,0), (42609359,82430836600613,0), (44990759,49226251561988,0), (48052559,117904057884113,0), (51794759,93567778166363,1), 
  (55196759,18290302768238,1), (63361559,71500134693488,0), (67103759,47163854975738,1), (69485159,13959269937113,1), (75608759,151314882581363,1), (78670559,25096211502863,1), 
  (82412759,759931785113,1), (82752959,51701127465488,0), (84794159,162451824147113,0), (85814759,120378933787613,1), (88536359,138115544429363,0), (90917759,104910959390738,0), 
  (93979559,173588765712863,1), (97721759,149252485995113,0), (100103159,116047900956488,0), (110309159,85111952162738,1), (113030759,102848562804488,1), (115412159,69643977765863,0), 
  (119154359,45307698048113,1), (125618159,38708028972113,1), (128679959,107385835294238,0), (134463359,193800252258113,1), (136844759,160595667219488,1), (139906559,34376996140988,0), 
  (143988959,60981912103613,0), (147050759,129659718425738,1), (149772359,147396329067488,1), (152153759,114191744028863,0), (156236159,140796659991488,1), (159297959,14577988912988,1), 
  (162359759,83255795235113,0), (167462759,67787820838238,0), (171545159,94392736800863,1), (174266759,112129347442613,1), (174606959,163070543122988,1), (182771759,21383897647613,0), 
  (186854159,47988813610238,0), (201142559,43657780779113,1), (204884759,19321501061363,1), (207266159,181013393423363,0), (208286759,138940503063863,0), (211008359,156677113705613,1), 
  (213389759,123472528666988,0), (216451559,192150334989113,0), (217472159,150077444629613,0), (220193759,167814055271363,0), (226317359,110273190514988,1), (228698759,77068605476363,0), 
  (232781159,103673521438988,1), (235842959,172351327761113,1), (237884159,88205547042113,1), (241626359,63869267324363,0), (247069559,99342488607863,1), (259316759,179157236495738,0), 
  (263399159,10865675057738,0), (266120759,28602285699488,0), (266460959,79543481379863,1), (268502159,190294178061488,1), (272244359,165957898343738,0), (274625759,132753313305113,1), 
  (278708159,159358229267738,1), (281429759,177094839909488,1), (287553359,119553975153113,0), (296738759,130690916718863,0), (299120159,97486331680238,0), (300140759,55413441320738,0), 
  (302862359,73150051962488,1), (305243759,39945466923863,1), (308305559,108623273245988,1), (309326159,66550382886488,1), (312047759,84286993528238,1), (314429159,51082408489613,0), 
  (318171359,26746128771863,0), (320552759,188438021133863,1), (321489000,1,1)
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
private def list21 : List ℕ := [656, 1916, 2861, 3701, 6536, 6641, 10106, 11996, 13151, 13886, 14831, 15986, 17036, 19556, 20711, 21446, 23336, 24281, 25436, 25541, 26171, 26486, 27326, 28061, 29006, 30161, 30896, 34046, 34886, 35621, 36776, 38771, 39716, 41501, 42236, 43181, 44441, 45386, 46226, 46961, 48221, 49166, 50111, 51686, 52946, 53786, 53891, 56411, 57671, 62081, 63236, 63971, 64286, 65126, 65861, 66806, 67121, 67961, 69851, 70586, 71846, 72791, 73421, 74576, 76256, 80036, 81296, 82136, 82241, 82871, 84026, 84761, 86021, 86861, 88751, 91586, 92321, 92636, 93476, 94211, 95156, 95471, 96311, 97046, 98201, 98936, 99881, 101141, 102086, 102926, 105761, 105866, 109331, 111221, 112376, 113111, 114056, 115211, 116261, 118781, 119936, 120671, 122561, 123506, 124661, 124766, 125396, 125711, 126551, 127286, 128231, 129386, 130121, 133271, 134111, 134846, 136001, 137996, 138941, 140726, 141461, 142406, 143666, 144611, 145451, 146186, 147446, 148391, 149336, 150911, 152171, 153011, 153116, 155636, 156896, 161306, 162461, 163196, 163511, 164351, 165086, 166031, 166346, 167186, 169076, 169811, 171071, 172016, 172646, 173801, 175481, 179261, 180521, 181361, 181466, 182096, 183251, 183986, 185246, 186086, 187976, 190811, 191546, 191861, 192701, 193436, 194381, 194696, 195536, 196271, 197426, 198161]
set_option maxRecDepth 4096 in
private def listSurvA : List ℕ := [971, 1811, 2546, 4436, 5381, 5696, 7271, 7586, 8426, 9161, 10421, 11261, 11366, 12311, 15146, 16091, 16721, 17876, 18611, 19871, 20816, 21761, 22601, 24596, 29321, 30266, 31211, 32051, 32786, 33731, 34991, 35936, 37511, 38456, 39611, 40346, 40661, 43496, 44336, 45071, 47906, 49061, 49796, 50951, 52631, 54521, 54836, 55676, 57356, 58511, 58616, 59246, 59561, 60401, 61136, 62396, 63341, 68066, 68696, 69011, 71531, 72686, 73736, 75311, 76571, 77411, 77516, 78146, 78461, 79301, 80981, 83186, 85706, 86966, 87596, 87911, 89486, 90431, 90746, 91691, 96416, 97361]
set_option maxRecDepth 4096 in
private def listSurvB : List ℕ := [100196, 101036, 101771, 103661, 104606, 104921, 106496, 106811, 107651, 108386, 109646, 110486, 110591, 111536, 114371, 115316, 115946, 117101, 117836, 119096, 120041, 120986, 121826, 123821, 128546, 129491, 130436, 131276, 132011, 132956, 134216, 135161, 136736, 137681, 138836, 139571, 139886, 142721, 143561, 144296, 147131, 148286, 149021, 150176, 151856, 153746, 154061, 154901, 156581, 157736, 157841, 158471, 158786, 159626, 160361, 161621, 162566, 167291, 167921, 168236, 170756, 171911, 172961, 174536, 175796, 176636, 176741, 177371, 177686, 178526, 180206, 182411, 184931, 186191, 186821, 187136, 188711, 189656, 189971, 190916, 195641, 196586]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,0,6),(7,0,9),(14,0,2),(15,0,3),(5,0,61),(6,0,24),(4,0,3),(9,0,6),(10,0,2),(16,0,2),(12,0,20),(8,0,20),(13,0,7),(17,0,2),(18,0,3),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,42,13),(7,49,3),(14,82,86),(15,66,75),(5,103,111),(6,136,26),(4,70,85),(9,5,17),(10,56,60),(16,55,57),(12,129,19),(8,17,74),(13,1,24),(17,162,3),(18,62,67),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,27,6),(7,15,52),(14,85,94),(15,68,84),(5,46,145),(6,106,28),(4,11,28),(9,33,54),(10,0,6),(16,95,2),(12,14,99),(8,155,73),(13,85,112),(17,113,128),(18,66,69),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,40,24),(7,47,25),(14,61,71),(15,112,124),(5,59,62),(6,30,143),(4,92,20),(9,72,87),(10,5,10),(16,98,7),(12,97,44),(8,165,106),(13,35,72),(17,45,65),(18,44,53),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,43,6),(7,15,29),(14,77,94),(15,121,137),(5,74,170),(6,114,148),(4,92,32),(9,55,87),(10,33,46),(16,25,35),(12,92,126),(8,72,101),(13,116,19),(17,74,117),(18,49,63),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,17,24),(7,19,35),(14,104,4),(15,85,107),(5,15,119),(6,169,34),(4,41,79),(9,44,83),(10,69,84),(16,59,72),(12,67,96),(8,33,66),(13,89,161),(17,91,132),(18,71,79),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,39,31),(7,10,71),(14,41,65),(15,31,74),(5,161,79),(6,63,38),(4,31,90),(9,79,40),(10,29,49),(16,13,31),(12,38,12),(8,34,6),(13,9,108),(17,31,82),(18,14,34),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,12,19),(7,12,27),(14,50,79),(15,37,89),(5,57,150),(6,12,41),(4,0,66),(9,34,6),(10,12,36),(16,89,20),(12,152,11),(8,135,3),(13,11,132),(17,111,6),(18,18,39),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,33,6),(7,58,14),(14,110,23),(15,138,15),(5,50,80),(6,85,157),(4,29,9),(9,47,23),(10,33,59),(16,11,35),(12,140,37),(8,28,91),(13,45,3),(17,87,163),(18,64,84),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,27,6),(7,15,52),(14,57,94),(15,48,100),(5,130,47),(6,125,44),(4,63,47),(9,86,73),(10,0,28),(16,73,2),(12,88,9),(8,79,169),(13,13,154),(17,19,85),(18,21,47),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,14,45),(7,51,31),(14,62,100),(15,52,106),(5,72,89),(6,94,46),(4,0,86),(9,15,6),(10,40,70),(16,18,46),(12,145,89),(8,49,167),(13,93,78),(17,141,43),(18,23,54),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,36,31),(7,26,18),(14,8,42),(15,150,29),(5,66,18),(6,6,161),(4,29,25),(9,26,23),(10,62,93),(16,33,64),(12,137,116),(8,102,86),(13,125,118),(17,123,30),(18,68,95),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,41,45),(7,66,1),(14,35,75),(15,119,2),(5,125,168),(6,36,49),(4,11,15),(9,50,54),(10,40,76),(16,14,46),(12,160,5),(8,37,50),(13,16,22),(17,83,9),(18,89,116),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,32,13),(7,21,60),(14,87,17),(15,70,133),(5,157,95),(6,132,53),(4,63,80),(9,58,73),(10,56,96),(16,22,57),(12,81,3),(8,62,158),(13,20,54),(17,70,10),(18,30,70),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,11,45),(7,66,48),(14,30,75),(15,167,67),(5,149,25),(6,39,171),(4,92,22),(9,71,87),(10,75,16),(16,37,76),(12,76,31),(8,117,80),(13,52,87),(17,48,169),(18,76,109),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,5,45),(7,23,16),(14,97,31),(15,80,145),(5,49,163),(6,72,55),(4,31,58),(9,9,40),(10,40,87),(16,1,46),(12,22,2),(8,5,154),(13,21,71),(17,155,89),(18,36,77),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,21,31),(7,26,42),(14,105,42),(15,87,159),(5,121,65),(6,23,57),(4,0,38),(9,70,6),(10,29,74),(16,81,31),(12,131,1),(8,108,149),(13,23,88),(17,50,11),(18,38,80),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,7,24),(7,61,20),(14,111,48),(15,91,168),(5,64,104),(6,165,58),(4,31,74),(9,88,40),(10,69,21),(16,27,72),(12,16,86),(8,81,148),(13,100,18),(17,14,135),(18,40,85),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,29,13),(7,37,8),(14,49,113),(15,12,104),(5,56,33),(6,69,5),(4,57,16),(9,3,62),(10,91,38),(16,41,90),(12,6,110),(8,132,71),(13,135,60),(17,166,124),(18,82,125),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,3,31),(7,41,13),(14,74,19),(15,142,64),(5,165,151),(6,126,59),(4,11,61),(9,91,54),(10,29,80),(16,77,31),(12,146,85),(8,93,38),(13,102,34),(17,8,136),(18,100,140),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,23,13),(7,63,46),(14,3,60),(15,97,7),(5,136,3),(6,108,61),(4,0,54),(9,51,6),(10,56,8),(16,6,57),(12,125,84),(8,18,143),(13,103,41),(17,81,46),(18,45,92),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,34,24),(7,5,62),(14,80,28),(15,147,72),(5,116,17),(6,96,62),(4,41,4),(9,21,83),(10,69,25),(16,23,72),(12,30,170),(8,65,35),(13,26,121),(17,131,92),(18,103,146),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,1,45),(7,39,36),(14,55,9),(15,17,116),(5,129,105),(6,20,11),(4,29,91),(9,64,23),(10,75,30),(16,26,76),(12,114,107),(8,76,68),(13,136,75),(17,62,34),(18,88,129),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,41,45),(7,66,1),(14,12,75),(15,102,20),(5,31,73),(6,51,65),(4,63,33),(9,2,73),(10,40,99),(16,87,46),(12,69,82),(8,123,139),(13,104,62),(17,170,137),(18,48,96),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,25,38),(7,32,50),(14,16,83),(15,105,26),(5,147,113),(6,29,67),(4,0,68),(9,29,6),(10,86,43),(16,30,86),(12,119,167),(8,94,137),(13,30,153),(17,120,93),(18,51,99),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,4,24),(7,5,40),(14,70,28),(15,25,131),(5,142,38),(6,102,17),(4,29,12),(9,43,23),(10,5,64),(16,48,7),(12,111,24),(8,153,61),(13,56,29),(17,94,77),(18,91,137),(19,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,44,24),(7,34,6),(14,24,98),(15,110,38),(5,40,12),(6,144,70),(4,63,50),(9,84,73),(10,69,34),(16,15,72),(12,61,166),(8,39,134),(13,31,2),(17,22,15),(18,57,105),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,12,19),(7,12,27),(14,1,79),(15,1,125),(5,37,135),(6,48,74),(4,11,17),(9,45,54),(10,12,82),(16,49,20),(12,132,162),(8,160,19),(13,33,44),(17,90,95),(18,115,4),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,22,38),(7,45,69),(14,96,56),(15,44,164),(5,48,43),(6,139,25),(4,92,5),(9,80,87),(10,19,89),(16,51,24),(12,47,100),(8,1,58),(13,144,163),(17,27,39),(18,98,156),(19,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,18,38),(7,2,38),(14,44,15),(15,127,81),(5,127,21),(6,2,77),(4,31,45),(9,22,40),(10,86,57),(16,19,86),(12,169,77),(8,52,125),(13,111,142),(17,130,142),(18,65,121),(19,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,40,24),(7,47,25),(14,103,71),(15,51,4),(5,120,123),(6,79,31),(4,57,81),(9,37,62),(10,5,79),(16,34,7),(12,157,98),(8,104,54),(13,145,14),(17,106,129),(18,102,163),(19,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,30,31),(7,53,57),(14,22,117),(15,18,152),(5,124,140),(6,76,83),(4,70,13),(9,82,17),(10,29,7),(16,52,31),(12,70,75),(8,8,15),(13,115,5),(17,24,49),(18,122,16),(19,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,17,24),(7,19,35),(14,27,4),(15,22,158),(5,70,4),(6,52,84),(4,11,48),(9,10,54),(10,69,52),(16,91,72),(12,120,156),(8,141,13),(13,38,96),(17,153,17),(18,124,19),(19,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,15,38),(7,17,55),(14,10,108),(15,69,34),(5,30,132),(6,116,37),(4,29,75),(9,74,23),(10,19,4),(16,38,24),(12,90,13),(8,120,47),(13,66,149),(17,41,80),(18,110,8),(19,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,9,38),(7,45,22),(14,76,56),(15,143,123),(5,102,99),(6,153,89),(4,63,23),(9,18,73),(10,86,68),(16,3,86),(12,39,155),(8,9,113),(13,40,128),(17,139,18),(18,75,141),(19,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,39,31),(7,10,71),(14,81,65),(15,149,130),(5,45,137),(6,123,90),(4,0,56),(9,46,6),(10,29,14),(16,43,31),(12,93,72),(8,142,111),(13,119,59),(17,88,144),(18,78,147),(19,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,35,38),(7,59,64),(14,47,36),(15,35,19),(5,154,13),(6,82,91),(4,70,43),(9,52,17),(10,86,73),(16,96,86),(12,56,71),(8,161,4),(13,120,74),(17,79,146),(18,130,37),(19,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,21,31),(7,26,42),(14,51,42),(15,40,24),(5,98,42),(6,56,93),(4,11,82),(9,77,54),(10,29,20),(16,39,31),(12,109,153),(8,126,2),(13,43,165),(17,36,99),(18,132,41),(19,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,33,6),(7,58,14),(14,32,23),(15,90,77),(5,112,138),(6,152,43),(4,92,69),(9,13,87),(10,33,26),(16,42,35),(12,28,91),(8,136,41),(13,152,114),(17,150,42),(18,118,25),(19,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,27,6),(7,15,52),(14,99,94),(15,161,151),(5,14,109),(6,14,97),(4,31,18),(9,60,40),(10,0,94),(16,8,2),(12,148,68),(8,22,107),(13,122,94),(17,68,147),(18,81,159),(19,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,23,13),(7,63,46),(14,64,60),(15,53,47),(5,114,156),(6,150,99),(4,11,2),(9,63,54),(10,56,53),(16,61,57),(12,103,65),(8,42,166),(13,124,106),(17,64,148),(18,135,55),(19,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,10,6),(7,30,24),(14,68,67),(15,57,55),(5,60,22),(6,119,101),(4,41,39),(9,85,83),(10,0,98),(16,4,2),(12,163,150),(8,11,164),(13,48,42),(17,20,100),(18,136,58),(19,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,41,45),(7,66,1),(14,72,75),(15,60,63),(5,10,54),(6,86,104),(4,70,76),(9,14,17),(10,40,42),(16,44,46),(12,45,63),(8,144,163),(13,126,130),(17,145,54),(18,139,60),(19,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,2,19),(7,56,11),(14,7,11),(15,6,14),(5,94,117),(6,45,109),(4,0,14),(9,90,6),(10,12,18),(16,16,20),(12,83,147),(8,43,98),(13,49,69),(17,12,102),(18,90,5),(19,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,44,24),(7,34,6),(14,89,98),(15,71,86),(5,24,160),(6,7,111),(4,70,93),(9,92,17),(10,69,78),(16,66,72),(12,40,144),(8,56,157),(13,50,77),(17,7,103),(18,145,72),(19,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,11,45),(7,66,48),(14,66,75),(15,113,129),(5,35,83),(6,92,54),(4,57,84),(9,32,62),(10,75,83),(16,68,76),(12,128,87),(8,63,23),(13,162,36),(17,114,44),(18,127,56),(19,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,28,19),(7,70,54),(14,93,102),(15,78,95),(5,144,29),(6,154,113),(4,11,34),(9,24,54),(10,12,24),(16,9,20),(12,94,59),(8,24,156),(13,129,4),(17,127,56),(18,148,73),(19,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,21,31),(7,26,42),(14,29,42),(15,23,46),(5,6,126),(6,73,118),(4,63,6),(9,31,73),(10,29,39),(16,21,31),(12,17,57),(8,57,92),(13,131,37),(17,118,58),(18,97,20),(19,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,18,38),(7,2,38),(14,115,15),(15,92,117),(5,106,171),(6,40,120),(4,41,88),(9,35,83),(10,86,3),(16,70,86),(12,149,54),(8,70,147),(13,134,53),(17,108,59),(18,153,86),(19,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,25,38),(7,32,50),(14,52,83),(15,42,94),(5,34,166),(6,78,127),(4,63,40),(9,93,73),(10,86,9),(16,62,86),(12,7,51),(8,44,84),(13,138,92),(17,5,156),(18,106,42),(19,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,4,24),(7,5,40),(14,116,28),(15,139,16),(5,28,97),(6,163,68),(4,92,71),(9,8,87),(10,5,31),(16,78,7),(12,171,79),(8,95,10),(13,169,137),(17,157,138),(18,143,87),(19,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,44,24),(7,34,6),(14,59,98),(15,49,103),(5,100,67),(6,32,130),(4,31,21),(9,56,40),(10,69,1),(16,45,72),(12,115,50),(8,145,82),(13,140,113),(17,73,63),(18,111,50),(19,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,9,38),(7,45,22),(14,25,56),(15,111,156),(5,84,81),(6,21,131),(4,70,62),(9,27,17),(10,86,13),(16,56,86),(12,23,135),(8,27,133),(13,57,39),(17,122,109),(18,168,107),(19,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,20,13),(7,7,65),(14,5,38),(15,148,27),(5,93,167),(6,105,71),(4,57,53),(9,69,62),(10,91,23),(16,60,90),(12,106,78),(8,40,7),(13,170,159),(17,51,47),(18,150,93),(19,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,16,13),(7,37,33),(14,69,113),(15,58,115),(5,164,141),(6,146,135),(4,0,94),(9,7,6),(10,56,90),(16,28,57),(12,58,49),(8,85,78),(13,141,139),(17,160,158),(18,112,59),(19,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,0,6),(7,0,9),(14,73,2),(15,62,122),(5,115,7),(6,115,137),(4,31,35),(9,36,40),(10,0,35),(16,67,2),(12,112,133),(8,59,77),(13,61,67),(17,107,112),(18,114,61),(19,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,12,19),(7,12,27),(14,37,79),(15,120,5),(5,96,19),(6,103,138),(4,70,77),(9,11,17),(10,12,50),(16,80,20),(12,18,46),(8,99,128),(13,143,151),(17,152,159),(18,1,117),(19,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,22,38),(7,45,69),(14,18,56),(15,157,50),(5,110,107),(6,27,75),(4,57,67),(9,49,62),(10,19,54),(16,82,24),(12,101,161),(8,109,171),(13,84,99),(17,84,96),(18,152,101),(19,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,40,24),(7,47,25),(14,26,71),(15,165,65),(5,5,8),(6,142,80),(4,29,49),(9,1,23),(10,5,45),(16,65,7),(12,43,159),(8,53,168),(13,86,123),(17,171,16),(18,157,108),(19,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,34,24),(7,5,62),(14,95,28),(15,79,141),(5,78,148),(6,3,145),(4,63,89),(9,48,73),(10,69,11),(16,32,72),(12,164,130),(8,100,69),(13,63,101),(17,86,115),(18,120,74),(19,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,30,31),(7,53,57),(14,58,117),(15,132,36),(5,9,26),(6,140,147),(4,41,72),(9,53,83),(10,29,71),(16,84,31),(12,122,127),(8,114,121),(13,65,117),(17,78,116),(18,7,131),(19,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,17,24),(7,19,35),(14,63,4),(15,135,45),(5,131,58),(6,110,149),(4,70,19),(9,78,17),(10,69,17),(16,29,72),(12,8,42),(8,87,119),(13,147,51),(17,32,67),(18,9,133),(19,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,37,6),(7,43,67),(14,109,45),(15,88,163),(5,92,87),(6,88,151),(4,63,10),(9,28,73),(10,0,48),(16,53,2),(12,158,41),(8,14,64),(13,148,55),(17,121,161),(18,126,83),(19,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,15,38),(7,17,55),(14,46,108),(15,9,101),(5,88,16),(6,1,87),(4,92,44),(9,42,87),(10,19,67),(16,69,24),(12,151,74),(8,67,159),(13,6,91),(17,97,143),(18,166,123),(19,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,39,31),(7,10,71),(14,6,65),(15,99,13),(5,108,23),(6,10,155),(4,63,26),(9,12,73),(10,29,81),(16,74,31),(12,154,123),(8,88,60),(13,68,171),(17,151,26),(18,128,94),(19,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,27,6),(7,15,52),(14,21,94),(15,109,33),(5,69,162),(6,66,159),(4,0,78),(9,20,6),(10,0,61),(16,40,2),(12,34,121),(8,130,55),(13,70,47),(17,133,28),(18,134,104),(19,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,23,13),(7,63,46),(14,106,60),(15,166,108),(5,169,39),(6,35,160),(4,70,64),(9,25,17),(10,56,22),(16,93,57),(12,165,117),(8,150,105),(13,73,58),(17,126,29),(18,24,164),(19,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,36,31),(7,26,18),(14,84,42),(15,32,146),(5,11,134),(6,122,100),(4,57,55),(9,66,62),(10,62,27),(16,97,64),(12,80,64),(8,162,140),(13,15,8),(17,57,149),(18,6,149),(19,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,10,6),(7,30,24),(14,112,67),(15,170,114),(5,122,76),(6,4,162),(4,11,7),(9,57,54),(10,0,65),(16,36,2),(12,48,36),(8,116,103),(13,155,150),(17,72,165),(18,26,169),(19,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,30,31),(7,53,57),(14,34,117),(15,118,59),(5,86,101),(6,158,164),(4,0,1),(9,4,6),(10,29,95),(16,63,31),(12,29,35),(8,46,51),(13,156,158),(17,164,71),(18,138,113),(19,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,8,19),(7,28,44),(14,91,54),(15,41,160),(5,77,32),(6,64,107),(4,29,36),(9,16,23),(10,47,15),(16,79,50),(12,21,62),(8,96,138),(13,17,32),(17,140,55),(18,12,154),(19,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,2,19),(7,56,11),(14,43,11),(15,126,76),(5,153,1),(6,98,167),(4,63,73),(9,65,73),(10,12,85),(16,47,20),(12,138,33),(8,151,48),(13,157,10),(17,61,167),(18,142,119),(19,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,44,24),(7,34,6),(14,13,98),(15,10,136),(5,82,44),(6,60,170),(4,41,59),(9,67,83),(10,69,44),(16,99,72),(12,95,32),(8,170,97),(13,160,27),(17,53,168),(18,31,10),(19,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,11,45),(7,66,48),(14,107,75),(15,54,8),(5,91,139),(6,156,112),(4,29,51),(9,94,23),(10,75,51),(16,5,76),(12,15,143),(8,12,131),(13,97,146),(17,4,104),(18,13,165),(19,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,26,31),(7,68,4),(14,118,90),(15,61,21),(5,159,36),(6,95,117),(4,92,30),(9,59,87),(10,62,37),(16,83,64),(12,124,141),(8,110,129),(13,98,167),(17,69,21),(18,17,2),(19,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,29,13),(7,37,8),(14,14,113),(15,73,39),(5,2,146),(6,18,121),(4,92,46),(9,39,87),(10,91,72),(16,10,90),(12,118,53),(8,25,124),(13,25,109),(17,101,60),(18,22,11),(19,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,23,13),(7,63,46),(14,78,60),(15,144,128),(5,75,118),(6,50,8),(4,31,87),(9,81,40),(10,56,41),(16,71,57),(12,73,27),(8,75,36),(13,164,90),(17,25,1),(18,158,144),(19,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,34,24),(7,5,62),(14,39,28),(15,30,11),(5,55,133),(6,42,9),(4,70,37),(9,61,17),(10,69,58),(16,85,72),(12,142,108),(8,118,89),(13,76,12),(17,66,33),(18,46,32),(19,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,1,45),(7,39,36),(14,20,9),(15,83,56),(5,68,41),(6,133,124),(4,57,27),(9,89,62),(10,75,63),(16,88,76),(12,60,52),(8,127,122),(13,28,133),(17,13,154),(18,28,15),(19,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,41,45),(7,66,1),(14,88,75),(15,153,134),(5,143,20),(6,168,13),(4,0,65),(9,38,6),(10,40,32),(16,54,46),(12,10,26),(8,16,30),(13,166,110),(17,105,75),(18,160,151),(19,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,25,38),(7,32,50),(14,92,83),(15,155,140),(5,90,52),(6,141,15),(4,31,8),(9,68,40),(10,86,77),(16,94,86),(12,66,105),(8,152,29),(13,80,46),(17,52,35),(18,162,155),(19,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,37,6),(7,43,67),(14,53,45),(15,43,28),(5,71,63),(6,129,16),(4,70,52),(9,41,17),(10,0,92),(16,12,2),(12,139,25),(8,31,83),(13,168,127),(17,98,76),(18,52,43),(19,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,4,24),(7,5,40),(14,33,28),(15,93,82),(5,85,155),(6,47,128),(4,57,42),(9,76,62),(10,5,97),(16,17,7),(12,55,136),(8,45,115),(13,105,79),(17,37,23),(18,29,27),(19,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,44,24),(7,34,6),(14,101,98),(15,162,154),(5,158,128),(6,81,19),(4,0,83),(9,19,6),(10,69,66),(16,75,72),(12,4,104),(8,90,26),(13,82,64),(17,134,125),(18,167,161),(19,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,20,13),(7,7,65),(14,40,38),(15,98,96),(5,152,53),(6,166,134),(4,29,24),(9,30,23),(10,91,88),(16,92,90),(12,168,134),(8,146,112),(13,107,95),(17,119,110),(18,35,33),(19,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,16,13),(7,37,33),(14,114,113),(15,171,169),(5,51,27),(6,33,22),(4,63,60),(9,75,73),(10,56,55),(16,58,57),(12,113,102),(8,32,21),(13,83,81),(17,40,38),(18,171,170),(19,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,0,6),(7,0,9),(14,0,2),(15,0,3),(5,0,61),(6,0,24),(4,0,3),(9,0,6),(10,0,2),(16,0,2),(12,0,20),(8,0,20),(13,0,7),(17,0,2),(18,0,3),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,42,13),(7,49,3),(14,82,86),(15,66,75),(5,103,111),(6,136,26),(4,70,85),(9,5,17),(10,56,60),(16,55,57),(12,129,19),(8,17,74),(13,1,24),(17,162,3),(18,62,67),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,27,6),(7,15,52),(14,85,94),(15,68,84),(5,46,145),(6,106,28),(4,11,28),(9,33,54),(10,0,6),(16,95,2),(12,14,99),(8,155,73),(13,85,112),(17,113,128),(18,66,69),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,40,24),(7,47,25),(14,61,71),(15,112,124),(5,59,62),(6,30,143),(4,92,20),(9,72,87),(10,5,10),(16,98,7),(12,97,44),(8,165,106),(13,35,72),(17,45,65),(18,44,53),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,43,6),(7,15,29),(14,77,94),(15,121,137),(5,74,170),(6,114,148),(4,92,32),(9,55,87),(10,33,46),(16,25,35),(12,92,126),(8,72,101),(13,116,19),(17,74,117),(18,49,63),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,17,24),(7,19,35),(14,104,4),(15,85,107),(5,15,119),(6,169,34),(4,41,79),(9,44,83),(10,69,84),(16,59,72),(12,67,96),(8,33,66),(13,89,161),(17,91,132),(18,71,79),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,39,31),(7,10,71),(14,41,65),(15,31,74),(5,161,79),(6,63,38),(4,31,90),(9,79,40),(10,29,49),(16,13,31),(12,38,12),(8,34,6),(13,9,108),(17,31,82),(18,14,34),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,12,19),(7,12,27),(14,50,79),(15,37,89),(5,57,150),(6,12,41),(4,0,66),(9,34,6),(10,12,36),(16,89,20),(12,152,11),(8,135,3),(13,11,132),(17,111,6),(18,18,39),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,33,6),(7,58,14),(14,110,23),(15,138,15),(5,50,80),(6,85,157),(4,29,9),(9,47,23),(10,33,59),(16,11,35),(12,140,37),(8,28,91),(13,45,3),(17,87,163),(18,64,84),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,27,6),(7,15,52),(14,57,94),(15,48,100),(5,130,47),(6,125,44),(4,63,47),(9,86,73),(10,0,28),(16,73,2),(12,88,9),(8,79,169),(13,13,154),(17,19,85),(18,21,47),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,14,45),(7,51,31),(14,62,100),(15,52,106),(5,72,89),(6,94,46),(4,0,86),(9,15,6),(10,40,70),(16,18,46),(12,145,89),(8,49,167),(13,93,78),(17,141,43),(18,23,54),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,36,31),(7,26,18),(14,8,42),(15,150,29),(5,66,18),(6,6,161),(4,29,25),(9,26,23),(10,62,93),(16,33,64),(12,137,116),(8,102,86),(13,125,118),(17,123,30),(18,68,95),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,41,45),(7,66,1),(14,35,75),(15,119,2),(5,125,168),(6,36,49),(4,11,15),(9,50,54),(10,40,76),(16,14,46),(12,160,5),(8,37,50),(13,16,22),(17,83,9),(18,89,116),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,32,13),(7,21,60),(14,87,17),(15,70,133),(5,157,95),(6,132,53),(4,63,80),(9,58,73),(10,56,96),(16,22,57),(12,81,3),(8,62,158),(13,20,54),(17,70,10),(18,30,70),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,11,45),(7,66,48),(14,30,75),(15,167,67),(5,149,25),(6,39,171),(4,92,22),(9,71,87),(10,75,16),(16,37,76),(12,76,31),(8,117,80),(13,52,87),(17,48,169),(18,76,109),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,5,45),(7,23,16),(14,97,31),(15,80,145),(5,49,163),(6,72,55),(4,31,58),(9,9,40),(10,40,87),(16,1,46),(12,22,2),(8,5,154),(13,21,71),(17,155,89),(18,36,77),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,21,31),(7,26,42),(14,105,42),(15,87,159),(5,121,65),(6,23,57),(4,0,38),(9,70,6),(10,29,74),(16,81,31),(12,131,1),(8,108,149),(13,23,88),(17,50,11),(18,38,80),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,7,24),(7,61,20),(14,111,48),(15,91,168),(5,64,104),(6,165,58),(4,31,74),(9,88,40),(10,69,21),(16,27,72),(12,16,86),(8,81,148),(13,100,18),(17,14,135),(18,40,85),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,29,13),(7,37,8),(14,49,113),(15,12,104),(5,56,33),(6,69,5),(4,57,16),(9,3,62),(10,91,38),(16,41,90),(12,6,110),(8,132,71),(13,135,60),(17,166,124),(18,82,125),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,3,31),(7,41,13),(14,74,19),(15,142,64),(5,165,151),(6,126,59),(4,11,61),(9,91,54),(10,29,80),(16,77,31),(12,146,85),(8,93,38),(13,102,34),(17,8,136),(18,100,140),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,23,13),(7,63,46),(14,3,60),(15,97,7),(5,136,3),(6,108,61),(4,0,54),(9,51,6),(10,56,8),(16,6,57),(12,125,84),(8,18,143),(13,103,41),(17,81,46),(18,45,92),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,34,24),(7,5,62),(14,80,28),(15,147,72),(5,116,17),(6,96,62),(4,41,4),(9,21,83),(10,69,25),(16,23,72),(12,30,170),(8,65,35),(13,26,121),(17,131,92),(18,103,146),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,1,45),(7,39,36),(14,55,9),(15,17,116),(5,129,105),(6,20,11),(4,29,91),(9,64,23),(10,75,30),(16,26,76),(12,114,107),(8,76,68),(13,136,75),(17,62,34),(18,88,129),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,41,45),(7,66,1),(14,12,75),(15,102,20),(5,31,73),(6,51,65),(4,63,33),(9,2,73),(10,40,99),(16,87,46),(12,69,82),(8,123,139),(13,104,62),(17,170,137),(18,48,96),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,25,38),(7,32,50),(14,16,83),(15,105,26),(5,147,113),(6,29,67),(4,0,68),(9,29,6),(10,86,43),(16,30,86),(12,119,167),(8,94,137),(13,30,153),(17,120,93),(18,51,99),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,4,24),(7,5,40),(14,70,28),(15,25,131),(5,142,38),(6,102,17),(4,29,12),(9,43,23),(10,5,64),(16,48,7),(12,111,24),(8,153,61),(13,56,29),(17,94,77),(18,91,137),(19,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,44,24),(7,34,6),(14,24,98),(15,110,38),(5,40,12),(6,144,70),(4,63,50),(9,84,73),(10,69,34),(16,15,72),(12,61,166),(8,39,134),(13,31,2),(17,22,15),(18,57,105),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,12,19),(7,12,27),(14,1,79),(15,1,125),(5,37,135),(6,48,74),(4,11,17),(9,45,54),(10,12,82),(16,49,20),(12,132,162),(8,160,19),(13,33,44),(17,90,95),(18,115,4),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,22,38),(7,45,69),(14,96,56),(15,44,164),(5,48,43),(6,139,25),(4,92,5),(9,80,87),(10,19,89),(16,51,24),(12,47,100),(8,1,58),(13,144,163),(17,27,39),(18,98,156),(19,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,18,38),(7,2,38),(14,44,15),(15,127,81),(5,127,21),(6,2,77),(4,31,45),(9,22,40),(10,86,57),(16,19,86),(12,169,77),(8,52,125),(13,111,142),(17,130,142),(18,65,121),(19,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,40,24),(7,47,25),(14,103,71),(15,51,4),(5,120,123),(6,79,31),(4,57,81),(9,37,62),(10,5,79),(16,34,7),(12,157,98),(8,104,54),(13,145,14),(17,106,129),(18,102,163),(19,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,30,31),(7,53,57),(14,22,117),(15,18,152),(5,124,140),(6,76,83),(4,70,13),(9,82,17),(10,29,7),(16,52,31),(12,70,75),(8,8,15),(13,115,5),(17,24,49),(18,122,16),(19,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,17,24),(7,19,35),(14,27,4),(15,22,158),(5,70,4),(6,52,84),(4,11,48),(9,10,54),(10,69,52),(16,91,72),(12,120,156),(8,141,13),(13,38,96),(17,153,17),(18,124,19),(19,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,15,38),(7,17,55),(14,10,108),(15,69,34),(5,30,132),(6,116,37),(4,29,75),(9,74,23),(10,19,4),(16,38,24),(12,90,13),(8,120,47),(13,66,149),(17,41,80),(18,110,8),(19,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,9,38),(7,45,22),(14,76,56),(15,143,123),(5,102,99),(6,153,89),(4,63,23),(9,18,73),(10,86,68),(16,3,86),(12,39,155),(8,9,113),(13,40,128),(17,139,18),(18,75,141),(19,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,39,31),(7,10,71),(14,81,65),(15,149,130),(5,45,137),(6,123,90),(4,0,56),(9,46,6),(10,29,14),(16,43,31),(12,93,72),(8,142,111),(13,119,59),(17,88,144),(18,78,147),(19,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,35,38),(7,59,64),(14,47,36),(15,35,19),(5,154,13),(6,82,91),(4,70,43),(9,52,17),(10,86,73),(16,96,86),(12,56,71),(8,161,4),(13,120,74),(17,79,146),(18,130,37),(19,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,21,31),(7,26,42),(14,51,42),(15,40,24),(5,98,42),(6,56,93),(4,11,82),(9,77,54),(10,29,20),(16,39,31),(12,109,153),(8,126,2),(13,43,165),(17,36,99),(18,132,41),(19,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,33,6),(7,58,14),(14,32,23),(15,90,77),(5,112,138),(6,152,43),(4,92,69),(9,13,87),(10,33,26),(16,42,35),(12,28,91),(8,136,41),(13,152,114),(17,150,42),(18,118,25),(19,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,27,6),(7,15,52),(14,99,94),(15,161,151),(5,14,109),(6,14,97),(4,31,18),(9,60,40),(10,0,94),(16,8,2),(12,148,68),(8,22,107),(13,122,94),(17,68,147),(18,81,159),(19,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,23,13),(7,63,46),(14,64,60),(15,53,47),(5,114,156),(6,150,99),(4,11,2),(9,63,54),(10,56,53),(16,61,57),(12,103,65),(8,42,166),(13,124,106),(17,64,148),(18,135,55),(19,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,10,6),(7,30,24),(14,68,67),(15,57,55),(5,60,22),(6,119,101),(4,41,39),(9,85,83),(10,0,98),(16,4,2),(12,163,150),(8,11,164),(13,48,42),(17,20,100),(18,136,58),(19,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,41,45),(7,66,1),(14,72,75),(15,60,63),(5,10,54),(6,86,104),(4,70,76),(9,14,17),(10,40,42),(16,44,46),(12,45,63),(8,144,163),(13,126,130),(17,145,54),(18,139,60),(19,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,2,19),(7,56,11),(14,7,11),(15,6,14),(5,94,117),(6,45,109),(4,0,14),(9,90,6),(10,12,18),(16,16,20),(12,83,147),(8,43,98),(13,49,69),(17,12,102),(18,90,5),(19,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,44,24),(7,34,6),(14,89,98),(15,71,86),(5,24,160),(6,7,111),(4,70,93),(9,92,17),(10,69,78),(16,66,72),(12,40,144),(8,56,157),(13,50,77),(17,7,103),(18,145,72),(19,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,11,45),(7,66,48),(14,66,75),(15,113,129),(5,35,83),(6,92,54),(4,57,84),(9,32,62),(10,75,83),(16,68,76),(12,128,87),(8,63,23),(13,162,36),(17,114,44),(18,127,56),(19,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,28,19),(7,70,54),(14,93,102),(15,78,95),(5,144,29),(6,154,113),(4,11,34),(9,24,54),(10,12,24),(16,9,20),(12,94,59),(8,24,156),(13,129,4),(17,127,56),(18,148,73),(19,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,21,31),(7,26,42),(14,29,42),(15,23,46),(5,6,126),(6,73,118),(4,63,6),(9,31,73),(10,29,39),(16,21,31),(12,17,57),(8,57,92),(13,131,37),(17,118,58),(18,97,20),(19,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,18,38),(7,2,38),(14,115,15),(15,92,117),(5,106,171),(6,40,120),(4,41,88),(9,35,83),(10,86,3),(16,70,86),(12,149,54),(8,70,147),(13,134,53),(17,108,59),(18,153,86),(19,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,25,38),(7,32,50),(14,52,83),(15,42,94),(5,34,166),(6,78,127),(4,63,40),(9,93,73),(10,86,9),(16,62,86),(12,7,51),(8,44,84),(13,138,92),(17,5,156),(18,106,42),(19,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,4,24),(7,5,40),(14,116,28),(15,139,16),(5,28,97),(6,163,68),(4,92,71),(9,8,87),(10,5,31),(16,78,7),(12,171,79),(8,95,10),(13,169,137),(17,157,138),(18,143,87),(19,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,44,24),(7,34,6),(14,59,98),(15,49,103),(5,100,67),(6,32,130),(4,31,21),(9,56,40),(10,69,1),(16,45,72),(12,115,50),(8,145,82),(13,140,113),(17,73,63),(18,111,50),(19,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,9,38),(7,45,22),(14,25,56),(15,111,156),(5,84,81),(6,21,131),(4,70,62),(9,27,17),(10,86,13),(16,56,86),(12,23,135),(8,27,133),(13,57,39),(17,122,109),(18,168,107),(19,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,20,13),(7,7,65),(14,5,38),(15,148,27),(5,93,167),(6,105,71),(4,57,53),(9,69,62),(10,91,23),(16,60,90),(12,106,78),(8,40,7),(13,170,159),(17,51,47),(18,150,93),(19,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,16,13),(7,37,33),(14,69,113),(15,58,115),(5,164,141),(6,146,135),(4,0,94),(9,7,6),(10,56,90),(16,28,57),(12,58,49),(8,85,78),(13,141,139),(17,160,158),(18,112,59),(19,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,0,6),(7,0,9),(14,73,2),(15,62,122),(5,115,7),(6,115,137),(4,31,35),(9,36,40),(10,0,35),(16,67,2),(12,112,133),(8,59,77),(13,61,67),(17,107,112),(18,114,61),(19,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,12,19),(7,12,27),(14,37,79),(15,120,5),(5,96,19),(6,103,138),(4,70,77),(9,11,17),(10,12,50),(16,80,20),(12,18,46),(8,99,128),(13,143,151),(17,152,159),(18,1,117),(19,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,22,38),(7,45,69),(14,18,56),(15,157,50),(5,110,107),(6,27,75),(4,57,67),(9,49,62),(10,19,54),(16,82,24),(12,101,161),(8,109,171),(13,84,99),(17,84,96),(18,152,101),(19,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,40,24),(7,47,25),(14,26,71),(15,165,65),(5,5,8),(6,142,80),(4,29,49),(9,1,23),(10,5,45),(16,65,7),(12,43,159),(8,53,168),(13,86,123),(17,171,16),(18,157,108),(19,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,34,24),(7,5,62),(14,95,28),(15,79,141),(5,78,148),(6,3,145),(4,63,89),(9,48,73),(10,69,11),(16,32,72),(12,164,130),(8,100,69),(13,63,101),(17,86,115),(18,120,74),(19,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,30,31),(7,53,57),(14,58,117),(15,132,36),(5,9,26),(6,140,147),(4,41,72),(9,53,83),(10,29,71),(16,84,31),(12,122,127),(8,114,121),(13,65,117),(17,78,116),(18,7,131),(19,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,17,24),(7,19,35),(14,63,4),(15,135,45),(5,131,58),(6,110,149),(4,70,19),(9,78,17),(10,69,17),(16,29,72),(12,8,42),(8,87,119),(13,147,51),(17,32,67),(18,9,133),(19,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,37,6),(7,43,67),(14,109,45),(15,88,163),(5,92,87),(6,88,151),(4,63,10),(9,28,73),(10,0,48),(16,53,2),(12,158,41),(8,14,64),(13,148,55),(17,121,161),(18,126,83),(19,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,15,38),(7,17,55),(14,46,108),(15,9,101),(5,88,16),(6,1,87),(4,92,44),(9,42,87),(10,19,67),(16,69,24),(12,151,74),(8,67,159),(13,6,91),(17,97,143),(18,166,123),(19,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,39,31),(7,10,71),(14,6,65),(15,99,13),(5,108,23),(6,10,155),(4,63,26),(9,12,73),(10,29,81),(16,74,31),(12,154,123),(8,88,60),(13,68,171),(17,151,26),(18,128,94),(19,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,27,6),(7,15,52),(14,21,94),(15,109,33),(5,69,162),(6,66,159),(4,0,78),(9,20,6),(10,0,61),(16,40,2),(12,34,121),(8,130,55),(13,70,47),(17,133,28),(18,134,104),(19,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,23,13),(7,63,46),(14,106,60),(15,166,108),(5,169,39),(6,35,160),(4,70,64),(9,25,17),(10,56,22),(16,93,57),(12,165,117),(8,150,105),(13,73,58),(17,126,29),(18,24,164),(19,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,36,31),(7,26,18),(14,84,42),(15,32,146),(5,11,134),(6,122,100),(4,57,55),(9,66,62),(10,62,27),(16,97,64),(12,80,64),(8,162,140),(13,15,8),(17,57,149),(18,6,149),(19,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,10,6),(7,30,24),(14,112,67),(15,170,114),(5,122,76),(6,4,162),(4,11,7),(9,57,54),(10,0,65),(16,36,2),(12,48,36),(8,116,103),(13,155,150),(17,72,165),(18,26,169),(19,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,30,31),(7,53,57),(14,34,117),(15,118,59),(5,86,101),(6,158,164),(4,0,1),(9,4,6),(10,29,95),(16,63,31),(12,29,35),(8,46,51),(13,156,158),(17,164,71),(18,138,113),(19,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,8,19),(7,28,44),(14,91,54),(15,41,160),(5,77,32),(6,64,107),(4,29,36),(9,16,23),(10,47,15),(16,79,50),(12,21,62),(8,96,138),(13,17,32),(17,140,55),(18,12,154),(19,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,3),(2,4,9),(11,2,19),(7,56,11),(14,43,11),(15,126,76),(5,153,1),(6,98,167),(4,63,73),(9,65,73),(10,12,85),(16,47,20),(12,138,33),(8,151,48),(13,157,10),(17,61,167),(18,142,119),(19,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,44,24),(7,34,6),(14,13,98),(15,10,136),(5,82,44),(6,60,170),(4,41,59),(9,67,83),(10,69,44),(16,99,72),(12,95,32),(8,170,97),(13,160,27),(17,53,168),(18,31,10),(19,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,11,45),(7,66,48),(14,107,75),(15,54,8),(5,91,139),(6,156,112),(4,29,51),(9,94,23),(10,75,51),(16,5,76),(12,15,143),(8,12,131),(13,97,146),(17,4,104),(18,13,165),(19,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,3),(2,8,11),(11,26,31),(7,68,4),(14,118,90),(15,61,21),(5,159,36),(6,95,117),(4,92,30),(9,59,87),(10,62,37),(16,83,64),(12,124,141),(8,110,129),(13,98,167),(17,69,21),(18,17,2),(19,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,29,13),(7,37,8),(14,14,113),(15,73,39),(5,2,146),(6,18,121),(4,92,46),(9,39,87),(10,91,72),(16,10,90),(12,118,53),(8,25,124),(13,25,109),(17,101,60),(18,22,11),(19,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,23,13),(7,63,46),(14,78,60),(15,144,128),(5,75,118),(6,50,8),(4,31,87),(9,81,40),(10,56,41),(16,71,57),(12,73,27),(8,75,36),(13,164,90),(17,25,1),(18,158,144),(19,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,34,24),(7,5,62),(14,39,28),(15,30,11),(5,55,133),(6,42,9),(4,70,37),(9,61,17),(10,69,58),(16,85,72),(12,142,108),(8,118,89),(13,76,12),(17,66,33),(18,46,32),(19,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,1,45),(7,39,36),(14,20,9),(15,83,56),(5,68,41),(6,133,124),(4,57,27),(9,89,62),(10,75,63),(16,88,76),(12,60,52),(8,127,122),(13,28,133),(17,13,154),(18,28,15),(19,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,3),(2,12,13),(11,41,45),(7,66,1),(14,88,75),(15,153,134),(5,143,20),(6,168,13),(4,0,65),(9,38,6),(10,40,32),(16,54,46),(12,10,26),(8,16,30),(13,166,110),(17,105,75),(18,160,151),(19,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,4,3),(2,10,5),(11,25,38),(7,32,50),(14,92,83),(15,155,140),(5,90,52),(6,141,15),(4,31,8),(9,68,40),(10,86,77),(16,94,86),(12,66,105),(8,152,29),(13,80,46),(17,52,35),(18,162,155),(19,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,3),(2,0,7),(11,37,6),(7,43,67),(14,53,45),(15,43,28),(5,71,63),(6,129,16),(4,70,52),(9,41,17),(10,0,92),(16,12,2),(12,139,25),(8,31,83),(13,168,127),(17,98,76),(18,52,43),(19,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,4,24),(7,5,40),(14,33,28),(15,93,82),(5,85,155),(6,47,128),(4,57,42),(9,76,62),(10,5,97),(16,17,7),(12,55,136),(8,45,115),(13,105,79),(17,37,23),(18,29,27),(19,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,3),(2,6,3),(11,44,24),(7,34,6),(14,101,98),(15,162,154),(5,158,128),(6,81,19),(4,0,83),(9,19,6),(10,69,66),(16,75,72),(12,4,104),(8,90,26),(13,82,64),(17,134,125),(18,167,161),(19,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,20,13),(7,7,65),(14,40,38),(15,98,96),(5,152,53),(6,166,134),(4,29,24),(9,30,23),(10,91,88),(16,92,90),(12,168,134),(8,146,112),(13,107,95),(17,119,110),(18,35,33),(19,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,3),(2,2,1),(11,16,13),(7,37,33),(14,114,113),(15,171,169),(5,51,27),(6,33,22),(4,63,60),(9,75,73),(10,56,55),(16,58,57),(12,113,102),(8,32,21),(13,83,81),(17,40,38),(18,171,170),(19,0,86),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route21 (q : ℕ) (hq : q % 9450 ∈ ([656, 971, 1811, 1916, 2546, 2861, 3701, 4436, 5381, 5696, 6536, 6641, 7271, 7586, 8426, 9161] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 198450 ∈ listSurvA ∨ q % 198450 ∈ listSurvB := by
  have hfin : ∀ r0 ∈ ([656, 971, 1811, 1916, 2546, 2861, 3701, 4436, 5381, 5696, 6536, 6641, 7271, 7586, 8426, 9161] : List ℕ), ∀ j : Fin 21,
      r0 + 9450 * j.val ∈ list21 ∨ r0 + 9450 * j.val ∈ listSurvA ∨ r0 + 9450 * j.val ∈ listSurvB := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 21, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 21) = q % 198450 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([971, 1811, 2546, 4436, 5381, 5696, 7271, 7586, 8426, 9161, 10421, 11261, 11366, 12311, 15146, 16091, 16721, 17876, 18611, 19871, 20816, 21761, 22601, 24596, 29321, 30266, 31211, 32051, 32786, 33731, 34991, 35936, 37511, 38456, 39611, 40346, 40661, 43496, 44336, 45071, 47906, 49061, 49796, 50951, 52631, 54521, 54836, 55676, 57356, 58511, 58616, 59246, 59561, 60401, 61136, 62396, 63341, 68066, 68696, 69011, 71531, 72686, 73736, 75311, 76571, 77411, 77516, 78146, 78461, 79301, 80981, 83186, 85706, 86966, 87596, 87911, 89486, 90431, 90746, 91691, 96416, 97361] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([100196, 101036, 101771, 103661, 104606, 104921, 106496, 106811, 107651, 108386, 109646, 110486, 110591, 111536, 114371, 115316, 115946, 117101, 117836, 119096, 120041, 120986, 121826, 123821, 128546, 129491, 130436, 131276, 132011, 132956, 134216, 135161, 136736, 137681, 138836, 139571, 139886, 142721, 143561, 144296, 147131, 148286, 149021, 150176, 151856, 153746, 154061, 154901, 156581, 157736, 157841, 158471, 158786, 159626, 160361, 161621, 162566, 167291, 167921, 168236, 170756, 171911, 172961, 174536, 175796, 176636, 176741, 177371, 177686, 178526, 180206, 182411, 184931, 186191, 186821, 187136, 188711, 189656, 189971, 190916, 195641, 196586] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hA hB q _ hq
  have hq' : q % 9450 ∈ ([656, 971, 1811, 1916, 2546, 2861, 3701, 4436, 5381, 5696, 6536, 6641, 7271, 7586, 8426, 9161] : List ℕ) := hq
  have bound : 21 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 21 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route21 q hq' with h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact hA q h
  · exact hB q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
