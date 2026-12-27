import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Column-21 shared-orbit binary long-division proof and column-22/23 reduction
   for OeisA249609 progression 3240*q + 209 on 11 classes mod 9450.
   Unconditionally proves 120/231 mod-198450 lifts via column 21 inline, and reduces the rest to
   H1 (0 finite column-22 checks), H2 (0 finite column-23 checks), and H3 (0 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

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
private def orb2 : Orbit := (3564636075, 3089691463, [
  (1199,336851444,1), (2520,1561990288,1), (3719,1355318894,1), (5040,34289113,0), (6239,2373786344,0), (7560,2071224013,0), 
  (8759,3392253794,1), (10080,543522838,0), (11279,846085169,0), (12600,2580457738,1), (13799,1864552619,0), (15120,1052756563,0), 
  (16319,2883020069,0), (17640,3089691463,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (19249034805, 9597980374, [
  (22680,1348394029,0), (45360,12347842489,1), (68040,4098256144,1), (84359,14465241782,0), (90720,15097704604,1), (113400,6848118259,0), 
  (136080,17847566719,0), (158760,9597980374,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (26723773125, 12181661522, [
  (696719,4340778961,0), (1036919,24616911586,1), (1207019,21393091336,0), (1320419,1428029086,1), (1547219,14945450836,1), (1984500,26038432772,1), 
  (2737919,19102482211,1), (2851319,25861193086,1), (3588419,2983380961,0), (3758519,26483333836,1), (3871919,6518271586,1), (3928619,23259513586,1), 
  (4098719,20035693336,1), (5402819,4227662461,1), (5953500,304429022,1), (6139919,8073623461,1), (6650219,25125935836,0), (7500719,9006834586,0), 
  (7840919,2559194086,0), (7954319,9317904961,1), (8351219,19611506461,1), (9031619,6716225461,0), (9201719,3492405211,0), (9922500,1294198397,0), 
  (10052219,14097077086,0), (10335719,17631967711,0), (10505819,14408147461,0), (10902719,24701748961,1), (10959419,14719217836,1), (11242919,18254108461,1), 
  (11413019,15030288211,1), (11526419,21788999086,0), (11753219,8582647711,0), (11907000,15150969647,0), (12887219,22722210211,0), (13454219,3068218336,1), 
  (13510919,19809460336,0), (13891500,2283967772,0), (13964519,20120530711,0), (14134619,16896710461,1), (15438719,1088679586,1), (15495419,17829921586,0), 
  (16062419,24899702836,1), (16516019,25210773211,0), (16856219,18763132711,0), (17706719,2644031461,1), (17860500,3273737147,1), (18046919,22920164086,0), 
  (18160319,2955101836,1), (18557219,13248703336,0), (18897419,6801062836,1), (19067519,3577242586,1), (19180919,10335953461,1), (19237619,353422336,0), 
  (19845000,17130508397,0), (20541719,11269164586,0), (20598419,1286633461,1), (21448919,11891305336,1), (21959219,2219844586,0), (22809719,12824516461,0), 
  (23093219,16359407086,1), (23149919,6376875961,0), (23263319,13135586836,0), (23814000,18120277772,0), (24340619,10533907336,1), (24510719,7310087086,0), 
  (25361219,17914758961,1), (26211719,1795657711,0), (26551919,22071790336,0), (26722019,18847970086,0), (26892119,15624149836,1), (27783000,19110047147,1), 
  (27912719,23005001461,1), (29103419,438259711,1), (29767500,6243045272,1), (30464219,1371470836,1), (30917819,1682541211,0), (31314719,11976142711,0), 
  (31371419,1993611586,1), (31654919,5528502211,1), (31752000,20099816522,1), (31825019,2304681961,1), (31938419,9063392836,1), (31995119,25804634836,0), 
  (32165219,22580814586,1), (33299219,9996603961,1), (33469319,6772783711,0), (33866219,17066385211,0), (34489919,14153635336,1), (34716719,947283961,1), 
  (35721000,21089585897,0), (35850719,15086846461,0), (36020819,11863026211,0), (36417719,22156627711,0), (36757919,15708987211,1), (37041419,19243877836,1), 
  (37098119,9261346711,1), (37268219,6037526461,1), (37705500,8222584022,1), (38458919,10194557836,1), (39309419,20799229711,0), (39479519,17575409461,1), 
  (40953719,25267331461,0), (41010419,15284800336,1), (41520719,5613339586,1), (41577419,22354581586,1), (41674500,9212353397,0), (42144419,2700589711,0), 
  (42201119,19441831711,1), (43505219,3633800836,0), (43561919,20375042836,1), (43675319,409980586,0), (44072219,10703582086,0), (44412419,4255941586,0), 
  (44582519,1032121336,0), (44695919,7790832211,1), (44752619,24532074211,1), (45643500,10202122772,0), (45773219,5189152711,0), (46056719,8724043336,0), 
  (46963919,9346184086,1), (47304119,2898543586,0), (47628000,24058894022,0), (48324719,10279395211,0), (48778319,10590465586,0), (49175219,20884067086,1), 
  (49612500,11191892147,0), (49685519,11212606336,0), (49798919,17971317211,1), (50025719,4764965836,0), (50876219,15369637711,1), (51216419,8921997211,0), 
  (51726719,25974309586,1), (51783419,15991778461,0), (52066919,19526669086,1), (52237019,16302848836,1), (52577219,9855208336,1), (53581500,12181661522,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (32662389375, 22576974617, [
  (35219,21527449696,0), (75600,5571794117,0), (94500,1320498992,0), (110819,13024859446,1), (148619,8773564321,0), (173819,5939367571,0), 
  (186419,4522269196,1), (207900,8475117617,1), (224219,270974071,1), (230519,15893619571,1), (283500,24132326492,0), (318719,5973930946,1), 
  (428400,2426526992,1), (472500,14281764617,0), (476219,4591395946,1), (488819,3174297571,1), (491400,10030469492,1), (510300,5779174367,0), 
  (567000,25687678367,1), (642600,8682497867,1), (696719,28785758446,1), (740819,7494719446,1), (756000,15837116492,0), (759719,21700266571,0), 
  (793800,7334526242,0), (869400,22991735117,1), (885719,7529282821,0), (898319,6112184446,0), (913500,2184583367,0), (926100,10237849742,0), 
  (945000,5986554617,0), (961319,31689081946,1), (980219,13232239696,1), (999119,27437786821,1), (1024319,24603590071,1), (1039500,17392468367,1), 
  (1058400,13141173242,1), (1064700,836611742,1), (1077300,8889878117,0), (1081019,1895452696,0), (1121400,20745115742,1), (1152900,24547086992,0), 
  (1197000,3739935242,0), (1228500,7541906492,1), (1282619,11884268071,1), (1307819,9050071321,0), (1320419,7632972946,1), (1339319,21838520071,0), 
  (1341900,14696525117,0), (1348200,2391963617,1), (1360800,10445229992,0), (1404900,22300467617,0), (1480500,5295287117,0), (1493100,13348553492,0), 
  (1512000,9097258367,1), (1528319,582044446,1), (1566119,28993138696,0), (1603919,24741843571,1), (1622819,6285001321,1), (1625400,16251876992,1), 
  (1641719,20490548446,0), (1644300,12000581867,1), (1648019,3450804571,0), (1688400,23855819492,0), (1701000,31909085867,0), (1736219,26193505321,1), 
  (1776600,14903905367,1), (1811819,17690915071,1), (1849619,13439619946,0), (1887419,9188324821,0), (1890000,22058523992,0), (1893719,24810970321,1), 
  (1906319,23393871946,0), (1925219,4937029696,0), (2032319,9222888196,0), (2095319,2137396321,0), (2114219,16342943446,1), (2177219,9257451571,1), 
  (2192400,19362580742,0), (2208719,22045900321,0), (2211300,15111285617,1), (2286900,30768494492,0), (2303219,27748857196,0), (2331000,9961342742,0), 
  (2362500,13763313992,1), (2378819,19246266946,0), (2397719,789424696,1), (2416619,14994971821,1), (2454419,10743676696,0), (2457000,25169227742,0), 
  (2475900,20917932617,1), (2482200,8613371117,1), (2494800,16666637492,1), (2498519,22115027071,0), (2538900,28521875117,1), (2551500,3912752117,1), 
  (2586719,12195338446,0), (2614500,11516694617,0), (2681219,17898295321,0), (2725319,29269645696,1), (2740500,26724579617,1), (2744219,10812803446,0), 
  (2759400,22473284492,1), (2765700,10168722992,1), (2778300,18221989367,0), (2782019,6561508321,1), (2853900,1216808867,0), (2870219,29304209071,0), 
  (2898000,13072046492,1), (2910600,21125312867,1), (2929500,16874017742,1), (2945819,20801618821,1), (2983619,16550323696,1), (3021419,12299028571,1), 
  (3024000,28279931492,1), (3027719,27921674071,0), (3042900,24028636367,0), (3059219,8047733446,0), (3061800,19777341242,1), (3065519,23670378946,0), 
  (3137400,2772160742,1), (3194100,22680664742,1), (3229319,5248100071,0), (3263400,17980045742,1), (3311219,12368155321,0), (3332700,13279426742,1), 
  (3342719,25156604071,1), (3345300,21332693117,1), (3349019,8116860196,0), (3389400,525541367,0), (3402000,8578807742,1), (3420900,4327512617,0), 
  (3546900,19535397617,1), (3575819,15271478821,1), (3588419,13854380446,0), (3591000,31390635242,0), (3607319,28059927571,0), (3609900,27139340117,0), 
  (3616200,14834778617,1), (3685500,10134159617,1), (3720719,15306042196,1), (3733319,13888943821,0), (3761100,25791368492,0), (3780000,21540073367,0), 
  (3796319,6803451946,0), (3834119,2552156821,1), (3871919,30963251071,0), (3890819,12506408821,0), (3893400,28694691992,1), (3909719,26711955946,0), 
  (3987900,7438216367,1), (4004219,32414912821,1), (4016819,30997814446,1), (4032000,19293453992,1), (4044600,27346720367,1), (4063500,23095425242,1), 
  (4079819,23912322571,1), (4174319,29615279446,1), (4176900,30250043867,0), (4183200,17945482367,0), (4199519,26781082696,0), (4239900,5191596992,0), 
  (4271400,8993568242,1), (4287719,16861394071,0), (4300319,15444295696,0), (4347000,24650777117,1), (4382219,22564350946,0), (4397400,24201453242,1), 
  (4401119,4107508696,1), (4426319,1273311946,0), (4438919,32518602946,0), (4441500,3394301492,1), (4457819,14061760696,0), (4476719,28267307821,1), 
  (4479300,27554100617,1), (4536000,14800215242,0), (4599000,22404157742,0), (4630500,26206128992,0), (4646819,25467674446,1), (4665719,7010832196,1), 
  (4709819,18382182571,1), (4725000,4949653367,0), (4750200,21056186117,0), (4760219,12713789071,0), (4766519,28336434571,1), (4806900,8302300742,1), 
  (4819500,16355567117,1), (4854719,18416745946,0), (4914000,27761480867,0), (4930319,9914155696,0), (4949219,24119702821,0), (4964400,27312156992,1), 
  (5005919,1411565446,1), (5008500,6505005242,1), (5027400,2253710117,1), (5033700,22611537992,0), (5043719,29822659696,0), (5090400,9857652617,0), 
  (5121900,13659623867,1), (5138219,2863227196,0), (5166000,25514861492,0), (5178600,905738492,0), (5197500,29316832742,1), (5213819,27023026321,0), 
  (5232719,8566184071,1), (5251619,22771731196,0), (5276819,19937534446,0), (5292000,8060357117,0), (5295719,1480692196,1), (5308319,63593821,0), 
  (5327219,14269140946,0), (5373900,11413004492,0), (5386500,19466270867,0), (5405400,15214975742,0), (5462100,2461090367,0), (5531400,30422860742,1), 
  (5535119,7218212446,0), (5572919,2966917321,1), (5579219,18589562821,0), (5594400,5364413867,0), (5600700,25722241742,1), (5610719,31378011571,1), 
  (5617019,14338267696,0), (5705219,4418579071,1), (5717819,3001480696,1), (5733000,28625565242,0), (5745600,4016442242,0), (5764500,32427536492,0), 
  (5780819,28578378196,1), (5799719,10121535946,0), (5818619,24327083071,0), (5843819,21492886321,1), (5859000,11171060867,0), (5862719,3036044071,1), 
  (5875319,1618945696,0), (5884200,27277593617,0), (5894219,15824492821,0), (5900519,31447138321,0), (5940900,14523708242,1), (5953500,22576974617,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (97987168125, 71468096398, [
  (75600,55810887523,1), (129719,59115244499,0), (226800,24496469773,0), (245700,94072543648,1), (283500,37250355148,0), (318719,47709330749,1), 
  (356519,84623015249,0), (413219,42006373874,1), (432119,60463216124,0), (472500,47100917023,1), (567000,3032613898,0), (583319,12143617874,1), 
  (623700,15786499273,0), (810119,37651388624,1), (850500,66802040773,1), (907200,79555926148,1), (926100,51144831898,0), (980219,7788632624,0), 
  (1001700,35487623023,0), (1134000,32584299523,1), (1169219,94369886999,1), (1207019,33296403374,0), (1263719,88666930124,1), (1433819,58804174124,0), 
  (1474200,11120443648,0), (1530900,23874329023,1), (1757700,74889870523,1), (1776600,46478776273,1), (1792919,17535504374,1), (2019719,43043275124,1), 
  (2038619,61500117374,0), (2133119,55797160499,0), (2284319,7477562249,1), (2381400,19208273398,1), (2397719,20231447624,0), (2511119,32985332999,1), 
  (2627100,41812720648,1), (2702700,26155511773,1), (2794619,15876462374,0), (2797200,80074376773,1), (2908019,28630347749,0), (2964719,84000874499,0), 
  (2983619,4470548624,1), (3134819,54138118499,0), (3175200,1788332398,0), (3231900,14542217773,0), (3248219,66892003874,1), (3361619,79645889249,1), 
  (3458700,65557759273,1), (3477600,37146665023,1), (3493919,12869448749,1), (3531719,49783133249,0), (3645119,62537018624,0), (3647700,75408321148,0), 
  (3685500,18586132648,1), (3720719,38377219499,1), (3815219,32674262624,0), (3834119,51131104874,1), (3874500,28436694523,0), (3969000,82355559523,0), 
  (4082400,9876162148,0), (4212119,28319277374,0), (4252500,48137818273,1), (4382219,96443689499,0), (4403700,16823400523,1), (4495619,11210406749,1), 
  (4498200,70742265523,1), (4571219,85037775749,1), (4609019,23964292124,1), (4725000,23770638898,0), (4819500,77689503898,1), (5062619,74979833624,0), 
  (5178600,27814553773,1), (5329800,94487304148,1), (5346119,57870962999,1), (5348700,66076209898,0), (5516219,28008206999,1), (5575500,19104583273,1), 
  (5670000,73023448273,1), (5686319,96132619124,0), (5726700,85777333648,0), (6010200,51559592398,0), (6045419,54863949374,0), (6083219,91777633874,0), 
  (6180300,89821248523,0), (6310019,19298236499,1), (6366719,74668763249,1), (6520500,68357392648,0), (6536819,44806007249,0), (6633900,93865163398,0), 
  (6650219,57559892624,1), (6763619,70313777999,1), (6860700,46893536773,1), (6879600,18482442523,0), (6895919,3537337499,0), (6955200,2825233648,0), 
  (7030800,85155192898,0), (7087500,97909078273,1), (7141619,47501950499,1), (7217219,23342151374,1), (7387319,91466563499,0), (7427700,76445222398,0), 
  (7500719,6233280749,0), (7614119,18987166124,0), (7654500,29473595773,0), (7730100,13816386898,0), (7746419,50197893749,1), (7784219,87111578249,1), 
  (7805700,96146346148,0), (7881300,80489137273,0), (7897619,1878295499,1), (7900200,52078043023,0), (7938000,93243022648,1), (7973219,75705664499,0), 
  (7992119,94162506749,0), (8011019,14632180874,1), (8086619,88459549874,1), (8127000,5106416398,1), (8221500,59025281398,0), (8237819,40139951624,0), 
  (8278200,71779166773,0), (8334900,84533052148,1), (8351219,52893836999,1), (8580600,9150331273,1), (8634719,35784966374,1), (8731800,75823081648,1), 
  (8750700,47411987398,0), (8788500,88576967023,0), (8823719,24379052624,1), (8842619,42835894874,0), (8918219,18676095749,0), (8977500,440360773,1), 
  (9072000,54359225773,0), (9128700,67113111148,0), (9185400,79866996523,0), (9315119,14321110499,0), (9355500,20141484523,0), (9431100,4484275648,1), 
  (9485219,82445522624,1), (9598619,95199407999,0), (9639000,83910911398,1), (9828000,93761473273,0), (9938819,35473895999,1), (9979200,62447055523,0), 
  (10165619,60981666749,1), (10206000,15475428898,1), (10262700,28229314273,1), (10281600,97805388148,1), (10297919,92192394374,0), (10335719,31118910749,0), 
  (10489500,79244855773,1), (10524719,19712996999,1), (10638119,32466882374,1), (10773000,45027114523,0), (10829700,57780999898,0), (11056500,10809373273,0), 
  (11186219,77779466999,1), (11283300,61824914773,0), (11299619,90533352374,1), (11340000,74578800148,0), (11375219,66373553249,1), (11413019,5300069624,1), 
  (11469719,60670596374,0), (11623500,40361058898,0), (11639819,30807840374,0), (11680200,53114944273,0), (11866619,56315611124,0), (11963700,18897203023,1), 
  (11998919,87526338749,0), (12036719,26452855124,0), (12133800,57158859148,0), (12190500,69912744523,1), (12225719,15046941374,1), (12263519,51960625874,0), 
  (12474000,35695003273,1), (12587400,61202774023,0), (12717119,4988999249,0), (12757500,1477262023,1), (12814200,14231147398,1), (12887219,73113411374,0), 
  (12984300,52492803523,0), (13003200,24081709273,0), (13041000,65246688898,0), (13095119,80164339874,1), (13114019,634013999,1), (13170719,56004540749,1), 
  (13189619,74461382999,1), (13230000,75097250773,0), (13381200,43782833023,0), (13437900,56536718398,1), (13454219,38895670124,0), (13567619,51649555499,0), 
  (13608000,94798374523,1), (13664700,9565091773,0), (13834800,47826747898,0), (13851119,34540684874,0), (14021219,4677928874,1), (14040119,23134771124,0), 
  (14175000,26362892023,1), (14191319,72802340999,1), (14304719,85556226374,1), (14550419,31533671249,0), (14685300,43160692273,0), (14701619,81201241124,0), 
  (14704200,14749598023,0), (14742000,55914577648,1), (14815019,93955126499,1), (14871719,51338485124,0), (14931000,65765139523,1), (15082200,34450721773,0), 
  (15138900,47204607148,0), (15155219,34229614499,1), (15268619,46983499874,1), (15365700,232980523,0), (15400919,78194227499,0), (15535800,38494636648,0), 
  (15552119,29874629249,0), (15554700,10083542398,0), (15741119,18468715499,1), (15892319,68136285374,1), (16005719,80890170749,1), (16119119,93644056124,0), 
  (16159500,80800207648,0), (16251419,26867615624,1), (16310700,49485789898,0), (16443000,46582466398,0), (16497119,70832228624,0), (16516019,89289070874,1), 
  (16632000,56433028273,0), (16726500,12364725148,0), (16783200,25118610523,1), (17101919,73528171874,0), (17139719,12454688249,1), (17423219,93332985749,0), 
  (17442119,13802659874,0), (17577000,7698669523,0), (17633700,20452554898,1), (17690400,33206440273,0), (17706719,76224115124,0), (17860500,71468096398,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (115803016875, 50614234037, [
  (356519,76309717531,1), (510300,10910342537,1), (696719,101676092656,0), (866819,56457771781,0), (1020600,87009467912,1), (1207019,81824146906,1), 
  (2041200,7601684912,1), (2057519,87338576281,1), (2227619,42120255406,0), (2397719,112704951406,1), (2551500,83700810287,1), (2908019,92853005656,1), 
  (3061800,43996918787,1), (3248219,2416363906,0), (3418319,73001059906,0), (3572100,4293027287,1), (3758519,98367435031,0), (4082400,80392152662,0), 
  (4438919,33297168406,0), (4592700,40688261162,1), (4609019,103881864406,0), (4779119,58663543531,0), (4949219,13445222656,0), (5103000,984369662,0), 
  (5459519,109396293781,0), (5613300,77083495037,1), (5799719,18959652031,0), (5969819,89544348031,0), (6123600,37379603537,0), (6310019,114910723156,1), 
  (6633900,113478728912,0), (6990419,49840456531,0), (7144200,73774837412,1), (7160519,4622135656,1), (7330619,75206831656,1), (7500719,29988510781,1), 
  (7654500,34070945912,1), (8011019,10136565031,0), (8164800,110170071287,1), (8351219,35502940156,0), (8521319,106087636156,1), (8675100,70466179787,1), 
  (8861519,15650994406,0), (9185400,30762288287,0), (9541919,66383744656,0), (9695700,106861413662,1), (9882119,91750119781,1), (10052219,46531798906,0), 
  (10206000,67157522162,0), (10562519,26679853156,1), (10716300,27453630662,1), (10902719,52046228281,0), (11072819,6827907406,1), (11226600,103552756037,0), 
  (11413019,32194282531,0), (11736900,63848864537,0), (12093419,82927032781,0), (12247200,24144973037,1), (12433619,108293407906,1), (12603719,63075087031,1), 
  (12757500,100244098412,1), (13114019,43223141281,1), (13267800,60540206912,1), (13454219,68589516406,1), (13778100,20836315412,1), (13964519,48737570656,0), 
  (14288400,96935440787,1), (14644919,99470320906,0), (14815019,54252000031,1), (14985119,9033679156,0), (15155219,79618375156,1), (15309000,17527657787,0), 
  (15665519,59766429406,1), (15819300,93626783162,1), (16005719,85132804531,0), (16175819,39914483656,0), (16329600,53922891662,1), (16516019,65280858781,1), 
  (16839900,14219000162,1), (17196419,210592156,1), (17350200,90318125537,0), (17536619,25576967281,1), (17706719,96161663281,1), (17860500,50614234037,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (115803016875, 68730822089, [
  (129719,115011962257,0), (207900,109292513714,1), (283500,50349390839,1), (299819,63176326132,0), (396900,19836214964,0), (413219,105821246632,1), 
  (567000,31967959589,0), (718200,29884730714,0), (734519,72244498882,0), (1036919,108762275632,0), (1150319,35604179257,1), (1247400,80494938089,1), 
  (1263719,78249099757,1), (1304100,7336841714,0), (1358219,75185527882,0), (1360800,49981762214,0), (1433819,26413463632,1), (1547219,69058384132,0), 
  (1568700,90543453839,0), (1585019,44672352007,1), (1830719,59867668507,1), (1908900,114806943089,1), (1984500,55863820214,1), (2000819,8032032382,1), 
  (2097900,25350644339,1), (2114219,50676952882,0), (2154600,67995564839,1), (2208719,47613381007,1), (2211300,110640485339,0), (2284319,114644333632,1), 
  (2286900,51697362464,1), (2362500,108557256464,0), (2397719,41486237257,1), (2473319,108517189882,0), (2511119,84131157757,1), (2664900,104390798714,1), 
  (2681219,32295521632,1), (2737919,53617981882,0), (2835000,719526464,0), (2851319,96262902382,0), (2964719,23104806007,0), (3059219,20041234132,1), 
  (3137400,112356085589,1), (3248219,13914090382,1), (3361619,56559010882,0), (3515400,49246504964,1), (3609900,4518355589,1), (3796319,65627183632,0), 
  (3815219,111335676007,0), (3855600,73509994214,0), (3969000,42996818339,0), (3985319,59500039882,0), (3987900,57211791839,0), (4063500,114071685839,1), 
  (4098719,102144960382,1), (4136519,77758928257,1), (4212119,28986864007,1), (4382219,92954244757,0), (4438919,114276705007,1), (4460400,65177078714,1), 
  (4536000,6233955839,0), (4646819,38055036757,1), (4649400,91523796839,1), (4706100,18365700464,1), (4760219,80699957257,0), (4762800,61010620964,1), 
  (4819500,103655541464,0), (4835819,31927893007,0), (4914000,58927392089,0), (5062619,1414717132,1), (5103000,85274110214,1), (5216400,54760934339,1), 
  (5232719,65382097882,1), (5289419,86704558132,0), (5386500,66892678964,1), (5497319,10482889882,1), (5499900,36379503089,0), (5516219,56191382257,1), 
  (5556600,79024423589,1), (5610719,53127810382,1), (5613300,5866327214,0), (5670000,48511247714,1), (5688900,62726221214,1), (5821200,46428018839,0), 
  (5837519,22614634507,0), (6083219,37809951007,0), (6139919,59132411257,1), (6161400,70691508089,0), (6237000,11748385214,1), (6350400,97038226214,1), 
  (6520500,109169970839,0), (6536819,92586616132,1), (6615000,64441821464,1), (6671700,107086741964,0), (6725819,86459472382,0), (6804000,90788539589,1), 
  (6917400,60275363714,0), (7087500,72407108339,0), (7198319,71141613007,0), (7200900,41893932464,0), (7217219,1047088507,0), (7257600,84538852964,1), 
  (7371000,54025677089,1), (7387319,65014469257,0), (7465500,9297527714,0), (7576319,58887325507,1), (7614119,34501293382,0), (7767900,5131069964,0), 
  (7954319,46633038007,1), (8048819,43569466132,0), (8067719,89277958507,1), (8164800,72039479714,1), (8221500,114684400214,1), (8237819,37442322382,0), 
  (8316000,69956250839,1), (8389019,55701210757,0), (8426819,31315178632,1), (8618400,65789793089,0), (8634719,70896527257,1), (8788500,77921537714,1), 
  (8804819,19060891132,1), (9012719,58642239757,1), (9072000,59540106464,0), (9088319,9870175507,0), (9166500,14811957089,1), (9201719,52515096007,0), 
  (9223200,57456877589,0), (9239519,28129063882,1), (9315119,95160016507,1), (9355500,41158675214,1), (9468900,10645499339,0), (9485219,43324380382,1), 
  (9541919,64646840632,0), (9563400,81720366839,1), (9655319,107291761132,1), (9749819,104228189257,1), (9809100,34908988589,1), (9863219,31070092882,0), 
  (9865800,77553909089,1), (9941400,18610786214,0), (10052219,24942949132,0), (10073700,2312583839,0), (10090019,556917007,0), (10335719,15752233507,0), 
  (10602900,52922791214,0), (10619219,6561517882,1), (10659600,95567711714,1), (10773000,65054535839,0), (10789319,70528898632,0), (10867500,20326386464,1), 
  (10902719,113173819132,1), (10940519,88787787007,1), (11056500,46673104589,0), (11169900,16159928714,1), (11242919,9502546882,0), (11340000,28291673339,0), 
  (11450819,49083895507,0), (11453400,113581514339,0), (11469719,94792387882,1), (11510100,40423417964,1), (11564219,91728816007,1), (11718000,80985109589,1), 
  (11866619,12443575882,0), (12036719,76410956632,0), (12114900,32090502464,0), (12190500,88950396464,0), (12206819,24575320507,0), (12301319,21511748632,0), 
  (12303900,58437220589,0), (12320219,67220241007,1), (12414719,64156669132,1), (12417300,27924044714,0), (12474000,70568965214,1), (12757500,52187533964,0), 
  (12943919,70161270007,1), (12965400,92749225589,0), (13041000,33806102714,0), (13211100,45937847339,0), (13265219,36584522257,0), (13267800,88582767839,0), 
  (13324500,15424671464,0), (13340819,103615474882,1), (13419000,86499538964,1), (13492019,6071346382,1), (13529819,97488331132,1), (13567619,73102299007,1), 
  (13608000,112846257089,0), (13721400,82333081214,1), (13907819,85234043632,0), (14061600,106596570464,1), (14118300,33438474089,0), (14175000,76083394589,0), 
  (14191319,76043328007,1), (14193900,90298368089,1), (14304719,2885231632,0), (14326200,74000165714,0), (14458500,57701963339,0), (14588219,109497532882,1), 
  (14644919,15016976257,0), (14666400,98263654964,0), (14742000,39320532089,0), (14852819,54598324882,1), (14855400,8807356214,0), (14912100,51452276714,1), 
  (15025500,20939100839,1), (15155219,91116101632,0), (15176700,18855871964,1), (15193019,66730069507,1), (15268619,17958005257,0), (15309000,2557669589,1), 
  (15608819,30089749882,1), (15705900,69466079339,1), (15819300,38952903464,1), (15892319,20899034257,1), (16027200,79514595089,1), (16119119,106188875257,1), 
  (16289219,54353239132,0), (16345919,75675699382,0), (16556400,14321785589,1), (16572719,45162523507,1), (16669800,99611626589,1), (16742819,109129904257,0), 
  (16877700,24370301339,0), (16931819,103002760507,0), (16969619,78616728382,1), (17010000,8072098964,1), (17123400,93361939964,1), (17139719,26781092257,0), 
  (17196419,48103552507,0), (17217900,48633790589,0), (17293500,105493684589,1), (17404319,87684901132,1), (17406900,74980508714,1), (17423219,17590376632,0), 
  (17593319,81557757382,0), (17706719,8399661007,0), (17728200,85029024464,0), (17744519,99816645757,0), (17820119,51044581507,0), (17860500,68730822089,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (293961504375, 78015184046, [
  (226800,156715988921,1), (340200,49085639171,0), (1830719,106978383373,1), (2211300,36953894546,1), (2551500,8024349671,1), (2664900,194355504296,1), 
  (2891700,273056309171,1), (3402000,82681239671,0), (3572100,215197219421,1), (3815219,292065256498,1), (4536000,182223759671,1), (4762800,260924564546,0), 
  (5103000,231995019671,1), (5799719,183190625248,1), (5953500,12690405296,0), (6804000,87347295296,0), (7087500,112232925296,0), (7654500,162004185296,1), 
  (7767900,54373835546,1), (7784219,74315993998,0), (7994700,133074640421,1), (8675100,75215550671,1), (9015300,46286005796,1), (9355500,17356460921,1), 
  (11056500,166670240921,0), (11226600,5224716296,0), (11566800,270256675796,1), (11753219,150528235873,1), (11907000,241327130921,1), (12190500,266212760921,1), 
  (12417300,50952061421,1), (12757500,22022516546,1), (13097700,287054476046,1), (13608000,96679406546,1), (13778100,229195386296,1), (14118300,200265841421,1), 
  (14401800,225151471421,1), (14742000,196221926546,1), (15535800,30732487046,1), (15649200,217063641671,0), (16159500,26688572171,0), (16329600,159204551921,0), 
  (17010000,101345462171,0), (17293500,126231092171,0), (17706719,117865846498,0), (17973900,68372002421,1), (18087300,254703157046,1), (19504800,85169802671,0), 
  (19561500,31354627796,0), (19691219,8991215248,0), (20071800,134941062671,0), (20638800,184712322671,1), (21262500,180668407796,1), (21675719,194078088373,1), 
  (21772800,284254842671,1), (22056300,15178968296,1), (22113000,255325297796,0), (22623300,64950228296,1), (22963500,36020683421,0), (23660219,85203457123,1), 
  (24324300,214264008296,0), (24607800,239149638296,0), (24664500,185334463421,1), (25515000,259991353421,1), (25644719,270290330248,0), (26535600,173202718796,1), 
  (26875800,144273173921,1), (27216000,115343629046,1), (28066500,190000519046,0), (28179900,82370169296,1), (28406700,161070974171,0), (28917000,264657409046,0), 
  (29087100,103211884421,1), (29613719,52541067748,1), (29710800,99167969546,0), (30277800,148939229546,1), (31468500,194666574671,0), (31978800,4291505171,0), 
  (32262300,29177135171,1), (32319000,269323464671,0), (32829300,78948395171,1), (33282900,236350004921,1), (33396300,128719655171,0), (33509700,21089305421,1), 
  (34020000,124675740296,1), (35154000,224218260296,1), (35380800,8957560796,0), (35567219,19878678373,1), (36571500,54684905921,1), (37365300,183156970796,0), 
  (37422000,129341795921,1), (37551719,204965551498,0), (37705500,154227425921,1), (37932300,232928230796,1), (38385900,96368336171,1), (38612700,175069141046,1), 
  (39123000,278655575921,1), (39293100,117210051296,0), (39536219,96090920248,0), (39633300,88280506421,1), (39973500,59350961546,0), (40257000,84236591546,0), 
  (40483800,162937396421,1), (40937400,26377501796,0), (41520719,281177793373,0), (41844600,47219216921,0), (42184800,18289672046,1), (42525000,283321631546,0), 
  (43035300,92946562046,0), (43375500,64017017171,0), (43488900,250348171796,0), (43505219,172303162123,0), (43602300,142717822046,0), (43715700,35087472296,1), 
  (44396100,271189886921,1), (44736300,242260342046,1), (45019800,267145972046,0), (45360000,238216427171,1), (45586800,22955727671,0), (45927000,287987687171,1), 
  (46040400,180357337421,1), (46267200,259058142296,1), (46777500,68683072796,1), (47474219,248515403998,0), (47911500,168225592796,0), (48138300,246926397671,0), 
  (48591900,110366503046,1), (48818700,189067307921,1), (50122800,127164303296,1), (50689800,176935563296,1), (51143400,40375668671,1), (51370200,119076473546,1), 
  (51880500,222662908421,1), (52050600,61217383796,0), (52674300,57173468921,0), (52731000,3358294046,1), (53427719,215853014623,1), (53581500,78015184046,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (881884513125, 292463774671, [
  (2397719,465697792748,0), (3248219,820318020248,0), (3928619,222129689123,0), (4438919,434901825623,0), (4949219,647673962123,0), (5289419,789522053123,0), 
  (7500719,829650131498,0), (7654500,502436277796,1), (8011019,160537754873,0), (10052219,129741787748,0), (12943919,453566048123,1), (14474819,209997944498,1), 
  (15155219,493694126498,0), (15309000,712408780921,1), (17196419,462898159373,1), (17706719,675670295873,0), (18557219,148406010248,0), (18897419,290254101248,1), 
  (19237619,432102192248,1), (19747919,644874328748,1), (20598419,117610043123,1), (22963500,40496770921,0), (23320019,370510257998,0), (25361219,339714290873,0), 
  (26211719,694334518373,0), (26892119,96146187248,1), (27912719,521690460248,1), (28252919,663538551248,0), (29783819,419970447623,0), (30464219,703666629623,0), 
  (30618000,250469274046,0), (30974519,34554252998,0), (32505419,672870662498,0), (33866219,358378513373,0), (34206419,500226604373,1), (35056919,854846831873,1), 
  (38118719,367710624623,0), (38272500,460441777171,0), (40159919,336914657498,0), (40670219,549686793998,0), (41520719,22422508373,1), (41860919,164270599373,0), 
  (42711419,518890826873,1), (43221719,731662963373,1), (43561919,873511054373,1), (45092819,629942950748,1), (45927000,670414280296,1), (46283519,244526756123,0), 
  (47814419,958652498,0), (49515419,710199107498,1), (50365919,182934821873,0), (50876219,395706958373,1), (51216419,537555049373,0), (52747319,293986945748,0), 
  (53581500,880386783421,1), (53938019,790455264248,0), (55468919,546887160623,0), (56829719,232395011498,1), (58020419,728863329998,0), (58530719,59750953373,0), 
  (60401819,839915453873,0), (61236000,208474773421,0), (63633719,423703292123,1), (64484219,778323519623,1), (66185219,605679461498,1), (68736719,787655630873,1), 
  (68890500,418447276546,1), (70777919,756859663748,0), (72819119,726063696623,1), (74179919,411571547498,0), (75710819,168003443873,1), (76391219,451699625873,1), 
  (76901519,664471762373,1), (78942719,633675795248,0), (79793219,106411509623,0), (80473619,390107691623,1), (81494219,815651964623,1), (84045719,115743620873,0), 
  (84199500,838392282796,0), (84556019,328515757373,1), (88128119,54151686623,1), (88638419,266923823123,0), (89148719,479695959623,0), (91019819,377975946998,1), 
  (91854000,166480272796,0), (93741419,630876161873,1), (95782619,600080194748,1), (96292919,812852331248,1), (96803219,143739954623,1), (97143419,285588045623,0), 
  (99354719,325716123998,0), (99508500,376452775921,1), (101906219,507692293373,1), (103096919,122276098748,1), (103437119,264124189748,0), (103947419,476896326248,0), 
  (104457719,689668462748,0), (107163000,586425279046,0), (107519519,202532255498,0), (111091619,810052697873,0), (111601919,140940321248,0), (112112219,353712457748,1), 
  (113983319,251992445123,0), (114663719,535688627123,0), (114817500,796397782171,0), (115174019,748460763623,1), (119256419,686868829373,1), (121637819,797920953248,0), 
  (122828519,412504758623,0), (124359419,168936654998,0), (126400619,138140687873,1), (127761419,705533051873,0), (129972719,745661130248,1), (130126500,334458275296,1), 
  (132524219,45752786498,1), (134565419,14956819373,0), (135075719,227728955873,1), (137627219,409705125248,0), (137781000,544430778421,1), (138137519,622477261748,0), 
  (139668419,378909158123,0), (141029219,64417008998,0), (141369419,206265099998,0), (143070419,33621041873,1), (144601319,671937451373,1), (147833219,255725289623,0), 
  (149874419,224929322498,1), (152255819,335981446373,0), (152936219,619677628373,1), (153090000,82491271546,1), (153446519,832449764873,0), (154977419,588881661248,0), 
  (156338219,274389512123,0), (157018619,558085694123,0), (157528919,770857830623,1), (158039219,101745453998,0), (160590719,283721623373,1), (160744500,292463774671,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1273833185625, 220084359109, [
  (510300,256479592984,1), (680400,1117833461359,0), (1020600,292874826859,0), (1360800,741749377984,0), (1701000,1190623929109,0), (2211300,1227019162984,0), 
  (2397719,313225872767,0), (2551500,402060528484,0), (3061800,438455762359,1), (3231900,25976445109,0), (3572100,474850996234,0), (4252500,98766912859,0), 
  (4592700,547641463984,1), (4762800,135162146734,0), (4949219,1041130550267,1), (5103000,584036697859,0), (5613300,620431931734,0), (5783400,207952614484,0), 
  (6123600,656827165609,1), (6804000,280743082234,1), (7144200,729617633359,0), (7314300,317138316109,1), (7500719,495202042142,0), (7654500,766012867234,1), 
  (8164800,802408101109,1), (8334900,389928783859,0), (8675100,838803334984,0), (9015300,13844700484,0), (9355500,462719251609,1), (9695700,911593802734,1), 
  (9865800,499114485484,1), (10052219,1223106719642,0), (10206000,947989036609,1), (10716300,984384270484,0), (10886400,571904953234,0), (11226600,1020779504359,1), 
  (11907000,644695420984,1), (12247200,1093569972109,1), (12417300,681090654859,0), (12603719,677178211517,1), (12757500,1129965205984,0), (13267800,1166360439859,0), 
  (13437900,753881122609,0), (14118300,377797039234,0), (14458500,826671590359,0), (14798700,1712955859,0), (14968800,863066824234,0), (15155219,131249703392,0), 
  (15309000,38108189734,0), (15819300,74503423609,0), (15989400,935857291984,1), (16329600,110898657484,1), (16669800,559773208609,1), (17010000,1008647759734,0), 
  (17350200,183689125234,1), (17520300,1045042993609,1), (17706719,859154380892,0), (17860500,220084359109,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1273833185625, 677861104933, [
  (129719,1107173140079,0), (132300,130584625183,1), (148619,400836008579,1), (189000,987894578683,1), (283500,1142911315558,0), (340200,726388083433,1), 
  (451019,563940575204,1), (453600,1167174804808,1), (567000,334128340558,1), (640019,1143568373954,0), (642600,203375092933,0), (696719,298390165079,0), 
  (753419,727045141829,1), (829019,449362987079,0), (923519,739176886454,1), (999119,461494731704,1), (1039500,1109212024933,0), (1115100,978458777308,0), 
  (1190700,847705529683,0), (1247400,431182297558,1), (1263719,763440375704,1), (1547219,359048888204,1), (1603919,787703864954,1), (1679519,510021710204,0), 
  (1774019,799835609579,0), (1890000,1230529471183,0), (2114219,824099098829,0), (2152019,685258021454,1), (2268000,576763233058,0), (2341019,1264885820204,0), 
  (2343600,446009985433,0), (2438100,601026722308,0), (2551500,1041813443683,1), (2567819,431839355954,1), (2586719,999335410079,1), (2681219,15316123829,0), 
  (2700119,582812177954,0), (2964719,884757821954,0), (3005100,257293957933,1), (3194100,567327431683,1), (3288600,722344168558,1), (3380519,631339156454,0), 
  (3402000,1163130889933,0), (3437219,1059994133204,0), (3531719,75974846954,0), (3534300,615854410183,0), (3550619,643470901079,0), (3591000,199331178058,1), 
  (3685500,354347914933,0), (4042019,112370080829,0), (4139100,843661614808,1), (4287719,1120652856329,0), (4382219,136633570079,0), (4441500,320648624308,0), 
  (4517100,189895376683,0), (4536000,475665361183,1), (4592700,59142129058,0), (4703519,867234190829,0), (4819500,940715571808,0), (4892519,173028803954,1), 
  (4895100,809962324183,0), (4949219,601683780704,0), (5005919,1030338757454,1), (5251619,764788347329,0), (5386500,596982807433,0), (5443200,180459575308,0), 
  (5499900,1037769528808,0), (5516219,1066733991329,1), (5556600,621246296683,0), (5670000,1062033018058,1), (5745600,931279770433,1), (5856419,1090997480579,0), 
  (6026519,1103129225204,0), (6350400,1159086975058,1), (6407100,742563742933,1), (6520500,1183350464308,0), (6593519,294346250204,1), (6596100,1052597216683,1), 
  (6782519,873974048954,0), (6839219,28795840079,0), (6877019,1163787948329,0), (6933719,318609739454,1), (6936300,1101124195183,1), (6952619,886105793579,0), 
  (7087500,839617699933,1), (7217219,1188051437579,1), (7371000,30834724933,1), (7444019,355004973329,0), (7500719,783659950079,0), (7557419,1212314926829,1), 
  (7633019,934632772079,1), (7689719,89454563204,0), (7803119,946764516704,0), (7843500,805918409308,0), (7919100,675165161683,0), (8051400,127888681933,1), 
  (8067719,1248710160704,1), (8108100,985198635433,1), (8221500,152152171183,1), (8294519,415663696454,1), (8297100,21398923558,1), (8407919,1272973649954,0), 
  (8483519,995291495204,1), (8505000,617202381808,0), (8521319,856450417829,0), (8540219,150113286329,0), (8634719,439927185704,0), (8637300,69925902058,0), 
  (8694000,927235855558,1), (8788500,1082252592433,0), (8845200,665729360308,0), (8918219,35535698204,0), (8958600,1106516081683,1), (9355500,738519828058,1), 
  (9371819,917109140954,1), (9504119,1068081962954,0), (9639000,1203570038683,1), (9695700,787046806558,0), (9752400,370523574433,1), (9809100,1227833527933,1), 
  (9995519,536981142704,1), (10052219,965636119454,0), (10092600,419050552933,0), (10206000,859837274308,0), (10222319,977767864079,0), (10279019,132589655204,1), 
  (10338300,312560794558,1), (10354619,1128740686079,0), (10395000,1169870748058,1), (10489500,51054299308,1), (10546200,908364252808,0), (10602900,491841020683,0), 
  (10619219,156853144454,0), (10659600,75317788558,1), (10773000,516104509933,0), (10846019,597639865829,0), (10902719,1026294842579,0), (10943100,540367999183,1), 
  (11035019,1177267664579,0), (11072819,1038426587204,1), (11186219,621903355079,1), (11188800,433878240808,1), (11245500,17355008683,0), (11340000,172371745558,1), 
  (11396700,1029681699058,0), (11453400,613158466933,0), (11510100,196635234808,0), (11696519,658298588954,1), (11793600,661685445433,1), (11809919,241775356829,0), 
  (11923319,1099085310329,1), (11942219,392748178829,1), (11980019,253907101454,1), (12036719,682562078204,1), (12039300,555195687058,1), (12096000,138672454933,0), 
  (12171600,7919207308,0), (12190500,293689191808,1), (12303900,734475913183,1), (12360600,317952681058,0), (12474000,758739402433,0), (12547019,718957312079,0), 
  (12660419,302434079954,1), (12830519,314565824579,0), (12887219,743220801329,1), (12889800,676513133308,0), (13022100,129236653558,1), (13097700,1272316591558,0), 
  (13154400,855793359433,0), (13170719,338829313829,0), (13208519,199988236454,0), (13211100,439270127308,1), (13324500,880056848683,0), (13400100,749303601058,0), 
  (13454219,1208271011954,0), (13510919,363092803079,0), (13586519,85410648329,0), (13608000,71273873683,1), (13624319,1220402756579,1), (13643219,514065625079,1), 
  (13681019,375224547704,0), (13737719,803879524454,1), (13740300,797830579558,1), (13756619,97542392954,1), (13872600,250554099808,0), (13891500,536324084308,1), 
  (14004900,977110805683,1), (14021219,399488036954,0), (14059019,260646959579,0), (14061600,560587573558,1), (14175000,1001374294933,0), (14248019,840274758329,0), 
  (14250600,870621047308,0), (14304719,1268929735079,0), (14345100,1025637784183,1), (14361419,423751526204,1), (14474819,7228294079,1), (14588219,864538247579,1), 
  (14590800,919148025808,0), (14607119,158201116079,0), (14742000,657641530558,0), (14798700,241118298433,1), (14871719,460146760079,1), (14912100,681905019808,1), 
  (15098519,900933481454,0), (15309000,313908766183,1), (15325319,67887017204,1), (15344219,635383071329,1), (15382019,496541993954,0), (15438719,925196970704,0), 
  (15592500,778958976808,0), (15705900,1219745698183,0), (15722219,520805483204,1), (15876000,1244009187433,0), (15949019,961592204579,1), (15951600,1113255939808,1), 
  (16005719,116413995704,0), (16046100,1268272676683,0), (16062419,545068972454,0), (16138019,267386817704,0), (16159500,435226212433,0), (16175819,128545740329,0), 
  (16232519,557200717079,1), (16291800,1161782918308,1), (16610519,442623128954,0), (16726500,91493448058,1), (16896600,115756937308,1), (16912919,605727695579,0), 
  (17010000,556543658683,0), (17026319,189204463454,0), (17045219,756700517579,0), (17139719,1046514416954,1), (17350200,605070637183,0), (17406900,188547405058,1), 
  (17423219,642122929454,0), (17463600,1045857358558,1), (17706719,237731441954,1), (17747100,237074383558,1), (17839019,388704263954,1), (17860500,677861104933,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3821499556875, 1932654504743, [
  (129719,1597702859734,1), (186419,2552066770234,0), (696719,3498342850984,0), (850500,3813074921618,0), (866819,2539935025609,1), (1207019,623119374859,1), 
  (1547219,2527803280984,1), (1701000,1871995781618,0), (2041200,1859864036993,1), (2154600,3129653307743,0), (2381400,1847732292368,0), (2737919,3461947617109,0), 
  (3248219,586724140984,0), (3288600,541547787743,0), (3361619,2495451961984,0), (3418319,3449815872484,0), (4098719,3437684127859,0), (4195800,3056862839993,0), 
  (4422600,1774941824618,1), (4592700,3679625730743,0), (4609019,562460651734,0), (4932900,3667493986118,0), (4949219,2467144557859,0), (5103000,1750678335368,0), 
  (5273100,3655362241493,1), (5289419,550328907109,1), (5953500,3631098752243,0), (6650219,526065417859,0), (6747300,1055124976868,1), (6804000,1690019612243,0), 
  (6877019,522021502984,1), (6974100,3594703518368,0), (7144200,1677887867618,0), (7444019,2422661494234,1), (7824600,1653624378368,1), (8464619,493714098859,1), 
  (8505000,1629360889118,0), (8521319,1448078009359,0), (9201719,1435946264734,0), (9355500,3509781305993,0), (9639000,2862754925993,1), (9695700,3497649561368,0), 
  (9712019,2382222345484,0), (9809100,945939275243,1), (10035900,3485517816743,1), (10206000,1568702165993,1), (10335719,1415726690359,1), (10376100,3473386072118,0), 
  (10902719,3316366681609,0), (10943100,2179333312118,1), (11016119,1403594945734,0), (11056500,3449122582868,1), (11413019,441143205484,1), (11753219,2345827111609,0), 
  (11850300,873148807493,0), (11907000,1508043442868,1), (11980019,2341783196734,1), (12077100,3412727348993,1), (12190500,861017062868,1), (12247200,1495911698243,0), 
  (12263519,3292103192359,0), (12360600,2765700968993,0), (12587400,1483779953618,0), (12757500,3388463859743,0), (13567619,2313475792609,0), (13608000,1447384719743,0), 
  (13964519,1351024052359,0), (14304719,3255707958484,0), (14401800,2692910501243,0), (14458500,3327805136618,1), (14628600,1410989485868,1), (14742000,2680778756618,0), 
  (14815019,380484482359,0), (14912100,763963105868,0), (15098519,1330804477984,1), (15138900,3303541647368,1), (15155219,2285168388484,1), (15438719,3235488384109,0), 
  (15479100,3291409902743,1), (16005719,1314628818484,1), (16046100,1997357142743,0), (16119119,3223356639484,1), (16175819,356220993109,0), (17010000,1326067273493,1), 
  (17083019,340045333609,0), (17180100,3230751179618,0), (17350200,1313935528868,0), (17366519,1290365329234,0), (17650019,2240685324859,1), (17690400,1301803784243,1), 
  (17706719,3195049235359,1), (18030600,1289672039618,1), (18557219,2224509665359,1), (18670619,311737929484,0), (18727319,1266101839984,1), (19504800,2510934331868,1), 
  (19561500,3145828967243,0), (19901700,3133697222618,0), (20412000,1204749827243,1), (20541719,1233750520984,1), (20582100,3109433733368,0), (20598419,2188114431484,0), 
  (21108719,3134390512234,0), (21149100,1815380973368,1), (21262500,3085170244118,1), (21278819,2175982686859,0), (21619019,259167036109,1), (22283100,3048775010243,1), 
  (22396500,497064724118,1), (22453200,1131959359493,1), (22469519,3110127022984,0), (22753019,238947461734,0), (22809719,1193311372234,1), (22963500,3024511520993,1), 
  (23133600,1107695870243,0), (23830319,3085863533734,1), (24510719,3073731789109,0), (24607800,2328958162493,0), (24737519,3069687874234,1), (24948000,2316826417868,0), 
  (25004700,2951721053243,0), (25118100,400010767118,1), (25644719,3053512214734,1), (26211719,1132652649109,1), (26365500,2903194074743,1), (26722019,2078928729859,0), 
  (27159300,327220299368,0), (27216000,962114934743,0), (27499500,315088554743,1), (27556200,949983190118,1), (27572519,1108389159859,1), (27896400,937851445493,1), 
  (28236600,925719700868,0), (28252919,1096257415234,1), (28763219,2042533495984,1), (28803600,3453166497743,0), (28917000,901456211618,0), (28933319,1084125670609,1), 
  (29273519,2988809576734,0), (30221100,218034597743,1), (30447900,2757613139243,1), (30464219,101454355984,1), (30618000,840797488493,1), (30788100,2745481394618,1), 
  (30804419,2006138262109,1), (31355100,1451428634618,0), (31468500,2721217905368,1), (32165219,1981874772859,0), (32262300,145244129993,0), (32319000,780138765368,0), 
  (32489100,2684822671493,1), (32675519,2928150853609,1), (32772600,2037796291493,1), (33015719,1011335202859,1), (33339600,743743531493,0), (33355919,2916019108984,1), 
  (33866219,40795632859,1), (34716719,2891755619734,1), (34813800,1965005823743,1), (35040600,683084808368,1), (35227019,16532143609,1), (35324100,36058428368,0), 
  (35510519,966852139234,1), (35550900,2575636969868,0), (35850719,2871536045359,1), (35907419,4400398984,1), (36417719,950676479734,0), (36571500,2539241735993,1), 
  (36587819,3813768211234,0), (37705500,3772635772868,1), (37778519,926412990484,0), (38062019,1876732986109,0), (38102400,573899106743,1), (38118719,2831096896609,1), 
  (38272500,2478583012868,1), (38402219,3781416892234,1), (38442600,561767362118,1), (38458919,914281245859,0), (38969219,1860557326609,0), (39479519,2806833407359,1), 
  (39819719,890017756609,1), (39973500,2417924289743,0), (40330019,1836293837359,0), (40427100,3675581815868,1), (40670219,3740977743484,0), (40953719,869798182234,0), 
  (40994100,2381529055868,1), (41010419,1824162092734,1), (41520719,2770438173484,0), (41634119,857666437609,0), (41690819,1812030348109,1), (42525000,416186426618,0), 
  (42808500,3590659603493,1), (42881519,2746174684234,1), (43221719,829359033484,0), (44185619,1767547284484,1), (44226000,355527703493,1), (44242319,2721911194984,1), 
  (44582519,805095544234,0), (44922719,2709779450359,1), (45019800,1601053484993,0), (45076500,2235948120368,1), (45416700,2223816375743,0), (45433019,3656055531109,0), 
  (45716519,784875969859,0), (46097100,2199552886493,0), (46737119,2677428131359,1), (46777500,2175289397243,0), (47134019,1714976391109,1), (47571300,3420815178743,1), 
  (47798100,2138894163368,1), (47911500,3408683434118,0), (48081600,1491867783368,1), (48268019,1694756816734,1), (48308400,209946767993,0), (48324719,2649120727234,1), 
  (48478500,2114630674118,0), (48608219,3599440722859,0), (48664919,732305076484,1), (49288619,3587308978234,1), (49329000,173551534118,1), (49685519,2624857237984,1), 
  (50025719,708041587234,0), (50252519,703997672359,1), (50349600,137156300243,0), (50536019,1654317667984,1), (50819519,2604637663609,0), (50859900,2029708461743,1), 
  (51030000,112892810993,0), (51159719,687822012859,1), (51200100,2017576717118,1), (51216419,1642185923359,1), (51726719,2588462004109,0), (51840119,675690268234,0), 
  (52577219,1617922434109,1), (52731000,52234087868,0), (52804019,1613878519234,1), (53014500,3226707264743,0), (53371019,3514518510484,0), (53581500,1932654504743,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (11464498670625, 6583153568809, [
  (3572100,9385586577184,1), (3928619,1329043048742,1), (4082400,8148148625434,1), (5103000,5673272721934,1), (6293700,6607417058059,0), (6804000,5369979106309,1), 
  (7654500,10950581633809,1), (8521319,7225070936492,0), (10206000,4763391875059,1), (10716300,3525953923309,0), (10886400,6934974162934,0), (11736900,1051078019809,0), 
  (12587400,6631680547309,0), (13114019,1656600153617,0), (14458500,9737407171309,0), (17706719,7552628041367,1), (17860500,9130819940059,0), (18370800,7893381988309,1), 
  (18540900,11302402227934,0), (19391400,5418506084809,1), (20241900,10999108612309,1), (20412000,2943630181309,0), (21602700,3877774517434,1), (22299419,1984157258492,1), 
  (25515000,2033749334434,0), (26535600,11023372101559,0), (26892119,7880185146242,0), (29597400,3598744391059,0), (31484819,2311714363367,1), (33169500,6401177399434,0), 
  (34190100,3926301495934,0), (34700400,2688863544184,0), (36077519,8207742251117,0), (36911700,1148131976809,1), (37251900,7966172456059,0), (37422000,11375192695684,0), 
  (38272500,5491296552559,1), (40670219,2639271468242,0), (40824000,10768605464434,1), (41504400,1475689081684,0), (41844600,8293729560934,0), (43375500,4581415705684,1), 
  (44566200,5515560041809,0), (45076500,4278122090059,1), (45262919,8535299355992,0), (48478500,3671534858809,0), (48988800,2434096907059,1), (49499100,1196658955309,0), 
  (49855619,2966828573117,1), (50009400,11423719674184,0), (51030000,8948843770684,1), (52220700,9882988106809,1), (52560900,5236529915434,0), (52731000,8645550155059,1), 
  (54448319,8862856460867,1), (56133000,8038962923809,1), (56643300,6801524972059,1), (57153600,5564087020309,1), (58684500,1851773165059,1), (59041019,3294385677992,0), 
  (59875200,2785917501184,1), (63633719,9190413565742,0), (63787500,941892318184,1), (64467900,3113474606059,0), (64808100,9931515085309,1), (65318400,8694077133559,1), 
  (67529700,7153345566184,1), (68890500,32011471309,0), (71952300,4071882431434,0), (72122400,7480902671059,1), (72972900,1597006527934,0), (75524400,6874315439809,0), 
  (77411819,3949499887742,0), (79096500,9676748448184,1), (79776900,383832065434,1), (80627400,5964434592934,0), (82004519,9845527775492,1), (83178900,11241743504809,0), 
  (83349000,3186265073809,1), (84199500,8766867601309,1), (86597219,4277056992617,0), (87431400,4751260130434,1), (87771600,104801939059,1), (88281900,10331862657934,0), 
  (89302500,7856986754434,0), (91189919,10173084880367,0), (91854000,1669796995684,1), (94405500,6947105907559,0), (94915800,5709667955809,0), (95782619,4604614097492,1), 
  (96786900,8815394579809,0), (96957000,759916148809,0), (98658000,456622533184,1), (99508500,6037225060684,1), (100375319,10500641985242,0), (103590900,7602220117309,1), 
  (104611500,5127344213809,0), (104968019,4932171202367,1), (109560719,10828199090117,1), (109714500,4217463366934,1), (110224800,2980025415184,0), (110394900,6389045654809,0), 
  (112266000,9494772278809,0), (113796900,5782458423559,1), (113967000,9191478663184,1), (114153419,5259728307242,0), (114817500,3307582520059,0), (117369000,8584891431934,1), 
  (117879300,7347453480184,0), (118049400,10756473719809,1), (118746119,11155756194992,1), (119750400,10453180104184,1), (122472000,7675010585059,1), (123338819,5587285412117,0), 
  (125533800,250382874559,0), (126554400,9240005641684,0), (127575000,6765129738184,0), (127931519,18814629242,1), (129105900,3052815882934,1), (129276000,6461836122559,1), 
  (132524219,5914842516992,0), (133188300,4617810939559,0), (133698600,3380372987809,1), (135059400,7723537563559,1), (135229500,11132557803184,0), (136420200,602203468684,1), 
  (136760400,7420243947934,1), (137116919,346371734117,0), (140332500,10222676956309,0), (141353100,7747801052809,1), (141709619,6242399621867,1), (141863400,6510363101059,1), 
  (144074700,4969631533684,1), (144414900,323173342309,0), (145435500,9312796109434,1), (146302319,673928838992,1), (149007600,650730447184,0), (149517900,10877791166059,0), 
  (150368400,4993895022934,0), (150538500,8402915262559,1), (150895019,6569956726742,1), (151729200,9337059598684,1), (155487719,1001485943867,1), (156151800,6255596463934,0), 
  (156321900,9664616703559,0), (156662100,5018158512184,0), (157172400,3780720560434,1), (158193000,1305844656934,0), (159383700,2239988993059,0), (159723900,9058029472309,1), 
  (159894000,1002551041309,0), (160080419,6897513831617,0), (160744500,6583153568809,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (11464498670625, 6319550283842, [
  (1377119,902001949246,1), (2041200,7120245429092,1), (2397719,6834425070871,0), (2551500,1588169880092,0), (3078119,10789373818621,0), (3402000,3832542635717,1), 
  (4949219,4468734868996,1), (5103000,8321288146967,1), (5443200,4633237780967,1), (5969819,10401157990621,0), (6650219,2891608067746,0), (7500719,2103044667121,0), 
  (9185400,9922678437467,1), (9695700,4390602888467,0), (10206000,10323026010092,1), (10732619,3692303212996,1), (11056500,1102900095092,0), (12757500,5591645606342,1), 
  (13114019,6070125159496,1), (13267800,59570057342,1), (13624319,3304087384996,1), (14134619,538049610496,1), (14304719,7259036132746,0), (14628600,8236365934592,1), 
  (14798700,6392340751592,1), (15155219,6470472732121,1), (16686119,9636858079246,1), (17350200,1660960347842,0), (17706719,4104782530246,0), (20258219,1739092328371,1), 
  (20412000,2862003065717,1), (20922300,8794426187342,1), (21278819,7671515449996,1), (21602700,1418325455342,0), (22283100,5506723393967,0), (22809719,10837900797121,1), 
  (24494400,4463393356217,0), (25004700,10395816477842,0), (25191119,1751224072996,1), (25361219,8472210595246,1), (25515000,4863740928842,1), (26365500,7108113684467,0), 
  (27912719,6106520393371,0), (28066500,132360525092,0), (28423019,3340482618871,0), (28576800,6064783646717,0), (28933319,574444844371,1), (29103419,7295431366621,1), 
  (29937600,2777080853342,1), (32659200,7666173937217,1), (34020000,4378471143842,0), (36061200,5179166289092,1), (36077519,7707910683871,1), (36757919,198360760996,0), 
  (37098119,2175835134871,0), (37268219,8896821657121,0), (37592100,47438312717,1), (37762200,9667911800342,0), (39649619,11274643603621,0), (40313700,4936531396592,0), 
  (43885800,605498565467,0), (44412419,4565788825996,1), (44922719,1799751051496,1), (45246600,8782294442717,0), (45927000,1406193710717,0), (47304119,4177572997996,0), 
  (47457900,7738964404967,1), (48154619,3389009597371,0), (48478500,8139311977592,1), (49005119,2600446196746,0), (49329000,10383684733217,1), (50876219,7744305917746,1), 
  (51896819,2212230368746,0), (52066919,8933216890996,1), (52407119,10910691264871,0), (52577219,6167179116496,1), (52901100,6052651902092,0), (53427719,5378615715871,1), 
  (55112400,5009321864342,1), (55979219,3012925513996,1), (56133000,5409669436967,0), (58684500,678289033217,1), (59024700,8454737337842,0), (59721419,1836146285371,0), 
  (59875200,10699110093467,0), (60061619,3813620659246,0), (60555600,3323009361467,0), (61082219,9746043780871,1), (61236000,7411407300092,1), (62766900,2279679323717,0), 
  (63277200,8212102445342,1), (63463619,659367056746,1), (63787500,2680026896342,0), (64314119,11335302326746,1), (66679200,5725094797217,1), (66695519,2248625602621,1), 
  (66849300,3881069614217,0), (67716119,8181048724246,0), (68380200,10213840308467,0), (68736719,2648973175246,0), (70931700,5482459904717,0), (71968619,4238231721121,0), 
  (74350019,6616053667621,1), (74503800,1151427073592,1), (75030419,10571002415371,0), (75370619,1083978118621,0), (76391219,7016401240246,1), (77922119,10182786587371,0), 
  (78075900,8284892913092,0), (78586200,2752817364092,1), (78772619,9394223186746,1), (79096500,8685240485717,1), (81494219,2285020836496,1), (81988200,265809715967,0), 
  (82158300,9886283203592,1), (83025119,5451406183621,1), (83195219,707894035246,1), (84199500,10686978348842,0), (85730400,5555250372467,0), (86240700,23174823467,0), 
  (86597219,9018139103371,0), (89148719,6652448901496,0), (89302500,1224217541342,1), (89659019,3886411126996,0), (90339419,7841359874746,0), (90679619,9818834248621,0), 
  (91700219,4286758699621,0), (93231119,7453144046746,0), (94932119,5876017245496,0), (96803219,11019876966496,0), (96957000,9959073671342,1), (97467300,4426998122342,0), 
  (97823819,5487801417496,0), (97993919,744289269121,0), (98504219,9442750165246,1), (98828100,1139295328967,0), (98998200,10759768816592,0), (99354719,8654186764621,0), 
  (99508500,5227693267592,0), (100885619,356073441121,1), (101736119,11032008711121,0), (101906219,6288496562746,0), (102060000,496312863842,0), (104457719,3922806360871,1), 
  (104611500,7229431130717,0), (104951700,3541380764717,0), (105121800,1697355581717,1), (105478319,9855229482496,0), (105648419,5111717334121,1), (105988619,7089191707996,0), 
  (106482600,9874151458967,1), (106652700,8030126275967,0), (108540119,4723501506121,1), (108693900,8830821421217,0), (109390619,3934938105496,1), (109560719,10655924627746,0), 
  (109714500,9231168993842,1), (110565000,11043078842,0), (112112219,8290234425871,0), (112266000,4499788590092,0), (112606200,811738224092,1), (112622519,5524196651371,0), 
  (112776300,10432211711717,1), (113132819,2758158876871,1), (113302919,9479145399121,1), (113456700,3056110979717,1), (113813219,6713107624621,0), (114663719,5924544223996,0), 
  (114817500,11232906856967,1), (116348400,6101178880592,1), (116858700,569103331592,1), (117215219,3558854022121,1), (117895619,7513802769871,1), (119766719,1193163820246,0), 
  (119920500,1770146049467,1), (120787319,7125586941871,0), (120957419,2382074793496,1), (121111200,326468439092,1), (121297619,4359549167371,1), (121961700,2570841194717,0), 
  (122318219,10291972288996,1), (122472000,8503264316342,1), (123849119,1993858965496,0), (124513200,9303959461592,1), (125023500,3771883912592,1), (125550119,416732164246,1), 
  (125874000,6016256668217,1), (127421219,5560591885246,0), (127575000,10505002179467,0), (127915200,6816951813467,1), (127931519,2794554110746,1), (128441819,28516336246,1), 
  (128765700,9061324569092,0), (129122219,3983465083996,1), (129446100,1685223837092,1), (129972719,3194901683371,0), (130126500,5773621775717,0), (132167700,6574316920967,0), 
  (132524219,829211481496,0), (132678000,1042241371967,0), (133204619,4784160229246,1), (133528500,3286614127592,1), (135075719,9928019950246,1), (135229500,7775359638842,1), 
  (135586019,7161982175746,1), (136606619,1629906626746,1), (137100600,10420079967092,0), (137270700,8576054784092,1), (137781000,3043979235092,1), (139311900,9376749929342,0), 
  (140178719,5196639546496,1), (140859119,9151588294246,0), (143224200,1357666732217,1), (143240519,64911570121,1), (144074700,3602039487842,0), (144261119,5997334691746,1), 
  (144925200,5846412243467,1), (145281719,465259142746,1), (146966400,6647107388717,1), (147987000,7047454961342,0), (148837500,9291827716967,0), (150384719,7198377409621,0), 
  (150538500,2316074557592,0), (150878700,10092522862217,1), (150895019,4432339635121,0), (151048800,8248497679217,1), (151405319,1666301860621,1), (151915619,10364762756746,0), 
  (152579700,3116769702842,0), (153090000,9049192824467,1), (154467119,7999072554871,1), (155131200,9849887969717,0), (155641500,4317812420717,0), (156492000,6562185176342,0), 
  (158703300,5518855138592,0), (159059819,6033729925621,0), (159570119,3267692151121,1), (159740219,9988678673371,0), (160234200,387127162217,0), (160744500,6319550283842,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (11464498670625, 2132033365529, [
  (2551500,7773294616154,1), (3231900,5456131392779,0), (5613300,3078309446279,1), (6123600,4206561696404,0), (9695700,639828776654,1), (10052219,7752863937352,0), 
  (12757500,7409342277404,1), (14118300,2775015830654,0), (15819300,2714357107529,0), (17350200,6099113857904,1), (17706719,10482506477977,1), (17860500,7227366108029,0), 
  (20071800,8294959635029,0), (20412000,1404128688029,1), (20922300,2532380938154,0), (21432600,3660633188279,0), (22113000,1343469964904,1), (22963500,7045389938654,1), 
  (23473800,8173642188779,1), (25004700,93900268529,1), (25361219,1747650347977,1), (25515000,1222152518654,1), (26195400,10369487965904,0), (27726300,2289746045654,0), 
  (28066500,6863413769279,0), (28576800,7991666019404,1), (29767500,6802755046154,1), (30618000,1040176349279,1), (31128300,2168428599404,1), (32659200,5553185349779,1), 
  (33015719,4477292888602,1), (33169500,6681437599904,1), (36741600,3114704680154,0), (37422000,797541456779,1), (38782800,7627713680654,0), (40670219,7206935429227,1), 
  (40824000,676224010529,0), (41504400,9823559457779,0), (43035300,1743817537529,0), (44396100,8573989761404,0), (44736300,1683158814404,1), (47968200,5007256841654,1), 
  (48324719,9936577969852,0), (48478500,6135509091779,0), (51030000,312271671779,0), (51540300,1440523921904,1), (52731000,251612948654,1), (55979219,1201721839852,1), 
  (56133000,130295502404,0), (58344300,1197889029404,0), (58684500,5771556753029,0), (59705100,8028061253279,1), (60385500,5710898029904,1), (61236000,11412818003654,1), 
  (61746300,1076571583154,1), (63277200,4461328333529,0), (63633719,3931364380477,1), (63787500,5589580583654,0), (64467900,3272417360279,1), (65998800,6657174110654,1), 
  (66339000,11230841834279,1), (66849300,894595413779,0), (68890500,5407604414279,0), (71288219,6661006921102,0), (72122400,8731702441529,0), (74503800,6353880495029,1), 
  (75014100,7482132745154,0), (76545000,10866889495529,0), (77055300,530643075029,1), (78942719,9390649461727,1), (79776900,2726488852154,0), (81307800,6111245602529,0), 
  (81648000,10684913326154,1), (82158300,348666905654,0), (86240700,9374684906654,0), (86597219,655793331727,1), (87431400,8185773933404,0), (88962300,106032013154,0), 
  (89302500,4679699736779,0), (89812800,5807951986904,0), (90323100,6936204237029,0), (90663300,45373290029,1), (91003500,4619041013654,0), (92364300,11449213237529,1), 
  (96616800,5565317094404,0), (98317800,5504658371279,1), (98658000,10078326094904,1), (101549700,8828756398529,1), (101906219,6115078412977,1), (102060000,9957008648654,1), 
  (104611500,4133771228654,0), (105121800,5262023478779,0), (105632100,6390275728904,0), (105972300,10963943452529,1), (109560719,8844720953602,0), (109714500,3951795059279,1), 
  (110394900,1634631835904,0), (112266000,9593056309904,0), (112776300,10721308560029,1), (113967000,9532397586779,1), (115327800,4898071140029,0), (117215219,109864823602,0), 
  (117369000,9411080140529,1), (119920500,3587842720529,1), (121621500,3527183997404,0), (122472000,9229103971154,0), (122982300,10357356221279,0), (124513200,2277614301029,1), 
  (124869719,2839507364227,0), (125703900,1088703327779,0), (128085300,10175380051904,1), (129276000,8986469078654,0), (130126500,3223890381779,0), (130636800,4352142631904,1), 
  (132167700,7736899382279,0), (132524219,5569149904852,1), (134889300,9932745159404,1), (135229500,3041914212404,1), (135739800,4170166462529,1), (136250100,5298418712654,0), 
  (137781000,8683175463029,1), (139822200,1731685792904,0), (140332500,2859938043029,1), (143904600,10757703793904,0), (144244800,3866872846904,1), (145435500,2677961873654,0), 
  (147476700,7190970874154,0), (147833219,11028434986102,0), (147987000,8319223124279,1), (148667400,6002059900904,1), (151048800,3624237954404,1), (151559100,4752490204529,1), 
  (155487719,2293578856102,0), (156321900,11461344982154,1), (157852800,3381603061904,1), (158193000,7955270785529,1), (158703300,9083523035654,1), (160744500,2132033365529,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (64965492466875, 57135667932038, [
  (696719,21574979021944,1), (1490519,34086851645194,1), (1701000,55073271345788,0), (1814400,46273712577788,0), (2397719,20543780728819,1), (3061800,14444058596663,0), 
  (3402000,53010874759538,1), (4098719,19512582435694,1), (4422600,38780338314413,1), (4876200,3582103242413,0), (5119319,44880060446569,0), (5783400,63116618032163,0), 
  (6593519,30993256765819,0), (6917400,40086522819038,1), (6933719,17793918613819,0), (9201719,16418987556319,1), (9525600,32593148555663,1), (9541919,3219649404319,0), 
  (9979200,62360405950538,0), (10222319,41786465567194,1), (10789319,41442732802819,0), (10886400,56929428273413,0), (10902719,15387789263194,0), (11340000,21731193201413,0), 
  (11923319,40755267274069,1), (12603719,14356590970069,1), (13608000,40636495242038,1), (14628600,26405958796913,1), (14758319,39036603452194,1), (14985119,51892208839819,0), 
  (15082200,56173216191788,0), (15309000,38574098655788,1), (15325319,38692870687819,1), (15892319,38349137923444,0), (15989400,50742238514663,0), (16443000,15544003442663,0), 
  (16799519,24806067007069,0), (17123400,27712143301538,0), (17690400,48679841928413,0), (17706719,11262996090694,1), (18370800,60847981787288,1), (19407719,10231797797569,1), 
  (19731600,20218769038163,0), (19747919,61997952112444,1), (19958400,2619651502163,1), (20088119,48798613960444,1), (20185200,49986026433038,1), (20412000,32386908897038,0), 
  (20995319,35255543044069,0), (21092400,44555048755913,1), (22113000,30324512310788,0), (22129319,34568077515319,0), (22793400,42492652169663,0), (22809719,8169401211319,0), 
  (23473800,54660792028538,1), (24510719,7138202918194,1), (24850919,58904357233069,1), (25288200,43798836674288,0), (25531319,32505680929069,0), (26195400,38367858997163,1), 
  (26211719,6107004625069,1), (26649000,3169623925163,0), (27005519,18618877248319,1), (27216000,24137322552038,0), (27896400,36305462410913,0), (27912719,5075806331944,0), 
  (28576800,48473602269788,0), (28917000,22074925965788,0), (29613719,4044608038819,0), (29937600,7844389520663,0), (29953919,55810762353694,0), (30067319,29755818814069,1), 
  (30294119,42611424201694,0), (30391200,37611646915538,0), (31201319,29068353285319,0), (31298400,32180669238413,1), (31314719,3013409745694,1), (31752000,61947926633288,0), 
  (32319000,17950132793288,0), (32335319,28380887756569,1), (32432400,9150574025288,0), (34020000,15887736207038,0), (34716719,951013159444,1), (35056919,52717167474319,1), 
  (35397119,39517829322319,1), (35737319,26318491170319,1), (36401400,25993479479663,1), (36855000,55760736874538,1), (38118719,63854109040069,1), (39123000,9700546448288,1), 
  (40143600,60435502470038,0), (40159919,49623572594944,0), (40370400,42836384934038,0), (40597200,25237267398038,0), (40840319,23224896290944,1), (41504400,19806289720913,0), 
  (42314519,9338092610194,0), (42525000,5575753275788,1), (42638400,61741686974663,0), (43205400,17743893134663,0), (44226000,3513356689538,1), (44922719,59729315867569,0), 
  (45262919,46529977715569,1), (45376319,20475034175944,0), (45603119,33330639563569,0), (45943319,20131301411569,1), (46607400,13619099962163,0), (46623719,58698117574444,1), 
  (47417519,6244497730819,0), (47741400,55554497215913,0), (47757719,58010652045694,1), (48324719,57666919281319,0), (48988800,23724843234788,1), (49329000,62291659397663,0), 
  (50025719,56635720988194,1), (50349600,48061122952538,0), (50479319,17381439296569,1), (50803200,12862887880538,0), (51030000,60229262811413,0), (51046319,17037706532194,1), 
  (52731000,58166866225163,1), (52747319,16006508239069,1), (53411400,5369513617163,0), (54091800,17537653476038,1), (55809119,27143449804819,0), (56133000,54042073052663,0), 
  (56149319,13944111652819,0), (56716319,13600378888444,0), (57834000,51979676466413,1), (57947400,43180117698413,1), (57963719,51823462286944,1), (58514400,64147816325288,1), 
  (60231719,50448531229444,1), (60685319,11194249537819,0), (61236000,47854883293913,1), (61916400,60023023152788,0), (61932719,49417332936319,0), (62726519,61929205559569,1), 
  (62937000,45792486707663,1), (63050400,36992927939663,0), (63066719,48729867407569,0), (63617400,57960626566538,0), (64638000,43730090121413,1), (65788319,8100654658444,0), 
  (65885400,11900436140288,1), (66015119,20956260046069,1), (67019400,53835833394038,0), (67035719,46323738056944,0), (67829519,58835610680194,1), (68040000,39605296948913,1), 
  (68056319,6725723600944,1), (68153400,30805738180913,0), (68736719,45292539763819,1), (70437719,44261341470694,0), (70891319,5007059779069,0), (70988400,5713246381538,1), 
  (71215200,53079621312413,1), (72138719,43230143177569,0), (72576000,12450408563288,1), (73143000,33418107190163,0), (73272719,42542677648819,0), (74503800,57754386907913,1), 
  (74844000,31355710603913,1), (75864600,17125174158788,1), (75880919,27968408439319,1), (75994319,1913464899694,1), (76091400,64491549089663,0), (76221119,14769070287319,1), 
  (76561319,1569732135319,0), (77241719,40136548298194,1), (77679000,6263218804538,1), (78262319,538533842194,1), (78359400,18431358663413,0), (78375719,39449082769444,0), 
  (78926400,39399057290288,0), (79606800,51567197149163,0), (79947000,25168520845163,0), (80643719,38074151711944,0), (80967600,10937984400038,0), (80983919,24874813559944,0), 
  (81324119,11675475407944,1), (81648000,23106124258913,1), (81664319,63441629722819,0), (82231319,63097896958444,0), (82328400,35274264117788,0), (82344719,37042953418819,0), 
  (82782000,76029045788,0), (83138519,49554826042069,0), (83349000,21043727672663,0), (83365319,62410431429694,0), (83478719,36355487890069,1), (84029400,33211867531538,1), 
  (84045719,36011755125694,0), (84709800,45380007390413,1), (85050000,18981331086413,0), (85746719,34980556832569,1), (86427119,8581880528569,0), (86767319,60348034843444,1), 
  (88452000,14856537913913,0), (88468319,59316836550319,1), (88581719,33261893010694,1), (89132400,27024677772788,0), (89812800,39192817631663,1), (90849719,31886961953194,0), 
  (91173600,63529097349413,0), (91189919,18687623801194,0), (91303319,57598172728444,0), (91627200,28330862277413,1), (91854000,10731744741413,0), (91870319,57254439964069,0), 
  (92550719,30855763660069,1), (92988000,52667141995163,1), (93344519,43367636283319,0), (93555000,8669348155163,0), (93571319,56223241670944,0), (94251719,29824565366944,0), 
  (95256000,6606951568913,1), (96292919,15594028921819,0), (96957000,4544554982663,0), (97637400,16712694841538,1), (97653719,27762168780694,0), (98091000,46479952236413,1), 
  (98787719,27074703251944,1), (100018800,26818438114163,1), (100359000,419761810163,0), (101379600,51154717831913,1), (101509319,51410982969694,1), (101736119,64266588357319,1), 
  (101833200,15956482759913,0), (102060000,63322857690788,0), (102076319,51067250205319,0), (102740400,10525505082788,1), (102756719,24668573901319,0), (103550519,37180446524569,1), 
  (103777319,50036051912194,1), (103890719,23981108372569,0), (106482600,44967528073163,0), (106709400,27368410537163,0), (106839119,61172993477944,0), (107163000,57135667932038,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (194896477400625, 129876614426927, [
  (340200,185148842938427,1), (1036919,159241361446351,1), (1377119,121911983235226,1), (2397719,9923848601851,1), (5103000,179374132496927,1), (6480119,146660742270226,1), 
  (7500719,34672607636851,0), (9185400,63054965032427,0), (9525600,118327193543927,1), (13284119,179659087650226,1), (13608000,2008026079427,1), (13624319,142329709439101,1), 
  (16345919,38591161150726,1), (16686119,1261782939601,1), (17350200,25313107504052,1), (17706719,84170125706851,1), (21789119,26010541974601,0), (22809719,108918884741851,1), 
  (24494400,16651041841802,0), (24510719,117168471086851,1), (24834600,71923270353302,0), (25515000,182467727376302,1), (27912719,133667643776851,0), (28593119,59008887354601,1), 
  (28917000,150500580289427,1), (30294119,67258473699601,0), (30958200,92340996557177,0), (32659200,173805661714052,1), (35721000,86566286115677,0), (36077519,17348476312351,0), 
  (37098119,100256819079601,0), (37762200,28406702383427,1), (38118719,183165161846851,1), (40824000,136063804185677,0), (43221719,13017443481226,1), (43885800,48824428587302,1), 
  (44226000,104096657098802,0), (44242319,95925786248476,0), (45927000,185561322255677,1), (46267200,45937073366552,1), (47304119,149754337149601,1), (49669200,13969926279677,0), 
  (51030000,40162362925052,1), (52407119,174503096184601,1), (53071200,176899256593427,1), (55112400,118739672861177,1), (55128719,70764547896226,0), (56133000,89659880995052,1), 
  (58530719,87263720586226,1), (59211119,12604964163976,0), (59551319,170172063353476,1), (61236000,139157399065052,0), (62272919,66433515065101,1), (63277200,80997815332802,0), 
  (66339000,188654917135052,0), (66695519,165841030522351,1), (67716119,53852895888976,0), (68380200,130495333402802,1), (68736719,136761238656226,1), (70437719,145010825001226,0), 
  (70761600,127607978182052,1), (73839719,161509997691226,0), (74503800,150913059606677,1), (74860319,49521863057851,1), (76885200,148025704385927,0), (77581919,140679792170101,1), 
  (78586200,34593892142177,1), (81648000,142250993944427,0), (83025119,128099172993976,1), (85730400,25931826479927,0), (89829119,161097518373976,0), (92194200,101621781195302,0), 
  (93231119,177596691063976,1), (96957000,95847070753802,1), (98334119,7448972698351,0), (101055719,98606901810601,0), (101379600,34800131800802,1), (102060000,145344588823802,1), 
  (105138119,40447318078351,0), (105478319,3117939867226,0), (107503200,55217858004677,0), (109204200,136682523161552,1), (109560719,139854833535601,1), (110905200,23250710917802,1), 
  (112266000,49443147563177,1), (112622519,193683384436726,0), (114663719,164603592570601,0), (116348400,128020457499302,0), (116364719,172853178915601,0), (117369000,98940665633177,0), 
  (120430800,11701290034802,0), (122472000,148438183703177,1), (124513200,90278599970927,0), (127575000,3039224372552,0), (127931519,73033184141101,0), (129972719,43953392274976,1), 
  (131673719,52202978619976,0), (132678000,52536742442552,0), (135075719,68702151309976,0), (135739800,160193844244802,1), (135756119,188939872288351,0), (137457119,2292981232726,0), 
  (137781000,102034260512552,0), (139822200,43874676780302,0), (140178719,93450910344976,0), (143240519,147279461246101,1), (144261119,35291326612726,1), (145281719,118199669379976,1), 
  (146966400,35212611118052,0), (146982719,126449255724976,1), (147306600,90484839629552,1), (151048800,113789921054177,0), (151389000,169062149565677,1), (151405319,30960293781601,0), 
  (152766119,76539258337726,0), (153090000,55630337321927,0), (154126919,122118222893851,1), (154467119,84788844682726,0), (159570119,109537603717726,1), (160234200,46968271659677,1), 
  (162615600,44080916438927,1), (163296000,154625373461927,0), (166357800,67385997863552,1), (166698000,122658226375052,0), (166714319,105206570886601,0), (168075119,150785535442726,1), 
  (169435919,1468022598226,0), (170440200,145963307799677,1), (173858519,100875538055476,1), (174879119,183783880822726,1), (175543200,564348469052,0), (175899719,71795746189351,1), 
  (177600719,80045332534351,0), (177924600,192573470648927,1), (178605000,108221450271302,1), (182007000,76254303184427,0), (182023319,179452847991601,1), (184048200,18094719452177,1), 
  (184744919,75714299703226,1), (185749200,99559384609052,1), (186105719,121293264259351,0), (189167519,175121815160476,0), (190188119,63133680527101,1), (190852200,149056902679052,1), 
  (192909719,154291609639351,0), (196311719,170790782329351,1), (196992119,96132025907101,1), (198693119,104381612252101,1), (200053919,149960576808226,0), (202759200,134620126575302,0), 
  (204120000,160812563220677,0), (206161200,102652979488427,1), (208202400,44493395756177,0), (209223000,15413603890052,1), (211620719,50140582033726,0), (212284800,123070705692302,0), 
  (212625000,178342934203802,0), (212641319,133048924800976,1), (215362919,29310376512601,0), (215703119,186877475702101,0), (216723719,74889341068726,0), (218068200,88216203384677,0), 
  (219429000,114408640030052,0), (221826719,99638100103726,1), (223511400,192985949966177,0), (223527719,107887686448726,1), (223851600,53361701077052,0), (224532000,163906158100052,1), 
  (226929719,124386859138726,1), (227593800,76666782501677,1), (227934000,131939011013177,1), (227950319,12398724505351,0), (229975200,73779427280927,0), (230671919,103556653617601,0), 
  (231012119,66227275406476,1), (231676200,155244092437802,1), (233377200,41812280194052,1), (234738000,68004716839427,0), (235094519,8067691674226,1), (237135719,173884377208726,1), 
  (238820400,146582026775552,0), (239841000,117502234909427,0), (242238719,3736658843101,1), (242902800,30262859311052,1), (242919119,123974379821476,0), (243259319,86645001610351,1), 
  (244944000,166999752979427,0), (245980919,177802930722601,0), (247341719,28485417878101,1), (250403519,82313968779226,1), (251424119,165222311546476,1), (252088200,158337687317177,1), 
  (254469600,155450332096427,0), (257547719,77982935948101,1), (258211800,178755413521052,1), (258228119,3324179525851,1), (260253000,120595829788802,1), (261630119,19823352215851,1), 
  (262294200,62436246056552,0), (262650719,102731694983101,0), (266733119,44572111250851,1), (267753719,127480454018101,1), (269438400,53774180394302,1), (270459000,24694388528177,0), 
  (272856719,152229213053101,1), (275238119,85820042975851,0), (275562000,74191906598177,0), (275902200,129464135109677,0), (277603200,16032322865927,0), (277959719,176977972088101,0), 
  (280665000,123689424668177,1), (282042119,118818388355851,1), (282706200,65529840935927,0), (283062719,6830253722476,1), (288165719,31579012757476,1), (288829800,85947567139802,0), 
  (288846119,151816733735851,1), (289170000,141219795651302,1), (290871000,27787983407552,0), (291211200,83060211919052,1), (292248119,168315906425851,1), (292912200,164524877075927,1), 
  (293268719,56327771792476,1), (295974000,77285501477552,0), (296330519,110156322693601,1), (300056400,155862811413677,0), (300396600,16238562524552,1), (304479000,94815872460677,0), 
  (307557119,47665706130226,1), (308221200,118120953885302,1), (309922200,4689141641552,1), (311639519,184402599798601,1), (313324200,167618471955302,0), (313680719,155322807932476,1), 
  (315705600,164731116734552,1), (316386000,80379096356927,0), (318783719,180071566967476,1), (319447800,188036198159177,1), (319804319,68083432334101,1), (321489000,129876614426927,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (194896477400625, 1, [
  (7500719,87504332202788,0), (12603719,72036357805913,0), (17706719,56568383409038,1), (22129319,134114495052038,1), (22809719,41100409012163,1), (26892119,67705324974788,1), 
  (27912719,25632434615288,0), (30974519,94310240937413,0), (35056919,120915156900038,1), (37438319,87710571861413,0), (38118719,189592963222163,0), (41860919,165256683504413,1), 
  (42201119,21301401784163,0), (43221719,174124988825288,0), (46283519,47906317746788,0), (52747319,41306648670788,1), (56829719,67911564633413,0), (58870919,178662261315038,1), 
  (61592519,1502394556163,1), (63633719,112253091237788,1), (65674919,28107310518788,0), (70777919,12639336121913,0), (72138719,21507641442788,0), (72819119,123390032803538,1), 
  (73839719,81317142444038,1), (76901519,149994948766163,0), (78942719,65849168047163,1), (80983919,176599864728788,1), (84045719,50381193650288,1), (86086919,161131890331913,1), 
  (89148719,34913219253413,0), (96292919,130195941538163,0), (98674319,96991356499538,0), (99354719,3977270459663,1), (101395919,114727967141288,1), (102756719,123596272462163,0), 
  (103096919,174537468142538,0), (103437119,30582186422288,1), (104797919,39450491743163,1), (111601919,83792018347538,0), (116704919,68324043950663,0), (118065719,77192349271538,0), 
  (119766719,137001850272788,0), (122828519,10783179194288,1), (129292319,4183510118288,1), (129972719,106065901479038,1), (133374719,30788426080913,1), (134055119,132670817441663,1), 
  (135075719,90597927082163,0), (138137519,159275733404288,1), (140178719,75129952685288,0), (142219919,185880649366913,1), (150384719,44194003891538,1), (150724919,95135199571913,1), 
  (153446519,112871810213663,0), (155487719,28726029494663,1), (157528919,139476726176288,0), (160590719,13258055097788,1), (162631919,124008751779413,0), (164332919,183818252780663,1), 
  (164673119,39862971060413,1), (166033919,48731276381288,0), (168755519,66467887023038,1), (170796719,177218583704663,1), (175219319,59868217947038,0), (175899719,161750609307788,0), 
  (181002719,146282634910913,0), (188146919,46668879795038,1), (190528319,13464294756413,1), (191208719,115346686117163,1), (193249919,31200905398163,0), (196651919,150819907400663,0), 
  (199373519,168556518042413,0), (203455919,264956604413,0), (205837319,161956848966413,1), (206517719,68942762926538,1), (221146319,115552925775788,0), (221826719,22538839735913,0), 
  (223867919,133289536417538,0), (225909119,49143755698538,0), (226929719,7070865339038,1), (227269919,58012061019413,0), (229991519,75748671661163,1), (234073919,102353587623788,0), 
  (237135719,171031393945913,0), (240537719,95753918547788,1), (241218119,2739832507913,0), (242578919,11608137828788,1), (249382919,55949664433163,0), (252444719,124627470755288,1), 
  (255846719,49349995357163,1), (256186919,100291191037538,0), (256527119,151232386717913,0), (257547719,109159496358413,0), (262650719,93691521961538,0), (264691919,9545741242538,0), 
  (267073319,171237633604538,1), (269794919,188974244246288,1), (271155719,2946072166538,0), (271495919,53887267846913,1), (272856719,62755573167788,1), (273196919,113696768848163,1), 
  (275918519,131433379489913,1), (277959719,47287598770913,1), (285103919,142570321055663,1), (286804919,7483344656288,0), (287145119,58424540336663,0), (288165719,16351649977163,1), 
  (288505919,67292845657538,0), (293268719,883675580288,0), (295309919,111634372261913,0), (297691319,78429787223288,1), (300412919,96166397865038,1), (301773719,105034703185913,0), 
  (303814919,20888922466913,0), (306536519,38625533108663,0), (308577719,149376229790288,1), (310618919,65230449071288,0), (317082719,58630779995288,1), (317763119,160513171356038,1), 
  (321489000,1,1)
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
private def list21 : List ℕ := [5465, 7040, 8615, 10820, 11555, 13025, 14285, 20270, 21845, 22265, 22475, 23735, 24365, 25940, 27515, 29720, 30455, 31295, 31715, 31925, 32345, 36965, 39905, 41165, 41375, 42635, 43265, 46415, 48620, 50195, 50825, 51245, 52085, 52715, 54290, 55865, 58070, 58805, 59645, 60695, 61535, 63740, 68255, 69095, 69725, 70145, 70985, 73190, 76970, 78965, 79175, 81065, 83795, 84215, 87995, 88625, 89045, 90515, 95870, 97865, 98075, 101540, 103115, 106055, 107525, 108785, 110990, 112145, 112565, 115505, 116765, 117395, 118235, 118865, 122015, 124220, 125795, 129890, 131045, 133670, 135245, 135665, 137135, 139340, 140915, 143120, 145745, 146585, 147215, 148790, 149945, 153305, 158240, 162020, 162755, 167690, 169265, 171470, 173465, 173675, 174095, 177140, 178295, 178715, 180920, 181655, 182495, 182915, 183545, 184385, 185015, 187745, 188165, 190370, 191105, 191945, 192365, 192995, 193835, 194465]
set_option maxRecDepth 4096 in
private def listSurvA : List ℕ := [1370, 2105, 2945, 3365, 3575, 3995, 4835, 8195, 12395, 12815, 13445, 14915, 16490, 17645, 18065, 21005, 22895, 27095, 33185, 33815, 35390, 36545, 39170, 40745, 41795, 44840, 45995, 49355, 50615, 55445, 60065, 60275, 62165, 64895, 65315, 67520, 69515, 71615, 74345, 74765, 77705, 78545, 79595, 80435, 82640, 86420, 87155, 88415, 89885, 92090, 93245, 93665, 96605, 97445, 98495]
set_option maxRecDepth 4096 in
private def listSurvB : List ℕ := [99335, 99965, 102695, 105320, 106895, 107315, 107945, 109415, 114770, 116345, 116975, 120440, 121595, 124955, 126215, 126425, 126845, 127685, 128315, 131465, 134405, 135875, 136295, 137765, 140495, 143855, 144695, 145115, 145325, 150365, 152570, 154145, 154565, 154775, 155195, 156035, 156665, 159395, 159815, 163595, 164015, 164225, 164645, 165485, 166115, 168845, 172205, 173045, 174935, 175565, 183125, 186590, 192575, 196040, 197195, 197615]

set_option maxRecDepth 4096 in
private lemma col21_ok : checkRows21 orbitTable list21 [
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,0,57),(7,0,83),(14,0,16),(15,0,29),(5,0,230),(6,0,239),(4,0,46),(9,0,45),(10,0,16),(16,0,11),(12,0,237),(8,0,236),(13,0,91),(17,0,40),(18,0,16),(19,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,8,23),(7,72,10),(14,63,81),(15,160,203),(5,111,74),(6,183,2),(4,34,90),(9,108,28),(10,105,118),(16,96,116),(12,49,107),(8,91,159),(13,128,223),(17,51,102),(18,163,183),(19,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,16,48),(7,61,23),(14,117,143),(15,93,127),(5,233,152),(6,119,8),(4,64,133),(9,77,14),(10,67,89),(16,51,76),(12,87,235),(8,177,73),(13,4,135),(17,101,158),(18,90,108),(19,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,50,48),(7,77,73),(14,84,114),(15,184,237),(5,60,32),(6,25,14),(4,75,30),(9,126,74),(10,67,96),(16,46,76),(12,113,100),(8,158,149),(13,133,43),(17,22,106),(18,176,201),(19,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,43,48),(7,26,35),(14,23,60),(15,57,105),(5,160,238),(6,73,95),(4,127,87),(9,46,3),(10,14,54),(16,134,31),(12,46,64),(8,223,9),(13,96,15),(17,157,2),(18,121,149),(19,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,27,48),(7,7,41),(14,47,86),(15,37,96),(5,128,147),(6,176,22),(4,91,65),(9,26,137),(10,67,100),(16,40,76),(12,131,230),(8,139,218),(13,9,198),(17,194,44),(18,19,56),(19,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,21,57),(7,67,32),(14,1,49),(15,115,192),(5,30,217),(6,126,24),(4,64,44),(9,33,14),(10,0,48),(16,115,11),(12,74,228),(8,160,57),(13,11,219),(17,179,46),(18,100,137),(19,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,42,23),(7,5,62),(14,138,55),(15,232,86),(5,49,56),(6,121,36),(4,123,16),(9,87,124),(10,105,20),(16,62,116),(12,172,88),(8,203,124),(13,144,194),(17,87,231),(18,199,6),(19,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,50,48),(7,77,73),(14,53,114),(15,152,27),(5,163,137),(6,49,39),(4,15,62),(9,61,105),(10,67,121),(16,9,76),(12,227,223),(8,46,40),(13,19,107),(17,132,52),(18,120,175),(19,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,29,32),(7,11,14),(14,36,99),(15,187,56),(5,53,78),(6,118,129),(4,6,56),(9,17,65),(10,130,64),(16,87,6),(12,48,52),(8,54,65),(13,109,186),(17,212,131),(18,228,47),(19,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,19,23),(7,20,28),(14,101,24),(15,79,191),(5,119,171),(6,26,41),(4,0,54),(9,134,45),(10,105,26),(16,52,116),(12,202,222),(8,180,199),(13,20,116),(17,6,165),(18,46,95),(19,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,13,32),(7,79,19),(14,65,131),(15,163,47),(5,20,5),(6,216,44),(4,107,31),(9,2,60),(10,47,109),(16,127,57),(12,132,219),(8,204,35),(13,22,134),(17,237,168),(18,123,186),(19,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,41,7),(7,24,60),(14,113,38),(15,89,211),(5,213,33),(6,193,47),(4,91,18),(9,69,137),(10,85,10),(16,28,95),(12,104,217),(8,96,195),(13,24,142),(17,119,54),(18,52,105),(19,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,49,32),(7,11,71),(14,25,99),(15,18,130),(5,85,118),(6,128,52),(4,123,66),(9,43,124),(10,47,113),(16,123,57),(12,158,82),(8,181,111),(13,150,39),(17,160,115),(18,211,35),(19,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,0,57),(7,0,83),(14,85,16),(15,185,78),(5,208,200),(6,60,57),(4,15,105),(9,15,105),(10,0,83),(16,79,11),(12,214,213),(8,23,21),(13,27,189),(17,217,170),(18,135,202),(19,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,34,57),(7,16,50),(14,50,136),(15,38,179),(5,37,76),(6,210,62),(4,34,2),(9,58,28),(10,0,88),(16,74,11),(12,236,77),(8,5,104),(13,155,111),(17,136,120),(18,222,57),(19,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,26,57),(7,51,9),(14,133,77),(15,136,54),(5,139,40),(6,17,149),(4,81,63),(9,121,92),(10,98,46),(16,23,109),(12,155,47),(8,84,208),(13,118,82),(17,31,13),(18,167,2),(19,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,42,23),(7,5,62),(14,104,55),(15,208,108),(5,151,158),(6,147,66),(4,64,48),(9,27,14),(10,105,57),(16,29,116),(12,41,209),(8,97,11),(13,32,6),(17,192,172),(18,144,221),(19,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,20,7),(7,24,3),(14,93,38),(15,234,135),(5,43,102),(6,209,152),(4,55,41),(9,125,112),(10,38,122),(16,100,48),(12,94,44),(8,105,42),(13,120,100),(17,24,15),(18,11,89),(19,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,11,57),(7,33,15),(14,10,106),(15,119,45),(5,105,193),(6,122,69),(4,47,40),(9,98,88),(10,0,95),(16,67,11),(12,19,207),(8,221,175),(13,33,16),(17,67,57),(18,70,142),(19,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,47,40),(7,54,43),(14,145,95),(15,146,70),(5,239,134),(6,182,153),(4,38,32),(9,56,50),(10,79,28),(16,135,89),(12,71,42),(8,230,202),(13,122,112),(17,140,134),(18,173,10),(19,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,49,32),(7,11,71),(14,140,99),(15,233,168),(5,194,224),(6,154,77),(4,64,94),(9,123,14),(10,47,5),(16,91,57),(12,29,203),(8,75,1),(13,37,103),(17,27,61),(18,154,7),(19,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,18,32),(7,63,82),(14,43,14),(15,195,134),(5,126,63),(6,106,169),(4,127,49),(9,82,3),(10,130,108),(16,38,6),(12,224,37),(8,127,184),(13,127,220),(17,94,138),(18,193,53),(19,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,12,40),(7,37,75),(14,151,121),(15,42,238),(5,29,125),(6,59,173),(4,99,26),(9,86,20),(10,79,58),(16,112,89),(12,156,35),(8,150,15),(13,129,1),(17,88,141),(18,37,133),(19,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,3,32),(7,46,4),(14,69,45),(15,170,124),(5,93,218),(6,211,86),(4,91,22),(9,66,137),(10,47,19),(16,81,57),(12,66,197),(8,29,155),(13,42,169),(17,124,180),(18,88,190),(19,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,55,40),(7,18,80),(14,26,2),(15,20,227),(5,2,45),(6,158,89),(4,64,3),(9,71,14),(10,119,106),(16,10,133),(12,20,196),(8,50,225),(13,45,188),(17,116,181),(18,170,38),(19,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,13),(11,24,15),(7,49,36),(14,80,62),(15,182,142),(5,187,77),(6,137,91),(4,47,131),(9,5,88),(10,22,1),(16,54,36),(12,229,194),(8,187,151),(13,46,195),(17,230,66),(18,92,200),(19,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,41,7),(7,24,60),(14,51,38),(15,41,26),(5,182,12),(6,236,100),(4,107,78),(9,85,60),(10,85,77),(16,104,95),(12,76,188),(8,120,217),(13,52,3),(17,90,186),(18,182,59),(19,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,17,7),(7,42,25),(14,12,8),(15,120,116),(5,17,123),(6,155,104),(4,123,114),(9,130,124),(10,85,82),(16,99,95),(12,98,60),(8,100,52),(13,177,161),(17,12,127),(18,28,143),(19,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,25,32),(7,29,38),(14,72,73),(15,58,59),(5,132,210),(6,82,111),(4,15,19),(9,100,105),(10,47,49),(16,55,57),(12,149,181),(8,188,211),(13,58,67),(17,65,190),(18,192,73),(19,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,52,7),(7,58,76),(14,122,128),(15,219,225),(5,81,7),(6,61,116),(4,0,12),(9,35,45),(10,85,87),(16,93,95),(12,118,179),(8,81,133),(13,60,83),(17,176,71),(18,109,232),(19,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,31,48),(7,77,17),(14,110,114),(15,9,16),(5,212,181),(6,127,198),(4,127,4),(9,129,3),(10,14,21),(16,24,31),(12,193,24),(8,88,157),(13,140,163),(17,14,144),(18,220,101),(19,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,13),(11,46,15),(7,31,68),(14,83,90),(15,61,73),(5,227,69),(6,3,120),(4,107,128),(9,40,60),(10,22,32),(16,30,36),(12,67,176),(8,102,209),(13,63,102),(17,164,73),(18,195,80),(19,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,16,48),(7,61,23),(14,135,143),(15,230,3),(5,176,99),(6,223,123),(4,91,119),(9,110,137),(10,67,74),(16,68,76),(12,43,175),(8,226,126),(13,64,113),(17,48,193),(18,116,4),(19,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,13),(11,24,15),(7,49,36),(14,46,62),(15,145,174),(5,55,184),(6,160,125),(4,123,23),(9,80,124),(10,22,37),(16,22,36),(12,85,53),(8,82,41),(13,182,7),(17,98,8),(18,43,169),(19,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,33,40),(7,37,48),(14,103,121),(15,81,107),(5,172,27),(6,88,131),(4,15,68),(9,53,105),(10,119,136),(16,118,133),(12,135,170),(8,166,198),(13,66,157),(17,143,77),(18,204,96),(19,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,9,40),(7,54,12),(14,71,95),(15,171,216),(5,8,145),(6,237,136),(4,34,101),(9,94,28),(10,119,4),(16,111,133),(12,160,50),(8,145,30),(13,187,73),(17,76,11),(18,54,191),(19,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,2,40),(7,2,59),(14,5,33),(15,49,84),(5,104,106),(6,50,215),(4,81,20),(9,19,92),(10,79,103),(16,65,89),(12,83,16),(8,215,143),(13,149,36),(17,208,149),(18,235,139),(19,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,17,7),(7,42,25),(14,127,8),(15,99,140),(5,121,235),(6,179,140),(4,64,7),(9,67,14),(10,85,110),(16,69,95),(12,218,164),(8,227,189),(13,71,209),(17,123,80),(18,213,118),(19,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,22,23),(7,5,6),(14,19,55),(15,52,102),(5,198,207),(6,218,219),(4,38,129),(9,90,50),(10,62,90),(16,39,70),(12,11,14),(8,134,136),(13,153,75),(17,81,29),(18,1,147),(19,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,38,48),(7,44,57),(14,137,27),(15,104,164),(5,215,88),(6,97,143),(4,15,115),(9,7,105),(10,67,99),(16,42,76),(12,119,163),(8,147,186),(13,76,2),(17,226,197),(18,216,125),(19,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,16,48),(7,61,23),(14,100,143),(15,204,30),(5,44,211),(6,5,150),(4,34,13),(9,49,28),(10,67,104),(16,37,76),(12,144,45),(8,123,13),(13,192,158),(17,150,133),(18,68,215),(19,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,13),(11,51,15),(7,13,47),(14,67,118),(15,87,177),(5,92,129),(6,148,232),(4,127,8),(9,127,3),(10,114,29),(16,77,128),(12,142,3),(8,19,116),(13,159,190),(17,19,37),(18,21,188),(19,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,9,40),(7,54,12),(14,35,95),(15,137,1),(5,107,16),(6,27,159),(4,107,132),(9,36,60),(10,119,39),(16,84,133),(12,32,153),(8,36,167),(13,86,126),(17,175,200),(18,233,160),(19,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,13),(11,36,15),(7,81,53),(14,89,152),(15,67,162),(5,62,47),(6,238,162),(4,91,122),(9,106,137),(10,22,81),(16,120,36),(12,6,151),(8,172,87),(13,87,138),(17,55,84),(18,153,86),(19,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,14,57),(7,16,78),(14,75,136),(15,95,201),(5,186,232),(6,67,235),(4,81,116),(9,62,92),(10,98,11),(16,50,109),(12,61,239),(8,176,110),(13,162,214),(17,130,155),(18,27,196),(19,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,30,23),(7,56,45),(14,48,111),(15,147,21),(5,202,113),(6,195,165),(4,64,102),(9,114,14),(10,105,23),(16,56,116),(12,187,150),(8,190,163),(13,90,156),(17,43,85),(18,238,172),(19,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,8,23),(7,72,10),(14,9,81),(15,8,113),(5,31,237),(6,98,170),(4,75,137),(9,16,74),(10,105,30),(16,49,116),(12,211,36),(8,173,234),(13,202,68),(17,214,16),(18,85,23),(19,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,50,48),(7,77,73),(14,32,114),(15,28,150),(5,220,190),(6,189,177),(4,123,74),(9,31,124),(10,67,135),(16,137,76),(12,39,30),(8,233,222),(13,206,131),(17,185,20),(18,93,44),(19,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,37,57),(7,0,27),(14,79,16),(15,221,117),(5,226,219),(6,188,21),(4,6,110),(9,93,65),(10,98,41),(16,27,109),(12,143,231),(8,93,171),(13,170,123),(17,78,161),(18,124,76),(19,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,27,48),(7,7,41),(14,144,86),(15,109,19),(5,51,70),(6,90,185),(4,0,109),(9,73,45),(10,67,3),(16,132,76),(12,57,140),(8,213,59),(13,98,38),(17,113,206),(18,181,129),(19,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,49,32),(7,11,71),(14,7,99),(15,118,40),(5,140,167),(6,15,191),(4,91,76),(9,13,137),(10,47,126),(16,106,57),(12,221,137),(8,130,55),(13,99,77),(17,219,89),(18,187,141),(19,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,28,40),(7,54,69),(14,139,95),(15,193,111),(5,13,153),(6,65,115),(4,24,37),(9,1,10),(10,31,123),(16,86,43),(12,18,58),(8,53,106),(13,14,31),(17,238,128),(18,162,126),(19,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,8,23),(7,72,10),(14,125,81),(15,220,138),(5,136,97),(6,133,197),(4,15,28),(9,89,105),(10,105,65),(16,14,116),(12,70,133),(8,61,132),(13,105,124),(17,82,211),(18,34,234),(19,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,50,48),(7,77,73),(14,150,114),(15,239,183),(5,82,59),(6,214,204),(4,64,104),(9,107,14),(10,67,33),(16,107,76),(12,138,126),(8,131,121),(13,108,180),(17,53,215),(18,45,14),(19,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,19,23),(7,20,28),(14,57,24),(15,154,103),(5,39,89),(6,190,207),(4,47,97),(9,42,88),(10,105,76),(16,4,116),(12,111,125),(8,16,38),(13,110,191),(17,162,92),(18,203,179),(19,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,56,7),(7,42,55),(14,40,8),(15,190,129),(5,162,35),(6,4,43),(4,38,89),(9,135,50),(10,38,6),(16,78,48),(12,174,220),(8,22,62),(13,184,34),(17,4,166),(18,72,50),(19,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,41,7),(7,24,60),(14,68,38),(15,169,121),(5,131,191),(6,105,212),(4,0,67),(9,120,45),(10,85,63),(16,121,95),(12,33,122),(8,174,33),(13,114,216),(17,32,216),(18,207,189),(19,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,34,57),(7,16,50),(14,147,136),(15,110,98),(5,195,4),(6,134,222),(4,75,51),(9,103,74),(10,0,127),(16,26,11),(12,147,10),(8,90,182),(13,231,183),(17,60,33),(18,140,130),(19,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,20,7),(7,24,3),(14,44,38),(15,71,63),(5,201,24),(6,132,68),(4,99,86),(9,30,20),(10,38,34),(16,53,48),(12,26,208),(8,183,122),(13,193,176),(17,187,174),(18,171,166),(19,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,11,57),(7,33,15),(14,109,106),(15,210,205),(5,25,114),(6,34,228),(4,91,84),(9,9,137),(10,0,134),(16,16,11),(12,168,115),(8,66,10),(13,121,106),(17,224,218),(18,226,225),(19,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,41,7),(7,24,60),(14,30,38),(15,131,144),(5,3,61),(6,141,233),(4,75,98),(9,57,74),(10,85,91),(16,90,95),(12,130,1),(8,67,170),(13,236,28),(17,139,154),(18,151,155),(19,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,49,32),(7,11,71),(14,92,99),(15,69,88),(5,115,141),(6,71,234),(4,107,1),(9,25,60),(10,47,60),(16,45,57),(12,191,112),(8,156,86),(13,125,179),(17,195,221),(18,78,87),(19,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,18,32),(7,63,82),(14,142,14),(15,35,62),(5,50,223),(6,28,83),(4,38,93),(9,131,50),(10,130,12),(16,130,6),(12,127,200),(8,207,20),(13,201,65),(17,10,63),(18,111,127),(19,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,3,32),(7,46,4),(14,18,45),(15,13,53),(5,18,135),(6,135,7),(4,0,71),(9,115,45),(10,47,69),(16,33,57),(12,233,105),(8,112,229),(13,130,5),(17,41,103),(18,8,30),(19,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,55,40),(7,18,80),(14,123,2),(15,97,133),(5,155,206),(6,74,12),(4,107,52),(9,122,60),(10,119,9),(16,108,133),(12,169,102),(8,137,70),(13,132,26),(17,28,105),(18,91,114),(19,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,33,40),(7,37,48),(14,88,121),(15,189,7),(5,228,80),(6,226,18),(4,123,85),(9,24,124),(10,119,13),(16,103,133),(12,201,232),(8,113,146),(13,8,181),(17,199,42),(18,178,205),(19,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,4,23),(7,5,34),(14,13,55),(15,85,141),(5,216,225),(6,96,184),(4,24,134),(9,39,10),(10,8,50),(16,125,21),(12,185,28),(8,194,34),(13,50,237),(17,167,21),(18,231,26),(19,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,41,7),(7,24,60),(14,148,38),(15,112,181),(5,101,164),(6,164,23),(4,15,126),(9,133,105),(10,85,117),(16,61,95),(12,9,97),(8,201,58),(13,137,93),(17,7,108),(18,98,132),(19,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,10,7),(7,74,70),(14,52,98),(15,77,149),(5,38,10),(6,124,107),(4,81,77),(9,95,92),(10,38,84),(16,2,48),(12,199,184),(8,8,238),(13,210,207),(17,74,188),(18,134,174),(19,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,13),(11,5,15),(7,49,64),(14,6,62),(15,158,11),(5,177,72),(6,70,114),(4,55,61),(9,102,112),(10,114,25),(16,83,128),(12,129,180),(8,32,80),(13,212,230),(17,62,191),(18,218,20),(19,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,31,48),(7,77,17),(14,64,114),(15,83,173),(5,130,100),(6,40,117),(4,38,53),(9,37,50),(10,14,70),(16,117,31),(12,101,177),(8,165,232),(13,213,239),(17,173,72),(18,138,185),(19,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,13),(11,46,15),(7,31,68),(14,31,90),(15,132,236),(5,143,231),(6,171,33),(4,15,39),(9,84,105),(10,22,80),(16,122,36),(12,234,90),(8,178,45),(13,141,178),(17,91,228),(18,112,158),(19,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,16,48),(7,61,23),(14,87,143),(15,65,156),(5,96,21),(6,146,35),(4,0,25),(9,18,45),(10,67,115),(16,18,76),(12,206,89),(8,71,206),(13,143,185),(17,209,112),(18,39,83),(19,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,33,40),(7,37,48),(14,59,121),(15,157,36),(5,90,188),(6,11,42),(4,64,113),(9,97,14),(10,119,52),(16,73,133),(12,59,86),(8,3,37),(13,147,233),(17,68,233),(18,122,180),(19,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,9,40),(7,54,12),(14,20,95),(15,14,126),(5,159,68),(6,166,48),(4,75,9),(9,4,74),(10,119,59),(16,66,133),(12,75,215),(8,219,114),(13,25,152),(17,232,169),(18,209,31),(19,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,17,7),(7,42,25),(14,78,8),(15,180,66),(5,42,148),(6,93,53),(4,107,57),(9,116,60),(10,85,15),(16,19,95),(12,123,81),(8,72,24),(13,151,53),(17,39,235),(18,131,198),(19,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,16,48),(7,61,23),(14,56,143),(15,44,188),(5,203,127),(6,172,64),(4,75,59),(9,91,74),(10,67,7),(16,129,76),(12,65,210),(8,205,101),(13,30,235),(17,79,56),(18,224,62),(19,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,44,32),(7,29,8),(14,124,73),(15,178,92),(5,192,28),(6,38,227),(4,118,106),(9,113,99),(10,92,42),(16,8,102),(12,55,7),(8,43,224),(13,81,57),(17,45,34),(18,42,115),(19,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,13),(11,1,15),(7,65,1),(14,76,29),(15,60,228),(5,149,86),(6,13,72),(4,123,135),(9,109,124),(10,22,116),(16,80,36),(12,134,205),(8,25,92),(13,35,61),(17,50,59),(18,230,75),(19,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,9,40),(7,54,12),(14,134,95),(15,229,153),(5,26,173),(6,194,75),(4,15,42),(9,78,105),(10,119,86),(16,35,133),(12,195,73),(8,118,4),(13,160,199),(17,100,122),(18,152,3),(19,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,45,23),(7,72,40),(14,120,81),(15,17,194),(5,154,116),(6,10,161),(4,6,35),(9,38,65),(10,62,17),(16,105,70),(12,17,152),(8,125,28),(13,238,47),(17,171,201),(18,25,110),(19,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,30,23),(7,56,45),(14,146,111),(15,235,176),(5,122,34),(6,110,80),(4,107,10),(9,21,60),(10,105,73),(16,5,116),(12,96,72),(8,27,239),(13,164,232),(17,205,239),(18,156,12),(19,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,8,23),(7,72,10),(14,108,81),(15,82,43),(5,189,150),(6,20,84),(4,123,45),(9,63,124),(10,105,78),(16,1,116),(12,117,198),(8,7,78),(13,40,148),(17,129,178),(18,5,99),(19,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,16,48),(7,61,23),(14,22,143),(15,15,218),(5,71,1),(6,199,87),(4,15,88),(9,34,105),(10,67,44),(16,98,76),(12,173,68),(8,98,228),(13,168,49),(17,177,1),(18,168,33),(19,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,50,48),(7,77,73),(14,132,114),(15,101,75),(5,138,112),(6,102,92),(4,34,121),(9,76,28),(10,67,51),(16,92,76),(12,204,192),(8,77,68),(13,48,204),(17,107,183),(18,15,119),(19,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,6,32),(7,29,66),(14,82,73),(15,224,212),(5,95,170),(6,76,187),(4,38,11),(9,75,50),(10,130,124),(16,13,6),(12,40,139),(8,60,168),(13,10,205),(17,110,207),(18,208,79),(19,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,21,57),(7,67,32),(14,58,49),(15,46,33),(5,110,57),(6,203,101),(4,15,136),(9,128,105),(10,0,131),(16,20,11),(12,159,63),(8,79,216),(13,173,145),(17,17,125),(18,184,64),(19,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,49,32),(7,11,71),(14,107,99),(15,209,199),(5,65,87),(6,178,103),(4,0,124),(9,59,45),(10,47,40),(16,63,57),(12,124,62),(8,210,141),(13,175,154),(17,135,5),(18,103,223),(19,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,0,57),(7,0,83),(14,17,16),(15,123,122),(5,178,174),(6,113,108),(4,34,33),(9,29,28),(10,0,137),(16,12,11),(12,186,182),(8,51,49),(13,56,54),(17,189,69),(18,29,146),(19,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,28,40),(7,54,69),(14,91,95),(15,34,39),(5,168,75),(6,225,31),(4,72,79),(9,47,54),(10,31,35),(16,41,43),(12,167,225),(8,140,185),(13,104,119),(17,156,49),(18,84,206),(19,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,35,23),(7,39,22),(14,126,141),(15,24,48),(5,236,94),(6,1,202),(4,127,27),(9,104,3),(10,62,71),(16,59,70),(12,183,128),(8,196,152),(13,18,94),(17,58,213),(18,227,117),(19,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,49,32),(7,11,71),(14,74,99),(15,175,222),(5,166,197),(6,206,139),(4,75,17),(9,136,74),(10,47,72),(16,32,57),(12,5,165),(8,103,26),(13,70,200),(17,3,196),(18,55,194),(19,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,34,57),(7,16,50),(14,96,136),(15,198,22),(5,117,157),(6,45,145),(4,123,95),(9,12,124),(10,0,43),(16,119,11),(12,69,162),(8,169,17),(13,79,21),(17,220,198),(18,67,212),(19,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,26,57),(7,51,9),(14,34,77),(15,64,125),(5,221,120),(6,94,224),(4,38,14),(9,70,50),(10,98,128),(16,71,109),(12,2,116),(8,237,128),(13,29,234),(17,118,97),(18,9,159),(19,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,41,7),(7,24,60),(14,129,38),(15,223,72),(5,156,222),(6,55,157),(4,123,5),(9,101,124),(10,85,129),(16,44,95),(12,56,154),(8,148,6),(13,84,117),(17,64,83),(18,74,237),(19,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,49,32),(7,11,71),(14,42,99),(15,143,12),(5,36,66),(6,230,163),(4,15,50),(9,72,105),(10,47,102),(16,136,57),(12,99,38),(8,231,164),(13,197,13),(17,114,137),(18,236,164),(19,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,25,32),(7,29,38),(14,3,73),(15,2,106),(5,103,179),(6,144,167),(4,34,80),(9,119,28),(10,47,107),(16,131,57),(12,120,148),(8,212,235),(13,92,171),(17,35,86),(18,82,17),(19,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,12,40),(7,37,75),(14,54,121),(15,202,76),(5,109,209),(6,142,6),(4,55,120),(9,44,112),(10,79,2),(16,17,89),(12,4,106),(8,69,179),(13,41,165),(17,159,223),(18,113,60),(19,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,3,32),(7,46,4),(14,115,45),(15,90,214),(5,175,58),(6,46,174),(4,47,117),(9,22,88),(10,47,111),(16,124,57),(12,145,34),(8,191,74),(13,203,95),(17,203,18),(18,165,106),(19,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,13),(11,39,15),(7,65,30),(14,102,29),(15,114,5),(5,64,6),(6,112,9),(4,38,108),(9,117,50),(10,114,53),(16,60,128),(12,216,103),(8,200,99),(13,44,172),(17,38,104),(18,40,217),(19,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,33,40),(7,37,48),(14,39,121),(15,31,159),(5,144,9),(6,151,180),(4,34,130),(9,68,28),(10,119,66),(16,58,133),(12,110,141),(8,192,220),(13,97,17),(17,121,204),(18,94,49),(19,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,4,23),(7,5,34),(14,112,55),(15,166,68),(5,133,142),(6,19,99),(4,72,43),(9,83,54),(10,8,94),(16,82,21),(12,95,189),(8,31,117),(13,136,85),(17,93,184),(18,150,102),(19,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,41,7),(7,24,60),(14,97,38),(15,200,100),(5,23,83),(6,79,186),(4,64,36),(9,41,14),(10,85,27),(16,7,95),(12,161,27),(8,39,144),(13,208,167),(17,163,23),(18,22,214),(19,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,17,7),(7,42,25),(14,66,8),(15,50,206),(5,91,204),(6,231,192),(4,75,69),(9,81,74),(10,85,36),(16,3,95),(12,190,136),(8,12,214),(13,101,88),(17,96,210),(18,104,69),(19,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,10,7),(7,74,70),(14,149,98),(15,151,74),(5,196,161),(6,37,29),(4,127,125),(9,6,3),(10,38,125),(16,97,48),(12,108,93),(8,94,85),(13,55,51),(17,229,109),(18,61,13),(19,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,1,4),(2,8,1),(11,25,32),(7,29,38),(14,119,73),(15,217,128),(5,214,48),(6,168,196),(4,107,111),(9,55,60),(10,47,132),(16,101,57),(12,238,25),(8,108,135),(13,211,222),(17,142,25),(18,32,229),(19,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,13),(11,5,15),(7,49,64),(14,105,62),(15,6,167),(5,98,234),(6,229,30),(4,99,103),(9,11,20),(10,114,75),(16,34,128),(12,54,92),(8,115,161),(13,59,78),(17,222,111),(18,136,97),(19,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,31,48),(7,77,17),(14,11,114),(15,161,94),(5,52,22),(6,205,32),(4,81,96),(9,79,92),(10,14,112),(16,72,31),(12,31,91),(8,2,76),(13,62,89),(17,99,227),(18,65,24),(19,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,5,4),(2,4,13),(11,46,15),(7,31,68),(14,130,90),(15,226,148),(5,67,146),(6,85,200),(4,64,82),(9,132,14),(10,22,120),(16,75,36),(12,146,23),(8,14,129),(13,215,12),(17,9,146),(18,36,239),(19,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,16,48),(7,61,23),(14,37,143),(15,139,80),(5,19,180),(6,63,201),(4,47,73),(9,64,88),(10,67,24),(16,113,76),(12,114,22),(8,153,44),(13,217,23),(17,126,26),(18,197,161),(19,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,0,4),(2,0,11),(11,53,57),(7,16,21),(14,21,136),(15,215,155),(5,124,165),(6,109,130),(4,118,29),(9,52,99),(10,55,18),(16,94,64),(12,157,171),(8,83,95),(13,146,224),(17,145,75),(18,177,148),(19,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,33,40),(7,37,48),(14,4,121),(15,4,196),(5,14,108),(6,175,208),(4,107,21),(9,8,60),(10,119,97),(16,25,133),(12,226,21),(8,89,119),(13,221,80),(17,225,148),(18,48,18),(19,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,9,40),(7,54,12),(14,116,95),(15,91,55),(5,79,229),(6,81,213),(4,123,58),(9,51,124),(10,119,101),(16,15,133),(12,8,121),(8,63,193),(13,115,226),(17,147,95),(18,128,107),(19,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,3,4),(2,10,9),(11,2,40),(7,2,59),(14,61,33),(15,207,165),(5,183,185),(6,138,51),(4,38,112),(9,111,50),(10,79,61),(16,110,89),(12,166,84),(8,142,56),(13,69,196),(17,47,234),(18,77,66),(19,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,2,4),(2,2,5),(11,17,7),(7,42,25),(14,28,8),(15,25,231),(5,199,73),(6,16,217),(4,15,100),(9,23,105),(10,85,68),(16,114,95),(12,51,15),(8,154,109),(13,225,139),(17,202,151),(18,58,41),(19,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,54,48),(7,61,52),(14,15,143),(15,51,23),(5,84,15),(6,78,56),(4,6,92),(9,118,65),(10,14,133),(16,47,31),(12,109,80),(8,162,138),(13,72,218),(17,36,236),(18,157,145),(19,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,22,23),(7,5,6),(14,70,55),(15,213,186),(5,41,46),(6,54,58),(4,127,83),(9,48,3),(10,62,45),(16,85,70),(12,78,79),(8,47,48),(13,74,227),(17,152,117),(18,81,71),(19,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,6,4),(2,12,3),(11,38,48),(7,44,57),(14,41,27),(15,32,10),(5,54,169),(6,181,220),(4,107,70),(9,96,60),(10,67,56),(16,88,76),(12,212,13),(8,64,107),(13,228,166),(17,70,30),(18,63,51),(19,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,1),(3,7,4),(2,6,7),(11,8,23),(7,72,10),(14,94,81),(15,197,172),(5,11,205),(6,156,221),(4,91,60),(9,32,137),(10,105,93),(16,126,116),(12,178,12),(8,197,18),(13,229,174),(17,182,153),(18,219,210),(19,0,117),(0,0,0)]
] = true := by decide +kernel

private lemma column21 : ∀ r ∈ list21,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 :=
  checkRows21_sound orbitTable_ok col21_ok

set_option maxRecDepth 4096 in
private lemma route21 (q : ℕ) (hq : q % 9450 ∈ ([1370, 2105, 2945, 3365, 3575, 3995, 4835, 5465, 7040, 8195, 8615] : List ℕ)) :
    q % 198450 ∈ list21 ∨ q % 198450 ∈ listSurvA ∨ q % 198450 ∈ listSurvB := by
  have hfin : ∀ r0 ∈ ([1370, 2105, 2945, 3365, 3575, 3995, 4835, 5465, 7040, 8195, 8615] : List ℕ), ∀ j : Fin 21,
      r0 + 9450 * j.val ∈ list21 ∨ r0 + 9450 * j.val ∈ listSurvA ∨ r0 + 9450 * j.val ∈ listSurvB := by decide +kernel
  have h := hfin (q % 9450) hq ⟨(q / 9450) % 21, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 9450 + 9450 * (q / 9450 % 21) = q % 198450 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([1370, 2105, 2945, 3365, 3575, 3995, 4835, 8195, 12395, 12815, 13445, 14915, 16490, 17645, 18065, 21005, 22895, 27095, 33185, 33815, 35390, 36545, 39170, 40745, 41795, 44840, 45995, 49355, 50615, 55445, 60065, 60275, 62165, 64895, 65315, 67520, 69515, 71615, 74345, 74765, 77705, 78545, 79595, 80435, 82640, 86420, 87155, 88415, 89885, 92090, 93245, 93665, 96605, 97445, 98495] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([99335, 99965, 102695, 105320, 106895, 107315, 107945, 109415, 114770, 116345, 116975, 120440, 121595, 124955, 126215, 126425, 126845, 127685, 128315, 131465, 134405, 135875, 136295, 137765, 140495, 143855, 144695, 145115, 145325, 150365, 152570, 154145, 154565, 154775, 155195, 156035, 156665, 159395, 159815, 163595, 164015, 164225, 164645, 165485, 166115, 168845, 172205, 173045, 174935, 175565, 183125, 186590, 192575, 196040, 197195, 197615] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hA hB q _ hq
  have hq' : q % 9450 ∈ ([1370, 2105, 2945, 3365, 3575, 3995, 4835, 5465, 7040, 8195, 8615] : List ℕ) := hq
  have bound : 21 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 21 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route21 q hq' with h | h | h
  · exact witness _ 21 (by decide) (by omega) (lift21 q (column21 _ h))
  · exact hA q h
  · exact hB q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
