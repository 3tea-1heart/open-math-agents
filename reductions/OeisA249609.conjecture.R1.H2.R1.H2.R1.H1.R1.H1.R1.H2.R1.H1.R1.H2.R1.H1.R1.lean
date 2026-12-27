import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 3240*q + 209 on 55 classes mod 198450.
   Unconditionally proves 299/605 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (141 finite column-23 checks) and H2 (165 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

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
private def orb2 : Orbit := (10082827755, 2462814236, [
  (1199,6610140478,1), (7560,6129297056,0), (8759,8443381888,0), (15120,9795779876,1), (16319,193795543,0), (22680,3379434941,0), 
  (23879,2027036953,1), (30240,7045917761,0), (31439,3860278363,1), (37800,629572826,1), (38999,5693519773,0), (45360,4296055646,1), 
  (46559,7526761183,1), (52920,7962538466,0), (54119,9360002593,1), (60480,1546193531,0), (61679,1110416248,0), (68040,5212676351,0), 
  (69239,2943657658,1), (75600,8879159171,1), (76799,4776899068,1), (83160,2462814236,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 249410019706, [
  (119700,66673456081,0), (129719,243721401578,1), (567000,45658924081,0), (611100,129613361956,0), (667800,288881393956,1), (875700,274053706081,0), 
  (910919,302963026328,1), (917219,112207759703,0), (1005419,315924291953,1), (1014300,24644392081,0), (1178100,285148549456,0), (1285200,27098391706,0), 
  (1348200,44380079206,1), (1383419,8483071328,0), (1417500,278961705331,0), (1442700,70302610456,0), (1461600,3629860081,0), (1581300,180179579581,0), 
  (1698419,171449384453,0), (1704719,339980400953,1), (2334719,306626744078,1), (2366219,71422977203,1), (2422919,151056993203,0), (2618219,345510540953,1), 
  (2702700,56650077331,0), (2765700,73931764831,1), (2964719,273273087203,0), (2986200,134417671081,1), (2998800,209731265206,1), (3049200,151699358581,0), 
  (3061800,227012952706,1), (3122219,175113102203,1), (3219300,270217171456,1), (3238200,203544421081,0), (3248219,312156884078,0), (3282300,287498858956,0), 
  (3405719,213996899078,1), (3880800,92388607081,1), (3985319,269540242703,0), (4561200,207173575456,0), (4699800,317050544581,1), (4762800,334332232081,0), 
  (5128200,3422479831,0), (5220119,247281429203,0), (5239019,34301912453,1), (5254200,37985854831,0), (5298300,121940292706,0), (5411700,81190073581,1), 
  (5446919,206531210078,1), (5453219,15775943453,1), (5484719,139858459703,0), (5487300,173785355206,0), (5550300,191067042706,0), (5686319,143556740828,0), 
  (5736719,54659740328,1), (5821200,193521042331,1), (5824919,258376272578,0), (5919419,271337538203,0), (5953500,86098072831,0), (6073200,262647792331,0), 
  (6083219,341708569703,1), (6234419,75017568203,0), (6335219,256509850328,1), (6520500,241633260331,0), (6564600,325587698206,0), (6650219,60189880328,0), 
  (6820319,299091928328,0), (6829200,110741759206,1), (6864419,41663911328,1), (6967800,220618728331,1), (7238700,223072727956,0), (7242419,93508973828,0), 
  (7371000,115649758456,0), (7387319,17573238953,0), (7396200,266276946706,0), (7437719,287962521578,0), (7534800,16867632706,1), (7597800,34149320206,1), 
  (7774200,10680788581,0), (7790519,24969801203,1), (7998419,197199098828,1), (8341200,166215976081,1), (8376419,249044161328,0), (8470919,262005426953,0), 
  (8571719,84211425953,1), (8656200,252624413581,0), (8719200,269906101081,1), (8939700,330392007331,0), (9002700,347673694831,0), (9191700,40232474206,1), 
  (9352919,143453050703,1), (9355500,300736631581,1), (9485219,89741565953,1), (9506700,126640911706,0), (9569700,143922599206,1), (9802800,279722099581,1), 
  (9989219,278630410328,1), (10514700,43861628581,1), (10653300,153738597706,1), (10684800,162379441456,1), (10716300,171020285206,0), (11081700,199396816081,1), 
  (11157300,291992097706,0), (11207700,233960191081,0), (11438219,237845627828,1), (11440800,10473408331,0), (11566800,45036783331,1), (11589419,330440909453,1), 
  (11623500,204304815331,1), (11639819,241543908953,1), (11740619,63749907953,0), (12026700,99335845456,0), (12070800,183290283331,0), (12366900,336371471206,1), 
  (12474000,78321313456,0), (12572219,34094532203,1), (12574800,321543783331,1), (12603719,158177048453,0), (12761219,60017063453,0), (12782700,306716095456,0), 
  (13192200,59760781081,1), (13340819,115560407078,1), (13349700,102964999831,1), (13391219,26663406578,1), (13454219,274828439078,0), (13803300,299250406456,0), 
  (13951919,295186266953,1), (14067900,84404467456,1), (14241719,143314797203,0), (14273219,267397313453,1), (14275800,69576779581,1), (14338800,86858467081,0), 
  (14424419,706311953,1), (14518919,13667577578,1), (14672700,106594154206,0), (14739419,163672625078,1), (14871719,109961140328,0), (14956200,184361747956,0), 
  (14968800,259675342081,1), (15029219,11801155328,1), (15126300,302879560831,1), (15145200,236206810456,1), (15155219,148844937203,0), (15306419,241440218828,0), 
  (15312719,50684952203,1), (15460200,322615247956,0), (15756300,116410152706,0), (15787800,125050996456,0), (16156919,358091609453,1), (16226219,56215092203,1), 
  (16459319,183995889578,0), (16638300,358353777706,1), (17035200,36084869206,0), (17146019,230276248703,0), (17161200,70648244206,0), (17164919,17296731953,0), 
  (17205300,154602682081,1), (17353919,43219263203,0), (17457300,223729432081,0), (17520300,241011119581,1), (17577000,40992868456,0), (17593319,339531077078,1), 
  (17643719,250634076578,1), (17694119,161737076078,0), (17728200,226183431706,1), (17826419,108025591328,0), (17990219,178396622828,1), (18024300,19978336456,0), 
  (18141419,270991904453,1), (18242219,93197903453,0), (18427500,274295649706,1), (18471600,358250087581,0), (18557219,256164216578,0), (18714719,158004231578,0), 
  (18727319,135779981453,1), (18736200,143404148581,1), (18771419,237638247578,0), (18777719,46882980953,0), (18828119,317272263578,0), (18865919,250599513203,0), 
  (18874800,253281117706,0), (19061219,85766777828,1), (19208700,273016804831,0), (19243919,302444575703,0), (19278000,148312147831,0), (19294319,213547575203,0), 
  (19407719,13529324078,1), (19504800,66811709581,0), (19565219,274655622203,1), (19788300,144579303331,0), (20229300,265551115831,0), (20248200,198878365456,1), 
  (20283419,85732214453,0), (20472419,111654745703,1), (20563200,285286802956,1), (20626200,302568490456,1), (20922300,96363395206,0), (21079800,139567613956,1), 
  (21259919,339427386953,0), (22179719,154202260328,1), (22230119,65305259828,1), (22412819,281983057703,0), (22421700,76524017956,0), (22591800,195041830831,0), 
  (22724100,87618861331,0), (23080619,181956650453,1), (23099519,328263416828,0), (23118419,115283900078,0), (23345219,74533680953,1), (23410800,60417485206,0), 
  (23473800,77699172706,0), (23546819,78231962078,0), (23597219,348621244703,1), (23685419,193051493828,0), (23814000,314734798456,1), (23933700,131998234831,0), 
  (24094919,9692789453,1), (24273900,9747577456,1), (24425100,194938140706,0), (24510719,354151384703,1), (24689700,339378484831,1), (24781619,55973148578,1), 
  (24819419,348586681328,1), (24948000,266518890331,1), (25099200,92423170456,0), (25231500,344286484081,0), (25361219,111516492203,1), (25395300,245504358331,0), 
  (25512419,204111773828,1), (25634700,239317514206,0), (25710300,331912795831,0), (25741800,340553639581,0), (25858919,131874320078,0), (26148719,339289133453,0), 
  (26182800,102239168956,1), (26201700,35566418581,0), (26236919,183719382578,1), (26331419,196680648203,0), (26516700,121974856081,0), (26579700,139256543581,1), 
  (26778719,305935476578,0), (26863200,217024137331,1), (26875800,292337731456,1), (26929919,39244475078,1), (26936219,207775491578,0), (27052200,268869199831,0), 
  (27062219,344819273453,1), (27159300,10819042081,0), (27216000,170087074081,1), (27219719,246659288453,0), (27345719,24416787203,1), (27367200,355277637331,0), 
  (27430200,13273041706,1), (27799319,302202632078,1), (28063919,194779662578,1), (28133219,252189428453,1), (28513800,23089040206,0), (28545300,31729883956,1), 
  (29068200,103310633581,1), (29112300,187265071456,1), (29260919,239193599453,1), (29364300,256391821456,1), (29427300,273673508956,1), (29449919,265116130703,0), 
  (29484000,73655257831,0), (29500319,176219130203,0), (29550719,87322129703,0), (29767500,151422851581,1), (30048419,107679957578,0), (30464219,92852269703,1), 
  (30621719,353978567828,1), (30643200,176066537956,1), (30735119,153960316703,0), (30772919,87287566328,0), (30781800,285943507081,0), (30968219,281741114078,0), 
  (31056419,126171363203,0), (31115700,305679194206,1), (31210200,331601725456,1), (31314719,209503660328,1), (31348800,82192411456,1), (31465919,302098941953,0), 
  (31588200,76005567331,0), (31695300,177241692706,0), (32133719,202072534703,0), (32155200,231540754831,1), (32199300,315495192706,0), (32284919,294667816328,1), 
  (32379419,307629081953,1), (32470200,317949192331,0), (32599919,98347846328,1), (32732219,44636361578,1), (32829300,129025784581,0), (32889719,305762659703,0), 
  (33015719,83520158453,1), (33166919,176115440078,0), (33320700,191965690456,1), (33616800,345046878331,1), (33648300,353687722081,1), (33752819,40903517078,1), 
  (33803219,311292799703,1), (34017419,292766830703,0), (34137119,261279596078,0), (34328700,109186407331,0), (35006519,164951469953,0), (35021700,299284969831,0), 
  (35065800,23953124581,0), (35220719,146425500953,0), (35254800,75798187081,0), (35403419,3817015703,0), (35437500,269629594081,0), (35592419,29739546953,1), 
  (35686919,42700812578,1), (36288000,143646092206,1), (36332100,227600530081,0), (36386219,66756921578,1), (36388800,27582278956,0), (36417719,190839437828,0), 
  (36575219,92679452828,0), (36587819,70455202703,1), (36596700,12754591081,1), (36631919,172313468828,0), (36726419,185274734453,1), (36899100,23849434456,0), 
  (37009919,224158531328,0), (37104419,237119796953,0), (37205219,59325795953,1), (37268219,307490828453,1), (37419419,40799826953,1), (37541700,271979903581,0), 
  (37648800,13929745831,1), (37765919,327848656328,0), (37881900,149729246206,1), (38055719,175977186578,1), (38087219,300059702828,1), (38143919,20407435703,0), 
  (38238419,33368701328,0), (38332919,46329966953,1), (38423700,154637245456,0), (38486700,171918932956,0), (38553419,196335014453,1), (38685719,142623529703,0), 
  (38782800,325000120831,0), (38836919,235218811328,1), (38843219,44463544703,1), (38940300,8918056456,1), (38959200,301531589206,1), (39120419,274102608203,1), 
  (39252719,220391123453,0), (39274200,28653743581,1), (39337200,45935431081,0), (39570300,181734931456,0), (39601800,190375775206,1), (39706319,138890685203,1), 
  (39970919,31467715703,1), (40483800,73033117081,0), (40849200,101409647956,1), (40978919,49959121328,0), (41174219,244412669078,1), (41205719,9208902203,1), 
  (41208300,271772523331,1), (41334300,306335898331,0), (41356919,101804183828,0), (41542200,291508210456,1), (41640419,140687980703,1), (41674500,184085240956,1), 
  (41690819,51790980203,1), (41804219,211059012203,0), (41838300,85303115206,0), (42134400,238384303081,1), (42241500,339620428456,1), (42285600,64288583206,0), 
  (42339719,164744089703,1), (42371219,288826605953,1), (42541319,168442370828,0), (42550200,208728927331,1), (42642119,349934652953,1), (42808500,135869332831,0), 
  (42875219,118429167203,1), (42959700,321059896081,1), (42963419,322145699453,1), (43092000,213636926581,0), (43136100,297591364456,0), (43221719,46191713453,1), 
  (43318800,132136488331,0), (43372919,138786995078,1), (43495200,108667956706,0), (43511519,253606526828,0), (43719419,66549541328,0), (44009219,273964354703,1), 
  (44043300,330875894581,1), (44062200,264203144206,0), (44097419,118394603828,1), (44191919,131355869453,0), (44377200,350611581706,0), (44673300,144406486456,0), 
  (44723700,86374579831,1), (44790419,333205979453,0), (44956800,222174080206,0), (45019800,239455767706,1), (45073919,12803493203,1), (45076500,39437516581,0), 
  (45227700,224628079831,1), (45363719,220218306578,1), (45523800,18422984581,0), (45555300,27063828331,0), (45659819,236877853328,1), (45710219,147980852828,1), 
  (46235700,141848796706,1), (46437300,269007453331,0), (46878300,30692982706,0), (46894619,214619039828,0), (46972800,56615513956,1), (47086200,15865294831,1), 
  (47159219,107196070328,1), (47161800,108460576456,1), (47287800,143023951456,0), (47310419,199791351953,1), (47360819,110894351453,0), (47411219,21997350953,0), 
  (47499419,225713883203,1), (47644319,149778148328,1), (47747700,197323013581,0), (47791800,281277451456,0), (48295800,60244668331,1), (48324719,27527490953,1), 
  (48482219,288653789078,1), (48494819,266429538953,1), (48545219,177532538453,0), (48595619,88635537953,0), (48633419,21962787578,0), (48642300,155293949581,1), 
  (48762000,331843669081,1), (48806100,56511823831,1), (48828719,216416335328,1), (48916919,60846584453,1), (49011419,73807850078,0), (49045500,50324979706,0), 
  (49061819,344197132703,0), (49070700,200952167956,1), (49175219,144178881578,1), (49209300,310829137081,0), (49272300,328110824581,0), (49326419,236774163203,1), 
  (49332719,46018896578,0), (49448700,304642292956,1), (49672919,164536709453,1), (49994219,136747755953,1), (50050919,216381771953,0), (50145419,229343037578,0), 
  (50239919,242304303203,1), (50330700,187299634831,1), (50626800,340380822706,0), (50677200,282348916081,0), (50689800,357662510206,0), (50750219,240437880953,0), 
  (50866200,334193978581,0), (50973300,76143820831,1), (51027419,110790661328,0), (51033719,279321677828,0), (51244200,78597820456,0), (51477300,214397320831,0), 
  (51663719,245968020953,0), (51877919,227442051953,0), (51947219,284851817828,0), (52189200,337823132956,0), (52390800,105695506456,0), (52491600,348917976331,0), 
  (52848119,312606207953,0), (52926300,252589850206,0), (53039700,211839631081,1), (53074919,271855988828,0), (53081219,81100722203,0), (53112719,205183238453,0), 
  (53115300,304434912706,1), (53364719,119984519078,0), (53449200,324170599831,1), (53581500,216747630331,1), (53597819,247765316453,1), (53862419,140342346953,0), 
  (53963219,321834629078,1), (54041400,271046692456,1), (54148500,12996534706,0), (54246719,1432142828,0), (54249300,256219004581,1), (54435719,27354674078,1), 
  (54448319,5130423953,0), (54457200,241391316706,1), (54492419,106988690078,0), (54549119,186622706078,0), (54586919,119949955703,0), (54595800,351268285831,1), 
  (54759600,252486160081,1), (54782219,314403503453,0), (54870419,158833752578,1), (54929700,11717689831,0), (54964919,171795018203,0), (54999000,246299315956,0), 
  (55015319,82898017703,0), (55043100,330253753831,1), (55128719,242166049703,0), (55279919,334761331328,1), (55286219,144006064703,0), (55402200,141330346081,0), 
  (55477800,233925627706,1), (55509300,242566471456,0), (55626419,262523877578,0), (55950300,4252000831,1), (56004419,314368940078,1), (56098919,327330205703,1), 
  (56193419,340291471328,1), (56413919,131010235703,0), (56546219,77298750953,1), (56567700,101755281706,0), (56630700,119036969206,1), (56643300,194350563331,0), 
  (56697419,169894032578,1), (56703719,338425049078,0), (56800800,237554782081,1), (56819700,170882031706,1), (56829719,116182547828,0), (56863800,254836469581,1), 
  (56926800,272118157081,0), (56980919,208777829453,1), (56983500,72099905956,0), (57134700,257290469206,1), (57270719,56906359703,0), (57430800,51085373956,0), 
  (57462300,59726217706,1), (57566819,73565906453,1), (57617219,343955189078,1), (57831419,325429220078,1), (57900719,23552702828,0), (58133819,151333500203,0), 
  (58281300,284388155206,1), (58839419,343920625703,0), (58879800,89277903331,1), (58993200,48527684206,1), (59034719,179087890328,1), (59066219,303170406578,1), 
  (59131800,158404653331,1), (59194800,175686340831,1), (59217419,36479405078,1), (59251500,334954372831,0), (59267819,306868687703,0), (59318219,217971687203,1), 
  (59368619,129074686703,1), (59551319,345752484578,0), (59698800,313939840831,0), (59916719,60535514078,1), (60200219,99419310953,1), (60202800,92907057706,0), 
  (60231719,223501827203,0), (60883200,207692026081,0), (60918419,269782186328,0), (60977700,233614557331,0), (60996600,166941806956,0), (61233419,73462216328,0), 
  (61239719,241993232828,0), (61355700,337304682331,1), (61431300,70613680831,0), (61462800,79254524581,1), (61869719,208639575953,0), (61901219,332722092203,1), 
  (61922700,133553586706,1), (61957919,53069825078,1), (61966800,217508024581,0), (62146919,78992356328,0), (62153219,247523372828,0), (62300700,237243711706,0), 
  (62521200,297729617956,1), (62596800,31038616456,0), (62940719,116009730953,1), (63066719,253053512828,1), (63088200,93978522331,1), (63151200,111260209831,0), 
  (63384300,247059710206,0), (63520319,171553074578,0), (64096200,11199239206,0), (64234800,121076208331,0), (64266300,129717052081,1), (64663200,166734426706,1), 
  (64789200,201297801706,0), (64792919,82621510703,1), (64833300,285252239581,0), (64946700,244502020456,0), (64981919,108544041953,0), (64988219,277075058453,1), 
  (65019719,41871291578,1), (65022300,337097302081,0), (65085300,354378989581,1), (65148300,12374393956,1), (65170919,134466573203,1), (65271719,315958855328,1), 
  (65322119,227061854828,1), (65359919,160389104453,1), (65454419,173350370078,1), (65488500,249410019706,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 159066829693, [
  (180119,73366433834,0), (262019,34620890459,1), (283500,194839922818,1), (340200,58280028193,1), (526619,75267419459,0), (592200,169919729443,0), 
  (810119,272797107584,1), (829019,70393983584,1), (1014300,231166029943,1), (1112519,267923671709,1), (1486800,171025757443,0), (1629119,244627956959,1), 
  (1770300,206798850568,1), (1833300,55065634318,1), (1912619,82871361959,1), (2089019,109969047959,0), (2242800,146658578068,1), (2372519,307498736084,1), 
  (2450700,5225247568,0), (2530019,177713262959,1), (2545200,136911706318,0), (2620800,314118129943,0), (2637119,348145265084,0), (2904300,349891223068,1), 
  (2967300,198158006818,1), (3046619,154417548209,1), (3112200,208457892568,0), (3143700,132591284443,0), (3204119,24632075084,1), (3412019,313201692959,1), 
  (3525419,176641798334,1), (3565800,193837584943,1), (3603600,102797655193,1), (3685500,264830757193,0), (3928619,289905978209,1), (3962700,315777171943,1), 
  (3979019,348974786084,1), (4054619,257934856334,0), (4262519,187218191084,0), (4495619,325679071334,1), (4718700,291409992568,0), (4869900,286536556693,1), 
  (4888800,241016591818,1), (5188619,329481042584,0), (5402819,311058763709,1), (5518800,160829561818,0), (5695200,95262839443,1), (5726700,19396231318,1), 
  (6076919,157977575834,0), (6133619,269340770084,0), (6215519,230595226709,0), (6237000,227502312193,0), (6253319,185075261834,1), (6293700,90942417568,1), 
  (6480119,271241755709,0), (6545700,202582118818,1), (6684300,228055326193,0), (6703200,182535361318,1), (6778800,455501818,1), (6782519,266368319834,1), 
  (6820319,220848354959,1), (6829200,238355211943,1), (6967800,263828419318,0), (7144200,198261696943,0), (7440300,203688146818,1), (7582619,81316010084,1), 
  (7723800,239461239943,1), (7866119,278845698209,1), (8042519,305943384209,1), (8120700,2114543818,0), (8149619,117089103209,0), (8196300,179320967443,0), 
  (8404200,37887636943,1), (8420519,210030018584,1), (8483519,14401316084,1), (8498700,169574095693,1), (8561700,17840879443,1), (8574300,346780519318,1), 
  (8590619,184833318209,0), (8637300,195047303068,1), (8716619,152862196334,1), (8788500,190173867193,0), (8857800,23267329318,1), (8920800,230820396193,0), 
  (9065700,241120281943,0), (9176519,18203287334,1), (9252119,286449640709,0), (9365519,149889746084,1), (9412200,125160158818,1), (9519300,226499974318,0), 
  (9557100,135460044568,0), (9639000,297493146568,0), (9743519,53976380459,1), (9762419,210859539584,0), (9838019,119819609834,0), (9882119,126594031334,0), 
  (9938819,237957225584,1), (10008119,94622909459,1), (10121519,317349297959,1), (10514700,344119139443,1), (10546200,268252531318,1), (10672200,324072381943,0), 
  (11583119,233913310709,0), (11787300,153398436193,1), (11803619,267785418209,1), (11907000,224391608443,1), (12030419,353951912084,0), (12150119,269686403834,1), 
  (12206819,21763314959,0), (12247200,123604806943,1), (12474000,295937794693,1), (12499200,235244508193,1), (12685619,43987565084,0), (12736019,103056372959,1), 
  (12773819,57536408084,1), (13019519,300586061084,1), (13097700,230924086318,0), (13252619,79760658209,0), (13393800,236350536193,0), (13536119,277290346334,0), 
  (13608000,79743884068,0), (13740300,120390413068,1), (13916700,54823690693,0), (13996019,142631437334,0), (14074200,34776933193,1), (14149800,211983356818,0), 
  (14336219,92238036584,0), (14374019,46718071709,1), (14452200,202236485068,0), (14527800,20156625568,0), (14544119,21521371334,0), (14590800,227709692443,1), 
  (14657519,244247759834,1), (14742000,222836256568,0), (14953619,187079937584,0), (15000300,319302636193,1), (15019200,273782671318,1), (15130019,214177623584,1), 
  (15283800,355075729318,0), (15319019,345864082334,0), (15365700,157822548193,1), (15472800,259162363693,1), (15724800,11515781818,0), (15869700,21815667568,0), 
  (15961619,290597245709,0), (16008300,47288874943,0), (16037219,199557315959,1), (16075019,154037351084,1), (16175819,272174966834,0), (16499700,300914920693,1), 
  (16625700,356734771318,0), (16776900,351861335443,0), (16906619,230456973209,0), (17133419,316623467084,1), (17309819,343721153084,0), (17425800,226154340568,0), 
  (17536619,70601363834,0), (17587019,129670171709,0), (17602200,160587618193,1), (17633700,84721010068,1), (17740800,186060825568,0), (17983919,190639965209,1), 
  (18144000,292827090943,1), (18160319,217737651209,0), (18200700,156267196318,1), (18387119,303904145084,1), (18639119,239961901334,0), (18670619,142147550084,0), 
  (18736200,303679990693,0), (18973019,137274114209,1), (19206119,275734994459,1), (19256519,334803802334,0), (19271700,91806501943,1), (19347300,269012925568,1), 
  (19489619,113978399459,1), (19693800,153052802443,1), (20027700,67439322568,0), (20153700,123259173193,1), (20233019,176849178584,1), (20327519,242692407959,1), 
  (20481300,52819014943,1), (20623619,185524585709,1), (20674019,244593393584,0), (20827800,296145174943,1), (20953800,351965025568,1), (21064619,253268800709,1), 
  (21159119,319112030084,1), (21272519,182552135459,1), (21426300,291824753068,0), (21464100,200784823318,0), (21546000,3531642193,1), (21669419,243521928959,1), 
  (21678300,44178171193,1), (21745019,152481999209,0), (21789119,159256420709,0), (21823200,54478056943,1), (21879900,277204445443,0), (21961800,79951264318,0), 
  (22028519,350011687334,0), (22123019,56568633584,0), (22138200,14384541943,1), (22314600,308104102693,0), (22412819,306392708084,1), (22421700,50157635068,1), 
  (23013900,61010534818,0), (23049119,198831485084,1), (23086919,153311520209,1), (23379300,258816729943,0), (23540519,325644507959,0), (23555700,193250007568,0), 
  (24076019,99945669209,0), (24340619,140592198209,0), (24381000,1976290318,0), (24544800,326042494318,0), (24624119,338121886334,0), (24643019,135718762334,0), 
  (25004700,296248865068,0), (25300800,301675314943,0), (25443119,309952735709,0), (25647300,185715191818,1), (25903019,175293826709,0), (26010119,345725828834,1), 
  (26056800,277308135568,0), (26132400,95228276068,0), (26243219,124900425959,0), (26264700,135874805068,1), (26281019,79380461084,0), (26293619,183969233834,0), 
  (26359200,267561263818,0), (26451119,54183760709,0), (26564519,276910149209,1), (26627519,81281446709,0), (26718300,121254497443,0), (26781300,328807564318,0), 
  (26907300,25341131818,1), (26926200,339107450068,1), (26957700,263240841943,1), (27018119,89956853834,0), (27037019,246840012959,1), (27112619,155800083209,0), 
  (27144119,57985731959,0), (27417600,233447212693,0), (27499500,36194031568,1), (27604019,282613106084,0), (27622919,80209982084,0), (27631800,76840560568,1), 
  (27679619,191573176334,1), (27742619,355230756959,1), (27793019,55013281709,1), (27799319,107307668084,0), (27982019,186699740459,0), (28309619,31717566959,0), 
  (28406700,6953416318,0), (28532700,62773266943,0), (28683900,57899831068,1), (28702800,12379866193,0), (28813619,263119362584,1), (28967400,93672924193,1), 
  (29216819,17097259334,1), (29332800,291479119318,0), (29494019,162332561084,1), (29509200,225912396943,0), (29540700,150045788818,1), (29647800,251385604318,1), 
  (29664119,137135860709,1), (29947619,334665548834,0), (30010619,139036846334,1), (30029519,295920005459,0), (30067319,250400040584,1), (30107700,221591975068,0), 
  (30294119,336566534459,1), (30359700,333231676318,1), (30498300,358704883693,1), (30592800,131105059318,1), (30634319,286173133709,0), (30880019,169936503584,1), 
  (31163519,8179908584,0), (31396619,146640788834,0), (31680119,344170476959,0), (32060700,188583951943,1), (32140019,209511567959,1), (32218200,168537194443,1), 
  (32247119,20657286959,0), (32312700,300223653193,0), (32518019,113598202334,0), (32581019,277255782959,0), (32671800,153916886818,0), (32734800,2183670568,1), 
  (32860800,58003521193,1), (32879700,12483556318,0), (32911200,295903231318,0), (32971619,285931190084,0), (32990519,83528066084,0), (33066119,351774419459,0), 
  (33097619,253960068209,1), (33144300,93776614318,1), (33179519,215214524834,1), (33226200,255809716318,0), (33333300,357149531818,1), (33453000,68856420943,0), 
  (33557519,119301159209,1), (33652019,185144388584,1), (33696119,191918810084,0), (33746519,250987617959,0), (33752819,303282004334,1), (33868800,145276043068,0), 
  (33935519,23387793584,1), (34030019,89231022959,1), (34036319,141525409334,1), (34045200,79709320693,0), (34221600,14142598318,0), (34263119,227691903209,1), 
  (34328700,115482413818,1), (34360200,39615805693,0), (34502519,59160886709,1), (34656300,45042255568,1), (34956119,231493874459,0), (34993919,185973909584,0), 
  (35170319,213071595584,1), (35286300,324141508693,0), (35462700,258574786318,1), (35494200,182708178193,1), (35601300,284047993693,1), (35721000,355041165943,0), 
  (35901119,171353601959,1), (35964119,335011182584,1), (36004500,31527975943,1), (36020819,87088093709,1), (36061200,254254364443,1), (36247619,173254587584,0), 
  (36451800,32080989943,1), (36470700,345847308193,1), (36499619,109312343834,1), (36546300,163767448693,0), (36587819,122861186834,0), (36596700,42380875693,1), 
  (36833519,6624556709,1), (37066619,145085436959,0), (37132200,189793670068,1), (37207800,7713810568,1), (37422000,210393441568,0), (37491300,43486903693,0), 
  (37633619,180858530084,1), (37730700,185473248193,1), (37963800,342632914318,0), (38171700,201199583818,1), (38200619,216631623209,1), (38341800,150806183068,0), 
  (38358119,86846150084,1), (38471519,309572538584,0), (38484119,54875028209,1), (38534519,113943836084,0), (38556000,353485814068,0), (38625300,186579276193,0), 
  (38814300,90665910568,0), (38833200,45145945693,1), (38944019,279502402334,1), (39019619,188462472584,1), (39051119,90648121334,0), (39097800,126439003693,1), 
  (39246419,274628966459,1), (39286800,30525638068,1), (39511019,315275495459,0), (39529919,112872371459,1), (39605519,21832441709,1), (39649619,28606863209,0), 
  (39700019,87675671084,1), (39740400,15905330443,0), (39822300,177938432443,0), (39851219,264882094709,0), (39889019,219362129834,0), (39998700,112371710068,0), 
  (40273319,175743150584,1), (40313700,72278195068,1), (40456019,255135222959,0), (40590900,123224609818,1), (40947419,22661962709,1), (41123819,49759648709,1), 
  (41401019,194994950459,0), (41571119,169798250084,0), (41854619,8041655084,1), (41917619,171699235709,1), (41936519,328582394834,1), (41958000,64190365318,1), 
  (42266700,39270171943,1), (42405300,64743379318,0), (42499800,196429838068,1), (42503519,5069204834,1), (42865200,34949750068,1), (43020119,341059773209,1), 
  (43085700,222456059443,0), (43303619,179303178209,1), (43444800,76149293068,1), (43870619,215076271334,0), (44047019,242173957334,1), (44103719,353537151584,0), 
  (44125200,233861973193,0), (44154119,53319676334,1), (44219700,6262148818,0), (44282700,213815215693,0), (44295300,183468572443,0), (44311619,282820486334,0), 
  (44358300,31735356193,0), (44425019,146260591709,0), (44437619,250849364459,1), (44641800,67508449318,0), (44818200,1941726943,0), (44878619,318593579459,1), 
  (45051300,159101393068,0), (45133200,321134495068,1), (45240300,63188027443,1), (45360000,134181199693,0), (45464519,151963548584,0), (45492300,174827728693,1), 
  (45603119,224581199459,0), (45842519,56050182959,1), (45937019,121893412334,1), (45952200,145034099443,0), (46226819,12431203709,1), (46235700,180807192568,0), 
  (46409519,91823276084,1), (46544400,155886999193,0), (46827900,191660092318,0), (47054700,4706796943,0), (47077319,245733984959,1), (47193300,30180004318,1), 
  (47304119,331900478834,1), (47354519,31683003584,1), (47369700,323899565068,1), (47401200,248032956943,0), (47628000,61079661568,1), (47808119,204015991334,0), 
  (47890019,165270447959,1), (47927819,119750483084,1), (47968200,319579143193,0), (48154619,205916976959,0), (48358800,97405768693,1), (48377700,51885803818,0), 
  (48438119,44160381959,0), (48453300,229092227443,1), (48494819,155523576209,1), (48642300,133178861818,1), (48740519,39286946084,1), (49024019,236816634209,1), 
  (49039200,255118448818,0), (49257119,15991231334,1), (49461300,316364749318,1), (49540619,213520919459,0), (49717019,240618605459,0), (49795200,230751269443,0), 
  (49946400,225877833568,0), (50000519,78862010459,1), (50078700,266524362568,1), (50095019,144705239834,0), (50248800,216130961818,1), (50311800,64397745568,1), 
  (50441519,146606225459,1), (50463000,59524309693,1), (50532300,251904054943,0), (50595300,100170838693,0), (50721300,155990689318,1), (50851019,312164791709,0), 
  (50926619,221124861959,0), (50958119,123310510709,0), (51004800,191763782443,1), (51418019,347937884834,0), (51445800,207490118068,0), (51512519,54494831084,1), 
  (51590700,217790003818,0), (51682619,29298130709,1), (51796019,252024519209,0), (51896819,10875851834,1), (52220700,137602973818,0), (52363019,287797612334,1), 
  (52627619,328444141334,0), (52781400,224322481693,1), (52854419,55324352084,1), (53039700,320788861318,1), (53257619,168588531959,0), (53308019,227657339834,1), 
  (53323200,356561954443,1), (53478119,202460639459,1), (53581500,93742050943,0), (53843519,1958501084,0), (53865000,129515144068,1), (53881319,315724819334,1), 
  (53921700,352241532568,1), (54108119,42605030084,1), (54148500,165288237193,0), (54331200,84548193193,0), (54391619,240134718209,0), (54406800,261754616818,0), 
  (54457200,140368043818,0), (54595800,165841251193,1), (54694019,235261282334,0), (54772200,100274528818,0), (55282500,308380609693,1), (55351800,141474071818,0), 
  (55748700,263413658818,1), (55874700,319233509443,1), (55899900,258540222943,0), (55954019,274836346709,1), (56010719,26913257834,1), (56032200,299186751943,0), 
  (56111519,145050873584,1), (56189700,279139994443,0), (56202300,248793351193,1), (56218619,315482875709,1), (56344619,283511753834,0), (56395019,342580561709,1), 
  (56628119,121755158834,1), (56674800,188653078693,1), (56785619,351255968834,1), (56911619,319284846959,1), (56958300,224426171818,1), (56993519,280539303584,0), 
  (57267000,199505978443,0), (57371519,184625937959,1), (57466019,250469167334,1), (57510119,257243588834,0), (57560519,316312396709,1), (57844019,154555801709,0), 
  (57859200,210358878193,1), (58077119,293016681959,0), (58133819,45093593084,0), (58174200,170265363193,1), (58300200,226085213818,0), (58316519,124485665459,0), 
  (58470300,175691813068,0), (58581119,165132194459,0), (58807919,251298688334,1), (58993200,353451250693,1), (59100300,95504783068,1), (59211119,5276585084,1), 
  (59276700,29938060693,0), (59431619,39148692584,0), (59535000,126404440318,0), (59658419,125315186459,0), (59715119,236678380709,0), (59797019,197932837334,1), 
  (59818500,162177533443,0), (59875200,25617638818,1), (60127200,137257340068,1), (60265800,162730547443,1), (60345119,76822771334,1), (60360300,294417006193,0), 
  (60401819,188185965584,1), (60410700,173030433193,1), (60549300,198503640568,1), (60647519,71949335459,1), (60880619,210410215709,0), (60931019,269479023584,0), 
  (60946200,320443227568,1), (61021800,138363368068,0), (61236000,341042999068,1), (61544700,316122805693,0), (61853400,291202612318,1), (62014619,281956401959,1), 
  (62065019,341025209834,0), (62080200,104249316943,1), (62143200,311802383818,1), (62155800,281455740568,0), (62172119,152170928834,0), (62285519,15611034209,1), 
  (62298119,120199806959,1), (62370000,124849088443,1), (62502300,165495617443,0), (62628300,221315468068,1), (62678700,99928895068,1), (62758019,344827181084,0), 
  (62865119,155972900084,0), (62947019,117227356709,1), (63325019,21313991084,1), (63352800,272814896818,1), (63400619,289560344459,0), (63419519,87157220459,0), 
  (63463619,93931641959,0), (63497700,283114782568,0), (63589619,61960520084,0), (63703019,284686908584,0), (63803819,43538241209,1), (63812700,243021267568,1), 
  (64087319,241067929334,0), (64096200,278794360693,1), (64127700,202927752568,0), (64253700,258747603193,1), (64404900,253874167318,1), (64423800,208354202443,0), 
  (64534619,1820247584,0), (64723619,133506706334,0), (64915200,102693965068,0), (64937819,115084427459,1), (64946700,26827356943,0), (65053800,128167172443,1), 
  (65215019,260319729209,1), (65261700,346020125068,1), (65368800,88073657443,1), (65488500,159066829693,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1058696914275, 826007988149, [
  (22680,111043838249,0), (45360,454776602624,1), (68040,798509366999,1), (90720,83545217099,1), (113400,427277981474,1), (136080,771010745849,1), 
  (152399,747538006387,1), (158760,56046595949,1), (181440,399779360324,1), (204120,743512124699,1), (226800,28547974799,0), (249480,372280739174,0), 
  (272160,716013503549,1), (294840,1049353649,1), (311159,362557310287,1), (317520,344782118024,0), (340200,688514882399,0), (362880,1032247646774,1), 
  (385560,317283496874,0), (408240,661016261249,1), (430920,1004749025624,1), (453600,289784875724,1), (469919,1036273528462,0), (476280,633517640099,0), 
  (498960,977250404474,0), (521640,262286254574,0), (544320,606019018949,0), (567000,949751783324,1), (589680,234787633424,0), (612360,578520397799,1), 
  (628679,651292832362,1), (635040,922253162174,1), (680400,551021776649,0), (703080,894754541024,0), (725760,179790391124,0), (748440,523523155499,0), 
  (771120,867255919874,1), (787439,266312136262,1), (793800,152291769974,0), (816480,496024534349,0), (839160,839757298724,1), (861840,124793148824,0), 
  (884520,468525913199,1), (907200,812258677574,0), (929880,97294527674,1), (946199,940028354437,0), (952560,441027292049,0), (975240,784760056424,1), 
  (997920,69795906524,1), (1020600,413528670899,0), (1043280,757261435274,0), (1065960,42297285374,0), (1088640,386030049749,0), (1104959,555047658337,1), 
  (1111320,729762814124,0), (1134000,14798664224,1), (1156680,358531428599,1), (1179360,702264192974,1), (1202040,1045996957349,1), (1224720,331032807449,1), 
  (1247400,674765571824,0), (1263719,170066962237,0), (1270080,1018498336199,0), (1292760,303534186299,0), (1315440,647266950674,0), (1338120,990999715049,1), 
  (1360800,276035565149,0), (1383480,619768329524,0), (1406160,963501093899,0), (1422479,843783180412,0), (1428840,248536943999,1), (1451520,592269708374,1), 
  (1474200,936002472749,0), (1496880,221038322849,1), (1519560,564771087224,1), (1542240,908503851599,0), (1564920,193539701699,0), (1581239,458802484312,1), 
  (1587600,537272466074,0), (1610280,881005230449,1), (1632960,166041080549,1), (1655640,509773844924,0), (1678320,853506609299,1), (1701000,138542459399,1), 
  (1723680,482275223774,0), (1739999,73821788212,0), (1746360,826007988149,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 857992309399, [
  (186419,557881845287,1), (696719,569080378787,0), (850500,895320754399,1), (2551500,969977644399,1), (2737919,613874512787,1), (3248219,625073046287,1), 
  (4252500,1044634534399,1), (4268819,647470113287,0), (5103000,4104130024,0), (5289419,669867180287,0), (5799719,681065713787,0), (5953500,41432575024,1), 
  (6820319,703462780787,0), (7330619,714661314287,0), (7654500,116089465024,0), (7840919,725859847787,0), (8351219,737058381287,1), (8505000,153417910024,1), 
  (8861519,748256914787,1), (9355500,190746355024,1), (9371819,759455448287,0), (10206000,228074800024,1), (10392419,781852515287,1), (10902719,793051048787,0), 
  (11056500,265403245024,0), (11907000,302731690024,1), (12757500,340060135024,1), (12943919,837845182787,1), (13454219,849043716287,0), (13608000,377388580024,0), 
  (14458500,414717025024,0), (15309000,452045470024,1), (15495419,893837850287,1), (16005719,905036383787,1), (16159500,489373915024,1), (17010000,526702360024,0), 
  (17026319,927433450787,1), (17860500,564030805024,0), (18046919,949830517787,0), (18557219,961029051287,0), (18711000,601359250024,0), (19561500,638687695024,1), 
  (20412000,676016140024,0), (22129319,1039418785787,1), (22963500,788001475024,1), (23149919,1061815852787,1), (23660219,1073014386287,1), (23814000,825329920024,0), 
  (24664500,862658365024,0), (24680819,17552603912,1), (25191119,28751137412,0), (25515000,899986810024,1), (25701419,39949670912,1), (26211719,51148204412,0), 
  (26365500,937315255024,1), (27216000,974643700024,0), (27232319,73545271412,0), (28066500,1011972145024,1), (28252919,95942338412,0), (28763219,107140871912,0), 
  (28917000,1049300590024,1), (29767500,8770185649,1), (30618000,46098630649,0), (30804419,151935005912,0), (31468500,83427075649,1), (33866219,219126206912,1), 
  (34020000,195412410649,1), (34376519,230324740412,0), (34870500,232740855649,1), (34886819,241523273912,1), (35721000,270069300649,0), (35907419,263920340912,0), 
  (36417719,275118874412,0), (36571500,307397745649,1), (37422000,344726190649,0), (38458919,319913008412,1), (39123000,419383080649,1), (39989819,353508608912,0), 
  (40824000,494039970649,0), (41010419,375905675912,0), (41520719,387104209412,0), (41674500,531368415649,0), (43375500,606025305649,0), (43561919,431898343412,0), 
  (44072219,443096876912,0), (44226000,643353750649,0), (45076500,680682195649,1), (45092819,465493943912,1), (45927000,718010640649,0), (46113419,487891010912,1), 
  (46623719,499089544412,0), (46777500,755339085649,0), (48478500,829995975649,0), (48664919,543883678412,1), (49175219,555082211912,0), (50179500,904652865649,1), 
  (51030000,941981310649,1), (51216419,599876345912,0), (51726719,611074879412,1), (51880500,979309755649,1), (52747319,633471946412,1), (53581500,1053966645649,0), 
  (53767919,655869013412,0), (54278219,667067546912,1), (54432000,13436241274,1), (54788519,678266080412,1), (55282500,50764686274,1), (55298819,689464613912,0), 
  (56133000,88093131274,0), (57834000,162750021274,0), (58870919,767854348412,0), (59381219,779052881912,0), (59535000,237406911274,1), (60401819,801449948912,1), 
  (61236000,312063801274,0), (61422419,823847015912,0), (61932719,835045549412,1), (62086500,349392246274,0), (62443019,846244082912,1), (62937000,386720691274,1), 
  (62953319,857442616412,0), (63973919,879839683412,0), (64994519,902236750412,1), (66339000,536034471274,0), (66525419,935832350912,0), (67035719,947030884412,1), 
  (67189500,573362916274,0), (68890500,648019806274,0), (69076919,991825018412,0), (69587219,1003023551912,1), (69741000,685348251274,0), (70097519,1014222085412,0), 
  (71442000,760005141274,1), (71628419,1047817685912,0), (72292500,797333586274,0), (73143000,834662031274,0), (73993500,871990476274,1), (74179919,25951504037,0), 
  (74690219,37150037537,0), (74844000,909318921274,0), (75694500,946647366274,0), (76545000,983975811274,1), (76731419,81944171537,1), (77241719,93142705037,1), 
  (77395500,1021304256274,0), (78262319,115539772037,1), (79096500,18102296899,0), (79282919,137936839037,0), (79793219,149135372537,1), (79947000,55430741899,0), 
  (80813819,171532439537,1), (81648000,130087631899,1), (81834419,193929506537,1), (82344719,205128040037,0), (82498500,167416076899,1), (83349000,204744521899,1), 
  (84199500,242072966899,1), (84896219,261120707537,1), (85050000,279401411899,0), (86937419,305914841537,1), (87447719,317113375037,1), (87601500,391386746899,1), 
  (87958019,328311908537,1), (88452000,428715191899,1), (89302500,466043636899,1), (89488919,361907509037,0), (89999219,373106042537,0), (90153000,503372081899,0), 
  (91003500,540700526899,1), (91019819,395503109537,1), (91854000,578028971899,1), (92550719,429098710037,0), (93571319,451495777037,1), (94405500,690014306899,0), 
  (94591919,473892844037,0), (95102219,485091377537,0), (95256000,727342751899,1), (96122819,507488444537,0), (96633119,518686978037,0), (96957000,801999641899,1), 
  (97143419,529885511537,1), (97653719,541084045037,1), (97807500,839328086899,1), (98164019,552282578537,0), (98674319,563481112037,0), (99508500,913984976899,0), 
  (99694919,585878179037,1), (100205219,597076712537,1), (100359000,951313421899,1), (100715519,608275246037,0), (101209500,988641866899,1), (102060000,1025970311899,1), 
  (102246419,641870846537,0), (102756719,653069380037,1), (102910500,1063298756899,1), (104611500,60096797524,0), (104797919,697863514037,0), (105308219,709062047537,0), 
  (105462000,97425242524,0), (106312500,134753687524,0), (107163000,172082132524,0), (107349419,753856181537,0), (107859719,765054715037,1), (108013500,209410577524,0), 
  (108864000,246739022524,0), (108880319,787451782037,1), (109714500,284067467524,1), (110411219,821047382537,0), (112266000,396052802524,0), (112452419,865841516537,1), 
  (112962719,877040050037,1), (113116500,433381247524,1), (113967000,470709692524,0), (114817500,508038137524,0), (115003919,921834184037,0), (115514219,933032717537,1), 
  (115668000,545366582524,1), (116518500,582695027524,1), (117369000,620023472524,1), (117555419,977826851537,1), (118065719,989025385037,0), (118219500,657351917524,0), 
  (118576019,1000223918537,0), (119920500,732008807524,1), (120106919,1033819519037,1), (120617219,1045018052537,1), (120771000,769337252524,1), (122472000,843994142524,0), 
  (122658419,11953337162,1), (123168719,23151870662,0), (123322500,881322587524,1), (124173000,918651032524,1), (124699619,56747471162,1), (125023500,955979477524,0), 
  (125209919,67946004662,0), (125720219,79144538162,0), (125874000,993307922524,0), (126230519,90343071662,0), (127575000,1067964812524,1), (127761419,123938672162,0), 
  (129292319,157534272662,0), (130126500,102091298149,1), (130312919,179931339662,0), (130823219,191129873162,0), (130977000,139419743149,1), (132354119,224725473662,1), 
  (132678000,214076633149,0), (132864419,235924007162,0), (133374719,247122540662,0), (133528500,251405078149,1), (135229500,326061968149,1), (135415919,291916674662,1), 
  (135926219,303115208162,0), (136080000,363390413149,1), (136436519,314313741662,1), (136930500,400718858149,1), (137781000,438047303149,1), (137967419,347909342162,1), 
  (138477719,359107875662,1), (138631500,475375748149,1), (140332500,550032638149,1), (140518919,403902009662,1), (141029219,415100543162,0), (141183000,587361083149,1), 
  (142033500,624689528149,0), (142560119,448696143662,1), (142884000,662017973149,1), (143070419,459894677162,0), (143580719,471093210662,1), (143734500,699346418149,1), 
  (144585000,736674863149,0), (146286000,811331753149,0), (147136500,848660198149,0), (147152819,549482945162,0), (148173419,571880012162,1), (148683719,583078545662,1), 
  (148837500,923317088149,0), (150538500,997973978149,0), (150724919,627872679662,1), (151235219,639071213162,0), (151389000,1035302423149,1), (152255819,661468280162,1), 
  (153090000,32100463774,0), (153276419,683865347162,0), (153786719,695063880662,1), (153940500,69428908774,0), (154297019,706262414162,0), (154791000,106757353774,0), 
  (155641500,144085798774,0), (155827919,739858014662,1), (156338219,751056548162,1), (156492000,181414243774,1), (158193000,256071133774,0), (158379419,795850682162,0), 
  (158889719,807049215662,0), (159043500,293399578774,0), (159894000,330728023774,1), (159910319,829446282662,1), (160744500,368056468774,1), (160930919,851843349662,0), 
  (161595000,405384913774,1), (162445500,442713358774,1), (163296000,480041803774,0), (163992719,919034550662,0), (164146500,517370248774,0), (164997000,554698693774,1), 
  (165013319,941431617662,1), (166033919,963828684662,0), (166544219,975027218162,1), (166698000,629355583774,0), (167548500,666684028774,1), (168399000,704012473774,0), 
  (168585419,1019821352162,0), (169095719,1031019885662,0), (169249500,741340918774,0), (169606019,1042218419162,1), (170116319,1053416952662,1), (170950500,815997808774,1), 
  (171136919,1075814019662,0), (171801000,853326253774,0), (173502000,927983143774,0), (173688419,53947837787,0), (174198719,65146371287,1), (174352500,965311588774,0), 
  (175203000,1002640033774,1), (176053500,1039968478774,0), (176239919,109940505287,1), (176750219,121139038787,0), (176904000,1077296923774,0), (177260519,132337572287,1), 
  (178605000,74094964399,1), (178791419,165933172787,0), (179301719,177131706287,1), (179455500,111423409399,1), (181156500,186080299399,1), (181342919,221925840287,0), 
  (181853219,233124373787,0), (182007000,223408744399,0), (183708000,298065634399,1), (183894419,277918507787,1), (184404719,289117041287,0), (185425319,311514108287,1), 
  (186259500,410050969399,1), (186956219,345109708787,0), (187110000,447379414399,0), (187976819,367506775787,0), (188811000,522036304399,1), (188997419,389903842787,0), 
  (189507719,401102376287,0), (189661500,559364749399,0), (190018019,412300909787,1), (190512000,596693194399,1), (191362500,634021639399,0), (191548919,445896510287,0), 
  (192059219,457095043787,1), (192213000,671350084399,1), (193914000,746006974399,0), (194610719,513087711287,1), (194764500,783335419399,0), (195615000,820663864399,0), 
  (195631319,535484778287,1), (196465500,857992309399,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 2018862479026, [
  (526619,1348960144613,0), (1587600,1742320915651,1), (2794619,1921329634613,0), (3572100,588249824401,0), (6196619,2779883869613,0), (6820319,2937285479363,0), 
  (8294519,75749099738,0), (11413019,862757148488,0), (12303900,684059499901,1), (13000619,1263415791488,1), (13494600,1285047464401,1), (13681019,1435126638488,1), 
  (14701619,1692692908988,0), (16402619,2121970026488,0), (17066700,3088011357901,0), (17463600,2210481830026,0), (17933519,2508319432238,1), (18257400,455422774276,1), 
  (19448100,1056410738776,1), (19804619,2980524261488,0), (20241900,2534928231151,1), (21432600,3135916195651,0), (23603519,705666609113,0), (23887019,777212795363,0), 
  (24210900,226786048651,0), (26041619,1320963810863,1), (29273519,2136590334113,0), (30164400,3231725871151,0), (31355100,599137287526,0), (31371419,2666032112363,0), 
  (32732219,3009453806363,0), (34886819,319628273738,1), (35721000,647042125276,0), (38102400,1849018054276,0), (39293100,2450006018776,1), (42071400,2774452419901,0), 
  (45489719,2995455639488,1), (47020619,148228497113,0), (49005119,649051800863,1), (50195819,949545783113,0), (50406300,514215075151,1), (51670019,1321585951613,0), 
  (52787700,1716191004151,1), (53184600,838661476276,0), (53978400,2317178968651,0), (55962900,1163107877401,0), (57153600,1764095841901,0), (59211119,3224714505863,1), 
  (59608019,91302618488,1), (59778119,134230330238,0), (60401819,291631939988,1), (61876019,663672108488,1), (62953319,935547616238,1), (64994519,1450680157238,1), 
  (65885400,1859905517401,1), (66979019,1951503460988,1), (67076100,2460893481901,1), (67262519,2023049647238,0), (68056319,2223378968738,1), (68283119,2280615917738,1), 
  (70648200,1030280827276,1), (71045100,152751299401,0), (71515019,3096242440988,1), (71838900,1631268791776,1), (72649019,148850637863,1), (73029600,2232256756276,1), 
  (73159319,277633773113,1), (73823400,477197700526,0), (75087119,764147839613,1), (76618019,1150497245363,1), (77792400,1402632066151,1), (82288019,2581420970363,0), 
  (82855019,2724513342863,1), (83592119,2910533427113,0), (83745900,1173995340526,0), (84726119,3196718172113,0), (84936600,1774983305026,0), (88468319,907551282488,0), 
  (88905600,2700417670651,1), (89302500,1822888142776,0), (89375519,1136499078488,1), (89545619,1179426790238,0), (91683900,3024864071776,0), (92380619,1894888652738,0), 
  (93968219,2295547295738,1), (97597019,3211338479738,1), (101452619,950790064613,1), (101606400,488085163651,1), (102586619,1236974809613,1), (103777319,1537468791863,1), 
  (103987800,1690061092651,1), (105251519,1909508960363,0), (106766100,2014507493776,1), (107163000,1136977965901,1), (107559900,259448438026,1), (107689619,2524806162113,0), 
  (108750600,860436402526,1), (109544400,2338953894901,1), (109787519,3054247940363,1), (113189519,679225627238,0), (115457519,1251595117238,1), (116534819,1523470624988,0), 
  (118576019,2038603165988,0), (119466900,3035751534901,1), (120163619,2439261808988,0), (120560519,2539426469738,1), (120844019,2610972655988,0), (121864619,2868538926488,0), 
  (123679019,92857970363,1), (124586219,321805766363,1), (124626600,1328597316901,1), (125420400,2807114809276,1), (125663519,593681274113,0), (126230519,736773646613,1), 
  (126611100,174526225651,0), (126967619,922793730863,0), (127404900,1653043718026,1), (128595600,2254031682526,0), (128668619,1352070848363,1), (130199519,1738420254113,1), 
  (130766519,1881512626613,0), (131373900,2578478083651,0), (132751019,2382335930363,1), (137327400,2349841358026,1), (138518100,2950829322526,0), (139895219,951723275738,1), 
  (140972519,1223598783488,0), (142487100,642687140026,0), (142884000,2998734160276,0), (145962119,2482811661488,1), (146359019,2582976322238,1), (146456100,1568121505651,1), 
  (149234400,1892567906776,0), (149931119,250881720863,1), (151178519,565684940363,1), (152652719,937725108863,1), (155187900,1663931181151,0), (156378600,2264919145651,0), 
  (156848519,1996608665363,0), (157358819,2125391800613,0), (157569300,2865907110151,1), (160347600,3190353511276,0), (160744500,2312823983401,1), (161141400,1435294455526,0), 
  (162332100,2036282420026,0), (163369019,408594400988,0), (164316600,882211328776,1), (166374119,1166983975238,0), (166941119,1310076347738,1), (167054519,1338694822238,1), 
  (167564819,1467477957488,1), (169039019,1839518125988,0), (172157519,2626526174738,1), (173048400,978021004276,1), (173745119,3027184817738,0), (174142019,3127349478488,1), 
  (174239100,1579008968776,1), (175219319,165648438113,0), (177811200,148396314151,1), (178208100,2504443334401,0), (178605000,1626913806526,0), (178678019,1038511910363,0), 
  (179001900,749384278651,1), (179812019,1324696655363,1), (180192600,1350372243151,1), (180322319,1453479790613,0), (180549119,1510716739613,0), (180986400,2828889735526,1), 
  (182177100,196301151901,1), (182250119,1939993857113,0), (184631519,2540981821613,1), (184955400,520747553026,0), (186786119,3084732837113,1), (190908900,292110827401,1), 
  (191889119,1138987641488,0), (192099600,893098791901,0), (193476719,1539646284488,1), (195631319,2083397299988,0), (196068600,1818533157526,0), (196465500,941003629651,1), 
  (199543619,3070734670238,0), (199657019,3099353144738,1), (200037600,2743967523151,1), (201811619,409527612113,0), (202815900,3068413924276,1), (203512619,838804729613,0), 
  (209749619,2412820827113,1), (210940319,2713314809363,0), (212414519,3085354977863,0), (214326000,255093452776,0), (214722900,2611140473026,1), (214852619,467075631488,0), 
  (217120619,1039445121488,1), (220352519,1855071644738,0), (220522619,1897999356488,0), (221146319,2055400966238,1), (227326619,381531278363,1), (227723519,481695939113,1), 
  (227820600,2754854986276,0), (228007019,553242125363,0), (229027619,810808395863,1), (230728619,1240085513363,0), (231749219,1497651783863,1), (231789600,446712803776,1), 
  (232583400,1925230296151,1), (232826519,1769527291613,1), (233903819,2041402799363,1), (234130619,2098639748363,1), (234567900,771159204901,0), (235758600,1372147169401,0), 
  (237362519,2914266271613,1), (237929519,3057358644113,0), (238213019,3128904830363,1), (238536900,1696593570526,1), (239914019,324605399738,0), (243032519,1111613448488,1), 
  (244336619,1440725905238,1), (245681100,2068944809401,0), (245697419,1784147599238,0), (248135519,2399444800988,0), (249212819,2671320308738,1), (249650100,2994379175026,0), 
  (250047000,2116849647151,0), (252428400,85249028026,1), (253125119,425081130863,1), (253238519,453699605363,0), (253522019,525245791613,1), (255393119,997450620863,1), 
  (256397400,1010683393651,0), (257094119,1426727738363,0), (258341519,1741530957863,0), (261346619,2499920532113,1), (262197119,2714559090863,1), (264521819,67661269988,1), 
  (267510600,2308468998151,0), (268304400,553409942401,0), (268434119,1054998640238,0), (269495100,1154397906901,1), (270702119,1627368130238,1), (271479600,326815651,1), 
  (274217519,2514540839738,0), (274727819,2643323974988,0), (279320519,568795644113,0), (280211400,96136491151,1), (280908119,969454287113,0), (281305019,1069618947863,1), 
  (282382319,1341494455613,1), (282609119,1398731404613,0), (284310119,1828008522113,0), (284423519,1856626996613,0), (284974200,2500088349151,0), (285330719,2085574792613,1), 
  (285371100,1622558821276,0), (285841019,2214357927863,1), (286164900,3101076313651,1), (286408019,2357450300363,0), (286975019,2500542672863,0), (287355600,468487730026,1), 
  (287485319,2629325808113,0), (287712119,2686562757113,0), (288149400,1947005222401,0), (289340100,2547993186901,1), (290944019,268612732238,0), (292118400,2872439588026,0), 
  (298071900,2643802862401,0), (299262600,11214278776,1), (302794319,25666769363,0), (303231600,936648644401,0), (303628500,59119116526,0), (303701519,254614565363,0), 
  (306009900,1261095045526,0), (306706619,1013004139613,1), (307200600,1862083010026,1), (308294219,1413662782613,0), (308974619,1585373629613,1), (309978900,2186529411151,0), 
  (311923019,2329453966613,1), (313397219,2701494135113,1), (314928119,3087843540863,1), (315932400,1957892685526,1), (317593019,526801143488,0), (318103319,655584278738,0), 
  (321092100,250738467526,0), (321489000,2606785487776,1), (321885900,1729255959901,1), (322015619,1642921648988,1), (323076600,2330243924401,1), (324113519,2172363427238,0), 
  (324283619,2215291138988,0), (325061100,1176172833151,1), (327685619,3073845373988,1), (327799019,3102463848488,0), (329896919,398329078613,1), (333792900,1271982508651,1), 
  (334489619,1557377295863,0), (334886519,1657541956613,1), (334983600,1872970473151,1), (335170019,1729088142863,1), (336190619,1986654413363,1), (338005019,2444550005363,0), 
  (338912219,2673497801363,0), (338952600,2798404838776,0), (339746400,1043345783026,0), (339989519,2945373309113,1), (340556519,3088465681613,1), (341066819,3217248816863,0), 
  (341293619,40909217738,1), (341730900,3122851239901,0), (342921600,490262656276,0), (345699900,814709057401,0), (347530619,1614925315238,1), (352633619,2902756667738,0), 
  (352844100,1187060296276,1), (352860419,2959993616738,1), (355298519,341714270363,0), (356813100,2112494661901,1), (357210000,1234965134026,0), (357453119,885465285863,0), 
  (359591400,2436941063026,1), (360288119,1600927148363,0), (360782100,3037929027526,0), (363560400,128798880526,1), (368509619,442190001488,1), (369360119,656828560238,1), 
  (369513900,3133738703026,0), (370494119,943013305238,0), (371174519,1114724152238,1), (374276700,2304114012901,1), (374673600,1426584485026,1), (375070500,549054957151,0), 
  (375467400,2905101977401,1), (375597119,2230844657738,1), (376658100,272513393776,1), (377695019,2760286435988,0), (377865119,2803214147738,0), (380700119,285099462113,1), 
  (383478419,986252087363,0), (386483519,1744641661613,1), (387374400,2447828526151,0), (388468019,2245464965363,0), (388751519,2317011151613,1), (392137200,1618203836026,0), 
  (392493719,27844261988,0), (392534100,740674308151,1), (392931000,3096721328401,0), (394138019,442812142238,1), (394518600,2820179765026,1), (395312400,1065120709276,0), 
  (396503100,1666108673776,0), (396576119,1058109343988,1), (398107019,1444458749738,0), (399281400,1990555074901,0), (400658519,2088374425988,0), (403777019,2875382474738,0), 
  (404344019,3018474847238,0), (405081119,3204494931488,1), (405234900,1761918349276,0), (406215119,257103128363,0), (406425600,2362906313776,0), (408880019,929637279113,1), 
  (411034619,1473388294613,1), (413172900,379210532401,0), (413869619,2188850157113,0), (414266519,2289014817863,1), (416137619,2761219647113,1), (417141900,1304644898026,1), 
  (417838619,3190496764613,1), (420560219,643763604488,1), (422091119,1030113010238,0), (422941619,1244751568988,0), (423095400,1076008172401,1), (425266319,1831430296238,1), 
  (427858200,246383482276,0), (428652000,1724900974651,1), (429048900,847371446776,1), (429178619,2818767666488,1), (430239600,1448359411276,0), (432224100,294288320026,1), 
  (434281619,873022470863,0), (434678519,973187131613,0), (440955900,390097995526,1), (441652619,2733223313363,1), (442333019,2904934160363,1), (445054619,358201000238,0), 
  (445168019,386819474738,1), (445718700,2794049853526,0), (446115600,1916520325651,1), (447719519,1030735150988,1), (448100100,762449234401,1), (448456619,1216755235238,0), 
  (448893900,2240966726776,0), (450084600,2841954691276,0), (450157619,1646032352738,0), (451688519,2032381758488,0), (452539019,2247020317238,1), (454240019,2676297434738,0), 
  (457358519,229728935363,0), (457925519,372821307863,0), (458816400,2937764366776,1), (460007100,305175783151,0), (461384219,1245684780113,0), (462461519,1517560287863,0), 
  (463538819,1789435795613,0), (463976100,1230610148776,1), (464373000,353080620901,0), (464616119,2061311303363,1), (467945100,2156044514401,1), (470723400,2480490915526,1), 
  (475672619,1618036018988,1), (476523119,1832674577738,1), (478337519,2290570169738,0), (481836600,544699971901,1), (482233500,2900746992151,0), (482630400,2023217464276,0), 
  (482760119,173114127113,1), (483821100,2624205428776,1), (484614900,869146373026,0), (484858019,702555905363,1), (485028119,745483617113,1), (488430119,1604037852113,1), 
  (488543519,1632656326613,0), (493646519,2920487679113,1), (494537400,1565944013026,1), (495234119,87569773988,1), (495631019,187734434738,1), (495728100,2166931977526,1), 
  (495914519,259280620988,0), (498636119,946124008988,1), (498749519,974742483488,0), (499300200,736319322901,1), (499656719,1203690279488,1), (499697100,3092366343151,0), 
  (500094000,2214836815276,0), (500490900,1337307287401,0), (500734019,1475565787238,0), (501301019,1618658159738,1), (502038119,1804678243988,0), (502475400,183236196151,1), 
  (503666100,784224160651,1), (505270019,2620304767238,0), (506120519,2834943325988,0), (506444400,1108670561776,1), (507821519,30643895363,0), (508275119,145117793363,1), 
  (512244119,1146764400863,0), (512397900,880033836151,1), (513378119,1432949145863,1), (513588600,1481021800651,0), (516043019,2105483296613,0), (517557600,2406456166276,1), 
  (517954500,1528926638401,0), (518197619,2649234312113,1), (520335900,2730902567401,0), (521146019,159738100988,1), (521429519,231284287238,1), (523300619,703489116488,1), 
  (524304900,422760384901,1), (526249019,1447569453488,1), (530258400,194123659276,0), (531919019,2878493178488,1), (532639800,1396099588276,1), (535418100,1720545989401,1), 
  (535815000,843016461526,0), (537402600,566474898151,1), (538196400,2044992390526,1), (538609619,1333406625863,0), (542011619,2191960860863,0), (542635319,2349362470613,1), 
  (544109519,2721402639113,1), (545186819,2993278146863,0), (547228019,274834139738,1), (548118900,2741790030526,1), (549309600,109201446901,0), (550289819,1047532951238,1), 
  (550516619,1104769900238,0), (552331019,1562665492238,1), (552881700,1912165340401,0), (553278600,1034635812526,0), (553748519,1920396423488,0), (554072400,2513153304901,0), 
  (554882519,2206581168488,1), (555263100,3114141269401,1), (555619619,2392601252738,1), (556056900,1359082213651,0), (557247600,1960070178151,0), (559702019,189289786613,0), 
  (560025900,2284516579276,0), (561403019,618566904113,0), (564521519,1405574952863,0), (565825619,1734687409613,1), (565979400,2055879853651,1), (566959619,2020872154613,0), 
  (567170100,2656867818151,1), (567186419,2078109103613,0), (570701819,2965281813113,1), (571139100,348725635651,0), (571536000,2704772655901,1), (573917400,673172036776,1), 
  (574614119,719042635238,1), (575011019,819207295988,0), (576882119,1291412125238,0), (578583119,1720689242738,0), (579830519,2035492462238,0), (582835619,2793882036488,1), 
  (583686119,3008520595238,1), (584820119,61128792113,0), (585030600,1970957641276,1), (586221300,2571945605776,0), (588602700,540344986651,1), (588999600,2896392006901,1), 
  (589396500,2018862479026,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 2080593973474, [
  (73019,513991414637,0), (680400,108718866349,1), (2664900,555104854474,0), (4042019,3116095101512,1), (6123600,501600749974,0), (6820319,1380633479387,1), 
  (6917400,1973585764474,0), (7614119,3194484836012,1), (8618400,1894262818849,1), (9242100,3050822473099,0), (10206000,1604656299724,0), (10829700,2761215953974,1), 
  (10886400,2866357740724,0), (11583119,2563011974762,1), (13721400,1656293981974,0), (13964519,1537412948387,1), (14912100,630694955599,1), (15949019,1221676517762,1), 
  (17933519,905940087137,0), (18540900,892616211349,1), (19521119,1300066252262,1), (25474619,352856960387,1), (25515000,890749789099,0), (27102600,601143269974,1), 
  (29046719,431246694887,1), (29443619,2954960647262,0), (29880900,2519514272599,0), (30561300,547639165474,0), (31428119,2639224216637,1), (31922100,3071042047474,0), 
  (35794019,1297888759637,1), (37381619,1692014924762,1), (39763019,666415898387,0), (41844600,2069395439974,0), (42144419,2874393420137,1), (42411600,3120813307474,1), 
  (43488900,1884930707599,1), (46890900,1726284816349,0), (47304119,113332771637,0), (47514600,2882844470599,0), (48081600,700685789974,1), (49158900,2698379738224,1), 
  (49288619,3031172889137,1), (49685519,2321310293387,0), (51670019,2005573862762,1), (52050600,1593457766224,1), (53581500,1198709460349,0), (53654519,1689837432137,0), 
  (55395900,1329670088224,1), (56246400,2906796889474,0), (57437100,1881197863099,1), (57720600,2406906796849,1), (59705100,2853292784974,0), (60498900,1091701251349,0), 
  (61179300,2353402692349,0), (61195619,1136754305387,1), (63787500,722771786599,1), (64767719,1215144039887,0), (64808100,2615323948099,0), (65164619,505281444137,1), 
  (67302900,774409468849,1), (69530519,2397522535262,1), (71515019,2081786104637,1), (73102619,2475912269762,0), (73256400,2113567433224,0), (77225400,3006339409474,1), 
  (78262319,2948428169387,1), (79056119,1528702977887,1), (79096500,8865275974,1), (80684100,2952835304974,1), (81761400,1716952705099,0), (83025119,897230116637,1), 
  (83462400,1637629759474,0), (85009619,581493686012,0), (85406519,3105207638387,1), (85787100,2714866468099,1), (89375519,2473734777137,1), (90266400,1320337976974,1), 
  (90890100,2476897631224,1), (90963119,2867860942262,0), (93344519,1842261915887,1), (95426100,1187510926849,0), (99508500,2290566476599,1), (100812600,1475251023724,0), 
  (102683700,1711353438349,1), (102740400,1816495225099,0), (102870119,973442358512,0), (103267019,263579762762,1), (104611500,2052597639724,0), (105632100,711573253099,1), 
  (106766100,2814408988099,1), (107236019,2865683449637,1), (107843400,1578526388224,1), (108183600,2209377108724,0), (108823619,26233066637,0), (108977400,447785575099,1), 
  (111018600,999313349974,1), (111205019,2234210588387,1), (113286600,1971408271849,0), (113983319,498748966262,1), (114760800,1471518179224,0), (114777119,2312600322887,0), 
  (115781400,130493792599,0), (118049400,1102588714474,1), (118746119,1681127461637,1), (121127519,655528435262,1), (125703900,2362423733224,0), (126684119,418181739137,1), 
  (129065519,2626159260887,0), (131843819,890697638762,1), (132637619,2704548995387,0), (132678000,2360557310974,0), (136606619,2073076134137,1), (137043900,755745246349,1), 
  (138591119,1757339703512,0), (139085100,1307273021224,1), (142146900,517776409474,1), (142957019,416004246512,1), (143507700,3041179291474,0), (143847900,438453463849,0), 
  (144471600,1595013118099,1), (144544619,810130411637,0), (146926019,3018107933387,0), (147987000,1646650800349,0), (150651900,121161681349,0), (151218900,1172579548849,1), 
  (152693100,672689456224,1), (153090000,1408681963474,1), (154053900,3196092338224,0), (154467119,2465024806637,0), (155244600,2170493311849,0), (156321900,934610711974,1), 
  (156451619,2149288376012,0), (156848519,1439425780262,1), (158833019,1123689349637,0), (159213600,3063265288099,0), (160347600,1932524474974,0), (160744500,2668516982224,0), 
  (160817519,807952919012,0), (162405119,1202079084137,1), (163409400,1143027863224,0), (164600100,117428836849,1), (164786519,176480057762,0), (164883600,643137770599,1), 
  (166868100,1089523758724,0), (167564819,1674594983762,1), (167661900,2561508773224,0), (168358619,254869792262,0), (169986600,405168933724,1), (170950500,2192579308474,0), 
  (171574200,115562414599,0), (171630900,220704201349,1), (171930719,333259526762,1), (171971100,851554921849,0), (174465900,2244216990724,0), (174709019,1831374452762,1), 
  (176693519,1515638022137,1), (178678019,1199901591512,0), (180192600,3162807808099,0), (180265619,1594027756637,1), (180419400,349798406974,0), (184388400,1242570383224,0), 
  (185425319,2066543656262,1), (186219119,646818464762,1), (186259500,1478672797849,0), (187847100,1189066278724,0), (190188119,15345603512,0), (190625400,3107437281349,1), 
  (191305800,1135562174224,0), (192172619,2933185721012,1), (192569519,2223323125262,1), (194027400,2948791390099,0), (195728400,2869468444474,1), (196538519,1591850264012,1), 
  (197089200,2159294778349,0), (197429400,2790145498849,0), (198126119,1985976429137,1), (200507519,960377402762,1), (202192200,1921325941474,0), (202589100,2657318448724,1), 
  (203285819,2458492328762,1), (204800400,290695035724,0), (206274600,3024381491224,1), (207635400,2314207825099,0), (208048619,407294276012,1), (208826100,1288608798724,0), 
  (209846700,3181160960224,0), (209903400,52726198849,1), (210033119,91557845387,1), (210430019,2615271797762,1), (211774500,288828613474,0), (212795100,2181380774974,1), 
  (213362100,3232798642474,0), (214326000,1786632469099,1), (214399019,1983798936512,0), (215346600,445608082474,1), (215986619,2377925101637,1), (216140400,1917593096974,1), 
  (218181600,2469120871849,0), (218465100,2994829805599,1), (221146319,2850441001262,1), (221940119,1430715809762,0), (225212400,2572396236349,0), (225512219,1509105544262,1), 
  (225836100,495379342474,1), (225909119,799242948512,0), (230275019,2691484039637,0), (232259519,2375747609012,1), (232866900,598654706974,0), (235758600,2727309283099,0), 
  (239006819,8813125637,1), (239800619,1822664482262,1), (242505900,2304875713849,1), (243769619,1191191621012,1), (245754119,875455190387,0), (246151019,165592594637,0), 
  (246248100,2777080543099,1), (246531600,69212928724,1), (247608900,2066906876974,0), (250120019,2767696281512,0), (251707619,3161822446637,1), (254089019,2136223420262,1), 
  (255150000,3116458322224,1), (255773700,1039441428349,1), (256170600,1775433935599,1), (257814900,1590969203224,0), (261557100,2063174032474,0), (262407600,406724285599,1), 
  (264011519,557541267137,1), (265996019,241804836512,0), (266376600,1299496261849,0), (267980519,3159644954012,0), (268587900,2166449396974,0), (268928100,2797300117474,1), 
  (271763100,1587236358724,0), (271949519,2528172092762,0), (272046600,2112945292474,0), (274031100,2559331280599,0), (275521619,2606561827262,1), (276525900,718416801349,1), 
  (277149600,1874976455599,1), (278737200,1585369936474,0), (278793900,1690511723224,1), (279093719,2684951561762,1), (279417600,2847071377474,1), (279490619,1975088966012,1), 
  (281628900,480447964474,0), (281872019,949489939637,1), (285841019,318017078387,0), (286448400,2950346741974,1), (287355600,1399038781849,1), (287428619,712143243512,0), 
  (287582400,1819605928849,0), (289810019,2920120765262,0), (291551400,2712377905099,1), (292588319,1184659143137,1), (293382119,2998510499762,0), (296087400,1422991200724,0), 
  (297351119,2367037638512,1), (297788400,1343668255099,0), (299335619,2051301207887,0), (301190400,1185022363849,0), (302891400,1105699418224,0), (304592400,1026376472599,0), 
  (305216100,2182936126849,1), (305289119,1104091916012,1), (307670519,78492889637,0), (308731500,2234573809099,0), (310319100,1944967289974,1), (310448819,1576607815637,1), 
  (311396400,709084690099,1), (313437600,1260612464974,1), (314798400,550438798849,0), (315138600,1181289519349,1), (315422100,1706998453099,0), (315989100,2758416320599,0), 
  (317066400,1522533720724,1), (319577519,1417650854012,0), (319958100,417611748724,0), (321562019,1101914423387,0), (322509600,1915415604349,1), (323149619,1496040588512,1), 
  (323303400,153824070724,1), (324153900,1730950871974,0), (325628100,1231060779349,1), (327612600,1677446767474,1), (328309319,1968556488137,1), (329103119,548831296637,1), 
  (330107400,3070108836349,1), (330731100,993091942474,1), (331695000,2780502317224,1), (332375400,808627210099,0), (332675219,627221031137,1), (332999100,1965186864349,1), 
  (333072119,3150934983512,1), (336401100,1806540973099,1), (337438019,1809599526512,0), (339422519,1493863095887,1), (340029900,2068462228849,0), (342921600,963540256849,0), 
  (346169819,2360505160637,1), (346963619,940779969137,1), (350535719,1019169703637,0), (350932619,309307107887,0), (351369900,461783741974,1), (352917119,3227147225387,1), 
  (353314019,2517284629637,1), (353411100,1013311516849,1), (356472900,223814905099,0), (356813100,854665625599,0), (357283019,1885811768387,0), (358173900,144491959474,0), 
  (358797600,1301051613724,0), (358870619,2279937933512,0), (361252019,1254338907137,0), (364977900,3060776725099,1), (365544900,878618044474,0), (367416000,1114720459099,0), 
  (368379900,2902130833849,0), (369003600,825113939974,0), (369570600,1876531807474,1), (370647900,640649207599,0), (370777619,385519349762,1), (371174519,2909233302137,1), 
  (374106600,587145103099,1), (374673600,1638562970599,0), (375143519,2277760440887,0), (376091100,1033531091224,1), (376884900,2505516105724,1), (377735400,849066358849,0), 
  (378926100,3057043880599,1), (379209600,349176266224,1), (381194100,795562254349,1), (381890819,3144402505637,1), (382684619,1724677314137,0), (385276500,1898617804099,0), 
  (386256719,1803067048637,0), (386653619,1093204452887,1), (389982600,924656459974,1), (391019519,2985445544012,1), (393004019,2669709113387,0), (393611400,1186577715724,1), 
  (394591619,3063835278512,1), (396503100,81655743724,0), (399751319,302774630012,1), (400545119,2116625986637,1), (400585500,1184711293474,1), (402173100,895104774349,0), 
  (404117219,2195015721137,1), (404514119,1485153125387,0), (404951400,2813475776974,0), (406498619,1169416694762,0), (406895519,459554099012,1), (408353400,2654829885724,0), 
  (410394600,3206357660599,1), (410864519,3061657785887,0), (411415200,1865333273974,0), (411755400,2496183994474,1), (412379100,419167100599,1), (414833519,2430184924637,0), 
  (417214919,1404585898262,1), (417482100,181198263724,1), (419126400,3230310079474,0), (420600600,2730419986849,0), (420997500,232835945974,0), (421961400,2020246320724,1), 
  (422301600,2651097041224,1), (423152100,994647294349,0), (424172700,2887199455849,0), (424229400,2992341242599,0), (424359119,1561365367262,1), (424756019,851502771512,1), 
  (426740519,535766340887,1), (427688100,2938837138099,0), (428255100,756678457474,1), (428652000,1492670964724,1), (428725019,220029910262,1), (429672600,151646578099,0), 
  (430466400,1623631592599,0), (432507600,2175159367474,1), (432694019,2822133597137,1), (434775600,3147254289349,1), (435472319,1086671975012,1), (435569400,1385662755724,1), 
  (436249800,2647364196724,1), (437894100,2462899464349,1), (438858000,1016733290974,0), (439481700,2173292945224,0), (439538400,2278434731974,0), (439838219,2978913066137,1), 
  (442373400,1068370973224,1), (442616519,1243451444012,0), (443564100,42771946849,0), (444601019,927715013387,0), (446585519,611978582762,0), (448100100,1986961790599,0), 
  (448173119,1006104747887,0), (448326900,2407528937599,0), (450084600,2433347778724,1), (453332819,1478620647512,0), (454126619,58895456012,0), (454167000,302826780349,0), 
  (456831900,2010914209474,0), (458095619,2660999142887,1), (460080119,2345262712262,0), (460857600,3008827972474,1), (461934900,1772945372599,0), (463635900,1693622426974,0), 
  (464446019,1003927255262,0), (465336900,1614299481349,0), (466033619,1398053420387,1), (468415019,372454394012,1), (469476000,2822496817849,0), (470796419,2580431915762,1), 
  (472140900,1297007698849,0), (475883100,1769212528099,0), (477810900,2110456729474,1), (477940619,2737211384762,0), (478337519,2027348789012,0), (480322019,1711612358387,1), 
  (480702600,1005534757474,0), (481269600,2056952624974,1), (482233500,610786451599,1), (482306519,1395875927762,1), (482913900,1872487892599,0), (483894119,1790002092887,1), 
  (484898400,2318873880724,0), (486089100,1293274854349,0), (486275519,764403066512,0), (486372600,1818983788099,1), (489053819,2262517992512,0), (489831300,1765479683599,1), 
  (489847619,842792801012,1), (490851900,424455296974,1), (492439500,134848777849,0), (493063200,1291408432099,0), (493460100,2027400939349,0), (493743600,2553109873099,0), 
  (496198019,2419297461512,1), (498182519,2103561030887,0), (501754619,2181950765387,1), (503666100,1551463265599,1), (506914319,2654466665012,1), (509336100,2364912296224,0), 
  (510413400,1129029696349,1), (511677119,603268612262,0), (512114400,1049706750724,0), (514058519,2811246134012,0), (517217400,811737913849,1), (518578200,101564247724,1), 
  (519615119,2573899437887,1), (521996519,1548300411512,1), (524377919,522701385137,0), (524645100,1651005785599,0), (525722400,415123185724,0), (527763600,966650960599,1), 
  (529464600,887328014974,1), (531522119,679480854137,0), (531919019,3203194806512,1), (533263500,1464674630974,0), (533903519,2887458375887,1), (534284100,123650244349,0), 
  (534851100,1175068111849,0), (535418100,2226485979349,1), (535888019,2571721945262,1), (536495400,990603379474,1), (537475619,2965848110387,0), (538479900,1436989367599,1), 
  (539857019,1940249084012,0), (539954100,937099274974,0), (542635319,204787461887,1), (542732400,2855470277599,0), (544433400,2776147331974,0), (546644700,409523918974,1), 
  (546701400,514665705724,0), (547001219,2097028553012,0), (547041600,1145516426224,0), (547398119,1387165957262,1), (550727100,1512579468724,0), (551764019,45830500262,1), 
  (553748519,2963670617762,0), (555336119,124220234762,0), (555489900,643759911349,1), (559458900,1536531887599,0), (560495819,596736134387,0), (561289619,2410587491012,1), 
  (561330000,1772634302224,1), (562917600,1483027783099,0), (564861719,2488977225512,1), (565258619,1779114629762,1), (565695900,167822237599,1), (567737100,719350012474,0), 
  (570798900,3163429948849,0), (571609019,122042742137,1), (572499900,3084107003224,0), (573123600,1007090109349,1), (573196619,516168907262,1), (575578019,2724146429012,1), 
  (576639000,1058727791599,1), (577959419,1698547402637,0), (578226600,769121272474,1), (578356319,988684806887,0), (581345100,84766447474,1), (582705900,2608169329474,0), 
  (583119119,2171063302262,1), (584917200,241545916474,1), (585103619,1855326871637,0), (585500519,1145464275887,0), (587485019,829727845262,0), (587865600,2475342279349,1), 
  (589396500,2080593973474,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 5844226240249, [
  (207900,891778489999,0), (737100,4845379266124,1), (1530900,3769697909374,0), (1717319,6702012831212,0), (2438100,2540347787374,1), (2551500,2386679022124,1), 
  (2567819,13131837482462,0), (3402000,1234163282749,0), (3418319,5549497091837,1), (3609900,10293880574374,0), (3985319,5165325178712,0), (3987900,5110929676249,0), 
  (4082400,312150691249,0), (4835819,11595149829962,1), (4930319,13866482018087,0), (5119319,4396981352462,0), (5594400,7604677182499,0), (5651100,7527842799874,0), 
  (5840100,11942449871749,1), (6820319,3244465613087,0), (7068600,5606983234249,0), (7481819,5131625888087,1), (7765319,11945622452462,1), (7919100,4454467494874,0), 
  (8048819,4747453974962,0), (8332319,11561450539337,1), (8505000,8331233888374,1), (8826300,3225117372874,0), (9088319,1707777960587,0), (9090900,12208000281874,1), 
  (9903600,1765264102999,1), (10092600,6179871174874,0), (10222319,939434134337,0), (10883819,2826594409337,0), (11037600,228576450499,0), (11828819,11527751248712,1), 
  (12228300,12627219457249,1), (12301319,8872247147462,0), (13151819,1289906756837,1), (13305600,11167366187374,0), (13435319,8103903321212,1), (15230819,9222719769962,0), 
  (15703319,6567215668712,1), (15800400,7786653351874,1), (16046100,12124426041124,0), (16081319,1640379379337,0), (16175819,3911711567462,0), (16745400,1835358627499,0), 
  (17274600,5788959403624,1), (17595900,682842888124,0), (17687819,12228696493712,0), (17782319,487863639962,0), (18068400,4713278046874,1), (18597600,8666878822999,0), 
  (18918900,3560762307499,0), (19294319,8804848566212,0), (19388819,11076180754337,1), (19391400,7591197466249,1), (19448100,7514363083624,1), (19577819,1606680088712,1), 
  (19955819,10692008841212,1), (20676600,1178896446124,0), (20903400,871558915624,1), (20995319,7652332826837,1), (21470400,103215089374,0), (21848400,8932429233124,1), 
  (21942900,4133650248124,1), (22790819,8771149275587,1), (22979819,13313813651837,0), (23357819,8386977362462,1), (23398200,11503011121999,0), (24680819,12161297912462,1), 
  (24775319,420465058712,0), (25779600,8275967051749,1), (25909319,13664286274337,0), (26192819,6466117796837,0), (26365500,12152733445249,0), (26759819,6081945883712,0), 
  (26948819,10624610259962,1), (27043319,12895942448087,1), (27232319,3426441782462,1), (27326819,5697773970587,1), (27953100,10001370731749,1), (28082819,9856266433712,1), 
  (28177319,12127598621837,1), (28898100,4050076007374,0), (29878319,10975082882462,0), (30088800,2436553972249,1), (30445319,10590910969337,1), (30539819,12862243157462,0), 
  (30599100,1745044528624,0), (31012319,10206739056212,1), (31166100,976700702374,1), (31298400,5468142156874,0), (31390319,5279902766837,1), (31789800,131522493499,0), 
  (32999400,3163110678124,1), (33563819,1471882926212,0), (33906600,1933760556124,1), (34001100,11147146612999,1), (34020000,1780091790874,1), (34792319,2974871288087,1), 
  (34886819,5246203476212,1), (35264819,319367186837,1), (35548319,7133363751212,1), (35721000,13487225353999,0), (35928900,8534777603749,0), (36458100,12488378379874,0), 
  (37154819,3709515823712,1), (37251900,11412697023124,0), (37438319,10523512388087,1), (37816319,5596676098712,1), (38253600,5384567916124,1), (38288819,2941171997462,1), 
  (38858400,13906444529374,0), (39139319,9370996648712,1), (39330900,3924714646249,0), (39706319,8986824735587,0), (39708900,12753928789999,1), (40084319,4059988446212,0), 
  (40556819,1404484344962,1), (40840319,8218480909337,0), (41218319,3291644619962,1), (41372100,1158676871749,0), (41561100,5573283943624,1), (43486319,1754956967462,1), 
  (44053319,1370785054337,1), (44547300,10868116486624,1), (44620319,986613141212,1), (44774100,10560778956124,1), (44809319,5529277517462,1), (44903819,7800609705587,0), 
  (45092819,12343274081837,1), (45624600,9408263216749,0), (46037819,7032265879337,1), (46604819,6648093966212,1), (47455319,13077918617462,0), (47738819,5879750139962,1), 
  (48022319,12693746704337,1), (48213900,1228771396249,0), (48305819,5495578226837,0), (48400319,7766910414962,0), (48459600,5566544085499,1), (48686400,5259206554999,1), 
  (48872819,5111406313712,1), (49156319,11925402878087,0), (49250819,184570024337,1), (49650300,3953022050374,1), (50101319,6614394675587,0), (50573819,3958890574337,0), 
  (50859900,6984610234999,0), (51424319,10388715225587,0), (51802319,5461878936212,1), (51880500,5601591347749,1), (52201800,495474832249,1), (52371900,264971684374,1), 
  (52466400,9478357741249,0), (53316900,8325842001874,1), (53408819,2038031008712,1), (53597819,6580695384962,1), (54318600,2297712894874,1), (54639900,11203761421249,0), 
  (55112400,1222031538124,0), (55298819,5428179645587,1), (55676819,501343356212,1), (56133000,13851177692749,1), (56624400,8514558029374,0), (56983500,12698661953374,1), 
  (57566819,3891491993087,1), (57663900,11776649361874,0), (59232600,4980176428624,0), (59364900,9471617883124,0), (59421600,9394783500499,0), (60401819,1970632427462,0), 
  (61063319,3857792702462,1), (61500600,1906801123624,0), (61821900,10812849649999,1), (62086500,5783567517124,0), (62102819,818116688087,0), (62407800,677451001624,0), 
  (62480819,9903445440587,1), (62634600,370113471124,1), (62669819,433944774962,1), (63709319,11406433802462,1), (63898319,1936933136837,1), (65223900,6202786692499,1), 
  (65410319,10253918063087,1), (65599319,784417397462,0), (65809800,10079553085999,1), (65882819,7598413961837,0), (66074400,5050270953124,0), (66166319,400245484337,0), 
  (66260819,2671577672462,1), (66320100,9388043642374,0), (66733319,16073571212,0), (67019400,13111141270624,0), (67510800,7774521607249,0), (68434319,12875722873712,1), 
  (68588100,6314668337374,1), (68720400,10806109791874,0), (69284819,5293382483087,1), (69722100,4777980684874,1), (69757319,2637878381837,0), (70232400,4086471241249,0), 
  (70326900,13299857298124,1), (70513319,6796370844962,0), (70856100,3241293032374,1), (71177400,12147341558749,0), (71269319,10954863308087,0), (71442000,7118059425874,1), 
  (71649900,2165611675624,1), (72875819,7531015380587,1), (73537319,9418175655587,0), (73974600,13027567029874,1), (74009819,6762671554337,1), (74258100,12643395116749,0), 
  (74576819,6378499641212,0), (74844000,2507996468374,0), (75051900,11567713759999,1), (75521819,1067491438712,0), (75524400,1585983876874,0), (75805319,7881488003087,0), 
  (76372319,7497316089962,0), (76561319,12039980466212,1), (77036400,8878510368124,0), (77093100,8801675985499,0), (77225400,13293117439999,0), (78246000,11910098552749,0), 
  (78262319,10887464726837,1), (78510600,6880816419874,1), (79207319,5576456524337,1), (79947000,9605067073999,1), (80341319,4808112698087,0), (80495100,4191613027999,0), 
  (80813819,2152608596837,0), (81345600,3039097288624,1), (81569819,6311101059962,0), (81664319,8582433248087,1), (83176319,2887253132462,0), (83270819,5158585320587,1), 
  (83459819,9701249696837,0), (84121319,11588409971837,0), (84407400,12902205668749,0), (84593819,8932905870587,1), (84877319,1734737393087,0), (85730400,1767960046249,0), 
  (86294819,7780390131212,1), (86391900,10213002276874,1), (86448600,10136167894249,0), (86580900,615444306874,0), (87185700,9137320920124,1), (87242400,9060486537499,1), 
  (87523319,9283378493087,0), (87601500,13244590461499,1), (87617819,11554710681212,0), (88092900,7907970798124,1), (88187400,3109191813124,1), (88468319,3972370290587,0), 
  (88846319,13057699043087,0), (89129819,5859530565587,1), (90039600,9940712008624,1), (90736319,2435682638087,0), (90833400,8865030651874,1), (90890100,8788196269249,1), 
  (91019819,9249679202462,0), (91870319,1667338811837,0), (92439900,11358778158124,0), (92704500,6329496025249,1), (92912400,1377048274999,0), (93287819,7712991549962,1), 
  (93384900,5407483433749,0), (94138319,130651159337,1), (94232819,2401983347462,1), (94421819,6944647723712,1), (94799819,2017811434337,0), (94840200,12776844307624,1), 
  (94953600,12623175542374,1), (95085900,3102451954999,1), (95142600,3025617572374,0), (96106500,1719433067749,0), (96122819,5792131984337,1), (96217319,8063464172462,1), 
  (97067819,481123781837,0), (97221600,9549800237374,1), (97351319,7295120346212,1), (98355600,8013112584874,0), (98390819,4255444331837,0), (98393400,3291167982499,0), 
  (98674319,11069440896212,0), (99206100,6860596845499,0), (99395100,11275203917374,1), (99524819,3487100505587,0), (99619319,5758432693712,0), (100340100,5323909192999,0), 
  (101036819,11804085431837,0), (101320319,4605916954337,1), (101603819,11419913518712,0), (101981819,6493077229337,0), (102041100,3018877714249,0), (102454319,3837573128087,1), 
  (102608100,2250533887999,0), (103231800,1405355679124,1), (103590900,5589459603124,1), (103682819,5340561489962,1), (104155319,2685057388712,1), (104309100,13957667451124,0), 
  (104533319,11770386141212,1), (105005819,9114882039962,0), (105443100,12420979798624,1), (105462000,3053924976499,1), (106047900,6930691369999,0), (106577100,10884292146124,1), 
  (106706819,7962366300587,0), (106898400,5778175630624,1), (106990319,764197823087,0), (107084819,3035530011212,1), (107163000,748893497749,1), (107179319,5306862199337,0), 
  (107900100,13762211565499,1), (108221400,8656095049999,1), (108596819,11352514937462,0), (108691319,13623847125587,1), (108693900,12686530208749,1), (108880319,4154346459962,0), 
  (109714500,11303511321499,0), (109730819,10584171111212,0), (109979100,6274229188624,0), (110205900,5966891658124,1), (110300400,1168112673124,0), (110565000,10150995582124,1), 
  (110581319,3001830720587,0), (111148319,2617658807462,1), (111245400,9228982990624,0), (112093319,11318815646837,0), (112757400,2509344439999,1), (112814100,2432510057374,0), 
  (113003100,6847117129249,1), (114231600,511650491749,1), (114644819,2583959516837,0), (114928319,9397956081212,1), (115400819,6742451979962,0), (115403400,8265183278749,0), 
  (115495319,9013784168087,0), (115668000,3235901145874,1), (115684319,13556448544337,0), (116251319,13172276631212,0), (116253900,7112667539374,1), (116345819,1431443777462,1), 
  (116534819,5974108153712,0), (117066600,10682096402374,0), (118046819,278928038087,1), (118805400,3655120321249,1), (118897319,6708752689337,0), (119180819,13522749253712,0), 
  (119464319,6324580776212,0), (119655900,2502604581874,0), (119747819,13138577340587,0), (119842319,1397744486837,1), (119901600,6840377271124,1), (120128400,6533039740624,0), 
  (120506400,1350088842499,1), (120598319,5556236949962,0), (120692819,7827569138087,1), (122015819,11601889688087,0), (122169600,3767001966124,1), (122393819,6675053398712,1), 
  (122963400,2691320609374,1), (123209100,7029093298624,0), (123813900,1538804869999,1), (123908400,10752190926874,0), (124437600,693626661124,1), (124567319,2867033558087,0), 
  (124758900,9599675187499,0), (124850819,9681030122462,0), (124945319,11952362310587,1), (125023500,4570393054624,1), (125039819,211529456837,1), (126081900,12477594606874,1), 
  (126457319,6257182194962,0), (126611100,2419030341124,1), (126740819,13071178759337,1), (127556100,10479900658624,1), (127591319,5488838368712,0), (127839600,10095728745499,0), 
  (128441819,11918663019962,1), (128633400,9020047388749,0), (129008819,11534491106837,0), (129011400,3837096490624,1), (129105900,13050482547499,1), (129859319,3952150716212,0), 
  (129953819,6223482904337,0), (130142819,10766147280587,1), (130520819,5839310991212,0), (130561200,6407678379499,1), (130617900,6330843996874,0), (130674600,6254009614249,1), 
  (131843819,9613631541212,1), (132092100,4333150048624,1), (132942600,3180634309249,0), (133261319,1647119237462,0), (133355819,3918451425587,1), (133528500,7057400702749,1), 
  (133544819,8461115801837,1), (133849800,1951284187249,1), (133922819,3534279512462,1), (134076600,1643946656749,0), (134114400,10934167096249,0), (134206319,10348276076837,0), 
  (134395319,878775411212,1), (135151319,5037267874337,0), (135340319,9579932250587,1), (135907319,9195760337462,0), (136061100,12966908306749,1), (136665900,7476619878124,1), 
  (136852319,3884752134962,0), (137041319,8427416511212,0), (137324819,1229248033712,0), (137762100,10661876827999,0), (138175319,7659072684962,1), (138461400,372809414374,0), 
  (138553319,2732236395587,0), (140030100,7588501522999,1), (140254319,1579720656212,1), (140726819,12936381596837,1), (141069600,10850592855499,1), (141104819,8009545307462,1), 
  (141674400,5360304426874,1), (141768900,561525441874,1), (142049819,2698537104962,1), (142298100,4515126217999,0), (142711319,4585697379962,0), (142805819,6857029568087,0), 
  (144317819,1161849452462,1), (144414900,6317364280624,1), (144601319,7975846016837,0), (145322100,5088014158624,1), (145416600,289235173624,0), (145435500,4934345393374,1), 
  (145700100,13917228302374,1), (146018819,9333713087,1), (146286000,3781829653999,0), (146869319,6439158364337,0), (147247319,1512322074962,1), (147814319,1128150161837,1), 
  (148003319,5670814538087,0), (148478400,10152343553749,0), (148535100,10075509171124,1), (148667400,554785583749,1), (148724100,477951201124,0), (149688000,13183931738374,1), 
  (149798819,6789630986837,1), (149952600,8154649605499,0), (150365819,6405459073712,0), (150649319,13219455638087,0), (150803100,7002133866124,1), (151121819,10563951536837,1), 
  (151216319,12835283724962,1), (151389000,10878900259624,0), (151405319,3365783059337,0), (151710300,5772783744124,1), (152350319,12066939898712,1), (152787600,4312930474249,0), 
  (152976600,8727537546124,0), (153767819,4100427594962,0), (153921600,2776242821749,0), (154712819,12801584434337,0), (155376900,10145603695624,1), (155468819,2947911855587,1), 
  (155563319,5219244043712,0), (155849400,163873812499,1), (156227400,8993087956249,1), (156319319,9377736506837,0), (156321900,4194308971249,0), (157172400,3041793231874,1), 
  (157264319,4066728304337,1), (158022900,1889277492499,0), (158114819,10496552955587,0), (158587319,7841048854337,0), (158627700,10411154105749,0), (158965319,2914212564962,0), 
  (159024600,9873313427374,1), (159043500,506258605249,1), (159364800,9412307131624,1), (159534900,9181803983749,0), (160158600,8336625774874,0), (160288319,6688533114962,0), 
  (160760819,4033029013712,0), (161481600,11214545194249,0), (162178319,10078681751837,1), (162275400,10138863837499,0), (162461819,2880513274337,1), (163182600,8909513715499,0), 
  (163277100,4110734730499,1), (163787400,3419225286874,0), (163879319,8926166012462,0), (163881900,12632611343749,0), (164354400,2650881460624,0), (164826900,6681316619374,0), 
  (166338900,13973843110624,0), (166395600,13897008727999,0), (166584600,4299450757999,1), (167564819,13435131098087,1), (167659319,1694298244337,0), (168663600,10823633422999,0), 
  (168793319,925954418087,1), (168982319,5468618794337,0), (168984900,5717516907499,1), (169076819,7739950982462,0), (169835400,4565001168124,0), (169927319,157610591837,1), 
  (170116319,4700274968087,1), (170648100,8134430031124,1), (170966819,11130099619337,0), (171061319,13401431807462,0), (171628319,13017259894337,0), (171782100,6597742378624,0), 
  (172762319,12248916068087,1), (172972800,4984220343499,1), (173045819,5050747590587,0), (173237400,13967103252499,1), (173423819,123911301212,0), (173709900,3985373369374,1), 
  (173896319,11480572241837,0), (174050100,3524367073624,1), (174274319,6553735952462,0), (175032900,6863292788749,1), (175883400,5710777049374,0), (176544900,143654238124,0), 
  (176790600,4481426927374,1), (177395400,13003303540624,1), (177770819,6520036661837,0), (178019100,12158125331749,1), (178340400,7052008816249,1), (178432319,8407196936837,1), 
  (178526819,10678529124962,1), (178605000,2022726683374,1), (178621319,12949861313087,1), (178812900,11082443974999,0), (179342100,1023879709249,1), (180192600,13883529011749,1), 
  (180700319,6870509284337,1), (181043100,12731013272374,0), (181172819,4215005183087,1), (181421100,7548062374249,1), (181647900,7240724843749,1), (181739819,3830833269962,1), 
  (181742400,2441945858749,0), (182007000,11424828767749,0), (182214900,6472381017499,1), (182590319,10260657921212,0), (182592900,1289430119374,0), (182684819,12531990109337,0), 
  (182687400,10502816176249,0), (182968319,5333821631837,0), (183535319,4949649718712,0), (184142700,3860012008249,0), (184445100,8120950314874,1), (185425319,8339798355587,0), 
  (185519819,10611130543712,0), (186086819,10226958630587,1), (186653819,9842786717462,0), (187431300,13415782857874,1), (187504319,2260446326837,1), (187658100,13108445327374,0), 
  (187695900,8386500724999,0), (187787819,9074442891212,1), (187976819,13617107267462,0), (188697600,2358371617999,1), (188827319,6034766876837,1), (188921819,8306099064962,1), 
  (189488819,7921927151837,1), (189642600,10419241935499,1), (191343600,8114210456749,0), (191570400,7806872926249,1), (191756819,6385239499337,1), (191910600,7345866630499,0), 
  (191948400,2623922028124,0), (192893400,10684792345624,0), (193554900,5117669534374,1), (194308319,11662548411212,1), (194405400,3965153794999,1), (194651100,8302926484249,1), 
  (194686319,6735712121837,1), (194745600,3504147499249,1), (195350400,12026024112499,0), (195536819,13165536773087,0), (195879600,1967459846749,0), (196009319,10510032671837,1), 
  (196292819,3311864194337,1), (196387319,5583196382462,1), (196465500,5844226240249,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 2951546515403, [
  (186419,10817059074064,0), (661500,1158744254153,0), (850500,646515036653,1), (1698419,4097420523439,0), (2208719,3405911079814,0), (2492219,3021739166689,1), 
  (2551500,10048617121028,0), (3213000,8255814859778,0), (4344419,9853259362189,0), (4347000,5182439554778,0), (4914000,3645751902278,0), (5194919,8700743622814,1), 
  (5197500,2877408076028,0), (5327219,13192185077314,0), (5481000,2109064249778,0), (6709500,12791739377903,0), (6744719,11271325511689,1), (6820319,1827436306939,0), 
  (7182000,11511166334153,1), (7371000,10998937116653,1), (7465500,10742822507903,1), (7654500,10230593290403,0), (7746419,5243196404689,0), (8275619,9196797180814,1), 
  (8596919,4090680665314,0), (8729219,8582122119814,0), (8883000,6901103376653,0), (9069419,8121115824064,0), (9371819,12382054130689,0), (9447419,2938164925939,1), 
  (9579719,7429606380439,0), (10222319,11229538391314,1), (10867500,1522696592903,1), (11718000,13229830156028,1), (11904419,4279396692814,0), (12074519,4048893544939,0), 
  (12568500,10924798677278,0), (12754919,3126880953439,1), (12849419,12340267010314,0), (13699919,11187751270939,0), (14175000,6570850328528,1), (14269500,6314735719778,1), 
  (14553000,5546391893528,0), (14682719,514511944189,1), (15022919,53505648439,0), (15325319,4314443955064,0), (15687000,2473016588528,1), (16065000,1448558153528,0), 
  (16726500,13667920934153,0), (17177519,11145964150564,0), (17574419,10608123472189,0), (17860500,10594545629153,0), (17952419,5425172574064,0), (18046919,626393589064,1), 
  (18238500,9570087194153,0), (18273719,319056058564,0), (18522000,8801743367903,1), (19124219,13178705361064,0), (19372500,6496711889153,0), (19558919,7918920080314,0), 
  (19561500,5984482671653,1), (19729019,7688416932439,1), (20412000,3679451192903,0), (21073500,1886648931653,0), (22207500,12825438668528,1), (22680000,11544865624778,0), 
  (22774500,11288751016028,1), (23055419,12522243179689,0), (23058000,10520407189778,1), (23187719,3001519592314,1), (23376719,7416126664189,1), (24759000,5910344232278,0), 
  (25042500,5142000406028,0), (25326000,4373656579778,1), (25455719,13940309329189,1), (25515000,3861427362278,0), (25606919,9064695961564,1), (26589719,12403621676689,1), 
  (27402419,1960885497814,1), (27440219,11251105937314,1), (27629219,1653547967314,0), (27877500,11470727185403,0), (28574219,9714418284814,0), (28917000,8653466489153,0), 
  (29935019,7870393101814,1), (30145500,5323976575403,0), (30275219,7409386806064,0), (30615419,6948380510314,0), (30709919,2149601525314,0), (30842219,6641042979814,0), 
  (32543219,4336011501064,1), (33075000,11396588746028,0), (33185819,8135943511939,1), (33264000,10884359528528,1), (33337019,3260330144314,0), (33355919,7905440364064,0), 
  (33547500,10116015702278,0), (33677219,2799323848564,0), (33790619,2645655083314,0), (34020000,8835442658528,1), (34587000,7298755006028,0), (34776000,6786525788528,1), 
  (34811219,1262636196064,1), (34965000,6274296571028,0), (35038019,955298665564,0), (35721000,4225379701028,1), (36099000,3200921266028,0), (36134219,4140555615439,0), 
  (36571500,1920348222278,0), (37419419,11740419637189,1), (37422000,13627481785403,1), (37608419,2142861667189,1), (38213219,10664738280439,0), (38272500,11322450306653,0), 
  (40635000,4919585087903,1), (40840319,11775466899439,0), (40918500,4151241261653,1), (41048219,6823019149189,1), (41202000,3382897435403,1), (41237219,11237626221064,1), 
  (42336000,309522130403,1), (42465719,4902159583564,0), (42541319,9470435420689,0), (42619500,13553343346028,1), (42903000,12784999519778,1), (43092000,12272770302278,0), 
  (43186500,12016655693528,1), (43375500,11504426476028,1), (44317919,11733679779064,0), (44604000,8174936562278,0), (44790419,1751949895939,1), (44982000,7150478127278,1), 
  (45168419,10581164039689,1), (45262919,5782385054689,0), (45300719,1060440452314,1), (45738000,5101561257278,0), (46113419,4629869315314,1), (46588500,2796529778528,0), 
  (46777500,2284300561028,1), (46963919,3477353575939,1), (47439000,491498299778,0), (48006000,12966975689153,1), (48135719,11230886362939,1), (48289500,12198631862903,0), 
  (48475919,10769880067189,1), (48478500,11686402645403,1), (49896000,7844683514153,1), (50403719,8157511057939,0), (50557500,6051881252903,1), (51124500,4515193600403,0), 
  (51216419,11726939920939,0), (51443219,11419602390439,0), (51597000,3234620556653,0), (51786000,2722391339153,0), (52447500,929589077903,0), (52671719,5084135752939,0), 
  (52728419,5007301370314,0), (52731000,161245251653,0), (52822919,208522385314,1), (53295419,4238957544064,1), (53298000,12636722641028,1), (53581500,11868378814778,1), 
  (53767919,8269392702814,1), (53959500,10843920379778,0), (54432000,9563347336028,1), (54845219,6809539432939,1), (55279919,1549754152189,0), (55790219,858244708564,0), 
  (56073719,474072795439,0), (56133000,4953284378528,1), (56794500,3160482117278,0), (56983500,2648252899778,1), (57925919,7305592990939,1), (57928500,87106812278,0), 
  (58212000,13330928027903,1), (58401000,12818698810403,1), (58495500,12562584201653,1), (58700819,1584801414439,0), (58776419,6153077251564,0), (58908719,10644518706064,0), 
  (59062500,11025896549153,1), (59440500,10001438114153,1), (60291000,7696406635403,1), (60326219,8723659140439,1), (60480000,7184177417903,1), (60763500,6415833591653,0), 
  (61047000,5647489765403,0), (61141500,5391375156653,0), (61176719,7571143401064,0), (61236000,5135260547903,1), (62178419,1543014294064,0), (62310719,6034455748564,1), 
  (62650919,5573449452814,0), (62953319,9834387759439,0), (63803819,8681872020064,1), (63973919,8451368872189,1), (64165500,11207872718528,0), (64295219,3345252356689,0), 
  (64449000,10439528892278,1), (64638000,9927299674778,1), (64824419,7298853132814,0), (65485919,1731730321564,1), (65996219,1040220877939,1), (66150000,5829465934778,1), 
  (66336419,579214582189,1), (67281419,8640084899689,1), (67753919,12670520058439,0), (67945500,963288368528,0), (68264219,11979010614814,0), (68796000,12670421931653,0), 
  (68906819,1766777583814,0), (69268500,11389848887903,0), (69303719,1228936905439,0), (69511619,10288654197064,1), (70497000,8060358974153,0), (70532219,8905635309814,0), 
  (70588919,8828800927189,1), (70683419,4030021942189,0), (70686000,7548129756653,1), (70759019,8598297779314,1), (71155919,8060457100939,1), (71158500,6267556712903,1), 
  (71533919,2877506202814,0), (71628419,12090892259689,1), (72292500,3194181407903,0), (73556219,9478523250439,1), (73650719,4679744265439,1), (73934219,4295572352314,0), 
  (73993500,12596283492278,1), (74655000,10803481231028,0), (74844000,10291252013528,1), (75694500,7986220534778,1), (75789000,7730105926028,1), (76072500,6961762099778,0), 
  (76261500,6449532882278,0), (76356000,6193418273528,0), (76636919,9974576808439,1), (76769219,453853221064,0), (76923000,4656730621028,0), (76958219,4868460292939,0), 
  (77301000,3632272186028,1), (78186719,12545158697314,1), (78262319,3101269492564,0), (78340500,815011489778,1), (78813000,13546603487903,0), (78907500,13290488879153,0), 
  (79037219,11392642957939,0), (79096500,12778259661653,1), (80511419,9394949009689,1), (80703000,8424311312903,0), (80889419,4211998111564,0), (81021719,8703439566064,1), 
  (81210719,13118046637939,0), (81664319,12503371576939,0), (81834419,12272868429064,1), (82155719,7166751913564,1), (82309500,4070362964153,0), (82495919,6705745617814,1), 
  (83346419,5553229878439,1), (83727000,228643832903,0), (84010500,13472465048528,0), (84199500,12960235831028,1), (84291419,13614100195939,1), (85066319,7893308619439,1), 
  (85614419,2479854573439,0), (85711500,8862402091028,1), (85806000,8606287482278,1), (86767319,5588277140689,0), (86845500,5789026786028,0), (86937419,5357773992814,1), 
  (87129000,5020682959778,0), (87258719,251657477314,0), (87318000,4508453742278,1), (87601500,3740109916028,0), (88357500,1691193046028,0), (88392719,12727134866689,0), 
  (89016419,11881956657814,0), (89019000,13910555826653,1), (89394419,6699005759689,0), (89488919,1900226774689,1), (89715719,1592889244189,1), (89964000,11349409739153,1), 
  (90153000,10837180521653,1), (91000919,9192753265939,0), (91003500,8532149042903,1), (91416719,13300022807314,1), (91511219,8501243822314,1), (91854000,6227117564153,0), 
  (92704500,3922086085403,0), (93555000,1617054606653,0), (93649500,1360939997903,1), (94216500,13836417387278,0), (94421819,9227800528189,1), (94497419,13796076365314,0), 
  (94629719,4275352777939,0), (94818719,8689959849814,1), (96012000,8970239821028,0), (96768000,6921322951028,0), (96897719,1201977472939,1), (98185500,3079603819778,0), 
  (98563500,2055145384778,0), (98882219,12524939122939,0), (99524819,2312706091939,0), (99886500,12481705904153,0), (100016219,10988251470439,0), (100170000,11713362077903,0), 
  (100359000,11201132860403,1), (101206919,9374729435314,1), (101377019,9144226287439,0), (102151919,3423434710939,0), (102284219,7914876165439,1), (102926819,11714808176314,0), 
  (103002419,2270918971564,0), (103474919,6301354130314,0), (103477500,2749350771653,0), (104139000,956548510403,1), (104325419,5148838390939,1), (104797919,9179273549689,1), 
  (104989500,12663682073528,0), (105024719,8871936019189,1), (105462000,11383109029778,1), (106218000,9334192159778,1), (106253219,2536469381689,0), (106309919,2459634999064,1), 
  (106312500,9078077551028,0), (106876919,1691291172814,1), (106879500,7541389898528,0), (107163000,6773046072278,1), (107254919,10520505316564,1), (107349419,5721726331564,1), 
  (107541000,5748587637278,0), (107576219,5414388801064,1), (107824500,4980243811028,1), (108013500,4468014593528,1), (108426719,4261873061689,0), (108675000,2675212332278,1), 
  (108864000,2162983114778,1), (109277219,3109357322314,1), (109655219,11938571466064,0), (110565000,11565085199153,0), (111510000,9003939111653,1), (111982500,7723366067903,0), 
  (112282319,13049300085064,1), (112360500,6698907632903,1), (112644000,5930563806653,0), (112679219,12511459406689,1), (113983319,10744268606314,0), (114534000,808271631653,0), 
  (114723000,296042414153,0), (114817500,39927805403,0), (115573500,12003175977278,0), (115892219,3486789377314,1), (116534819,7286721388189,1), (116704919,7056218240314,0), 
  (116931719,6748880709814,1), (117180000,7649227628528,1), (117385319,6134205648814,1), (117747000,6112539976028,1), (117876719,797585985439,0), (118405919,4751186761564,1), 
  (118881000,3039164671028,0), (119237519,12965725844314,0), (119577719,12504719548564,1), (119920500,221903974778,1), (120144719,11736375722314,0), (121335419,10122853687189,0), 
  (121527000,9880120667903,1), (122488319,13231276254439,1), (122566500,7062859971653,1), (122658419,13000773106564,1), (122850000,6294516145403,0), (122885219,12693435576064,1), 
  (122979719,7894656591064,1), (123322500,5013943101653,1), (123889500,3477255449153,0), (124078500,2965026231653,0), (124113719,6357968938564,0), (124173000,2708911622903,0), 
  (124264919,1482355570939,1), (124737419,5512790729689,0), (124740000,1172223970403,0), (125023500,403880144153,0), (125115419,329839831564,1), (125436719,9235888357939,1), 
  (125685000,12623242924778,0), (125874000,12111013707278,0), (126535500,10318211446028,0), (126892019,2593084189939,1), (127137719,6930856879189,1), (127575000,7500950749778,0), 
  (128236500,5708148488528,0), (129276000,2890887792278,0), (129370500,2634773183528,0), (129654000,1866429357278,0), (129843000,1354200139778,1), (129937500,1098085531028,0), 
  (130221000,329741704778,1), (130350719,11918351891689,1), (130504500,13573562920403,0), (130539719,2320793921689,0), (131733000,10244073006653,1), (131768219,9997492326064,1), 
  (131843819,553603121314,1), (132205500,8963499962903,0), (132394500,8451270745403,1), (132489000,8195156136653,0), (132583500,7939041527903,0), (132618719,8844976586689,0), 
  (133299119,7922963995189,0), (133434000,5634010049153,1), (133620419,2816847479689,0), (133906500,4353437005403,0), (134092919,6847282638439,0), (134603219,6155773194814,1), 
  (134792219,10570380266689,0), (135737219,4619085542314,0), (136266419,8572686318439,1), (137308500,9145476132278,0), (137778419,1853047767814,1), (137872919,11066433824689,0), 
  (138005219,1545710237314,1), (138723419,9913918085314,0), (139387500,3510954739778,0), (139860000,2230381696028,0), (140046419,12791837504689,1), (140238000,1205923261028,0), 
  (140348819,3040610769439,0), (140427000,693694043528,1), (140500019,12177162443689,1), (140518919,2810107621564,1), (140745719,2502770091064,1), (140953619,11562487382689,0), 
  (141939000,10608025345403,0), (141974219,10179468495439,0), (142030919,10102634112814,1), (142128000,10095796127903,1), (142600500,8815223084153,0), (142884000,8046879257903,0), 
  (143070419,13364725445314,0), (143297219,13057387914814,1), (144147719,11904872175439,0), (144771419,11059693966564,0), (145376219,5569405537939,0), (145435500,1131784821653,1), 
  (146097000,13351147602278,0), (146286000,12838918384778,1), (147228419,12400925733439,1), (147514500,9509428471028,1), (147798000,8741084644778,0), (148081500,7972740818528,1), 
  (148365000,7204396992278,1), (149593500,3874907078528,1), (150066000,2594334034778,1), (150255000,2082104817278,1), (150349500,1825990208528,1), (150444000,1569875599778,0), 
  (150479219,12666476143564,0), (150538500,1313760991028,1), (150630419,7790862775939,0), (151294500,13277009162903,1), (151480919,6638347036564,1), (152255819,917555460064,0), 
  (152425919,687052312189,0), (152652719,379714781689,1), (152901000,8923060814153,1), (153106319,13777204762564,0), (153597719,8440585099189,1), (153751500,6618029335403,0), 
  (153940500,6105800117903,0), (154126919,12394185875314,1), (154602000,4312997856653,0), (154958519,6596559916189,1), (155298719,6135553620439,0), (155638919,5674547324689,1), 
  (155641500,1495737160403,0), (155733419,875768339689,0), (155865719,5367209794189,1), (156508319,9167141805064,1), (156583919,13735417642189,0), (157056419,3753687759064,0), 
  (157059000,11666183071028,0), (157720500,9873380809778,0), (158098500,8848922374778,0), (158209319,6862110326314,0), (158287500,8336693157278,0), (158571000,7568349331028,1), 
  (158606219,6324269647939,1), (158700719,1525490662939,0), (158760000,7056120113528,1), (159043500,6287776287278,0), (159799500,4238859417278,1), (159894000,3982744808528,0), 
  (159988500,3726630199778,1), (160458419,13155789843439,0), (160461000,2446057156028,1), (160930919,3174059960314,0), (161122500,653254894778,0), (161157719,2866722429814,0), 
  (162256500,11592044631653,0), (162442919,10466586451564,0), (162631919,869028481564,0), (162953219,9775077007939,0), (163296000,8774783935403,1), (163957500,6981981674153,1), 
  (165091500,3908606369153,0), (165375000,3140262542903,0), (165863819,10501633713814,1), (166071719,5549185963564,0), (166225500,835231064153,1), (166260719,9963793035439,0), 
  (166603500,13822937671028,0), (167359500,11774020801028,0), (167643000,11005676974778,0), (167926500,10237333148528,1), (168115500,9725103931028,1), (168210000,9468989322278,0), 
  (169155000,6907843234778,1), (169473719,939123006064,0), (169627500,5627270191028,0), (169813919,478116710314,0), (170324219,13798772308564,1), (170761500,2553894886028,1), 
  (171136919,3356036129689,1), (171798419,11801078360314,1), (171801000,13748799231653,1), (171987419,2203520390314,0), (172462500,11955996970403,1), (172648919,10648562620939,1), 
  (172819019,10418059473064,1), (173029500,10419309317903,0), (173159219,9957053177314,1), (173313000,9650965491653,1), (173499419,9496046881564,1), (173593919,4697267896564,0), 
  (175108500,4784787925403,1), (175959000,2479756446653,1), (176221019,5807996515564,0), (176239919,10453106735314,1), (176431500,1199183402903,1), (176620500,686954185403,1), 
  (176674619,5193321454564,0), (176809500,174724967903,0), (176904000,13930775401028,1), (177471000,12394087748528,0), (177660000,11881858531028,0), (177846419,12946854241564,1), 
  (178318919,2965124358439,0), (178605000,9320712443528,0), (178791419,6995559517189,0), (179018219,6688221986689,1), (180492419,4690528038439,0), (183235500,10783261656653,0), 
  (183424500,10271032439153,1), (183799919,4879244065939,1), (183802500,9246574004153,1), (183932219,9370685520439,1), (184121219,13785292592314,0), (185425319,12018101791939,0), 
  (185976000,3355938002903,1), (186070500,3099823394153,0), (186165000,2843708785403,1), (186200219,6297310215439,0), (186259500,2587594176653,0), (187015500,538677306653,0), 
  (187334219,4760622562939,0), (187488000,13270269304778,0), (188827319,7408038834439,0), (188997419,7177535686564,1), (189189000,8660206347278,0), (189472500,7891862521028,0), 
  (189661500,7379633303528,0), (190323000,5586831042278,1), (191019719,13778552734189,0), (191454419,8518767453439,1), (192304919,7366251714064,0), (192969000,12427787039153,1), 
  (193158000,11915557821653,0), (193287719,10705177429189,0), (193441500,11147213995403,1), (193627919,10244171133439,0), (193819500,10122755560403,1), (194081519,9629496072439,1), 
  (194100419,262441250314,0), (194292000,8842182516653,0), (194421719,9168489776689,0), (195555719,7631802124189,1), (195612419,7554967741564,0), (195706919,2756188756564,0), 
  (195782519,7324464593689,0), (196182000,3719890341653,1), (196465500,2951546515403,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 10131467601487, [
  (374220,12346724170012,1), (476280,8365085584087,0), (696719,13186508225006,0), (714420,7481894575387,1), (900839,9204869639081,1), (1649279,3012827182481,1), 
  (3384299,7001744815181,0), (4813139,4352171789081,0), (5068980,5744628745087,0), (5579280,11058332890837,0), (6769980,6642377847337,0), (6820319,19846836024131,1), 
  (6838020,20802550173637,0), (7296599,2149046965181,1), (8368920,11521765535512,0), (9491580,18167535241087,0), (9559620,7105810492012,1), (10580220,17733218783512,0), 
  (11022480,8886750602962,1), (11600820,3138729999637,1), (12553380,24827863040212,1), (13250099,7923757406681,0), (13420199,8809374764306,0), (13539960,3153288093187,0), 
  (14474819,9255822966506,0), (15121199,17665548340556,1), (15172920,15112761944512,0), (16481999,24750487201556,1), (16652099,414207483806,1), (16839900,8930424883612,1), 
  (17724420,16459385597887,0), (18370800,24871537320862,1), (18591239,421486530581,0), (19271639,3963955961081,1), (19901700,15590752682737,0), (20632439,11048894822081,0), 
  (20786220,23119713397012,0), (21653039,16362598967831,1), (22435499,5303300567681,0), (23660219,6635366127506,1), (23864339,2653727541581,0), (24494400,12970295843737,1), 
  (24612779,21683582160356,1), (25497299,21244413004931,1), (26739720,1039938179512,0), (27028199,3993072148181,1), (27266339,20366074694081,0), (29087100,10349839004737,0), 
  (29393280,23626820322337,1), (29461320,12565095573262,1), (29563380,8583456987337,0), (29987939,9314055340706,1), (31264380,9481206089587,0), (31332420,23641378415887,1), 
  (31790999,3568461086306,1), (32625180,15243784786462,1), (32795280,200421451462,0), (35074620,20572047025762,0), (35124959,5793423050531,0), (35533199,23052042954056,0), 
  (35941439,15088765782206,1), (36451739,17745617855081,0), (37728180,17937032093212,0), (38578680,18385906644337,1), (40449780,4240292411587,1), (40500119,18645793306256,1), 
  (41452679,8472112263731,0), (41708520,13984509694387,0), (41912640,6021232522537,0), (43171380,15765449805337,0), (43341480,722086470337,0), (43595939,4497752724581,0), 
  (44106239,7154604797456,0), (44208299,17774734042181,1), (44260020,15331133347762,1), (45280620,736644563887,1), (45688860,10031987295562,0), (47168039,23095717234706,1), 
  (47270099,8493949404056,0), (48358739,4073141662706,0), (48630899,15578888265056,1), (48800999,16464505622681,0), (49873320,23338084800262,1), (50519700,6528339447862,1), 
  (51692699,6298103626931,1), (52050600,22469451885112,1), (52935120,4776515524012,0), (54584399,21353598706556,1), (56013239,18704025680456,1), (56643300,19848995046112,0), 
  (56761679,12511983223856,1), (57629880,23396317174462,0), (57646199,12072814068431,0), (58496699,16500900856556,0), (58888620,7918637381887,0), (59177099,20043370287056,1), 
  (61236000,17228538207112,0), (61542180,5283622449337,0), (61712280,15462156189712,1), (61950420,14578965181012,0), (62136839,142456404206,1), (62477039,1913691119456,1), 
  (62987339,4570543192331,0), (63413280,16359905291962,0), (63481320,5298180542887,1), (63753480,11495075697337,0), (64297800,23888866006237,1), (64603980,11943950248462,1), 
  (64672020,882225499387,0), (64994519,20065207427381,0), (65012220,21239292980137,1), (65300699,1481801010806,0), (66202920,16823337936637,1), (67001699,10337974587056,0), 
  (67223520,2228849152762,1), (67273859,21843721189406,1), (68005980,13739448452962,1), (68090339,5917166845706,0), (68754420,18169961590012,0), (69110939,11230870991456,0), 
  (69366780,19502027149837,1), (69536880,4458663814837,0), (70727580,42708771337,0), (71118119,1503638151131,0), (71594399,9027746167556,1), (72666720,57266864887,0), 
  (73789380,6703036570462,0), (73857420,20863208896762,0), (74878020,6268720112887,1), (75320280,22644149007712,0), (75898620,16896128404387,1), (76357199,8603135105681,1), 
  (76408920,22209832550137,0), (76851180,13363364369587,1), (77547899,14802456609056,1), (77717999,15688073966681,0), (78772619,16134522168881,0), (79316939,13924118298206,1), 
  (79929299,1979202540431,1), (80779799,6407289328556,1), (82430460,14290229658937,1), (82668600,13407038650237,1), (82889039,7300185732956,1), (84199500,4126254012112,0), 
  (84521999,668974120931,0), (85084020,11655214726387,1), (86716980,23614688577712,1), (87958019,13514065329881,0), (88792200,1505797173112,0), (88910579,3340384287356,0), 
  (89795099,2901215131931,1), (90645599,7329301920056,0), (91325999,10871771350556,0), (91564139,2022876821081,1), (93026999,19727944926806,1), (93384900,24107237409487,0), 
  (93691080,12162321651712,1), (93759120,1100596902637,1), (93861180,22340855392087,1), (94285739,16192754543081,0), (94625939,17963989258331,1), (95136239,20620841331206,0), 
  (95562180,23238604494337,1), (95630220,12176879745262,0), (96922980,3779286115837,0), (97093080,13957819856212,1), (97143419,10893608490881,1), (97347539,6911969904956,0), 
  (97449599,17532099149681,1), (98095979,719927448356,1), (100239239,21967464984581,0), (100801260,3808402302937,0), (100903320,25048660792387,0), (101259839,2059272054956,0), 
  (101515680,1158829276837,1), (101685780,11337363017212,0), (102025980,6472533422587,0), (103216680,2056578379087,1), (103267019,17553936290006,1), (103284720,16216750705387,1), 
  (104747580,17997690816337,1), (104815620,6935966067262,1), (105750479,15350811466106,0), (106006320,2520011023762,1), (107469180,4300951134712,0), (107859719,16243707870506,0), 
  (107893739,11376451926956,0), (109578420,14494042968637,1), (109986660,23789385700312,1), (111465839,4752519361706,1), (111567899,15372648606431,1), (111619620,10526962476262,1), 
  (114171120,11873586129637,1), (114579360,21168928861312,0), (115820399,12291185471681,1), (116670899,16719272259806,1), (117079139,8755995087956,1), (117232920,18533913928762,0), 
  (118099739,14069699233706,1), (118865880,5271490704712,1), (118882199,3010400833556,0), (120106919,4342466393381,1), (120311039,360827807456,1), (122794499,23379600058931,1), 
  (123186420,21676035786637,1), (123474899,1700172414056,0), (123713039,18073174959956,1), (125175899,10556345990306,0), (125533800,5764039536487,0), (125839980,19041020854087,1), 
  (125908020,7979296105012,0), (126010080,3997657519087,0), (126180180,14176191259462,0), (126248220,3114466510387,0), (126774839,8792390321831,1), (127779120,19055578947637,1), 
  (128237699,1275561352181,1), (128901780,479451577837,1), (129173940,6676346732287,1), (129292319,1722009554381,0), (129496439,22962268043831,0), (130500720,5358839266012,0), 
  (130772880,11555734420462,1), (131299499,17216673789431,0), (131469599,18102291147056,1), (132388139,12795866048081,1), (132558239,13681483405706,1), (132643980,22632017263087,0), 
  (132898439,15452718120956,1), (133052220,6705462919387,1), (133408739,18109570193831,1), (135433620,23095449907762,0), (139618080,11179650337087,1), (140008619,7072108934006,1), 
  (140042639,2204852990456,1), (140706720,10745333879512,1), (141148980,1898865698962,1), (141727320,21372742171012,1), (142135560,5446187827312,0), (143768520,17405661678637,0), 
  (145077599,13285988530931,1), (145247699,14171605888556,1), (146166239,8865180789581,0), (146320020,18752285332012,1), (147186839,14178884935331,0), (147867239,17721354365831,1), 
  (148819799,7547673323306,0), (149228039,24806293226831,0), (149381820,190716055762,1), (151031099,19060698972431,1), (151201199,19946316330056,1), (154092899,9779914334306,0), 
  (154262999,10665531691931,0), (155267280,14394562662712,1), (155335320,3332837913637,1), (155623799,17750470552931,1), (157988880,697822981087,1), (158056920,14857995307387,1), 
  (158158980,10876356721462,0), (158329080,21054890461837,0), (158397120,9993165712762,0), (159434039,2277643458206,1), (159859980,11774105823712,1), (159928020,712381074637,1), 
  (160744500,19303066537987,1), (161220780,17536684520587,1), (161390880,2493321185587,1), (161441219,17772307693256,1), (161645339,13790669107331,1), (161747399,24410798352056,0), 
  (162649620,12237538468387,1), (162921780,18434433622837,0), (163448399,8045074852931,1), (163618499,8930692210556,0), (163670220,22864946759887,0), (164128799,11587544283431,0), 
  (164707139,4509884469206,0), (164792880,4288819390087,0), (165099060,17565800707687,0), (165201120,13584162121762,0), (165983580,25094761421962,0), (166323780,20229931827337,1), 
  (166629960,8285016069562,1), (169045380,6533192145712,0), (171324720,1682920644637,0), (172345320,12310328936137,0), (172803899,6310235371556,0), (172855620,17624033081887,0), 
  (173876220,3029544298012,0), (174164699,13395174232556,1), (174284460,12324887029687,0), (175219319,13841622434756,1), (175763639,11631218564081,1), (176375999,24908199881681,0), 
  (177396599,5000006952056,0), (178315139,24915478928456,1), (179335739,5007285998831,1), (180016139,8549755429331,1), (180118199,19169884674056,1), (181530720,7069415258137,1), 
  (182397539,20948398436081,0), (183163680,19028889109462,1), (183179999,9889100035931,1), (184608839,7239527009831,1), (185238900,22141894780237,0), (185357279,1047484553231,0), 
  (186411899,1493932755431,1), (187092299,5036402185931,1), (187416180,21273261865087,1), (187484220,10211537116012,1), (187772699,8578871616431,1), (188010839,24951874162331,1), 
  (189473699,17435045192681,1), (189831600,19521437941237,0), (190137780,7576522183462,0), (190546020,16871864915137,0), (191072639,15671089524206,1), (191582939,18327941597081,1), 
  (192008880,18652805026087,1), (192076920,7591080277012,1), (192349080,13787975431462,0), (192893400,959868664987,0), (193267620,3175125233512,1), (193369680,24415383722962,1), 
  (193471740,20433745137037,1), (193539780,9372020387962,1), (193794239,4619070170831,0), (193896299,15239199415556,1), (195070680,91235749837,1), (195597299,24095372991806,1), 
  (196601580,16032348187087,1), (196685939,19674565250456,0), (196941780,11167518592462,0), (197196239,22331417323331,1), (197350020,20462861324137,1), (197706539,24988269396206,1), 
  (197962380,21794926883962,1), (198132480,6751563548962,1), (198778860,15163715271937,1), (199135379,22338696370106,1), (199323180,2335608505462,0), (199663380,22692675986212,1), 
  (201194280,13411891348087,0), (202384980,8995936304587,1), (202453020,23156108630887,1), (203473620,8561619847012,0), (204340439,9083552192831,0), (204494220,19189028138512,0), 
  (204850739,11740404265706,1), (205004520,24502732284262,1), (205446780,15656264103712,0), (206025120,9908243500387,0), (207368219,4670023498256,0), (208524899,15736600945181,1), 
  (209103239,8658941130956,0), (209375399,20164687733306,1), (209733300,24980723022487,0), (210617820,7287786661387,1), (211026060,16583129393062,1), (212165039,24600053568206,1), 
  (212437199,10883903095181,0), (213117599,14426372525681,1), (214240259,5138308840781,0), (214546439,11776799499581,0), (215312580,685691236462,1), (215328899,717501099431,0), 
  (216757739,23289825148706,0), (218560799,17544230894306,0), (219241199,21086700324806,1), (219633120,17090236318387,0), (219921599,24629169755306,1), (220159739,15780275225831,0), 
  (221980500,1178240068237,0), (222286680,14455221385837,1), (222456780,24633755126212,1), (222881339,4728255872456,0), (223221539,6499490587706,1), (224157780,309607153087,0), 
  (224225820,14469779479387,0), (225042300,7838567867362,1), (225348480,21115549184962,0), (225620640,2090547264037,1), (225688680,16250719590337,1), (226691579,14477325853106,0), 
  (226947420,773039797762,1), (227746199,14923774055306,1), (227916299,15809391412931,1), (227968020,11400448089262,0), (228426599,18466243485806,0), (228834839,10502966313956,1), 
  (229090680,18046217794837,0), (230281380,13630262751337,0), (230621580,8765433156712,1), (231284279,13167097433606,0), (231862619,6089437619381,1), (231880320,18509650439512,1), 
  (233393519,14059993838006,1), (233411220,9228865801387,0), (234346079,3886312795481,1), (234601920,4812910757887,1), (234806040,22071530661412,0), (235622520,15440319049387,0), 
  (236234880,16772384609212,0), (236489339,25133850331706,0), (237101699,13188934573931,0), (237153420,6159534411262,1), (237595680,22534963306087,1), (240061439,18509917766456,0), 
  (240163499,3908149935806,0), (240215220,12819862210387,0), (240673799,6565002008681,1), (241524299,10993088796806,1), (241694399,11878706154431,0), (242612939,6572281055456,0), 
  (244313939,15428454631706,1), (244415999,826686801056,1), (244586099,1712304158681,1), (244944000,13297852948612,0), (245266499,5254773589181,0), (245674739,22513393492706,1), 
  (246695339,2605200563081,0), (247817999,18539033953556,1), (248702519,18099864798131,1), (248906639,14118226212206,1), (249536700,10677396109612,1), (249655079,7926183755606,1), 
  (251782020,23968935520762,1), (252070499,15457570818806,0), (254129400,8056939270612,1), (254435580,21333920588212,1), (254503620,10272195839137,0), (255370439,22549788726581,1), 
  (256374720,21348478681762,0), (256646880,2323476760837,0), (256833299,15032959756931,1), (257191200,14717267069737,1), (257565420,16932523638262,0), (257667480,12950885052337,1), 
  (257887919,15479407959131,0), (257905620,12067694043637,0), (258092039,11497769373206,0), (260065199,6637792476431,1), (260167259,17257921721156,1), (260899380,4567849516462,1), 
  (261153839,2216984735081,0), (261494039,3988219450331,1), (262004339,6645071523206,1), (262430280,20508961953712,0), (262770480,15644132359087,1), (263076660,3699216601312,0), 
  (263620980,16093006910212,1), (264011519,22139735758256,0), (264487799,4441946699306,0), (266494979,19936610934356,1), (267771420,22319018251762,0), (268213680,13472550071212,1), 
  (268383780,23651083811587,0), (268604219,20829507338756,0), (268638239,15962251395206,1), (269148539,18619103468081,0), (269250599,4017335637431,0), (269302320,13038233613637,0), 
  (269744580,4191765433087,0), (270441299,10216657140806,0), (270611399,11102274498431,0), (271666019,11548722700631,1), (272210339,9338318829956,0), (272312399,19958448074681,1), 
  (273401039,15537640333331,0), (274761839,22622579194331,0), (275782439,2714386264706,0), (276564899,16876984939931,0), (276734999,17762602297556,0), (277092900,20176552150987,1), 
  (277415399,21305071728056,1), (277823639,13341794556206,1), (277977420,2483615789887,1), (279610380,14443089641212,1), (279966899,9367435017056,1), (280851419,8928265861631,0), 
  (281055539,4946627275706,0), (282858599,24422930096681,0), (284219399,6285971882306,0), (285920399,15142145458556,1), (286652520,17150895041512,0), (286924680,23347790195962,0), 
  (287519339,13378189790081,1), (288029639,16035041862956,1), (288795780,9202175963212,1), (289646280,9651050514337,1), (289714320,23811222840637,0), (289918440,15847945668787,1), 
  (290240939,2326170436706,1), (290989379,21356025055481,1), (292043999,21802473257681,1), (292214099,22688090615306,1), (292265820,25157846494012,1), (292316159,8086322784656,0), 
  (292724399,123045612806,0), (293048280,11446548718837,0), (293302739,18267282873956,0), (293796720,15877061855887,0), (294153239,22695369662081,1), (294919380,22522831561462,0), 
  (295225560,10577915803687,1), (297640980,8826091879837,1), (297691319,20938693040381,0), (297709020,22986264206137,0), (298899720,18570309162637,1), (300362580,20351249273587,1), 
  (300753119,11657908402256,1), (301297439,9447504531581,1), (301451220,19916932816012,0), (302471820,5322444032137,1), (302590199,1045058204306,1), (304461299,10786849138181,1), 
  (305822099,17871787999181,1), (305992199,18757405356806,1), (306910739,13450980257831,1), (307064520,2701987193137,1), (307472760,11997329924812,1), (308611739,22307153834081,0), 
  (308883899,8591003361056,0), (309564299,12133472791556,1), (310126320,9362314992262,1), (310686959,2845409106656,1), (311759280,21321788843587,1), (311775599,23646498440681,1), 
  (311945699,24532115798306,1), (313000319,24978564000506,0), (313204439,20996925414581,0), (313834500,24434794514362,1), (314837399,14365713802556,1), (315687899,18793800590681,0), 
  (316011780,23566161599212,0), (316606439,13487375491706,0), (318069299,5970546522056,0), (318733380,9869421917587,0), (318903480,20047955657962,1), (319073580,5004592322962,0), 
  (319141620,19164764649262,1), (319328039,2435356138331,1), (319668239,4206590853581,0), (320178539,6863442926456,0), (320604480,20945704760212,0), (322185719,22358107161506,0), 
  (322203420,603195373012,1), (322389839,18376468575581,0), (323394120,21409137404887,1), (325197180,18325247921212,0), (325281539,8210066579831,0), (325537380,13460418326587,1), 
  (325791839,10866918652706,1), (326302139,13523770725581,1), (326557980,24087826618087,0), (327918780,4628508239587,0), (328309319,3796537885256,0), (329789880,15704791082212,0), 
  (329857920,4643066333137,0), (330980580,11288836038712,1), (332069220,10854519581137,0), (332511480,2008051400587,0), (332681580,12186585140962,0), (332936039,22840950597581,0), 
  (333089820,21481927872637,1), (333446339,275905595081,1), (333600120,1573734943012,1), (334739099,17095356343181,0), (334909199,17980973700806,1), (335028960,21496485966187,1), 
  (336610199,1615250201681,1), (336661920,8234062742137,1), (337698839,22416339535706,1), (337970999,8700189062681,1), (338328900,2051725681237,1), (339213420,9580686395512,1), 
  (339859800,17992838118487,1), (341713199,2961873855056,1), (343142039,312300828956,0), (343924499,14474899504181,0), (344094599,15360516861806,1), (345149219,15806965064006,0), 
  (345983400,6091596641362,0), (346101779,5633284021481,1), (346969980,9638918769712,0), (346986299,5194114866056,0), (347156399,6079732223681,0), (348228720,19383136052512,1), 
  (348755339,4315776555206,0), (350218199,22020844660931,1), (350950320,5686396370887,1), (351052380,1704757784962,1), (351222480,11883291525337,1), (351817139,20256888992456,0), 
  (352327439,22913741065331,1), (352753380,2602506887212,1), (353093580,22959574367962,0), (353637900,10131467601487,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 12522472266683, [
  (680400,8312756881808,1), (1717319,38745356914954,1), (1871100,11454878739683,0), (3572100,21948837840308,0), (4268819,15088454896204,0), (6820319,33468048003079,0), 
  (8334900,34517325271808,0), (9371819,9811145984329,1), (11226600,6116911104683,0), (13097700,5049317577683,1), (14474819,4533837072454,1), (15989400,18685398536183,1), 
  (17026319,22913430179329,0), (17180100,21827520394058,0), (22129319,17636121267454,0), (24324300,40680251541308,0), (24494400,29118698913683,1), (24680819,36015714374329,1), 
  (24834600,5995593658433,1), (26535600,16489552759058,1), (27386100,718284746558,0), (29783819,30738405462454,1), (32335319,7081503443704,1), (37438319,1804194531829,1), 
  (37592100,21645544224683,1), (39803400,39491340568058,1), (39989819,20183787638704,0), (41844600,26862194413433,1), (42541319,38563380745579,1), (45756900,13165454731808,1), 
  (46607400,39430681844933,1), (47287800,35220966460058,0), (47457900,23659413832433,0), (47644319,33286071833704,1), (49499100,11030267677808,1), (50195819,9629169814954,0), 
  (50349600,37295494790933,1), (52747319,28008762921829,0), (52901100,32018185879058,1), (53411400,39370023121808,1), (54261900,23598755109308,0), (55298819,4351860903079,1), 
  (57850319,22731454009954,0), (60401819,41111047116829,0), (60555600,16186259143433,0), (61916400,7766828373683,1), (62596800,3557112988808,0), (62953319,17454145098079,0), 
  (64808100,21402909332183,1), (65504819,35833738204954,0), (65658600,5631641319683,0), (68056319,12176836186204,1), (70607819,30556429293079,1), (70761600,37113518621558,0), 
  (75710819,25279120381204,0), (76545000,22349185412933,0), (77225400,18139470028058,0), (77905800,13929754643183,0), (78075900,2368202015558,1), (78262319,1622218362454,0), 
  (78416100,21281591885933,1), (80117100,31775550986558,0), (83365319,38381404576204,0), (84199500,6517258677308,1), (85730400,28572770405558,1), (85916819,14724502557454,1), 
  (88468319,33104095664329,0), (88622100,172356238433,1), (91019819,9447193645579,1), (91173600,36931542452183,0), (91683900,2246884569308,1), (92534400,28512111682433,0), 
  (93725100,31654233540308,0), (96122819,4169884733704,0), (96786900,33728761871183,0), (98674319,22549477840579,0), (100869300,8470469561933,0), (101039400,38945412059933,0), 
  (101225819,40929070947454,0), (103777319,17272168928704,0), (106328819,35651762035579,0), (107163000,1057973596058,0), (108880319,11994860016829,0), (113983319,6717551104954,1), 
  (114137100,31472257370933,1), (114817500,27262541986058,1), (116534819,25097144211829,0), (119240100,20917639547183,0), (119750400,28269476789933,0), (121637819,19819835299954,0), 
  (121791600,15640330635308,1), (123152400,7220899865558,1), (124189319,38199428406829,1), (124343100,10363021723433,1), (127404900,12437550054308,1), (129292319,32922119494954,1), 
  (130126500,37635183640433,0), (131657400,17654200243058,1), (131843819,9265217476204,1), (131997600,36567590113433,1), (133698600,5025054088433,0), (134549100,31290281201558,1), 
  (136946819,3987908564329,0), (139498319,22367501671204,0), (142049819,40747094778079,1), (142203600,15458354465933,1), (144601319,17090192759329,0), (144755100,10181045554058,1), 
  (145265400,17532882796808,0), (145435500,5971330169183,1), (146115900,1761614784308,1), (147152819,35469785866204,0), (147306600,4903736642183,0), (149704319,11812883847454,0), 
  (150368400,6978264973058,0), (154620900,12194915161808,1), (154807319,6535574935579,0), (156662100,41602264132808,1), (157358819,24915168042454,0), (157512600,25830996120308,0), 
  (159910319,1258266023704,0), (160574400,27905524451183,0), (162461819,19637859130579,0), (162615600,15276378296558,1), (165013319,38017452237454,0), (167564819,14360550218704,0), 
  (168228900,12073597715558,0), (168399000,512045087933,0), (169759800,34129109443808,0), (169929900,22567556816183,1), (170116319,32740143325579,0), (172667819,9083241306829,0), 
  (175219319,27462834413704,0), (177770819,3805932394954,0), (177924600,25649019950933,1), (180986400,27723548281808,0), (182873819,40565118608704,0), (183708000,10884686742308,1), 
  (185238900,32940198470558,0), (185425319,16908216589954,0), (185579100,9817093215308,1), (187280100,20311052315933,0), (187976819,35287809696829,1), (188130600,4539784303433,0), 
  (190528319,11630907678079,1), (191362500,37089255132308,1), (192893400,17108271734933,1), (193079819,30010500784954,0), (195631319,6353598766204,0), (198182819,24733191873079,0), 
  (199017000,21257328396683,0), (199697400,17047613011808,0), (200377800,12837897626933,1), (200547900,1276344999308,1), (203949900,22264263200558,0), (205837319,37835476068079,1), 
  (208388819,14178574049329,0), (210243600,14851767234683,1), (210940319,32558167156204,1), (211094100,41116994347808,1), (213491819,8901265137454,1), (213645600,35839685435933,1), 
  (215006400,27420254666183,1), (216043319,27280858244329,1), (216197100,30562376524058,0), (221146319,22003549332454,0), (221300100,20007758700308,0), (221810400,27359595943058,0), 
  (223511400,37853555043683,0), (223697819,40383142439329,0), (225552600,25224408889058,1), (226249319,16726240420579,1), (226403100,9453140876558,1), (228800819,35105833527454,1), 
  (230315400,37792896320558,0), (231352319,11448931508704,0), (231506100,40935018178433,0), (237289500,26170684969808,1), (237969900,21960969584933,0), (239006819,24551215703704,1), 
  (240861600,35597050543433,1), (242732700,34529457016433,1), (244109819,19273906791829,1), (246661319,37653499898704,0), (249366600,3993855795308,1), (251764319,32376190986829,0), 
  (252598500,36543326624183,1), (253278900,32333611239308,1), (253959300,28123895854433,0), (254315819,8719288968079,0), (254469600,35475733097183,0), (256170600,3933197072183,1), 
  (257531400,37550261428058,1), (259418819,3441980056204,1), (260082900,32272952516183,1), (260933400,16501684503683,1), (261783900,730416491183,0), (261970319,21821573163079,0), 
  (263825100,30137765462183,0), (264675600,14366497449683,1), (267227100,9089188537808,1), (267737400,16441025780558,0), (267907500,4879473152933,0), (268587900,669757768058,0), 
  (269624819,34923857358079,1), (274727819,29646548446204,0), (276242400,26874326158058,1), (277279319,5989646427454,0), (279830819,24369239534329,0), (282382319,712337515579,1), 
  (282536100,19461830192183,1), (283896900,11042399422433,0), (284933819,19091930622454,1), (285087600,14184521280308,0), (288149400,16259049611183,1), (292588319,32194214817454,0), 
  (292742100,40389089670308,1), (294443100,8846553645308,0), (295293600,35111780758433,1), (297691319,26916905905579,1), (298525500,25624756461683,0), (300056400,5643773064308,1), 
  (300242819,3260003886829,0), (302794319,21639596993704,1), (302948100,19279854022808,1), (305345819,40019190100579,0), (305499600,14002545110933,1), (307710900,31848341454308,0), 
  (307897319,16362288081829,0), (308051100,8725236199058,0), (309752100,19219195299683,1), (311112900,10799764529933,0), (313000319,11084979169954,1), (315551819,29464572276829,0), 
  (317406600,3387268564058,1), (318257100,29652495677183,1), (320654819,24187263364954,0), (321318900,31727024008058,1), (321489000,20165471380433,1), (322169400,15955755995558,1), 
  (323206319,530361346204,1), (325061100,29591836954058,0), (328309319,37289547559954,0), (328973400,15895097272433,1), (329823900,123829259933,0), (330674400,26389056373058,0), 
  (330860819,13632645541204,0), (333412319,32012238648079,1), (333566100,40025137331558,1), (334076400,5340479448683,0), (334586700,12692316691433,0), (335963819,8355336629329,0), 
  (337478400,26328397649933,0), (338515319,26734929736204,1), (343618319,21457620824329,0), (344452500,14706186299183,1), (345983400,36761698027433,0), (346169819,39837213931204,1), 
  (346323600,13638592772183,1), (348721319,16180311912454,1), (349895700,23064958345808,1), (352107000,40910754689183,0), (353637900,20929771291808,0), (353824319,10903003000579,1), 
  (358927319,5625694088704,1), (359081100,29288543338433,0), (360441900,20869112568683,1), (361632600,24011234426558,0), (363333600,34505193527183,0), (364030319,348385176829,1), 
  (364694400,26085762757433,0), (366581819,18727978283704,1), (367245900,20808453845558,0), (368096400,5037185833058,0), (368776800,827470448183,1), (368946900,31302412946183,0), 
  (369133319,37107571390579,1), (370988100,18673266791558,1), (371684819,13450669371829,0), (374236319,31830262478704,1), (374900400,4976527109933,1), (375070500,35451469607933,1), 
  (375750900,31241754223058,1), (376787819,8173360459954,1), (376941600,34383876080933,1), (379339319,26552953566829,0), (381890819,2896051548079,1), (382044600,23829258257183,0), 
  (382554900,31181095499933,0), (383405400,15409827487433,0), (384442319,21275644654954,0), (387657900,20626477676183,1), (389545319,15998335743079,0), (389699100,7997331521558,0), 
  (392096819,34377928849954,1), (392250600,2720022609683,0), (395312400,4794550940558,1), (397199819,29100619938079,0), (398034000,29992184526683,0), (399564900,10011201129308,0), 
  (399751319,5443717919329,1), (403477200,38350956573308,1), (404854319,166409007454,1), (405688500,14160257791058,1), (407405819,18546002114329,1), (409957319,36925595221204,1), 
  (410111100,7815355352183,1), (412508819,13268693202454,0), (413172900,9889883683058,1), (414703800,31945395411308,1), (414873900,20383842783683,1), (415060319,31648286309329,0), 
  (415214100,39297232654058,1), (416915100,7754696629058,0), (417611819,7991384290579,1), (418275900,41371760984933,1), (420163319,26370977397454,1), (420827400,36094452073058,1), 
  (421677900,20323184060558,1), (422358300,16113468675683,1), (422528400,4551916048058,1), (422714819,2714075378704,0), (425266319,21093668485579,0), (427817819,39473261592454,1), 
  (428652000,8700972709808,1), (429332400,4491257324933,0), (430369319,15816359573704,1), (432224100,18127338283433,0), (435472319,10539050661829,0), (435626100,39115256484683,1), 
  (438023819,28918643768704,1), (439878600,2295411547808,1), (440575319,5261741749954,0), (443126819,23641334856829,1), (443280600,23283329749058,0), (445678319,42020927963704,0), 
  (448229819,18364025944954,1), (448893900,20080549168058,1), (450781319,36743619051829,0), (451615500,3241687628558,1), (452976300,36858751984433,0), (453146400,25297199356808,0), 
  (453486600,2174094101558,0), (455187600,12668053202183,0), (456038100,38933280315308,1), (459270000,29446256018558,0), (459950400,25236540633683,1), (460987319,26189001228079,0), 
  (463692600,23101353579683,0), (466090319,20911692316204,1), (466244100,17824044667808,0), (466754400,25175881910558,1), (467604900,9404613898058,0), (468795600,12546735755933,0), 
  (470496600,23040694856558,0), (471193319,15634383404329,1), (473744819,34013976511204,0), (475259400,35609182288058,0), (475939800,31399466903183,0), (476109900,19837914275558,0), 
  (476296319,10357074492454,1), (478847819,28736667599329,1), (479001600,33473995234058,1), (481399319,5079765580579,0), (481553100,28196686322183,0), (482063400,35548523564933,0), 
  (483950819,23459358687454,1), (484104600,22919377410308,1), (485805600,33413336510933,0), (489053819,18182049775579,1), (489207600,12364759586558,0), (489717900,19716596829308,1), 
  (489888000,8155044201683,0), (490568400,3945328816808,1), (491605319,36561642882454,1), (494156819,12904740863704,1), (494820900,9161979005558,1), (496708319,31284333970579,0), 
  (496862100,38569327976558,0), (499259819,7627431951829,0), (499413600,33292019064683,0), (501811319,26007025058704,0), (504362819,2350123039954,0), (505197000,18527685856058,1), 
  (505877400,14317970471183,0), (506557800,10108255086308,1), (506727900,40583197584308,0), (506914319,20729716146829,0), (508769100,27954051429683,0), (509465819,39109309253704,1), 
  (510640200,26886457902683,0), (512017319,15452407234954,1), (512851500,2695759120433,1), (513531900,40522538861183,1), (517274100,38387351807183,1), (519671819,28554691429954,0), 
  (519825600,33110042895308,0), (520335900,40461880138058,1), (520506000,28900327510433,0), (521186400,24690612125558,1), (522036900,8919344113058,0), (522377100,27832733983433,1), 
  (524078100,38326693084058,1), (524774819,23277382518079,0), (525438900,29907262314308,0), (527326319,41656975624954,0), (527990400,24629953402433,0), (529691400,35123912503058,0), 
  (531732600,22494766348433,0), (532583100,6723498335933,0), (534980819,12722764694329,1), (535134600,1446189424058,0), (535644900,8798026666808,0), (536495400,35063253779933,1), 
  (537532319,31102357801204,1), (540083819,7445455782454,1), (542635319,25825048889329,1), (542789100,27650757814058,0), (543299400,35002595056808,0), (544149900,19231327044308,0), 
  (545000400,3460059031808,0), (545186819,2168146870579,0), (547738319,20547739977454,0), (547892100,17096139990308,1), (548402400,24447977233058,0), (550289819,38927333084329,0), 
  (550443600,11818831078433,0), (552841319,15270431065579,1), (552995100,6541522166558,0), (555392819,33650024172454,1), (556056900,8616050497433,1), (557944319,9993122153704,0), 
  (558778500,33813684083558,0), (560309400,13832700686183,1), (560495819,28372715260579,1), (567113400,13772041963058,0), (567963900,40037269076183,0), (568150319,41474999455579,0), 
  (573253319,36197690543704,0), (573407100,6359545997183,0), (573917400,13711383239933,0), (574087500,2149830612308,0), (574767900,39976610353058,0), (575448300,35766894968183,0), 
  (575618400,24205342340558,0), (575958600,1082237085308,1), (577659600,11576196185933,0), (580907819,7263479613079,1), (583102800,19934968232558,0), (583272900,8373415604933,0), 
  (583459319,25643072719954,1), (585314100,37780764575933,0), (586010819,1986170701204,1), (588562319,20365763808079,0), (589396500,12522472266683,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 30098785694266, [
  (1150319,32255788980983,0), (3288600,25725447292141,1), (5103000,49850199154891,0), (6820319,12689462393483,0), (9088319,4862931758483,0), (10789319,53963835100358,1), 
  (16896600,41748682308391,0), (17026319,32440875854108,0), (20412000,54133638218641,1), (24494400,25958127932641,0), (25628400,54778798176391,0), (27102600,26280707911516,1), 
  (29500319,44365758679733,1), (31865400,48380080562641,1), (32335319,34582595385983,0), (35040600,8142194345266,0), (35607600,22552529467141,0), (35834400,39310823779516,1), 
  (40710600,42303942927766,1), (40937400,4091435922016,1), (45246600,47645021266516,1), (47174400,52663519626391,1), (47644319,36724314917858,0), (49215600,38575764483391,0), 
  (50349600,12425633409016,1), (51613319,23027886306608,0), (55015319,11288090354108,0), (55452600,32177046869641,1), (56716319,5418192377858,0), (62386319,40822667108483,1), 
  (62823600,54598999499641,1), (65885400,33467366785141,0), (66339000,12013154091766,0), (67489319,23212973179733,1), (67926600,19379611642141,1), (68056319,21256340520983,0), 
  (70324319,13429809885983,0), (73159319,3646646592233,1), (75427319,50790917275358,0), (75524400,3589057266391,0), (76561319,46877651957858,1), (80530319,33181223346608,0), 
  (80627400,23340470727016,1), (81761400,52161140970766,0), (83932319,21441427394108,1), (85730400,43091884187641,0), (86864400,16941753113266,1), (87901319,7744998782858,1), 
  (89035319,3831733465358,1), (90039600,31674668214016,1), (91967400,36693166573891,1), (92437319,47062738830983,0), (96973319,31409677560983,0), (98674319,25539779584733,1), 
  (101039400,47375323251391,1), (101606400,6814857055141,0), (102076319,13799983632233,0), (105348600,35958107277766,0), (107163000,5112057822391,1), (110451600,738719420266,0), 
  (113983319,27681499116608,0), (114550319,25724866457858,0), (117595800,6402377737891,0), (119086319,10071805187858,1), (127591319,35693116624733,0), (128822400,38861327087641,0), 
  (131560319,21996688013483,0), (134265600,1293980039641,0), (136663319,4386994084733,0), (138364319,53487897426608,1), (142203600,38126267791516,0), (142770600,52536602913391,1), 
  (142997400,14324095907641,0), (143467319,35878203497858,1), (147873600,17317215055891,0), (148100400,34075509368266,0), (148570319,18268509569108,1), (149137319,16311876910358,1), 
  (150271319,12398611592858,1), (154337400,27676791754516,1), (158079600,1849240659016,0), (162178319,26280127077233,0), (162615600,7190318997766,1), (163879319,20410229100983,1), 
  (165013319,16496963783483,1), (168415319,4757167830983,0), (169986600,29612271627766,0), (173502000,41997227538016,1), (175089600,49363685088391,1), (177487319,28421846609108,0), 
  (178151400,28232052373891,1), (180322319,18638683315358,1), (182590319,10812152680358,1), (182687400,33573130712641,0), (183708000,26529253141141,0), (184955400,36243669882016,0), 
  (187790400,53324544173266,0), (188827319,44259994752233,1), (189961319,40346729434733,0), (191095319,36433464117233,1), (192893400,18105156315766,1), (193233600,15757197125266,1), 
  (195631319,20780402847233,0), (196198319,18823770188483,0), (199130400,11706438702016,1), (199600319,7083974235983,1), (204136319,46401714284108,0), (205837319,40531816307858,0), 
  (208202400,22388595379516,1), (208542600,20040636189016,1), (209239319,28792020355358,0), (215476319,7269061109108,1), (220012319,46586801157233,1), (221146319,42673535839733,1), 
  (221713319,40716903180983,1), (224758800,36386451184141,0), (226249319,25063841910983,1), (231222600,46746027882766,1), (231352319,7454147982233,0), (234754319,50685153347858,0), 
  (235985400,13874599215766,0), (238723319,36988724736608,0), (238820400,30955473507016,0), (239954400,4805342432641,1), (240424319,31118826760358,0), (240748200,35973971866891,0), 
  (240991319,29162194101608,1), (243826319,19379030807858,0), (245057400,24556755893266,1), (245527319,13509132831608,1), (246191400,53377426137016,0), (246661319,9595867514108,0), 
  (249933600,27549875041516,1), (251764319,46956974903483,0), (255733319,33260546292233,0), (256300319,31303913633483,0), (257434319,27390648315983,0), (261500400,2690063882641,1), 
  (261970319,11737587045983,1), (263541600,43573110057766,0), (264675600,17422978983391,0), (265242600,31833314105266,1), (265939319,53011959752858,1), (269341319,41272163800358,1), 
  (269778600,37174392444016,0), (271042319,35402265824108,1), (274444319,23662469871608,1), (277149600,4625543755891,1), (280665000,17010499666141,1), (281815319,53197046625983,1), 
  (282252600,24376957216516,0), (282382319,51240413967233,0), (284650319,43413883332233,1), (285314400,3245324502016,1), (289753319,25804189403483,1), (289850400,8586402840766,0), 
  (290984400,37407073084516,0), (292118400,11256942010141,1), (294953400,28337816301391,0), (295990319,4281230157233,0), (296087400,2187685227016,1), (296557319,2324597498483,1), 
  (297124319,367964839733,1), (298258319,51425500840358,1), (300396600,45741270571516,1), (302227319,37729072229108,1), (302794319,35772439570358,1), (303361319,33815806911608,0), 
  (304365600,36672013788391,0), (311299319,6422949689108,1), (315365400,52372668825766,1), (315705600,50024709635266,1), (316272600,9464243439016,1), (317536319,39870791760983,1), 
  (322639319,22261097832233,0), (324777600,5736064994641,1), (326592000,29860816857391,0), (328309319,2694771244733,0), (332278319,43969143951608,1), (332602200,6703804931266,1), 
  (333412319,40055878634108,0), (341917319,10706388752858,1), (343051319,6793123435358,1), (343148400,43858672662016,1), (345886319,51980761459733,1), (345983400,5968745635141,0), 
  (347587319,46110863483483,1), (352690319,28501169554733,0), (353824319,24587904237233,1), (357323400,19321441482016,0), (358927319,6978210308483,0), (362199600,22314560630266,0), 
  (362896319,48252583015358,0), (363560400,12922723868266,1), (364597319,42382685039108,0), (366735600,27655638969016,1), (367529400,3853467085141,1), (372405600,6846586233391,0), 
  (372745800,4498627042891,1), (373102319,13033195157858,0), (378205319,50394302547233,1), (379339319,46481037229733,1), (381607319,38654506594733,0), (384312600,34609617202141,1), 
  (387374400,13477984487641,0), (387828000,46994573112391,1), (389415600,54361030662766,0), (389545319,11261649372233,1), (392477400,33229397948266,1), (394648319,48622756761608,1), 
  (396916319,40796226126608,0), (397013400,38570476287016,1), (398147400,12420345212641,1), (402019319,23186532197858,0), (404287319,15360001562858,1), (404724600,3673668408391,1), 
  (405421319,11446736245358,0), (407559600,20754542699641,1), (411528600,11685285916516,0), (413456400,16703784276391,0), (417425400,7634527493266,0), (420163319,15545088435983,1), 
  (422528400,27385940953891,0), (423095400,41796276075766,1), (423565319,3805292483483,1), (426837600,15968724980266,0), (427534319,45079665190358,1), (428652000,40093476843016,0), 
  (433301400,26328301678891,1), (433755000,4874088985516,1), (435472319,17686807967858,1), (436039319,15730175309108,0), (437740319,9860277332858,1), (439084800,41383796758516,0), 
  (440575319,77114039108,0), (445548600,51743373457141,0), (449064000,9157528049266,0), (449080319,25698425475983,0), (455074200,40971317441266,0), (455754600,36275399060266,0), 
  (459853319,43493206277858,1), (464259600,32547220615891,0), (464956319,25883512349108,1), (469589400,14086127070766,0), (470059319,8273818420358,1), (471760319,2403920444108,1), 
  (474692400,33837540531391,1), (475162319,45634925809733,0), (475826400,7687409457016,1), (477867600,48570455632141,1), (479908800,34482700489141,1), (489904319,49733278000358,1), 
  (491038319,45820012682858,0), (494537400,43462057933891,0), (496141319,28210318754108,1), (496578600,29374302790891,0), (497275319,24297053436608,1), (499640400,8242670076391,1), 
  (501811319,8643992166608,1), (505197000,6539870843641,0), (505310400,42404418658891,1), (510316319,34265303603483,0), (510413400,7185030801391,1), (514722600,50738616145891,1), 
  (516553319,12742344357233,0), (518691600,41669359362766,0), (520619400,46687857722641,1), (527326319,30537125159108,1), (529691400,2399213082016,1), (530031600,51253891516,0), 
  (530598600,14461589013391,1), (530728319,18797329206608,0), (531862319,14884063889108,1), (535815000,15106748971141,0), (540918000,34858162431766,0), (542635319,32678844690983,0), 
  (543202319,30722212032233,1), (544903319,24852314055983,1), (552711600,26756645585266,1), (560309400,10966091209516,1), (561330000,3922213638016,0), (561913319,21124135611608,1), 
  (565315319,9384339659108,0), (568150319,54571977683483,0), (576525600,27311906204641,0), (576752400,44070200517016,1), (577222319,23265855143483,1), (578923319,17395957167233,1), 
  (581061600,32652984543391,1), (582325319,5656161214733,0), (583459319,1742895897233,0), (586164600,52404398004016,0), (586731600,11843931807766,0), (591267600,17185010146516,1), 
  (592531319,25407574675358,1), (595933319,13667778722858,1), (598201319,5841248087858,0), (601700400,18475330062016,0), (602380800,13779411681016,1), (603741600,4387574919016,1), 
  (603871319,41245722818483,0), (606803400,38226743522641,0), (612376319,11896232937233,0), (613607400,46238361030766,1), (616345319,53170605644108,0), (617479319,49257340326608,0), 
  (618046319,47300707667858,0), (622679400,1949716390141,0), (623716319,27734381080358,1), (624283319,25777748421608,1), (624850319,23821115762858,0), (628252319,12081319810358,1), 
  (631751400,12631873067641,0), (632788319,51399059858483,1), (632998800,22346289808516,0), (634489319,45529161882233,1), (637194600,30035327337766,1), (637421400,46793621650141,0), 
  (641163600,20966070554641,0), (644128319,12266406683483,1), (647627400,31325647253266,0), (649798319,47670881414108,0), (652066319,39844350779108,1), (654901319,30061187485358,0), 
  (660004319,12451493556608,0), (663406319,711697604108,1), (665674319,47855968287233,0), (667375319,41986070310983,0), (667472400,40950164655766,0), (669076319,36116172334733,0), 
  (669643319,34159539675983,0), (672478319,24376376382233,1), (674843400,8401315967641,1), (678812400,54302860502641,1), (680416319,51954320477858,0), (684385319,38257891866608,1), 
  (684952319,36301259207858,1), (686086319,32387993890358,1), (689488319,20648197937858,0), (690622319,16734932620358,0), (694234800,39480046063516,1), (694591319,3038504009108,1), 
  (697993319,46269509374733,0), (698430600,47169083592766,1), (709317000,27005190814891,1), (710467319,3223590882233,1), (711034319,1266958223483,0), (711601319,54281126882858,1), 
  (716137319,38628065612858,1), (718405319,30801534977858,0), (718502400,18581093989516,1), (719539319,26888269660358,0), (719636400,47401764233266,1), (723508319,13191841049108,1), 
  (724642319,9278575731608,1), (726910319,1452045096608,0), (728708400,3113119592641,0), (729048600,765160402141,1), (730879319,42726417803483,0), (733017600,46666704937141,0), 
  (735415319,27073356533483,0), (741652319,5550397287233,0), (744017400,7396558656391,1), (744357600,5048599465891,0), (744924600,19458934587766,0), (749023319,35084974041608,0), 
  (750141000,20104094545516,1), (753429600,15730756143391,0), (754790400,6338919381391,0), (755244000,39855508006141,0), (755827319,11605382136608,0), (760930319,48966489525983,1), 
  (762064319,45053224208483,1), (767037600,31753991159641,1), (770553000,44138947069891,1), (770569319,15703734327233,0), (771703319,11790469009733,1), (771800400,53853363810766,1), 
  (774538319,2007305715983,0), (777243600,16286016762766,1), (780872400,9564719170141,1), (781342319,33498515129108,0), (782006400,38385389413891,0), (785748600,12557838318391,1), 
  (785975400,29316132630766,0), (790851600,32309251779016,0), (791548319,53249928589733,1), (792115319,51293295930983,0), (796181400,13848158233891,1), (796651319,35640234660983,0), 
  (799356600,28581073334641,1), (801397800,14493318191641,1), (801754319,18030540732233,0), (806857319,420846803483,1), (807991319,51478382804108,1), (810259319,43651852169108,0), 
  (812527319,35825321534108,1), (816026400,23472675636391,0), (816480000,2018462943016,1), (818067600,9384920493391,0), (818197319,16258994946608,0), (820465319,8432464311608,1), 
  (821129400,43224089097016,0), (825568319,45793571700983,1), (825665400,48565167435766,1), (826686000,41521289864266,0), (826799400,22415036361391,0), (830671319,28183877772233,1), 
  (831902400,42166449822016,1), (833376600,13668359557141,1), (834073319,16444081819733,0), (835871400,33097193038891,1), (836211600,30749233848391,0), (838609319,791020549733,1), 
  (842108400,26698475425141,1), (842578319,42065393256608,0), (847114319,26412331986608,1), (847324800,27343635382891,1), (848815319,20542434010358,0), (851180400,37380632102641,1), 
  (851520600,35032672912141,0), (852087600,49443008034016,0), (853351319,4889372740358,1), (856186319,50077010764733,1), (860592600,45714829589641,1), (861953400,36322992827641,0), 
  (862407000,14868780134266,1), (862990319,26597418859733,1), (874200600,6767263287766,1), (877716000,19152219198016,0), (877732319,30695771050358,0), (878963400,28866635938891,1), 
  (880000319,22869240415358,0), (881798400,45947510230141,1), (882819000,38903632658641,0), (883402319,11129444462858,1), (883726200,50966008590016,0), (883969319,9172811804108,1), 
  (886804319,54360449828483,1), (888035400,39548792616391,1), (889169400,13398661542016,1), (892911600,42541911764641,0), (898014600,7322523907141,1), (898241400,24080818219516,1), 
  (898711319,13271163994733,1), (899375400,52901488463266,0), (903814319,50632271384108,0), (904478400,17682100605766,0), (912319319,21282781502858,0), (912756600,52166429167141,0), 
  (914020319,15412883526608,1), (915154319,11499618209108,1), (917422319,3673087574108,0), (918556319,54730623574733,0), (919690319,50817358257233,0), (925927319,29294399010983,0), 
  (930463319,13641337740983,1), (932731319,5814807105983,1), (933962400,52399109807641,1), (935096400,26248978733266,0), (937931400,43329853024516,0), (938968319,39262649177858,0), 
  (939065400,17179721950141,1), (940539600,43652433003391,1), (941236319,31436118542858,0), (943034400,8110465167016,1), (944168400,36931135410766,0), (945205319,17739689931608,1), 
  (945772319,15783057272858,0), (949271400,1711747553266,0), (954277319,41404368709733,1), (954487800,2356907511016,1), (955978319,35534470733483,1), (958343400,12393904230766,0), 
  (959250600,24456280162141,0), (960514319,19881409463483,0), (964467000,25101440119891,0), (965617319,2271715534733,0), (967755600,20728101717766,1), (969116400,11336264955766,0), 
  (970153319,41589455582858,0), (971287319,37676190265358,1), (975256319,23979761654108,1), (981363600,36751336734016,1), (986126400,3879908067016,0), (988961400,20960782358266,1), 
  (989982000,13916904786766,1), (990095400,49781452602016,1), (991569600,21283362337141,1), (993967319,14381685233483,1), (995198400,14562064744516,0), (995668319,8511787257233,0), 
  (999507600,3144848770891,1), (1000074600,17555183892766,0), (1005874319,28263200717858,1), (1009713600,42647675692141,1), (1013682600,33578418909016,1), (1014816600,7428287834641,1), 
  (1015383600,21838622956516,1), (1015723800,19490663766016,0), (1016080319,48014614178483,1), (1019482319,36274818225983,0), (1019919600,27179701295266,1), (1025719319,14751858979733,0), 
  (1026853319,10838593662233,0), (1030352400,28470021210766,0), (1030806000,7015808517391,0), (1031956319,48199701051608,0), (1032393600,14382266067766,1), (1032523319,46243068392858,0), 
  (1033090319,44286435734108,1), (1034791319,38416537757858,1), (1035455400,48221434671391,0), (1039894319,20806843829108,0), (1046131319,54254685900983,1), (1047702600,18665705131516,0), 
  (1052368319,32731726654733,1), (1053502319,28818461337233,0), (1054506600,26677322639641,0), (1056434400,31695820999516,1), (1056904319,17078665384733,0), (1060403400,22626564216391,1), 
  (1061650800,32340980957266,1), (1063141319,50526507456608,1), (1065506400,42377977677016,1), (1065846600,40030018486516,0), (1067677319,34873446186608,0), (1069815600,30960761703391,0), 
  (1070512319,25090282892858,0), (1074918600,50712175164016,0), (1076733000,19866125708641,0), (1080718319,44841696353483,0), (1082062800,1405032163516,1), (1082419319,38971798377233,1), 
  (1082743200,51679915100641,0), (1083553319,35058533059733,1), (1092042000,24149564772391,0), (1092058319,5709043178483,1), (1093192319,1795777860983,0), (1093289400,33863981513266,1), 
  (1096124400,50944855804516,0), (1098052200,992552846266,1), (1098732600,51267435783391,1), (1101130319,29373721956608,0), (1102361400,44546138190766,0), (1102831319,23503823980358,0), 
  (1106670600,33128922217141,1), (1107237600,47539257339016,0), (1109068319,1980864734108,1), (1112340600,12319869481516,0), (1113037319,43255237440983,0), (1113604319,41298604782233,1), 
  (1114738319,37385339464733,0), (1118804400,22679446180141,1), (1121979600,37412361280891,0), (1122886800,49474737212266,0), (1126645319,51266854949108,0), (1127082600,2192973423391,1), 
  (1128346319,45396956972858,1), (1129480319,41483691655358,1), (1132882319,29743895702858,1), (1134453600,24614926053391,0), (1138195800,53758176276016,0), (1139556600,44366339514016,0), 
  (1139686319,6264303797858,1), (1140253319,4307671139108,1), (1141954319,53408574480983,1), (1142618400,23234706799516,0), (1144789319,43625411187233,1), (1147057319,35798880552233,0), 
  (1148175000,21531907566766,0), (1148191319,31885615234733,0), (1149422400,31246324307641,0), (1152160319,18189186623483,0), (1153294319,14275921305983,0), (1153391400,22177067524516,1), 
  (1154865600,48649778577766,0), (1155562319,6449390670983,0), (1159531319,47723763377858,0), (1160098319,45767130719108,1), (1160665319,43810498060358,0), (1161669600,1690594767766,0), 
  (1163597400,6709093127641,1), (1164067319,32070702107858,0), (1167566400,52610637662641,0), (1173009600,15043290614641,1), (1173236400,31801584927016,1), (1173576600,29453625736516,1), 
  (1174840319,49865482909733,1), (1176978600,5974033831516,1), (1178793000,30098785694266,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 11415014589604, [
  (16319,23217746316077,0), (1020600,13064931858604,0), (1360800,40082327138479,1), (1717319,51060100230452,0), (2381400,41732244407479,1), (2721600,68749639687354,1), 
  (3418319,78902454144827,0), (4082400,18014683665604,1), (4422600,45032078945479,0), (5119319,27342539488577,0), (5783400,73699391494354,0), (6123600,21314518203604,1), 
  (6820319,55184893402952,1), (7484400,49981830752479,1), (7824600,76999226032354,1), (8505000,51631748021479,1), (8521319,3624978746702,1), (9185400,26264270010604,1), 
  (9525600,53281665290479,0), (10206000,27914187279604,0), (10222319,31467332661077,0), (10886400,2546709268729,1), (11226600,29564104548604,1), (11923319,59309686575452,0), 
  (13267800,32863939086604,1), (13624319,7749771919202,0), (14288400,34513856355604,0), (14628600,61531251635479,1), (15309000,36163773624604,0), (15325319,35592125833577,0), 
  (15989400,10796295613729,0), (16329600,37813690893604,0), (17026319,63434479747952,0), (17690400,66481003442479,1), (18030600,14096130151729,0), (18711000,68130920711479,0), 
  (18727319,11874565091702,0), (19391400,42763442700604,0), (19731600,69780837980479,0), (20071800,17395964689729,0), (20412000,44413359969604,1), (20428319,39716919006077,1), 
  (20752200,71430755249479,0), (21092400,19045881958729,1), (21772800,73080672518479,1), (22113000,20695799227729,0), (22129319,67559272920452,1), (22793400,74730589787479,1), 
  (23133600,22345716496729,0), (23814000,76380507056479,0), (23830319,15999358264202,1), (24834600,78030424325479,0), (25531319,43841712178577,1), (26195400,27295468303729,0), 
  (26535600,54312863583604,1), (27216000,28945385572729,1), (27232319,71684066092952,1), (27896400,3577907561854,0), (28236600,30595302841729,0), (28933319,20124151436702,0), 
  (29597400,59262615390604,1), (29937600,6877742099854,0), (30634319,47966505351077,0), (30958200,8527659368854,1), (31298400,35545054648729,0), (31638600,62562449928604,0), 
  (31978800,10177576637854,0), (32319000,37194971917729,1), (32335319,75808859265452,1), (32999400,11827493906854,1), (33339600,38844889186729,0), (34036319,24248944609202,0), 
  (34700400,67512201735604,0), (35040600,15127328444854,1), (35737319,52091298523577,0), (37081800,18427162982854,1), (37438319,531383867327,0), (38102400,20077080251854,0), 
  (38442600,47094475531729,1), (39139319,28373737781702,1), (39803400,75761788080604,1), (40143600,23376914789854,1), (40840319,56216091696077,0), (41504400,52044227338729,1), 
  (41844600,79061622618604,0), (42541319,4656177039827,1), (43545600,55344061876729,1), (44242319,32498530954202,0), (44566200,56993979145729,0), (44906400,4609105854979,0), 
  (45927000,6259023123979,0), (45943319,60340884868577,0), (46607400,60293813683729,0), (47628000,61943730952729,0), (48308400,36576252941854,0), (48648600,63593648221729,1), 
  (49345319,36623324126702,0), (50009400,12858692199979,1), (50349600,39876087479854,1), (51046319,64465678041077,0), (51710400,68543400028729,0), (52050600,16158526737979,0), 
  (52747319,12905763384827,1), (53411400,44825839286854,1), (53751600,71843234566729,0), (54448319,40748117299202,0), (55112400,21108278544979,0), (55452600,48125673824854,0), 
  (55792800,75143069104729,0), (56133000,22758195813979,0), (56149319,68590471213577,1), (56813400,76792986373729,0), (57153600,24408113082979,1), (57834000,78442903642729,0), 
  (57850319,17030556557327,1), (58514400,53075425631854,1), (58854600,690552341104,1), (59551319,44872910471702,1), (60555600,56375260169854,0), (61252319,72715264386077,0), 
  (61916400,5640304148104,0), (62256600,32657699427979,0), (62937000,7290221417104,0), (62953319,21155349729827,1), (63617400,61325011976854,1), (63957600,8940138686104,1), 
  (64654319,48997703644202,0), (65318400,37607451234979,0), (65658600,64624846514854,1), (66355319,76840057558577,0), (67019400,13889890493104,0), (67359600,40907285772979,0), 
  (67699800,67924681052854,1), (68040000,15539807762104,0), (68056319,25280142902327,0), (68720400,69574598321854,1), (69757319,53122496816702,0), (70421400,45857037579979,1), 
  (71101800,20489559569104,1), (71442000,47506954848979,0), (71458319,1562582160452,0), (72462600,49156872117979,1), (73159319,29404936074827,0), (73823400,77824184666854,1), 
  (74163600,25439311376104,1), (74844000,71833365229,0), (74860319,57247289989202,1), (75524400,54106623924979,1), (75864600,1721750634229,1), (76561319,5687375332952,1), 
  (77225400,30389063183104,0), (77565600,57406458462979,0), (78262319,33529729247327,0), (78586200,59056375731979,0), (79266600,33688897721104,0), (79947000,8321419710229,0), 
  (79963319,61372083161702,1), (80627400,62356210269979,1), (80967600,9971336979229,1), (81664319,9812168505452,1), (82328400,38638649528104,0), (82668600,65656044807979,1), 
  (83349000,40288566797104,0), (83365319,37654522419827,0), (84029400,14921088786229,0), (84369600,41938484066104,0), (85066319,65496876334202,1), (85730400,70605796614979,0), 
  (86070600,18220923324229,1), (86751000,72255713883979,0), (86767319,13936961677952,1), (87431400,46888235873104,0), (87771600,73905631152979,0), (88468319,41779315592327,1), 
  (89132400,23170675131229,1), (89472600,50188070411104,0), (90169319,69621669506702,1), (90833400,78855382959979,1), (91173600,26470509669229,1), (91513800,53487904949104,0), 
  (91854000,1103031658354,1), (91870319,18061754850452,1), (92194200,28120426938229,1), (92534400,55137822218104,0), (93214800,29770344207229,1), (93555000,56787739487104,0), 
  (93571319,45904108764827,0), (94235400,31420261476229,1), (94575600,58437656756104,0), (94915800,6052783465354,1), (95272319,73746462679202,0), (95936400,7702700734354,1), 
  (96276600,34720096014229,1), (96973319,22186548022952,0), (97637400,63387408563104,0), (97977600,11002535272354,1), (98658000,65037325832104,1), (98674319,50028901937327,1), 
  (99338400,39669847821229,0), (99678600,66687243101104,1), (100375319,77871255851702,0), (101379600,42969682359229,0), (102060000,17602204348354,1), (102076319,26311341195452,1), 
  (102740400,71636994908104,1), (103420800,46269516897229,1), (103761000,73286912177104,1), (103777319,54153695109827,1), (104441400,47919434166229,0), (104781600,74936829446104,1), 
  (105478319,2593780453577,0), (106142400,24201873424354,1), (106482600,51219268704229,0), (106822800,78236663984104,1), (107179319,30436134367952,0), (107843400,484312682479,1), 
  (108183600,27501707962354,0), (108880319,58278488282327,1), (109544400,56169020511229,0), (109884600,3784147220479,0), (110581319,6718573626077,1), (111245400,32451459769354,1), 
  (111585600,59468855049229,0), (112282319,34560927540452,0), (112946400,8733899027479,1), (113286600,35751294307354,1), (113967000,10383816296479,1), (113983319,62403281454827,0), 
  (114647400,64418606856229,0), (114987600,12033733565479,1), (115668000,66068524125229,0), (115684319,10843366798577,1), (116008200,13683650834479,1), (116348400,40701046114354,1), 
  (116688600,67718441394229,1), (117385319,38685720712952,1), (118049400,16983485372479,0), (118389600,44000880652354,1), (119070000,18633402641479,1), (119086319,66528074627327,0), 
  (119750400,72668193201229,0), (120090600,20283319910479,0), (120430800,47300715190354,0), (120787319,14968159971077,1), (121451400,48950632459354,1), (121791600,75968027739229,1), 
  (122472000,50600549728354,1), (122488319,42810513885452,0), (123152400,25233071717479,0), (123492600,52250466997354,1), (124189319,70652867799827,1), (124853400,1515510975604,0), 
  (125193600,28532906255479,1), (125890319,19092953143577,0), (126554400,57200218804354,1), (126894600,4815345513604,0), (127591319,46935307057952,0), (128255400,33482658062479,0), 
  (129292319,74777660972327,0), (130296600,36782492600479,0), (130636800,63799887880354,1), (130977000,11415014589604,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (126109485376875, 13800140112877, [
  (186419,62747678510576,1), (2041200,83751779620627,1), (3248219,52156665452951,1), (6820319,18782235989576,0), (7654500,86954560201627,0), (17520300,88762190150752,1), 
  (21108719,11394003512951,1), (23149919,46369823266826,1), (26211719,35778810209201,0), (29273519,25187797151576,1), (30804419,82947033311201,0), (31978800,58796780927002,1), 
  (32829300,108961544951377,1), (35907419,107331840007451,0), (38458919,119524243355576,0), (40313700,71195423933752,0), (41334300,106171243687627,1), (50349600,57814109612377,0), 
  (52390800,1656263743252,0), (58360619,113737401169451,0), (61422419,103146388111826,1), (62596800,99195490528252,1), (64127700,88604477470627,1), (65658600,78013464413002,0), 
  (67035719,104747778402326,1), (69230700,11264605486252,1), (71782200,35649412182502,0), (78586200,58639068246877,1), (78756300,43450123976377,0), (84896219,63985116462326,1), 
  (92040419,123345742912451,1), (93895200,78838423047502,1), (94065300,63649478777002,1), (99694919,33813467579951,0), (102570300,60859177513252,1), (104797919,58198274276201,0), 
  (107859719,47607261218576,0), (110054700,23093056495627,1), (110224800,7904112225127,0), (112962719,71992067914826,1), (118065719,96376874611076,1), (121637819,63002445147701,0), 
  (122472000,49285493141002,0), (122658419,17435612336201,0), (123832800,53883424353877,0), (127761419,41820419032451,0), (130466700,92062024688752,1), (132337800,51093123090127,0), 
  (133374719,43421809322951,1), (139822200,13327002072502,1), (150214619,48225980194451,1), (155131200,33526356873127,1), (155301300,18337412602627,0), (160930919,74212177181201,0), 
  (162785700,106680776961877,1), (163992719,63621164123576,1), (168399000,109883557542877,0), (173178119,31848124950701,1), (173688419,9064708544951,0), (174862800,37141616771377,0), 
  (176239919,21257111893076,1), (176750219,124583180864201,0), (183894419,57834321937451,0), (190018019,36652295822201,1), (190171800,57340971572002,0), (190528319,13868879416451,1), 
  (191548919,94411531981826,1), (199203419,4879256649326,1), (199713719,108205325620451,0), (204816719,6480646939826,0), (214512419,78033676738076,1), (214666200,13994248026877,1), 
  (222166919,114610886782451,1), (225042300,96344530541377,0), (229975200,34193602827502,0), (232883219,14487598392326,1), (239330700,81568065588127,0), (242068619,108824044596326,1), 
  (242578919,86040628190576,0), (250743719,99834421829201,1), (252784919,8700756206201,0), (254639700,101767420388752,0), (259418819,90844799062076,0), (260439419,45277966250576,1), 
  (265542419,69662772946826,0), (268604219,59071759889201,1), (270288900,91588886648377,0), (271155719,71264163237326,1), (273350700,70406860533127,0), (277773300,53822765630752,1), 
  (281872019,97250360224076,0), (283402919,28900111006826,1), (290871000,19259425194127,1), (291211200,114991022030002,0), (293082300,74022120431377,0), (294119219,54886307993576,1), 
  (300566700,36255999413752,0), (301587300,71231819167627,0), (305345819,58089088574576,0), (306180000,39458779994752,1), (307540800,44056711207627,0), (311623200,57850504846252,1), 
  (314531219,26316049401701,0), (316215900,26077465673377,1), (319634219,50700856097951,1), (321489000,59658134795377,1), (323530200,3500288926252,0), (328309319,41711233330826,1), 
  (334432919,20529207215576,0), (337494719,9938194157951,1), (339009300,8510699456377,0), (342597719,34323000854201,1), (344638919,69298820608076,0), (350916300,80269968913252,1), 
  (351272819,25333378087076,0), (357550200,118448569248127,1), (359947919,16343755319951,0), (360458219,119669824291076,0), (361802700,117053418616252,1), (361972800,101864474345752,1), 
  (364184100,30517684206127,1), (370307700,114263117352502,0), (373879800,47514258425752,0), (375256919,89498175408701,0), (375410700,36923245368127,0), (382911419,126075385453076,0), 
  (384085800,18943999833877,0), (387147600,123871459095502,1), (388524719,1567290366701,0), (390719700,57122600168752,1), (393627719,25952097062951,0), (403323419,97505126861201,1), 
  (406385219,86914113803576,0), (411488219,111298920499826,1), (426286919,81127271617451,1), (428992200,44566244481877,1), (429348719,70536258559826,1), (431713800,53762106907627,0), 
  (431900219,82728661907951,0), (434095200,93335857874377,1), (436646700,117720664570627,0), (439554719,119305871952326,1), (443961000,95143487823502,1), (449250419,64749416373701,0), 
  (451955700,11810533994377,0), (457058700,60580147386877,1), (457415219,78543210012326,0), (461311200,59184996755002,0), (466090319,69553587245201,1), (466924500,62387777336002,0), 
  (469986300,41205751220752,0), (472367700,80779502187502,0), (476960400,49006463014627,1), (480378719,62165354768576,0), (482419919,97141174522451,1), (484274700,26429286267502,0), 
  (485481719,86550161464826,0), (494667119,54777122291951,1), (499753800,31439696797627,1), (511507019,59581293163451,1), (512017319,36797876757701,1), (518294700,15268081212502,1), 
  (522547200,13872930580627,1), (534624300,70443255767002,1), (536001419,100962674079326,1), (536155200,59852242709377,1), (544830300,41872997175127,0), (546361200,31281984117502,1), 
  (546531300,16093039847002,0), (547892100,20690971059877,0), (549269219,13031789037326,1), (551464200,80051597510002,1), (554015700,104436404206252,1), (554372219,37416595733576,1), 
  (560819700,1316574893752,1), (567129719,98378612474201,0), (572232719,122763419170451,0), (580907819,113773796403326,1), (587031419,92591770288076,1), (589736700,67495241823127,1), 
  (590093219,82000757230451,0), (592644719,94193160578576,0), (593819100,81289035461752,0), (595196219,106385563926701,1), (597237419,15251898303701,1), (599262300,99680760313252,0), 
  (600299219,4660885246076,1), (603361019,120179357565326,1), (604705500,118072485164752,0), (604891919,51829108348076,1), (606066300,122670416377627,0), (609994919,76213915044326,1), 
  (615608219,77815305334826,1), (618159719,90007708682951,1), (622055700,82113994096252,1), (623076300,117089813850127,0), (627669000,85316774677252,1), (633112200,103708499528752,0), 
  (636020219,49245046742951,1), (637364700,102313348896877,0), (637534800,87124404626377,1), (643164419,108605673193076,1), (646226219,98014660135451,1), (655411619,66241620962576,1), 
  (655921919,43458204556826,1), (657096300,105928608795127,0), (658473419,55650607904951,1), (660498300,54368694138877,1), (664086719,57251998195451,0), (672251519,71045791834076,1), 
  (672405300,18478218877,0), (672761819,48262375428326,1), (674956800,24403284915127,1), (681947219,16489336255451,0), (683291700,36801927921877,1), (684312300,71777747675752,1), 
  (691796700,34011626658127,1), (696899700,82781240050627,0), (698770800,41812338452002,0), (704400419,22894897417451,1), (705574800,64801994516377,1), (707105700,54210981458752,1), 
  (707275800,39022037188252,0), (708636600,43619968401127,0), (710013719,24496287707951,0), (712208700,102980594851252,0), (713229300,11846929228252,1), (714760200,1255916170627,1), 
  (715116719,48881094404201,0), (721734300,9056627964502,0), (724302119,17108055231326,1), (724812419,120434124202451,0), (727874219,109843111144826,0), (741652319,125238295073951,0), 
  (745548300,26465681501377,1), (748950300,101015252222002,0), (750327419,116248672306826,1), (750837719,93465255901076,0), (753032700,114809045860627,0), (753202800,99620101590127,1), 
  (753389219,105657659249201,1), (755584200,13084367180002,0), (755940719,117850062597326,1), (757981919,26716396974326,0), (758135700,37469173876252,0), (760006800,122609757654502,1), 
  (764615819,108860439830201,1), (765450000,14891997129127,0), (770739419,87678413714951,0), (773444700,57668528676877,1), (775315800,16699627078252,1), (776352719,89279804005451,0), 
  (782800200,105042991437502,1), (783820800,13909325814502,1), (787579319,92482584586451,0), (788413500,108245772018502,0), (791475300,87063745903252,1), (793856700,528011493127,0), 
  (796764719,60709545413576,0), (798449400,94864457697127,0), (799316219,72901948761701,0), (801867719,85094352109826,0), (803722500,2335641442252,1), (806970719,109479158806076,0), 
  (816666419,54922703227451,0), (817840800,2748120759502,0), (819217919,67115106575576,0), (819728219,44331690169826,0), (824831219,68716496866076,0), (826872419,103692316619951,1), 
  (829934219,93101303562326,0), (833149800,22947475560127,0), (833506319,59726874098951,0), (835701300,47332282256377,1), (836551800,97497046280752,1), (839629919,38544847983701,1), 
  (839783700,61126075895002,0), (842181419,50737251331826,0), (845056800,94706745017002,1), (847794719,52338641622326,0), (852541200,56940623999377,1), (856113300,116301250449502,1), 
  (857644200,105710237391877,1), (859515300,64741335793252,1), (862083119,44950409145701,1), (870758219,35960786378576,0), (872953200,125909592192502,0), (882478800,31985625305752,0), 
  (885556919,5789137496201,0), (897617700,67373924376877,1), (897787800,52184980106377,0), (906292800,49394678842627,0), (908520419,115520767629326,1), (909694800,123944249563252,0), 
  (911071919,1603685600576,0), (913947300,122549098931377,0), (914133719,117122157919826,1), (915308100,1037544767377,1), (918726419,38180895644951,0), (920751300,19429269618877,1), 
  (921788219,27589882587326,0), (926380919,74758105689326,0), (931483919,99142912385576,0), (933849000,110975414559127,1), (934189200,80597526018127,0), (936060300,39628624419502,0), 
  (939292200,3257654033752,0), (939648719,112936706024201,0), (943544700,1862503401877,0), (944565300,36838323155752,1), (948323819,103947083257076,1), (949158000,5065283982877,1), 
  (950518800,9663215195752,1), (954601200,23457008834377,0), (960060719,84366447432326,1), (964467000,25264638783502,1), (964653419,5425185157451,0), (966508200,95216278291252,1), 
  (971287319,87569228013326,1), (972121500,98419058872252,1), (977410919,66387201898076,0), (978585300,25677118100752,1), (979962419,78579605246201,0), (985575719,80180995536701,1), 
  (987616919,115156815290576,1), (990678719,104565802232951,1), (994250819,71191372769576,0), (995271419,25624539958076,0), (1000374419,50009346654326,0), (1002925919,62201750002451,0), 
  (1005801300,117635742358252,1), (1007162100,122233673571127,0), (1020259800,87670333134502,0), (1027063800,110659989198877,1), (1028594700,100068976141252,1), (1033697700,22729104156877,1), 
  (1034718300,57704923910752,0), (1036249200,47113910853127,0), (1036605719,71810091745451,1), (1043223300,54914622647002,0), (1049363219,6662623109201,1), (1056507419,66023249559326,1), 
  (1058532300,75113977447627,1), (1069264919,875780923076,1), (1071816419,13068184271201,1), (1071970200,10172748470002,1), (1072326719,116394253242326,1), (1074011400,80124387977752,0), 
  (1074521700,34557555166252,0), (1074691800,19368610895752,1), (1079470919,49645394315576,1), (1079624700,83327168558752,0), (1082532719,39054381257951,1), (1086104819,5679951794576,1), 
  (1094593500,7794926523502,1), (1104289200,24791500743127,1), (1109068319,115411581927701,0), (1114681619,117012972218201,1), (1115345700,46386006175627,1), (1118253719,83638542754826,1), 
  (1123356719,108023349451076,1), (1125211500,48193636124752,1), (1125397919,16889683828076,0), (1127252700,118145275632502,0), (1128459719,6298670770451,1), (1132866000,121348056213502,1), 
  (1137645119,100635116974451,0), (1139329800,48606115442002,0), (1140706919,90044103916826,0), (1141217219,67260687511076,0), (1142731800,123155686162627,1), (1148361419,511828584326,0), 
  (1151423219,116030300903576,0), (1154995319,82655871440201,0), (1157190300,93190276938877,0), (1163670419,73666248673076,1), (1164180719,50882832267326,1), (1166545800,14455254322627,1), 
  (1167906600,19053185535502,1), (1174030200,102798618681877,1), (1175561100,92207605624252,1), (1178979419,20711183384951,1), (1187808300,7479501163252,0), (1192247219,58889783719826,1), 
  (1194102000,76035990039127,1), (1196993700,70042908194377,1), (1197350219,83274590416076,0), (1210107719,18127121779826,1), (1217251919,77487748229951,0), (1219106700,113231919059377,0), 
  (1227781800,95252673525127,0), (1230009419,12340279593701,1), (1231183800,43692758868877,0), (1233071219,1749266536076,0), (1235266200,57486552507502,0), (1235436300,42297608237002,0), 
  (1235622719,13941669884201,0), (1237817700,81871359203752,1), (1240215419,61109892986201,0), (1252972919,122071909726826,0), (1255678200,346035323752,0), (1257549300,85486619102002,1), 
  (1258586219,123673300017326,1), (1260781200,49115648716252,1), (1261137719,9756217988576,0), (1265033700,47720498084377,0), (1269812819,766595221451,0), (1272007800,55521209878252,1), 
  (1275426119,2367985511951,0), (1280342700,67919852885002,0), (1280512800,52730908614502,1), (1284101219,119487848121701,0), (1285956000,71122633466002,1), (1286142419,28354182498701,1), 
  (1287997200,14964787596877,1), (1292776319,110498225354576,1), (1298389619,112099615645076,1), (1298899919,89316199239326,1), (1300074300,71535112783252,1), (1301451419,101508602587451,0), 
  (1303476300,19975198127002,1), (1307064719,103109992877951,1), (1309105919,11976327254951,1), (1315383300,91734467583877,1), (1315739819,94120370110826,0), (1316760419,48553537299326,0), 
  (1317934800,116119274280127,1), (1318785300,40174552927627,0), (1322017200,3803582541877,1), (1324414919,85130747343701,1), (1326269700,2408431910002,0), (1326439800,113328973016377,0), 
  (1327290300,37384251663877,0), (1336305600,115136602965502,0), (1338346800,58978757096377,0), (1339723919,32175682055576,0), (1339877700,48387744038752,0), (1347378419,68752892099951,1), 
  (1350083700,19817485446877,1), (1350253800,4628541176377,1), (1352991719,70354282390451,0), (1354846500,98964987380377,0), (1355186700,68587098839377,1), (1370852219,29591620450451,0), 
  (1379851200,10051431023752,1), (1380021300,120971972130127,1), (1384630319,44986804379576,0), (1385650919,125529456944951,0), (1393305419,35997181612451,0), (1396180800,65226605578252,0), 
  (1398562200,104800356545002,0), (1398918719,37598571902951,1), (1400959919,72574391656826,0), (1408428000,106607986494127,0), (1408614419,109151601701201,1), (1409788800,111205917707002,0), 
  (1419330719,9028313311076,1), (1421525700,72044646057502,0), (1426798800,105625315179502,1), (1431391500,73852276006627,1), (1432752300,78450207219502,0), (1434453300,52670249891377,0), 
  (1442294219,118759943444201,0), (1444845719,4842861415451,0), (1446886919,39818681169326,1), (1453520819,121962724025201,1), (1459644419,100780697909951,0), (1460818800,94464110124502,1), 
  (1464220800,42904195468252,0), (1467809219,114574491548576,0), (1469850419,23440825925576,0), (1472912219,12849812867951,0), (1477504919,60018035969951,1), (1482761700,26732579883127,0), 
  (1485159419,96595246014326,1), (1485669719,73811829608576,0), (1487184300,10148484980752,1), (1488034800,60313249005127,1), (1490772719,98196636304826,0), (1499091300,81907754437627,1), 
  (1500468419,43640180726201,1), (1505061119,90808403828201,1), (1508122919,80217390770576,1), (1509297300,53337495845752,1), (1510828200,42746482788127,0), (1512359100,32155469730502,0), 
  (1513736219,81818781061076,0), (1515591000,121893984721627,0), (1515931200,91516096180627,0), (1518482700,115900902876877,1), (1518839219,106203587757326,0), (1525286700,12781073564377,1), 
  (1531596719,41056119121076,0), (1538740919,100416745571201,1), (1540595700,32980428365002,0), (1540765800,17791484094502,1), (1546395419,10884470238701,1), (1552672800,89550753551377,1), 
  (1554203700,78959740493752,0), (1554560219,24678263877326,1), (1556755200,103344547190002,0), (1556925300,88155602919502,1), (1559306700,1619868509377,1), (1559663219,49063070573576,1), 
  (1561858200,26004675205627,0), (1569172500,3427498458502,1), (1569358919,120616100371826,1), (1570533300,8025429671377,0), (1574461919,18891421691201,0), (1579038300,5235128407627,1), 
  (1580075219,20492811981701,0), (1582270200,94973643398752,0), (1591301819,23695592562701,0), (1597579200,115172998199377,0), (1600487219,118032038766701,0), (1602001800,98588903297002,1), 
  (1603038719,4114956737951,0), (1605590219,16307360086076,1), (1607631419,51283179839951,1), (1609486200,60822782279377,1), (1614265319,7317737318951,0), (1615099500,64025562860377,1), 
  (1619878619,8919127609451,0), (1620388919,112245196580576,1), (1621563300,117393107465752,1), (1624965300,65833192809502,0), (1630594919,34905324596201,1), (1633656719,24314311538576,0), 
  (1637228819,117049367452076,0), (1639423800,35867783585752,0), (1643352419,95867341336826,1), (1648779300,83242246346377,0), (1650140100,87840177559252,1), (1656263700,45476125328752,1), 
  (1657794600,34885112271127,0), (1661212919,55104679396826,1), (1665805619,102272902498826,0), (1668867419,91681889441201,0), (1671572700,65675480129377,1), (1671742800,50486535858877,0), 
  (1673103600,55084467071752,0), (1676335500,18713496686002,1), (1679227200,12720414841252,1), (1686201300,20521126635127,0), (1692341219,52520617791701,1), (1701510300,40720481435752,1), 
  (1706119319,67915801720826,1), (1707139919,22348968909326,1), (1712242919,46733775605576,0), (1714794419,58926178953701,0), (1714948200,101888737835002,1), (1715304719,36142762547951,1), 
  (1717669800,111084600260752,1), (1720051200,24548865850627,1), (1722448919,95503388998076,1), (1722602700,48933672546877,1), (1724473800,7964770948252,1), (1729917000,26356495799752,0), 
  (1730103419,5971113665576,1), (1731277800,30954427012627,0), (1735206419,30355920361826,0), (1737911700,69133027347502,0), (1740819719,31957310652326,0), (1743014700,117902640740002,0), 
  (1743371219,44149714000451,0), (1748287800,25373824485127,1), (1752880500,119710270689127,1), (1754241300,124308201902002,0), (1755942300,98528244573877,1), (1757659619,36761481523826,0), 
  (1758323700,11992510163752,1), (1761231719,3387052060451,0), (1762576200,10597359531877,0), (1762746300,121517900638252,1), (1762916400,106328956367752,1), (1763783219,15579455408576,0), 
  (1766334719,27771858756701,0), (1768189500,13800140112877,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 27343182377989, [
  (1530900,30182010620239,1), (4082400,76949886149614,1), (6820319,102511443002207,0), (7500719,33081468513332,1), (11736900,91144027360864,0), (18881100,20318902240114,1), 
  (21789119,88365828769457,1), (22469519,18935854280582,1), (23984100,113854653298864,0), (26892119,9024218921957,0), (27045900,119532309783364,1), (28423019,10443633043082,1), 
  (34376519,1951411805582,1), (36741600,95475060191989,1), (37778519,33129995491832,0), (39293100,16133450344489,0), (45927000,112508029645489,1), (46947600,30327591555739,0), 
  (56489519,78502720389332,1), (58360619,108261889954457,1), (68056319,33178522470332,0), (70421400,31819796144614,1), (76391219,96955103963957,0), (80627400,92781812885239,1), 
  (87771600,21956687764489,1), (87958019,51630906044957,1), (89659019,67220197888082,1), (91854000,71563391536114,1), (92874600,115492438823239,0), (97313519,74317268493707,1), 
  (98334119,33227049448832,1), (99014519,89906560336832,0), (103267019,65825047256207,1), (105632100,97112845716364,1), (106669019,97003630942457,1), (110735100,64539111398239,1), 
  (110921519,72922117861832,0), (113643119,47421190660082,0), (114323519,104100701548082,0), (116194619,7750385736332,0), (118576019,80019188467457,1), (121297619,54518261265707,0), 
  (123849119,14847456341957,0), (126400619,101286136795082,0), (126554400,51837174775864,0), (127251119,46026040028207,0), (128595600,13585783973239,0), (129616200,57514831260364,0), 
  (131147100,60353659502614,0), (133698600,107121535031989,0), (146812619,36138668158832,1), (151559100,56168207606989,0), (167564819,125440440343457,1), (168245219,56010465854582,1), 
  (172481400,10892536666489,1), (183214019,41864851621832,0), (196975800,56313788542489,0), (197486100,15223569497614,1), (198506700,59152616784739,1), (198523019,56058992833082,1), 
  (203099400,67669101511489,0), (204476519,47566771595582,0), (206177519,63156063438707,1), (206671500,32256538951114,0), (218408400,96057383933989,1), (219105119,5081401918832,1), 
  (228800819,56107519811582,0), (229635000,74838962584864,0), (230655600,118768009871989,1), (231165900,77677790827114,0), (233717400,124445666356489,0), (241048019,67462832780582,1), 
  (242068619,26372613735707,1), (243413100,100388416765114,1), (244433700,18207978675364,0), (248516100,67814682446989,1), (248702519,74559903386207,1), (249026400,26724463402114,0), 
  (250403519,90149195229332,1), (252598500,117421386218614,0), (253619100,35240948128864,0), (259759019,112835557678082,1), (267413519,119932628283707,1), (271479600,110397106080739,0), 
  (274387619,70350188001332,1), (275068019,920213512457,0), (277092900,36733152717739,0), (279320519,102948185808707,1), (282042119,77447258606957,0), (287145119,124215134136332,0), 
  (290360700,103372825942864,0), (291891600,106211654185114,1), (293779019,46292938409957,1), (294443100,26870044337614,1), (294953400,111889310669614,0), (295650119,76052107975082,1), 
  (298371719,50551180773332,1), (298525500,76476748109239,0), (302607900,126083451880864,0), (303304619,83149178580707,0), (307557119,59067665500082,0), (312303600,102026202289489,0), 
  (317406600,69452467971364,1), (323019900,121897999985239,0), (325571400,42556390137739,1), (333225900,56750531348989,1), (339706019,88875362043707,1), (340370100,112034891605114,1), 
  (343958519,64793848963082,0), (345473100,79461157286989,0), (345983400,38370938242114,1), (347360519,95972432649332,1), (355865519,47809406488082,0), (359251200,105010611467239,1), 
  (360782100,107849439709489,0), (363690119,69076354815707,1), (365221019,70495768936832,1), (366922019,86085060779957,1), (368436600,122043580920739,1), (368793119,115844230345082,0), 
  (374236319,64842375941582,0), (374916719,121521886829582,0), (377978519,124360715071832,1), (379152900,15805893239614,1), (379849619,28010399260082,1), (386297100,71090253495739,0), 
  (389545319,79036517152832,1), (390379500,120696957267364,0), (391400100,38516519177614,0), (391910400,123535785509614,1), (392266919,53535589951082,0), (394461900,44194175662114,1), 
  (401792519,90391830121832,1), (402116400,58388316873364,0), (404157600,20136926070739,1), (409260600,113672677129489,0), (409770900,72582458084614,0), (413343000,37169895524239,0), 
  (420503519,9655069642457,0), (424926119,125852919660707,1), (428158019,16752140248082,1), (435132119,93279185342582,1), (437837400,82591147400239,0), (445338119,60705451024457,1), 
  (448740119,91884034710707,1), (450084600,105301773338239,1), (451105200,23121335248489,0), (452636100,25960163490739,0), (455187600,72728039020114,1), (455544119,28131716706332,1), 
  (455697900,31637819975239,1), (458435819,16800667226582,0), (460800900,125173571033989,0), (464049119,106078175921957,1), (473048100,21774711595114,1), (474068700,65703758882239,1), 
  (478661400,74220243608989,1), (479358119,120272317133207,0), (482233500,38807681048614,0), (483764400,41646509290864,0), (486315900,88414384820239,1), (489053819,45188949649082,0), 
  (493970400,102608526031489,1), (501114600,31783400910739,1), (504703019,87722846304332,1), (506217600,125319151969489,0), (506727900,84228932924614,0), (509125619,77811210945707,0), 
  (509279400,4887323077114,1), (510656519,79230625066832,1), (516610019,70738403829332,1), (518464800,21920292530614,0), (521526600,27597949015114,1), (523414019,6986085824957,0), 
  (524434619,92005352156957,0), (529181100,41792090226364,1), (529537619,12663742309457,0), (538723019,21180227036207,0), (540594119,50939396601332,1), (544490100,70180372648864,1), 
  (551124000,40445466572989,1), (555206400,90052170344614,0), (562537019,113320827463082,0), (562860900,104246311555864,0), (564902100,65994920753239,1), (571892519,9897704534957,1), 
  (573593519,25486996378082,0), (574087500,83027890206739,0), (579547019,16994775140582,1), (580567619,102014041472582,1), (585500519,8502553903082,0), (585670619,22672431625082,1), 
  (587865600,108577344386989,1), (593155019,15599624508707,0), (596557019,46778208194957,1), (598428119,76537377760082,1), (603531119,123305253289457,0), (608634119,43963643441957,1), 
  (608787900,63301673446489,1), (609484619,114813032051957,0), (611525819,32632593962207,1), (613380600,71818158173239,1), (616442400,77495814657739,1), (629046119,104925660182582,1), 
  (633792600,67632706277614,0), (642143819,61020876384707,1), (642978000,84665675731114,1), (644508900,87504503973364,1), (649798319,68117946990332,1), (661195019,8623871349332,1), 
  (661859100,77641395593239,1), (664767119,53972332757582,1), (665447519,110651843645582,0), (667472400,3977442230239,1), (677354519,93667401170582,1), (679209300,67778287213114,1), 
  (680740200,70617115455364,1), (684158519,29915083166207,0), (685179119,114934349498207,1), (686710019,116353763619332,1), (688411019,5833570085582,1), (689925600,87650084908864,0), 
  (690282119,35592739650707,1), (695725319,110700370624082,1), (699467519,44109224377457,1), (700641900,107521882604614,1), (701338619,73868393942582,0), (711868500,86303461255489,1), 
  (712889100,4123023165739,1), (713399400,89142289497739,0), (713755919,99393584633582,1), (715950900,9800679650239,1), (719369219,62561607952082,0), (723281519,10140339427457,1), 
  (723605400,23994820861489,0), (724302119,95159605759457,0), (725136300,26833649103739,1), (725646600,111852915435739,1), (730749600,79279181117614,0), (730936019,17237410033082,0), 
  (732637019,32826701876207,0), (734338019,48415993719332,1), (734832000,2776399512364,1), (740291519,39923772481832,1), (746245019,31431551244332,0), (746415119,45601428966332,1), 
  (748610100,28325853692614,1), (756621119,13027694648207,0), (759172619,99466375101332,0), (761554019,45625692455582,1), (764956019,76804276141832,0), (769378619,66892640783207,0), 
  (769532400,109159668128989,1), (770229119,11632544016332,1), (771573600,70908277326364,0), (772594200,114837324613489,0), (777883619,18729614621957,0), (779924819,62658661909082,0), 
  (780605219,119338172797082,0), (782289900,90780075022114,1), (784841400,11438465174614,1), (789790619,1745172146957,1), (794537100,113490700960114,0), (802888319,83949873725957,0), 
  (803722500,4414185036739,0), (807804900,54020888808364,1), (810542819,91046944331582,1), (815459400,68215030019614,1), (822603600,123499390275739,1), (825511619,76901330098832,0), 
  (826192019,7471355609957,1), (827706600,90925655957614,0), (828216900,49835436912739,1), (830614619,123669205628207,1), (830768400,96603312442114,0), (832145519,125088619749332,0), 
  (838099019,116596398511832,0), (840464100,72546062850739,1), (841484700,116475110137864,1), (841501019,21665496821207,0), (845923619,11753861462582,1), (846077400,124991594864614,1), 
  (849155519,28762567426832,0), (861386400,27270391910239,0), (862083119,96797391283832,0), (868530600,82554752166364,1), (871778819,21714023799707,1), (872613000,6051970561114,1), 
  (874143900,8890798803364,1), (876695400,55658674332739,0), (884026019,33069336768707,1), (884349900,69852815543989,1), (885046619,118088603100707,0), (886391100,31601424741364,0), 
  (891680519,40166407374332,0), (892004400,84046956755239,1), (893381519,55755699217457,0), (897463919,17504308414832,0), (909354600,74183848375114,0), (910391519,85539132271832,0), 
  (914457600,41610114056989,0), (917365619,35956691989457,1), (918046019,92636202877457,1), (919917119,122395372442582,0), (920070900,94055646070864,0), (925020119,43053762595082,1), 
  (925700519,99733273483082,1), (930123119,89821638124457,1), (930973619,34561541357582,0), (933014819,78490588644707,1), (933338700,34585833919114,1), (937421100,84192537690739,1), 
  (937777619,96918708730082,0), (937931400,43102318645864,0), (940669319,85587659250332,1), (943034400,10528584327739,0), (945585900,57296459857114,0), (955281600,33239210265739,1), 
  (956302200,77168257552864,1), (960384600,665475947614,0), (960894900,85684742279614,1), (961591619,62949823780082,0), (963632819,106878871067207,1), (964467000,50272179719239,1), 
  (968549400,99878883490864,1), (971967719,44545967183957,0), (976203900,114073024702114,0), (986256119,99830327440082,0), (988451100,10674165263239,1), (988961400,95693431595239,0), 
  (991359119,20488717592582,0), (991512900,16351821747739,1), (992890019,21908131713707,1), (994591019,37497423556832,0), (998843519,13415910476207,1), (1000698300,33384791201239,1), 
  (1003760100,39062447685739,0), (1010394000,9327541609864,1), (1011414600,53256588896989,1), (1017214319,30448879929707,0), (1017894719,87128390817707,1), (1022130900,73128386592739,1), 
  (1026723600,81644871319489,0), (1037439900,101516669015239,0), (1040858219,108419602634582,0), (1044770519,55998334109957,0), (1045094400,115710810226489,1), (1047135600,77459419423864,0), 
  (1052238600,44885685105739,0), (1052748900,3795466060864,1), (1055827019,94273988401832,0), (1056321000,94492388877364,0), (1057341600,12311950787614,1), (1058208419,40433305756082,1), 
  (1067734019,77289545926832,0), (1075202100,87468108739489,1), (1078110119,58885689330707,0), (1080661619,19214884406957,0), (1085764619,65982759936332,0), (1088316119,26311955012582,1), 
  (1090867619,112750635465707,1), (1091718119,57490538698832,0), (1093759319,101419585985957,0), (1094083200,80443828601614,0), (1095614100,83282656843864,1), (1097501519,34828439739332,1), 
  (1098165600,3941046996364,1), (1098675900,88960313328364,1), (1101413819,108516656591582,1), (1102094219,39086682102707,0), (1106330400,103154454539614,1), (1107027119,71684679910082,0), 
  (1116026100,79097204948239,0), (1124377319,3698383031582,1), (1126742400,98969002643989,1), (1129293900,19627392796489,0), (1143428519,77410863373082,1), (1144092600,89105894263864,1), 
  (1147681019,53329350292457,1), (1149705900,15441940900864,0), (1152103619,43417714933832,0), (1159588019,36344907817457,0), (1162990019,67523491503707,0), (1166392019,98702075189957,1), 
  (1167056100,5578832520739,0), (1167412619,57611856145082,1), (1167566400,90598098852739,1), (1171138500,55185536292364,0), (1181701019,112896216401207,0), (1182875400,118986381275239,1), 
  (1183572119,16545900589457,0), (1187468100,1393380625114,0), (1193267819,67572018482207,0), (1194102000,97767959926114,0), (1201602719,5239114598957,0), (1205838900,35459319532114,1), 
  (1206535619,37837112406332,1), (1207880100,123317414106364,0), (1213493400,49653460743364,1), (1214870519,101613693899957,0), (1217065500,14240898182989,0), (1218086100,58169945470114,1), 
  (1228478519,100218543268082,1), (1228648619,114388420990082,0), (1230843600,39790352363239,1), (1235946600,7216618045114,1), (1243787519,114412684479332,1), (1246509119,88911757277582,1), 
  (1249060619,49240952353832,0), (1251612119,9570147430082,1), (1251765900,120624166799614,0), (1252462619,80419536040082,0), (1258246019,57757437080582,1), (1258910100,49799041678864,0), 
  (1259266619,16667218035707,1), (1262158319,5336168555957,1), (1262992500,99405745450489,1), (1264523400,102244573692739,0), (1267074900,22902963845239,1), (1276770600,124955199630739,1), 
  (1282383900,51291246267739,0), (1285121819,26627380372832,0), (1287486900,18717511949614,1), (1290038400,65485387478989,0), (1297692900,79679528690239,0), (1304173019,100339860714332,1), 
  (1304837100,8854403569489,0), (1307745119,19578836745707,0), (1310450400,61299935583364,1), (1316080019,83355418239332,1), (1325249100,4668951673864,1), (1327136519,121631072531207,1), 
  (1327800600,51436827203239,1), (1328157119,80540853486332,0), (1329688019,81960267607457,1), (1331883000,101043530974864,0), (1332903600,18863092885114,0), (1333260119,1199243638832,1), 
  (1338703319,76306874612207,1), (1342445519,9715728365582,1), (1350764100,94019250836989,1), (1354012319,90501015823457,0), (1355867100,61445516518864,1), (1356377400,20355297473989,0), 
  (1356733919,65000088621707,0), (1358928900,67123173003364,1), (1362347219,28168111940207,0), (1366259519,101856328792457,0), (1366583400,81317314214614,0), (1367280119,60766109747582,0), 
  (1368624600,43065923411989,0), (1374237900,95511455425864,1), (1377810000,60098892865489,1), (1383269519,5530276469957,0), (1384290119,90549542801957,1), (1396691100,53074612727614,1), 
  (1396877519,4135125838082,1), (1400279519,35313709524332,1), (1402150619,65072879089457,1), (1404532019,11232196443707,1), (1407253619,111840754618832,0), (1413207119,103348533381332,0), 
  (1414551600,2121285302614,1), (1417103100,48889160831989,0), (1418990519,80686434421832,0), (1420011119,39596215376957,0), (1420164900,54566817316489,1), (1420861619,110445603986957,0), 
  (1423737000,19154254756114,1), (1428516119,117542674592582,0), (1432768619,93461161511957,1), (1437515100,44703708936364,0), (1438535700,88632756223489,1), (1442618100,12129974618239,0), 
  (1443128400,97149240950239,1), (1443825119,5627330426957,0), (1445866319,49556377714082,1), (1446700500,61736678389864,1), (1448231400,64575506632114,0), (1454201219,113332959207707,0), 
  (1458437400,125537523372739,1), (1464917519,123268858055582,0), (1465581600,54712398251989,1), (1471194900,107157930265864,1), (1472572019,4256443284332,1), (1473592619,89275709616332,0), 
  (1475123519,90695123737457,1), (1481077019,82202902499957,0), (1483442100,3759070826989,1), (1484479019,113381486186207,0), (1485993600,50526946356364,0), (1488545100,97294821885739,0), 
  (1488901619,103469850827582,1), (1489055400,56204602840864,0), (1492133519,120478556791832,1), (1494004619,24128240980082,1), (1505061119,62403895271957,1), (1508957100,93109369990114,0), 
  (1514756819,113430013164707,0), (1515591000,63374463914239,0), (1517121900,66213292156489,1), (1517478419,87929085962957,1), (1519673400,112981167685864,0), (1523091719,51097109281457,0), 
  (1527004019,124785326133707,0), (1527327900,1065823520239,0), (1536359519,21362203205582,1), (1538554500,105956887547989,1), (1539575100,23776449458239,0), (1544014019,28459273811207,1), 
  (1545034619,113478540143207,1), (1545715019,44048565654332,0), (1552332600,5396856351364,1), (1553369519,51145636259957,0), (1562895119,88001876430707,1), (1563048900,25268654047114,1), 
  (1567998119,8660266583207,0), (1573101119,55428142112582,0), (1573254900,86230670787739,1), (1575296100,47979279985114,1), (1577847600,94747155514489,1), (1580399100,15405545666989,0), 
  (1580909400,100424811998989,0), (1581606119,7265115951332,0), (1588563900,114618953210239,1), (1593513119,116390158853207,0), (1599280200,8381265529114,0), (1603362600,57987969300739,1), 
  (1608975900,110433501314614,1), (1614265319,79582445660957,0), (1619181900,45286032678364,0), (1625662019,20088370019957,1), (1629234119,65436831428207,1), (1629914519,122116342316207,1), 
  (1631429100,67996658616364,1), (1634490900,73674315100864,0), (1637569019,3103927544957,1), (1645223519,10200998150582,0), (1648625519,41379581836832,1), (1649799900,102062597523364,0), 
  (1652878019,17298068756207,1), (1654392600,110579082250114,1), (1663934519,55573723048082,1), (1665108900,4341394568989,0), (1669701600,12857879295739,1), (1677356100,27052020506989,0), 
  (1677866400,112071286838989,0), (1687748519,21604838098082,1), (1688769119,106624104430082,1), (1689603300,49762646444989,0), (1690113600,8672427400114,0), (1691134200,52601474687239,0), 
  (1695726900,61117959413989,0), (1697104019,44291200546832,1), (1700319600,69634444140739,0), (1704758519,51388271152457,1), (1705779119,10298052107582,1), (1706459519,66977562995582,1), 
  (1710882119,57065927636957,1), (1718180100,18681116715739,0), (1718366519,49993120520582,1), (1721088119,24492193318832,0), (1726021019,57090191126207,1), (1729423019,88268774812457,1), 
  (1731294119,118027944377582,0), (1733845619,78357139453832,0), (1738592100,14495664820114,0), (1740479519,434943727457,0), (1741143600,61263540349489,0), (1741500119,85454210059457,0), 
  (1742350619,30194113292582,0), (1745072219,4693186090832,0), (1754257619,13209670817582,0), (1764107100,103845963983239,0), (1764617400,62755744938364,1), (1765314119,51485325109457,1), 
  (1767355319,95414372396582,1), (1768189500,27343182377989,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 56113771354442, [
  (5953500,50169216488192,1), (6820319,26986418729671,0), (8351219,105490938198046,1), (8505000,101668472421317,1), (10902719,68185823476171,1), (11056500,27058242977567,0), 
  (12757500,61391080266317,0), (15495419,51480411127546,0), (26365500,83834807822567,0), (33866219,110768247109921,1), (41520719,124962388321171,1), (43375500,48834724579442,1), 
  (43561919,19452605317546,1), (46113419,108256975972546,0), (51880500,94389425646317,1), (52747319,112151265997171,1), (54432000,19779196202567,0), (74844000,53444787536942,1), 
  (76545000,87777624825692,1), (77241719,107128723722421,0), (79282919,1618940718796,0), (79793219,69823609000546,1), (83349000,98999488603817,0), (87601500,58722096448817,1), 
  (91854000,18444704293817,1), (95102219,98211891423046,1), (95256000,87110378871317,1), (98674319,71206627887796,1), (102910500,115498661293817,0), (110411219,490688468671,0), 
  (112452419,21090390841921,0), (113967000,86443132916942,0), (118065719,14684829679921,0), (125720219,28878970891171,0), (125874000,74554023184442,0), (130126500,34276631029442,1), 
  (135415919,63672814475671,0), (136080000,28332076163192,1), (137781000,62664913451942,1), (138631500,79831332096317,0), (141183000,5221102652567,0), (142884000,39553939941317,1), 
  (143734500,56720358585692,0), (144585000,73886777230067,1), (148173419,3256726243171,0), (151389000,85108641008192,1), (153276419,54755982176296,1), (158193000,96330504786317,1), 
  (158379419,106255238109421,0), (159894000,4553856698192,0), (160744500,21720275342567,0), (160930919,68950123387546,0), (171801000,118774232342567,1), (173502000,26997584254442,0), 
  (183894419,111532547021296,0), (186956219,16322615204296,0), (191362500,9163919655692,0), (194610719,30516756415546,1), (202265219,44710897626796,1), (204306419,65310600000046,0), 
  (213475500,77162348278817,0), (213491819,31899775302796,0), (215176500,111495185567567,1), (230485500,42162265035692,1), (235588500,19051291525067,0), (236455319,74482198936546,0), 
  (237289500,53384128813817,0), (237986219,26877233028046,1), (240027419,47476935401296,0), (245130419,98976191334421,0), (248192219,3766259517421,1), (250233419,24365961890671,0), 
  (252598500,110160693658817,0), (256000500,52716882859442,0), (259402500,121382557436942,1), (259418819,117064622570296,0), (266563019,63054095499796,0), (271155719,46348683151171,1), 
  (275562000,69216055549442,1), (283913219,112042080295546,1), (285954419,6532297291921,1), (286464719,74736965573671,0), (286618500,40160527172567,0), (296824500,120048065528192,1), 
  (301927500,96937092017567,0), (303628500,5160443929442,1), (305329500,39493281218192,0), (305345819,76119984460921,0), (314020919,100613976858796,1), (317082719,5404045041796,1), 
  (318937500,61937008774442,0), (319123919,26003747415046,1), (321489000,113436264707567,0), (329840219,71097442186171,0), (331881419,91697144559421,0), (332545500,84380736330692,0), 
  (336984419,17086915115671,0), (347700719,62180609886796,0), (347854500,15047815798817,0), (351256500,83713490376317,1), (352107000,100879909020692,1), (352803719,113679865819921,0), 
  (354844919,8170082816296,0), (355355219,76374751098046,1), (364864500,106157217932567,0), (367602419,73863479960671,1), (373369500,25602433622567,0), (375921000,77101689555692,0), 
  (377808419,50752506450046,1), (387828000,65212579823192,1), (397199819,120340193619046,1), (398034000,18990632801942,1), (398730719,72735227710546,0), (401282219,35430112988671,1), 
  (403137000,121989144668192,1), (405874919,18724700640046,0), (408936719,49624254199921,1), (409090500,116044589801942,1), (410977919,70223956573171,1), (413343000,75767197646942,1), 
  (416591219,63818395411171,0), (416745000,18323386847567,0), (420147000,86989061425067,0), (420163319,36813131875921,0), (420997500,104155480069442,0), (426951000,98210925203192,1), 
  (427307519,108912090182296,0), (434605500,489722248817,1), (436306500,34822559537567,0), (443961000,63210841960067,0), (444657719,31790589601171,0), (447209219,120594960256171,0), 
  (447363000,5767031160692,1), (450765000,74432705738192,1), (456904919,29279318463796,0), (459456419,118083689118796,0), (460120500,11044340072567,1), (462518219,22873757301796,0), 
  (462672000,62543596005692,1), (465223500,114042851938817,1), (466074000,5099785206317,0), (467621219,74373013234921,0), (469662419,94972715608171,1), (472878000,16321648984442,0), 
  (474579000,50654486273192,1), (477827219,51262039724296,0), (479868419,71861742097546,0), (481383000,61876350051317,1), (482233500,79042768695692,1), (482419919,34556627375671,1), 
  (488187000,73098213829442,1), (489053819,38450917400296,0), (490584719,116955436868671,1), (492625919,11445653865046,1), (493136219,79650322146796,0), (494991000,84320077607567,1), 
  (497728919,62944909798171,0), (505383419,77139051009421,0), (508599000,106763805163817,0), (512851500,66486413008817,0), (513548219,33428375125546,1), (515589419,54028077498796,1), 
  (517630619,74627779872046,0), (519161519,27022813963546,1), (523754219,10317401614921,1), (528346919,119721474643171,1), (534964500,8375356255067,0), (536665500,42708193543817,1), 
  (543469500,53930057321942,0), (548572500,30819083811317,1), (551974500,99484758388817,0), (557077500,76373784878192,0), (557944319,40088702924671,0), (561516419,13083439389421,0), 
  (563881500,87595648656317,1), (566619419,64582695322546,0), (569835000,81651093790067,0), (571722419,116081951255671,0), (572386500,7040864346317,0), (574087500,41373701635067,0), 
  (580907819,82671126558421,1), (584479919,55665863023171,1), (587695500,63817429191317,1), (592644719,11955187139296,1), (594685919,32554889512546,0), (597051000,429063525692,0), 
  (600299219,26149328350546,0), (604705500,28817345948192,0), (607953719,40343469561796,1), (608107500,97483020525692,0), (612360000,57205628370692,0), (620014500,85593910793192,1), 
  (620200919,37832198424421,1), (620865000,102760329437567,0), (623262719,68731751984296,1), (625117500,62482937282567,0), (625968000,79649355926942,1), (626818500,96815774571317,1), 
  (631071000,56538382416317,1), (633622500,108037638349442,0), (635509919,66220480846921,0), (640426500,119259502127567,0), (640612919,117719736780046,1), (642978000,44649272683817,0), 
  (643164419,80414622058171,1), (649798319,84308912082796,1), (651329219,36703946174296,1), (651483000,90203973750692,0), (653370419,57303648547546,1), (669343500,72370309151942,1), 
  (674292719,79286369808046,0), (676333919,99886072181296,0), (676844219,41981255086171,1), (686353500,37370225908817,1), (689091419,39469983948796,1), (692307000,31425671042567,0), 
  (694858500,82924926975692,0), (697410000,8314697531942,1), (702513000,111313209398192,0), (709317000,122535073176317,1), (710167500,13592006443817,0), (718688819,85946697607171,1), 
  (719523000,76313126155067,0), (720219719,38341731698671,1), (722260919,58941434071921,0), (722771219,1036616976796,1), (725833019,31936170536671,0), (726327000,87534989933192,1), 
  (727363919,110440690005046,1), (730579500,47257597778192,1), (732466919,35830460561296,0), (741652319,2419635864046,0), (742486500,35368488045692,0), (745224419,101523857705671,1), 
  (748440000,29423933179442,1), (755430419,78412884195046,0), (756945000,74978634246317,0), (768187919,17996795962546,0), (768698219,86201464244296,0), (773104500,22812132358817,1), 
  (778393919,120995307828796,1), (779058000,16867577492567,0), (780759000,51200414781317,0), (781609500,68366833425692,1), (785862000,28089441270692,0), (786712500,45255859915067,1), 
  (789110219,39979517223046,1), (793192619,81178921969546,1), (794723519,33573956061046,0), (799316219,16868543712421,1), (801171000,84866006115692,0), (801357419,37468246085671,0), 
  (802872000,119198843404442,0), (803722500,10255776671942,0), (810542819,4057421388421,0), (814114919,103161643230046,0), (814625219,45256826134921,0), (814779000,107309733671942,1), 
  (826872419,42745554997546,1), (829934219,73645108557421,1), (830088000,37976813140067,0), (834340500,123808906361942,1), (835037219,125144364490546,0), (840650519,118738803328546,1), 
  (845243219,102033390979921,0), (847098000,2976729896942,1), (847284419,122633093353171,0), (849835919,85327978631296,1), (853051500,123141660407567,1), (855603000,48531430963817,1), 
  (860041919,62217005120671,0), (863257500,76919713386317,1), (864958500,111252550675067,0), (873463500,30697766365067,1), (879433319,5695206912796,1), (880267500,41919630143192,0), 
  (880964219,84199726381171,1), (883005419,104799428754421,1), (886577519,77794165219171,0), (887071500,53141493921317,0), (888108419,30189199310671,0), (891170219,61088752870546,0), 
  (893211419,81688455243796,1), (895576500,98696194988192,1), (898824719,75282894081796,1), (902380500,109918058766317,0), (903231000,974992033817,1), (905968919,21272367011296,0), 
  (906633000,69640666611317,0), (916174919,124270878877546,1), (916839000,23418719590067,1), (918540000,57751556878817,0), (919390500,74917975523192,1), (921788219,117865317715546,0), 
  (926194500,86139839301317,1), (926891219,43255088271796,1), (929442719,5949973549921,1), (932998500,97361703079442,1), (939802500,108583566857567,1), (941689919,3438702412546,1), 
  (942354000,33973337413817,1), (947457000,10862363903192,1), (948307500,28028782547567,0), (949854719,85837511905546,1), (955111500,39250646325692,0), (955468019,79431950743546,0), 
  (956998919,31826984835046,1), (961915500,50472510103817,0), (962101919,83326240768171,1), (964467000,101971766036942,1), (964653419,46021126046296,1), (971287319,49915416070921,1), 
  (972972000,21416981726942,1), (975369719,91114820817421,0), (975523500,72916237660067,0), (977224500,107249074948817,1), (987616919,88603549680046,1), (988281000,78193546571942,1), 
  (990678719,119503103239921,0), (990832500,3583317128192,1), (994234500,72248991705692,1), (995085000,89415410350067,0), (995781719,44892873796171,0), (997822919,65492576169421,1), 
  (998333219,7587759074296,1), (1005987719,21781900285546,1), (1007842500,94692719261942,0), (1013796000,88748164395692,0), (1017198000,31304353596317,1), (1017214319,8970777961546,1), 
  (1020786419,108074999803171,1), (1024002000,42526217374442,1), (1025703000,76859054663192,0), (1032507000,88080918441317,0), (1034208000,122413755730067,1), (1047322019,123652159901671,0), 
  (1048852919,76047193993171,1), (1051914719,106946747553046,1), (1053955919,1436964549421,0), (1056321000,64302698976317,0), (1063141319,94135625229046,0), (1067377500,35247170599442,0), 
  (1069929000,86746426532567,0), (1070285519,40125098158546,1), (1074878219,23419685809921,0), (1079284500,23358060866942,1), (1080135000,40524479511317,0), (1082532719,37613827021171,1), 
  (1090187219,51807968232421,1), (1090341000,120412017866942,0), (1102434419,49296697095046,0), (1103098500,125689326778817,0), (1105496219,80196250654921,0), (1105650000,51079097335067,1), 
  (1108201500,102578353268192,1), (1113304500,79467379757567,0), (1114681619,46785425957671,1), (1115856000,4857150313817,1), (1117743419,77684979517546,1), (1122846419,3074750073796,1), 
  (1125397919,91879120728796,0), (1131165000,61633715158817,0), (1133562719,48168444844921,0), (1133716500,113132971091942,1), (1135603919,68768147218171,0), (1136268000,38522741648192,0), 
  (1140706919,120267403151296,1), (1151423219,39251612545546,1), (1151577000,95299306493192,1), (1156526219,90750868478671,0), (1158567419,111350570851921,1), (1159077719,53445753756796,0), 
  (1168587000,60299223250067,1), (1177092000,105853924316942,0), (1177942500,123020342961317,0), (1177958819,54828772644046,0), (1179643500,31243694873192,1), (1181530919,27823509108796,0), 
  (1184746500,8132721362567,1), (1191550500,19354585140692,0), (1192401000,36521003785067,1), (1193251500,53687422429442,0), (1194952500,88020259718192,1), (1200922319,97411196277796,0), 
  (1204494419,70405932742546,1), (1205004719,12501115647421,0), (1206859500,76131149985692,0), (1208560500,110463987274442,1), (1209597419,121905188675671,0), (1212659219,26695256858671,0), 
  (1212813000,70186595119442,0), (1214700419,47294959231921,1), (1220467500,98574877541942,1), (1223869500,41131066742567,1), (1223885819,13884134534671,1), (1224720000,58297485386942,1), 
  (1230673500,52352930520692,1), (1237663919,89877382865671,1), (1247683500,17352847277567,1), (1251085500,86018521855067,1), (1254487500,28574711055692,0), (1261291500,39796574833817,1), 
  (1262992500,74129412122567,0), (1266394500,16685601323192,1), (1268946000,68184857256317,1), (1269796500,85351275900692,1), (1269812819,99048981802171,0), (1271343719,51444015893671,0), 
  (1273384919,72043718266921,1), (1274049000,45073883745692,1), (1275426119,92643420640171,1), (1276600500,96573139678817,0), (1276957019,45038454731671,0), (1278301500,4796491590692,0), 
  (1283404500,107795003456942,0), (1283590919,48932744756296,1), (1285105500,16018355368817,0), (1286142419,11627630034421,0), (1294307219,94026439527421,1), (1294461000,78739475080067,0), 
  (1296348419,114626141900671,1), (1296858719,56721324805546,1), (1297012500,4129245636317,0), (1309105919,54210053668171,0), (1309770000,9406554548192,1), (1312167719,85109607228046,1), 
  (1315723500,3461999681942,0), (1316574000,20628418326317,1), (1317270719,10499377784296,1), (1319311919,31099080157546,1), (1319822219,99303748439296,1), (1321353119,51698782530796,1), 
  (1337836500,71460428305067,1), (1338687000,88626846949442,0), (1338703319,100686767326546,1), (1345491000,99848710727567,1), (1347192000,8072062639442,1), (1353996000,19293926417567,1), 
  (1360800000,30515790195692,0), (1362501000,64848627484442,1), (1363197719,95664225051796,1), (1365749219,58359110329921,1), (1367604000,41737653973817,0), (1368811019,89258663889796,1), 
  (1369305000,76070491262567,0), (1373557500,35793099107567,0), (1375444919,93152953914421,0), (1376109000,87292355040692,0), (1377810000,121625192329442,1), (1381058219,86747392752421,1), 
  (1384614000,6737570730692,0), (1384630319,59742129217171,1), (1388866500,92569663952567,1), (1391418000,17959434508817,1), (1399923000,63514135575692,1), (1400773500,80680554220067,0), 
  (1401624000,97846972864442,0), (1404021719,3220331009296,0), (1411676219,17414472220546,1), (1421371919,52208315805046,0), (1423923419,14903201083171,0), (1426985219,45802754643046,0), 
  (1429690500,33791361244442,1), (1430541000,50957779888817,1), (1430557319,18797491107796,1), (1434129419,117901712949421,1), (1437345000,62179643666942,0), (1437701519,90896449414171,1), 
  (1442294219,74191037065546,1), (1444149000,73401507445067,1), (1444335419,94790739438796,1), (1446700500,124900763378192,1), (1452654000,118956208511942,1), (1453520819,61379914741546,1), 
  (1455051719,13774948833046,0), (1455205500,44345979068192,0), (1457092919,34374651206296,1), (1457603219,102579319488046,0), (1457757000,95845235001317,0), (1472912219,4858116533671,0), 
  (1478015219,56357372466796,1), (1480056419,76957074840046,0), (1480566719,19052257744921,1), (1488221219,33246398956171,0), (1490076000,117621716603192,1), (1490262419,53846101329421,0), 
  (1496029500,111677161736942,1), (1498581000,37066932293192,1), (1499431500,54233350937567,0), (1503019919,119539498473796,1), (1513039500,76677078493817,0), (1521544500,122231779560692,1), 
  (1522411319,63017700265921,0), (1523942219,15412734357421,0), (1525983419,36012436730671,0), (1529555519,9007173195421,1), (1530049500,41676995250692,1), (1534148219,118411246223671,0), 
  (1536853500,52898859028817,1), (1538554500,87231696317567,1), (1541802719,6495902058046,1), (1541956500,29787885518192,1), (1545374819,105600123899671,1), (1546209000,115619978740067,0), 
  (1552162500,109675423873817,0), (1552519019,51589596829171,0), (1557111719,34884184480546,1), (1559152919,55483886853796,0), (1561518000,46287058208192,0), (1562368500,63453476852567,0), 
  (1564766219,49078325691796,1), (1569172500,74675340630692,0), (1569869219,100577581624921,0), (1571910419,121177283998171,1), (1572420719,63272466903046,0), (1572574500,17231529831317,1), 
  (1575976500,85897204408817,1), (1576827000,103063623053192,1), (1582116419,98066310487546,1), (1582780500,97119068186942,1), (1584667919,60761195765671,1), (1585332000,22508838743192,1), 
  (1587729719,91660749325546,1), (1590435000,125507350609442,0), (1591285500,16564283876942,0), (1594873919,37650222255046,0), (1595538000,102396377098817,0), (1596915119,58249924628296,1), 
  (1599790500,62118984943817,1), (1599976919,89149478188171,1), (1606594500,73340848721942,0), (1607631419,103343619399421,0), (1613398500,84562712500067,0), (1615796219,59632943515546,0), 
  (1615950000,9952483056317,1), (1618347719,22327828793671,1), (1618501500,61451738989442,1), (1620202500,95784576278192,1), (1622940419,5622416445046,1), (1633656719,50716111216171,1), 
  (1638063000,77950911679442,0), (1640800919,122815069522546,0), (1641311219,64910252427421,1), (1648965719,79104393638671,1), (1650820500,83228220591317,1), (1653558419,62398981290046,0), 
  (1656774000,77283665725067,1), (1659325500,2673436281317,0), (1673784000,42283582481942,0), (1683990000,122171120837567,1), (1684686719,61270729039921,1), (1686727919,81870431413171,1), 
  (1690300019,54865167877921,1), (1691830919,7260201969421,0), (1694892719,38159755529296,1), (1696933919,58759457902546,0), (1697598000,18505363016942,1), (1699299000,52838200305692,0), 
  (1702547219,52353896740546,0), (1702701000,121503874883192,1), (1706953500,81226482728192,1), (1710355500,23782671928817,0), (1722262500,11893562196317,0), (1725510719,94936320374296,1), 
  (1733319000,108947519196317,0), (1736721000,51503708396942,1), (1746076500,114224828108192,1), (1751179500,91113854597567,0), (1763783219,39797541053671,1), (1765638000,4614515421317,1), 
  (1768189500,56113771354442,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (238206805711875, 228322016523308, [
  (1225919,141465619020079,1), (1360800,88697767634183,1), (2797200,113354864598683,1), (3061800,92822560806683,0), (3175200,220141176731183,1), (5194919,225680146291954,1), 
  (5518800,72313172532308,1), (5745600,88743598669433,0), (6102119,20334192854329,1), (6577200,228390763076183,0), (6820319,105900735666079,1), (7333200,203756581629308,1), 
  (7975800,51803784257933,1), (9487800,2535421364183,0), (9865800,109321733496683,0), (10751519,10090956475954,0), (10864919,73750264438204,0), (11377800,60053370602933,0), 
  (11998919,233929732636954,1), (14023800,92937138394808,1), (15816719,74460645484579,1), (16291800,19034594054183,1), (16783200,14932716399308,0), (18462719,51201395095204,1), 
  (19407719,25879748119579,1), (19882800,80677336465433,0), (19936919,164151981468829,1), (20185200,23182302744308,1), (21508200,158727589496183,1), (22582919,140892731079454,0), 
  (23473800,142320078876683,1), (23830319,126524701528579,0), (24132719,137478318953329,0), (24283919,142955127665704,1), (24910200,166977175841183,0), (25477200,88949838328058,0), 
  (25930800,121810690602308,1), (26022719,86835025002079,0), (26157600,138241116739433,0), (26173919,92311833714454,1), (27216000,56111901571433,1), (27858600,142365909911933,1), 
  (28668719,63575774612704,0), (29786400,162921129221558,0), (29899800,52032939434183,0), (30369719,65638171198954,0), (30391200,47931061779308,1), (31314719,40316524223329,1), 
  (31617119,51270141648079,0), (32319000,68486281088933,0), (32410919,20471685960079,0), (32788919,153267110596954,0), (33415200,187601141703683,1), (34549200,31546466677433,0), 
  (35472719,71825360957704,1), (36228719,99209404519579,1), (36417719,46503713982079,1), (37422000,80860660606433,0), (38421119,59519727993079,1), (38518200,199975521221183,1), 
  (38593800,126050061362933,1), (38782800,179443217429183,0), (38896200,68555027641808,1), (39214919,28721272305079,0), (39441719,156039888229579,0), (39652200,43920846194933,0), 
  (39819719,50628507154579,0), (41239800,158933829154808,1), (42298200,76804613986808,1), (42541319,149211063977329,1), (43183919,112935799576954,0), (44641800,167183415499808,1), 
  (46434719,111583784037079,1), (46472519,53401284787204,0), (47098800,146674027225433,1), (47644319,155398253736079,0), (47719919,39033255236329,1), (49345319,157460650322329,1), 
  (49744800,179557795017308,0), (51121919,43158048408829,1), (52012800,105655250676683,1), (52504200,101553373021808,0), (53260200,76919191574933,0), (55301400,224793026809058,0), 
  (55657919,207462309780079,0), (56095200,163196115433058,1), (56829719,71252473017079,1), (57229200,7141440406808,0), (57607200,113927752539308,1), (58303919,184203059390704,0), 
  (58530719,73314869603329,1), (59194800,228940735499183,1), (60706800,179672372605433,0), (61554719,182851043850829,1), (61705919,188327852563204,0), (61743719,130145353313329,0), 
  (62937000,142732558193933,0), (63579600,228986566534433,1), (64638000,146857351366433,0), (65507400,11334980132183,0), (65620800,138653596056683,1), (65809800,192046752122933,0), 
  (66090719,108948499510204,1), (66981600,237236152879433,0), (67338119,94580469959329,0), (68131919,63782014271329,1), (68509919,196577438908204,1), (69211800,200296338467933,1), 
  (70270200,118167123299933,1), (70723800,151027975574183,1), (70912800,204421131640433,1), (71193719,115135689268954,1), (71442000,163356524056433,1), (72138719,89814042293329,0), 
  (72802800,23732275167308,0), (73143000,167481317228933,0), (75162719,199350216540829,0), (76960800,7347680065433,1), (78019200,163425270609308,1), (78775200,138791089162433,0), 
  (80929800,175776734609183,1), (81307800,44356241029808,1), (82155719,154894112348329,0), (82306919,160370921060704,0), (82647119,113142039235579,0), (83440919,82343583547579,1), 
  (87922800,7462257653558,1), (88225200,188174029644308,0), (88921919,221326197943204,1), (88959719,163143698693329,1), (88981200,163539848197433,0), (89110919,168620507405704,1), 
  (90660719,165206095279579,0), (91324800,15711843998558,1), (91378919,12565832379454,0), (91627200,196423615989308,0), (92550719,114562801328329,0), (93328200,200548409161808,0), 
  (93873719,222036578989579,0), (94024919,227513387701954,0), (94915800,77354586409808,1), (95218200,19859552688683,1), (95574719,224098975575829,1), (95725919,229575784288204,0), 
  (96352200,102011683374308,1), (96427800,28086223516058,0), (96919200,23984345861183,0), (97275719,226161372162079,0), (97464719,173455681624579,0), (97615919,178932490336954,0), 
  (98658000,229353214816433,0), (99165719,175518078210829,1), (101530800,40460603033558,0), (101833200,221172375024308,0), (102756719,126937180845829,0), (103059119,137890798270579,0), 
  (103852919,107092342582579,0), (104230919,1680961507579,1), (104857200,122635649236808,1), (105969719,183767664555829,1), (106444800,237648632196683,0), (106687919,31127401655704,0), 
  (107163000,11770374967058,0), (107859719,133124370604579,0), (109863119,146140384615579,0), (109960200,135010028754308,1), (110656919,115341928927579,0), (110883719,4453739140204,1), 
  (111094200,217162159439933,1), (112681800,93968336687933,0), (112735919,11992944438829,1), (113983319,235831720599829,0), (114496200,225411745784933,0), (115138800,73458948413558,0), 
  (116083800,102217923032933,0), (118027919,203681249371954,0), (118540800,81708534758558,1), (119086319,3812104646704,1), (120787319,5874501232954,1), (122472000,48893513519558,0), 
  (122563919,129778705031329,1), (123454800,40689758209808,1), (123643800,94082914276058,1), (124642919,26429720542579,1), (124831919,211930835716954,1), (125155800,44814551382308,1), 
  (126570719,155810733053329,1), (127045800,102332500621058,0), (128671200,180382753651808,0), (129745919,32616910301329,0), (130636800,163975243032308,1), (132073200,188632339996808,0), 
  (132148800,114706880138558,1), (132640200,110605002483683,1), (133093800,143465854757933,1), (133147919,36741703473829,1), (133185719,216766009935829,0), (133903919,64125747035704,1), 
  (134379000,77767065727058,1), (135739800,176349622549808,1), (135831719,193506759546454,0), (136080000,81891858899558,0), (137532719,195569156132704,0), (137554200,69586225934933,1), 
  (138423600,172270660412558,0), (138780119,181201126581829,1), (139573919,150402670893829,1), (139951919,44991289818829,0), (141501719,41576877692704,1), (141690719,227077992867079,0), 
  (141712200,53201630833058,1), (142279200,213381099031808,0), (142408919,74437729966954,1), (142635719,201756345891454,1), (143391719,229140389453329,1), (143580719,176434698915829,0), 
  (144109919,76500126553204,1), (144244800,196973588412308,0), (144585000,102515824762058,1), (145681200,221630685376808,1), (145945800,201098381584808,1), (146604719,47764067451454,1), 
  (146815200,65576010350558,0), (148078919,160714653825079,0), (148402800,180588993310433,1), (148456919,55303272750079,0), (149461200,98459778142433,1), (149704319,40935243199204,1), 
  (150217200,73825596695558,0), (150346919,4659978798829,1), (151896719,1245566672704,0), (152371800,110811242142308,1), (156508319,49184829544204,1), (156907800,201212959172933,1), 
  (158193000,135514170142058,0), (158284919,173089033342579,1), (159364800,180703570898558,0), (160401719,11557549603954,0), (160876800,131435208004808,0), (161346719,224442708340204,0), 
  (162291719,199121061364579,0), (162766800,188953157243558,0), (162820919,99186489001954,1), (163069200,131458123522433,1), (163258200,184851279588683,1), (163992719,201183457950829,0), 
  (164770200,135582916694933,0), (165693719,203245854537079,1), (166660200,193100865933683,1), (166714319,61559209061704,1), (167794200,37046190907433,1), (168717719,74575223072704,1), 
  (168814800,230086511380433,1), (169041600,8310131805683,1), (169624919,107436075346954,1), (170607719,23931929121454,0), (171460800,24763473460433,1), (172783800,160308760212308,0), 
  (172972800,213701916278558,0), (173275200,156206882557433,1), (174198719,213557837468329,1), (175203000,176762101867058,1), (175672919,88301618130079,0), (176866200,217849624968683,1), 
  (177222719,84887206003954,1), (177411719,32181515466454,0), (177433200,139822287455558,1), (177886800,172683139729808,1), (178075800,226076295796058,0), (178129919,117748058278204,0), 
  (179112719,34243912052704,0), (179301719,219745027227079,0), (179830919,119810454864454,0), (179965800,45387439322933,1), (181666800,49512232495433,0), (182023319,80120778337954,1), 
  (182536200,152196666973058,1), (183799919,204024982136329,0), (184177919,98613601061329,0), (184707119,236885834410579,0), (185425319,84245571510454,1), (186067919,47970307110079,0), 
  (186580800,8493455946683,0), (187525800,37252430566058,1), (189356519,226642598032204,0), (190528319,90432761269204,1), (190603919,212274568481329,1), (192229319,92495157855454,1), 
  (195085800,29117421809183,0), (195388200,209829193799933,0), (196084919,113050377165079,0), (196122719,54867877915204,1), (196144200,185195012353058,1), (197067719,29546230939579,0), 
  (198487800,37367008154183,0), (198541919,142496817313204,0), (198979200,33265130499308,1), (199713719,6286980550204,0), (200113200,115417261184933,1), (201414719,8349377136454,0), 
  (202381200,41514716844308,1), (202435319,104869537372954,0), (203590800,49741387671683,1), (204082200,45639510016808,0), (204438719,117885551383954,1), (204535800,78500362291058,1), 
  (204627719,65179860846454,1), (205345919,150746403658204,1), (206463600,99055581600683,0), (207181800,111384130082933,0), (207273719,41920610457079,0), (208693800,62115767189183,1), 
  (209919719,18661360067704,1), (210222119,29614977492454,1), (210924000,25175952777683,1), (211015919,237023327516329,0), (212020200,144290813392433,0), (212095800,70365353534183,0), 
  (212587200,66263475879308,1), (212943719,128197534315204,1), (213132719,75491843777704,0), (213607800,21096990640433,1), (213721200,148415606564933,0), (213850919,161058386589454,0), 
  (214077719,50170196802079,0), (215022719,24848549826454,1), (215551919,163120783175704,1), (217026119,37864563837454,1), (217123200,156665192909933,1), (217198800,82739733051683,1), 
  (217387800,136132889117933,0), (217819919,7066108149454,1), (218424719,28973342998954,0), (219520919,9128504735704,1), (220903200,33494285675558,0), (221659200,8860104228683,0), 
  (221788919,91280635421329,1), (222301800,95114112569183,0), (223338719,87866223295204,0), (223813800,45845749675433,1), (225039719,89928619881454,1), (225703800,103363698914183,0), 
  (225892800,156756854980433,1), (229726919,21502884253204,1), (231109200,58243044710558,1), (231805919,156360705476329,1), (231843719,98178206226454,1), (232788719,72856559250829,0), 
  (234511200,66492631055558,0), (234754319,144055072511704,0), (235834200,202037917807433,0), (236212200,70617424228058,1), (236757719,157071086522704,0), (236908919,162547895235079,1), 
  (237799800,185630407187933,1), (238102200,128135373466808,0), (238156319,148179865684204,0), (238458719,159133483108954,0), (238609919,164610291821329,0), (239236200,210287504152433,0), 
  (239803200,132260166639308,0), (240159719,161195879695204,1), (240310919,166672688407579,1), (240483600,181551445050683,0), (240499919,113966997870079,0), (241542000,99422229882683,0), 
  (242049719,110552585743954,0), (242902800,198004786705433,0), (242994719,85230938768329,1), (243243000,103547023055183,0), (244225800,95343267745433,1), (244414800,148736423811683,0), 
  (245489519,56494879666579,0), (245586600,193925824568183,1), (245640719,61971688378954,0), (246645000,111796609400183,1), (246736919,42126850115704,0), (247114919,174922274752579,1), 
  (248853719,118802172088954,0), (249328800,107717647262933,1), (249442200,235036263187433,0), (249517800,161110803329183,0), (249798719,93480525113329,1), (250047000,120046195745183,0), 
  (250554719,120864568675204,0), (251272919,206431111486954,0), (251748000,124170988917683,0), (252844200,5079043820558,1), (252919800,169360389674183,1), (253108800,222753545740433,0), 
  (253222200,111865355953058,0), (253465319,166741434960454,0), (253767719,177695052385204,0), (255241919,52438833046954,0), (255565800,202244157466058,1), (255619919,185234257683829,0), 
  (257509919,134590963732579,0), (258967800,210493743811058,0), (259534800,132466406297933,0), (259912800,1045912718558,1), (260760719,133238948192704,1), (260798519,75056448942829,1), 
  (260911919,138715756905079,0), (261424800,189984355536683,0), (261613800,5170705891058,1), (263671319,179115814477954,1), (264070800,222868123328558,1), (266338800,148965578987933,1), 
  (266830200,144863701333058,1), (267715919,146965343250079,0), (268509719,116166887562079,0), (269265719,143550931123954,1), (269929800,210608321399183,1), (269983919,229117473935704,1), 
  (271933200,157238080850558,1), (272856719,94970033758954,0), (273520800,34044258098558,0), (273823200,214756030089308,0), (273877319,191490193995454,1), (274179719,202443811420204,1), 
  (274330919,207920620132579,0), (274957200,58701355063058,1), (275032800,222982700916683,1), (275524200,218880823261808,0), (276220919,157277326181329,1), (276787919,237367060280704,1), 
  (277770719,153862914055204,1), (277905600,34090089133808,0), (279833400,54645308443433,1), (279946800,181963924367933,0), (280135800,235357080434183,0), (280416719,130603663665829,1), 
  (281210519,99805207977829,0), (281307600,42339675478808,0), (281361719,105282016690204,1), (282366000,198417266022683,0), (282457919,85437178426954,1), (283462200,79325320925558,1), 
  (284029200,1297983412433,1), (284385719,214818190937704,0), (284596200,161477451611183,0), (285163200,83450114098058,1), (285519719,136790853424579,1), (285768000,206666852367683,0), 
  (286464719,111469206448954,1), (288468119,124485220459954,1), (288829800,71167396651058,1), (288943200,198486012575558,0), (289186319,210051763271704,1), (289261919,93686764771954,1), 
  (289699200,173851831128683,1), (289866719,115593999621454,1), (291286800,50658008376683,0), (291870119,128610013632454,1), (293101200,182101417473683,1), (293743800,30148620102308,1), 
  (294688800,58907594721683,0), (294780719,174486879917704,1), (295633800,87666569341058,1), (296632919,182026085216329,0), (297145800,38398206447308,0), (297766919,103998747703204,0), 
  (299392319,222426142789204,0), (299791800,71281974239183,1), (301584719,182736466262704,0), (302059800,235586235610433,1), (302248800,50772585964808,1), (302551200,231484357955558,1), 
  (303247919,4774556386954,1), (303307200,206850176508683,1), (303436919,190275671561329,1), (304986719,186861259435204,1), (306142200,54920294654933,0), (306196319,230675729134204,0), 
  (307654200,5651931761183,1), (308350919,10961746145704,1), (308577719,138280362070204,0), (309241800,120664914721058,1), (309598319,234800522306704,1), (310678200,145322011685558,1), 
  (311790719,195110845780204,0), (311925600,116585952583808,1), (312984000,34456737415808,0), (313491719,197173242366454,0), (314344800,133039294238558,1), (315554400,141265965065933,0), 
  (315856800,83770931344808,1), (316159200,26275897623683,0), (317028600,128960332101308,0), (317082719,148592345001454,1), (318087000,46831116933308,1), (318178919,128747506738204,0), 
  (318556919,23336125663204,0), (319750200,87918640034933,1), (320317200,9891302521808,1), (321013919,52782565811329,1), (321240719,180101181735829,1), (321996719,207485225297704,1), 
  (322185719,154779534760204,0), (322714919,54844962397579,0), (323190000,59205496450808,0), (324550800,157788053273558,1), (324907319,15155285871079,0), (324982919,136997093083204,1), 
  (325209719,26108903295829,1), (325420200,22265682039308,1), (325587719,158904327932704,0), (326683919,139059489669454,1), (327007800,137278664999183,1), (328822200,30515268384308,0), 
  (328951919,221211620355079,1), (331354800,174287225963558,1), (332202719,219859604815204,1), (332353919,225336413527579,1), (332694119,178107531702454,1), (333055800,178412019136058,1), 
  (335113319,27529665388579,1), (335512800,157902630861683,1), (336798000,92203841830808,0), (336889919,151433869186954,0), (337305719,226046794573954,0), (337780800,84000086521058,1), 
  (339006719,228109191160204,1), (339157919,233585999872579,1), (341069400,203137862653433,1), (341425919,77531324846329,1), (341863200,141540951277433,0), (341917319,35779251733579,1), 
  (342597719,179528293795204,0), (343375200,92272588383683,1), (344071919,54272074456954,0), (344298719,181590690381454,1), (344962800,207285571343558,0), (345265200,149790537622433,1), 
  (345319319,39904044906079,1), (346399200,231942668308058,0), (346966200,153915330794933,1), (347322719,52920058917079,1), (347473919,58396867629454,1), (347511719,214368379579,1), 
  (348229919,85780911191329,0), (348705000,121077394038308,1), (349212719,2276764965829,1), (350157719,215161923702079,1), (352749600,215580988723808,0), (352803719,191902673312704,0), 
  (353106119,202856290737454,0), (354904200,14359828458683,1), (354979800,178641174312308,0), (355471200,174539296657433,0), (355827719,63232041848329,1), (356038200,96511959144308,1), 
  (356605200,18484621631183,0), (357210000,141701359900808,0), (357906719,198089863071454,1), (358435919,98155290708829,1), (360007200,26734207976183,1), (360271800,6201904184183,1), 
  (360628319,58465614182329,0), (360703919,180307421394454,0), (362404919,182369817980704,0), (362782919,76958436905704,1), (362955600,2122942046933,1), (363312119,215230670254954,0), 
  (363787200,141770106453683,0), (364030319,62590407354829,0), (364543200,117135925006808,0), (364672919,26315142954454,1), (366697800,154121570453558,1), (367075800,22701076874183,1), 
  (367923719,24963127414579,0), (368074919,30439936126954,0), (368776800,26825870046683,1), (369133319,68777597113579,0), (372519000,178824498453308,1), (373501800,170620743143558,0), 
  (373993200,166518865488683,0), (374689919,91395213009454,1), (374749200,141884684041808,0), (375672719,7891066783954,0), (376617719,220776225520204,1), (377146919,120841653157579,1), 
  (378718200,72106932873683,0), (379096200,178893245006183,1), (379792919,97582402768204,0), (380986200,236411194244933,1), (381342719,94167990642079,1), (382120200,80356519218683,0), 
  (383043719,96230387228329,0), (383232719,43524696690829,0), (383383919,49001505403204,1), (383950919,129091239502579,0), (387298800,18805438877933,1), (389529000,220072430178308,0), 
  (389620919,215368163360704,1), (389998919,109956782285704,0), (392682719,28515032646454,1), (392931000,228322016523308,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 2085853536826406, [
  (6820319,544707665506678,0), (8861519,1113310404335803,1), (10886400,290124829178531,0), (12263519,1346361218582053,0), (14968800,420674533088156,1), (20752200,69654634108406,0), 
  (25174800,1818979418565656,0), (43885800,809436289596281,1), (47304119,745378853348803,0), (75184200,1810317352903406,1), (85406519,2069231222062678,0), (87431400,58105213225406,1), 
  (100715519,974098634763928,1), (103096919,1994778705299053,0), (108540119,652571006967553,1), (109220519,1556725670379553,1), (112606200,1935092346371531,1), (116008200,971953140592781,1), 
  (119410200,8813934814031,0), (129632519,811169304450178,1), (134719200,2106271263030281,0), (146642519,1976423375681428,1), (147663119,1188794119392553,0), (153090000,1621814304920156,0), 
  (154467119,1654895747885053,0), (161935200,832741371020906,1), (162955800,1401344109850031,1), (165337200,2013463416649031,1), (175219319,1361416713661678,0), (175559519,1813494045367678,0), 
  (179285400,1923542925488531,1), (190868519,718361458068928,1), (198676800,2007688706207531,1), (211280519,2116666343546428,1), (224191800,1215728417087531,0), (231012119,466955314205053,1), 
  (249706800,423768127967531,0), (258892200,1253470274615906,1), (270135119,1003178426630053,1), (271495919,667626502047178,0), (273520800,113377441736906,1), (274201200,1207066351425281,0), 
  (275562000,1250582919395156,0), (281005200,1424649191274656,1), (284407200,461509985495906,0), (286804919,1716355166155303,1), (292248119,374147467823803,1), (292928519,1278302131235803,0), 
  (304138800,20569595355656,0), (310942800,238152435205031,0), (311623200,1331841344893406,1), (313000319,80668433600428,0), (316045800,937304877943781,1), (321489000,1111371149823281,0), 
  (330350519,1697999836537678,1), (332731919,574818655665928,1), (333752519,1931050650783928,0), (336457800,1590053397491906,0), (344979119,1842573837233803,1), (346663800,844497031562531,0), 
  (353484119,281339621442553,1), (365374800,1978815154000031,1), (367075800,1497245551110656,0), (372859200,1146225652130906,1), (379663200,1363808491980281,0), (382725000,925755457060781,0), 
  (387487800,6132819251906,0), (396009119,1050613548113803,1), (396673200,835834965900281,1), (403477200,1053417805749656,0), (408920400,1227484077629156,1), (411318119,2099342212221928,0), 
  (430029119,1237260439169428,1), (435812519,347130072543928,1), (438534119,1819887474785053,1), (440899200,1178192799217781,1), (446018519,1046282515282678,0), (450781319,943781404946053,1), 
  (451121519,1395858736652053,1), (452142119,608229480363178,1), (468131519,417251556476428,1), (469152119,1773483551594428,0), (474579000,647331917917031,0), (475956119,95723928680053,0), 
  (486826200,1038981029645906,1), (487863119,911401778541928,0), (489547800,1126014165585656,0), (495331200,774994266605906,0), (497048519,254322226162678,0), (502815600,2086266016143656,0), 
  (512357519,1303050890270803,0), (517444200,946173183264656,1), (517460519,1652627111640178,0), (520165800,1033206319204406,0), (528687119,1564150298090053,1), (529367519,324443710095178,1), 
  (530388119,1680675705213178,1), (532769519,557494524341428,0), (540577800,1685954838752531,1), (541258200,635782497034031,1), (545680800,241246030084406,1), (552501119,1051644746406928,1), 
  (557944319,1853298299482303,0), (567810119,2100373410515053,1), (571876200,542974650652781,0), (578680200,760557490502156,0), (580381200,278987887612781,0), (595026119,1820918673078178,1), 
  (595690200,232583964422156,1), (596710800,801186703251281,0), (605232119,376209864410053,1), (605896200,1630888849899656,0), (608293919,157183346950303,0), (613737119,958836900025678,0), 
  (614417519,1862991563437678,1), (626308200,139776118040906,0), (629046119,2007565564133803,0), (632431800,1407531299608781,0), (637551119,446331348342553,1), (640596600,1668630707428031,1), 
  (642978000,136888762820156,0), (649798319,1714086529910428,1), (650138519,22302610209553,1), (651839519,138828017332678,1), (655241519,371878831578928,0), (657946800,615571010488781,0), 
  (674973119,866029053644428,0), (686863800,1004332766996906,1), (690282119,1914757717752553,0), (698106719,1593230089956178,0), (704214000,2095134321464531,1), (714096119,1402252166069428,0), 
  (717498119,1635302980315678,1), (732790800,865120997425031,1), (732807119,540170393016928,0), (746074919,1020296318295928,0), (751518119,1821949871371303,0), (752198519,582243283376428,1), 
  (760023119,260715655580053,1), (763408800,772313151043781,0), (772270319,1528470837147928,1), (772610519,1980548168853928,0), (777697200,157306489024031,1), (789620519,1001940988678303,1), 
  (790641119,214311732389428,0), (796068000,1816710782320781,1), (809352119,1496091210743803,0), (812754119,1729142024990053,1), (813434519,489435436995178,1), (818537519,839011658364553,0), 
  (822263400,2118439402889156,1), (824304600,1111783629140531,0), (838933200,2115552047668406,1), (850856519,909133142297053,1), (851877119,121503886008178,0), (854258519,1142183956543303,1), 
  (862066800,711472451749406,0), (862747200,1805161361437781,0), (867169800,1410624894488156,0), (887922000,1538287243177031,1), (889299119,541201591310053,1), (893365200,1712353515056531,0), 
  (914473919,1837005366450928,1), (916498800,308273919137531,1), (918199800,1970565567655031,0), (923983200,1619545668675281,1), (926721119,960899296611928,0), (927385200,656406462896531,1), 
  (935226119,1543526332227553,0), (935906519,303819744232678,1), (947797200,1309154982444656,1), (949158000,1352671550414531,0), (954601200,1526737822294031,0), (955978319,1250047298004178,0), 
  (964467000,1306267627223906,1), (971627519,606992042411428,1), (973328519,723517449534553,1), (973668719,1175594781240553,0), (979435800,1784949874892531,0), (1010053800,1692142028511281,0), 
  (1015837200,1341122129531531,0), (1022641200,1558704969380906,0), (1025703000,1120651934461406,0), (1030465800,201029296652531,0), (1035585119,1986941598271303,0), (1039651200,1030731443300906,1), 
  (1046455200,1248314283150281,0), (1049873519,1679438267261428,1), (1054296119,1124859825218803,1), (1077073200,1155506436769031,1), (1080475200,192367230990281,1), (1081512119,845405087781928,0), 
  (1083877200,1373089276618406,1), (1084897800,1941692015447531,1), (1088996519,71800128279553,1), (1094099519,421376349648928,0), (1099186200,1326685353427781,1), (1111109519,1586630420880178,1), 
  (1126402200,53155461418406,0), (1127422800,621758200247531,0), (1129804200,1233877507046531,1), (1132525800,1320910642986281,0), (1134923519,1074124869197053,0), (1138309200,969890744006531,1), 
  (1143752400,1143957015886031,0), (1155335519,328568503267678,1), (1172345519,1493822574498928,1), (1175747519,1726873388745178,0), (1183555800,1880851316153156,1), (1184236200,830678974434656,1), 
  (1188658800,436142507485031,1), (1209411000,563804856173906,0), (1210788119,1125891023511928,1), (1214854200,737871128053406,0), (1217592119,1591992652004428,1), (1221658200,955453967902781,0), 
  (1221674519,585336878255803,1), (1234602119,613385471828803,1), (1237987800,1477652783541281,0), (1238004119,846436286075053,0), (1239688800,996083180651906,1), (1240029000,470997009792656,0), 
  (1245472200,645063281672156,1), (1248210119,1545588728813803,1), (1251271919,1326562211354053,1), (1256715119,2128215764429428,1), (1257395519,888509176434553,1), (1269286200,334672595441531,0), 
  (1275409800,1602427777009406,1), (1276090200,552255435290906,1), (1280529119,1615710212746303,1), (1283574600,1863527184828656,0), (1292776319,739604142907303,0), (1293116519,1191681474613303,0), 
  (1298219519,1541257695982678,0), (1306708200,459447588909656,1), (1309446119,1452780882432553,1), (1329841800,1199229244397531,1), (1331542800,717659641508156,0), (1333260119,940275330749428,1), 
  (1340728200,1547361788156531,1), (1341084719,618747702953053,0), (1344130200,584222582377781,1), (1357074119,427769779066303,1), (1360476119,660820593312553,1), (1361140200,56249056297781,0), 
  (1367944200,273831896147156,0), (1375768800,1060017474825656,0), (1375785119,1709549257420678,0), (1400279519,2101198369149553,1), (1401964200,1361746095394031,0), (1403001119,1430094519983803,1), 
  (1405366200,398606889615281,0), (1410485519,656489560481428,0), (1415248319,553988450144803,0), (1415588519,1006065781850803,0), (1439046000,2011607259721406,0), (1447891200,1222534325822156,0), 
  (1448911800,1791137064651281,0), (1451293200,259395120043406,1), (1454014800,346428255983156,0), (1456412519,1658814301398928,1), (1461175319,1556313191062303,0), (1467282600,1306680106541156,0), 
  (1476824519,913257935469553,0), (1481927519,1262834156838928,0), (1493154119,1174357343288803,0), (1494855119,1290882750411928,1), (1497236519,167701569540178,0), (1505044800,906368929150031,1), 
  (1505725200,2000057838838406,1), (1510147800,1605521371888781,0), (1516968119,661851791605678,1), (1522411319,1463505344681053,1), (1560157200,1596859306226531,1), (1561518000,1640375874196406,0), 
  (1566961200,1814442146075906,0), (1572760919,1911251643555928,0), (1578204119,569043945224428,0), (1578884519,1473198608636428,0), (1583647319,1370697498299803,1), (1590094800,410362550156906,0), 
  (1596898800,627945390006281,0), (1598956319,275564911001053,0), (1602001800,1327097832745031,0), (1607445000,1501164104624531,1), (1614605519,1776370906815178,1), (1616306519,1892896313938303,1), 
  (1619708519,2125947128184553,1), (1639440119,476236098843178,0), (1651330800,224746857394406,1), (1653031800,1887038505911906,1), (1654749119,1524964762951303,0), (1658815200,1536018606932156,1), 
  (1668681000,1315548411862031,1), (1673443800,395925774053156,0), (1689433200,1443210760550906,1), (1692851519,704955880258303,0), (1694876400,1617277032430406,1), (1697257800,85535087822531,1), 
  (1708160519,1753684544366428,0), (1716665519,192450328575178,0), (1720051200,1350402914169656,1), (1721768519,542026549944553,0), (1724490119,2014783952185678,0), (1731974519,1241178992683303,1), 
  (1736737319,1138677882346678,1), (1737077519,1590755214052678,0), (1742164200,1521581830828406,1), (1754087519,612148033877053,0), (1760535000,1037124872718281,0), (1769396519,1660876697985178,1), 
  (1770400800,816654677648156,0), (1775503800,1515807120386906,1), (1777221119,1339349070188803,1), (1782664319,2141002623264178,1), (1788771600,332197719538031,1), (1814643119,1759046775490678,0), 
  (1816344119,1875572182613803,0), (1818725519,752391001742053,1), (1826533800,2075747793553781,0), (1852389000,758701333574531,0), (1857151800,1982939947172531,1), (1860570119,617510265001303,0), 
  (1864652519,1754715742659553,1), (1880965800,1672549260941906,0), (1880982119,2015815150478803,0), (1891188119,571106341810678,1), (1891852200,2020681804700906,0), (1900373519,2057888040838303,1), 
  (1905136319,1955386930501678,0), (1911583800,1579741414560656,0), (1918387800,1797324254410031,0), (1920445319,860254343202928,1), (1923490800,352615445741906,0), (1935754319,1908983007311053,1), 
  (1936094519,217199087610178,0), (1937795519,333724494733303,0), (1939820400,874814261380406,1), (1943902800,1005363965290031,1), (1954108800,259807599360656,0), (1960929119,1060925531045053,0), 
  (1970438400,782006414999156,0), (1972819800,1394125721798156,0), (1974520800,912556118908781,1), (1980304200,561536219929031,1), (1983706200,1742258265557156,1), (1987108200,779119059778406,0), 
  (1990170000,341066024858906,0), (1994932800,1565304638456906,0), (2003454119,1830199457716303,0), (2004118200,251145533698406,0), (2018763119,735066870417553,0), (2029649519,194512725161428,1), 
  (2043257519,1126715982146428,1), (2044942200,1556642572794656,1), (2048344200,593503367015906,0), (2058226319,1723367314548553,1), (2059587119,1387815389965678,1), (2075576519,1196837466078928,1), 
  (2076597119,409208209790053,1), (2090869200,1417430803222781,1), (2090885519,101704878780178,1), (2094271200,454291597444031,0), (2104493519,1033908135765178,1), (2108219400,364371106283531,0), 
  (2119802519,2082636799873303,1), (2124905519,288351769835803,0), (2126590200,2023775399580281,0), (2127610800,448516887002531,0), (2136132119,199874956285678,0), (2140214519,1337080433943928,1), 
  (2159946119,1831230656009428,0), (2171836800,790874720320031,1), (2178640800,1008457560169406,1), (2182059119,1202199697203178,1), (2186125200,175868058300281,0), (2186141519,195543923454553,1), 
  (2187826200,1838159706817781,1), (2202454800,698066873938781,0), (2203135200,1791755783627156,0), (2209939200,2009338623476531,1), (2212677119,1155795774012553,1), (2213341200,1046199417697781,1), 
  (2215738919,936769256552803,1), (2233072800,605259027557531,1), (2233753200,1698947937245906,1), (2239876800,822841867406906,1), (2244979800,1521994310145656,0), (2257243319,349811188106053,1), 
  (2259624719,1370491258641178,0), (2261309400,2044193125784156,1), (2261665919,1939093997470303,1), (2262686519,1151464741181428,1), (2265391800,30881578286906,1), (2271175200,1823722930714031,1), 
  (2273913119,1062987927631303,0), (2296009800,2081934983312531,0), (2297727119,550482375948178,0), (2305195200,767775878554031,1), (2316421800,590822251453781,1), (2324943119,271027638511303,1), 
  (2332411200,1638107237951531,1), (2358963119,457674529566928,1), (2359643519,1361829192978928,1), (2363029200,1545299391570281,1), (2364746519,1711405414348303,0), (2366431200,582160185791531,0), 
  (2367468119,1040301565182553,1), (2369833200,1762882231419656,1), (2374952519,266696605680178,1), (2380055519,616272827049553,0), (2385142200,1716478308229031,0), (2398086119,993897641991928,0), 
  (2412374519,686394310982053,0), (2413378800,1011551155048781,1), (2415760200,1623670461847781,0), (2416797119,131815868939428,1), (2425642319,1166520236261053,0), (2429708400,1533749970687281,0), 
  (2446378200,1530862615466531,0), (2446394519,873041202037678,1), (2449099800,1617895751406281,0), (2458301519,1688719051899553,0), (2459322119,901089795610678,1), (2470192200,1220471929235906,1), 
  (2481435119,272058836804428,0), (2486878319,1073712389879803,0), (2493325800,1960253584723781,0), (2495367000,953597810975156,1), (2503548119,1786889129405053,0), (2507630519,780233355656428,0), 
  (2509315200,863677319814656,1), (2523943800,1867445738342531,0), (2523960119,1041332763475678,0), (2524624200,817273396624031,0), (2525644800,1385876135453156,0), (2525985000,860789964593906,1), 
  (2534166119,1740485206214428,0), (2537227919,1521458688754678,0), (2542671119,179250990423178,1), (2556603000,767982118212656,1), (2562046200,942048390092156,1), (2566468800,547511923142531,0), 
  (2566485119,1810606690146928,0), (2586880800,1200260442690656,1), (2595402119,1647677359833178,1), (2597086800,454704076761281,1), (2615797800,1589022199198781,0), (2617498800,1107452596309406,1), 
  (2619216119,1135171808150053,0), (2626684200,1937154742957781,0), (2627040719,813644180353678,0), (2633148000,535962502259531,0), (2637910800,1760201115857531,1), (2646432119,855717070713178,1), 
  (2653900200,663624850948406,0), (2661724800,1449810429626906,0), (2672627519,1363891589565178,0), (2687920200,1751539050195281,1), (2688957119,1624990997384428,1), (2691322200,788399844416531,0), 
  (2692342800,1357002583245656,1), (2696441519,851386037882053,1), (2706631200,741995921225906,1), (2718554519,222355079075803,1), (2725002000,257538963115781,1), (2726379119,2044688702686303,1), 
  (2733863519,1271083743183928,1), (2734867800,37068768045656,1), (2737249200,649188074844656,0), (2739970800,736221210784406,0), (2741688119,949556115387553,0), (2742368519,1853710778799553,0), 
  (2745754200,385201311804656,0), (2747131319,1751209668462928,0), (2762780519,1108154412870178,0), (2767883519,1457730634239553,1), (2780811119,1485779227812553,0), (2796103800,1995314326690031,1), 
  (2818233119,1905476933114428,1), (2821618800,1203354037570031,1), (2825037119,227717310200053,0), (2829103200,370764535700906,1), (2830804200,2033056184218406,0), (2843407919,1057419456848428,0), 
  (2845449119,1626022195677553,1), (2847133800,411393748450031,0), (2855655119,181313387009428,0), (2864160119,763940422625053,1), (2869603319,1565593975700428,1), (2876050800,800155504958156,1), 
  (2879469119,1812669086733178,1), (2883535200,2111427254495906,1), (2884912319,470461388401678,0), (2887957800,1716890787546281,0), (2887974119,251434870941928,0), (2893401000,1890957059425781,0), 
  (2902262519,2087792791338928,1), (2905664519,176982354178303,1), (2908369800,225778055687531,1), (2925396119,671132576243803,1), (2934905400,2420505396656,0), (2944771200,1925811561733406,0), 
  (2948173200,962672355954656,1), (2959399800,785718728854406,0), (2964519119,1207355688668803,1), (2967921119,1440406502915053,1), (2975389200,1833003715352156,0), (2978807519,899852357658928,1), 
  (2983213800,475328042623781,1), (2994116519,1948581021767053,1), (2996497919,825399840895303,1), (3002621519,387346805975803,0), (3006007200,1740195868970906,0), (3007724519,736923027345178,1), 
  (3009409200,777056663192156,0), (3010446119,65819178179428,1), (3012811200,1957778708820281,0), (3013831800,382520196242531,1), (3017930519,1436075470083928,0), (3022693319,1333574359747303,0), 
  (3023033519,1785651691453303,0), (3040043519,807044511277678,1), (3056356800,1206447632449406,0), (3059775119,1301194733343178,0), (3061459800,1905600075188156,0), (3072686400,1728646448087906,1), 
  (3089356200,1725759092867156,1), (3091057200,1244189489977781,1), (3092077800,1812792228806906,0), (3102300119,2070468660014428,0), (3104681519,947287479142678,0), (3113170200,1415368406636531,0), 
  (3129856319,99230002876678,0), (3136303800,11288810717531,1), (3138345000,1148494288375781,1), (3139722119,346305113909428,1), (3143107800,228871650566906,0), (3150592200,1540143400104656,1), 
  (3163536119,1977660813633178,1), (3166921800,2062342215743156,1), (3166938119,66850376472553,0), (3167602200,1012169874024656,0), (3186329519,108923266832053,0), (3199581000,962878595613281,1), 
  (3206401319,1055150820603553,0), (3221710319,2103879484711678,1), (3223751519,528620972133928,1), (3225776400,1264607216181656,1), (3229858800,1395156920091281,1), (3238380119,673194972830053,1), 
  (3240064800,649600554161906,1), (3258775800,1783918676599406,1), (3269662200,2132051220358406,1), (3270018719,1983023044757428,1), (3276126000,730858979660156,1), (3286008119,1792045120870678,1), 
  (3289410119,2025095935116928,0), (3296878200,858521328349031,0), (3302321400,1032587600228531,0), (3304702800,1644706907027531,0), (3315605519,389409202562053,1), (3317986919,1410089273097178,0), 
  (3323430119,67881574765678,1), (3330898200,1946435527595906,0), (3331935119,650508610381303,0), (3334300200,983296321817156,1), (3344182319,1918263791949178,1), (3344522519,226479872248303,0), 
  (3362553119,604104687190678,0), (3367980000,452435440516406,0), (3377845800,231965245446281,1), (3380227200,844084552245281,0), (3385346519,879228391796428,1), (3390449519,1228804613165803,1), 
  (3405758519,133672025867053,1), (3410861519,483248247236428,1), (3422088119,394771433686303,1), (3422768519,1298926097098303,0), (3423789119,511296840809428,1), (3439081800,46349552683781,1), 
  (3457792800,1180667675121281,1), (3461211119,930994546111303,1), (3468015119,1397096174603803,1), (3472097519,390440400855178,1), (3473782200,84091410212156,0), (3485025119,418488994428178,0), 
  (3486385919,82937069845303,0), (3488410800,1087859828740031,1), (3489091200,37687487021531,0), (3495895200,255270326870906,1), (3507138119,1933319287028803,1), (3519709200,2088740892047156,1), 
  (3522447119,838186699730053,1), (3525832800,1212634822208156,0), (3527890319,1639840252805428,0), (3536379000,2085853536826406,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (6820319,1349897282646413,1), (9541919,198255028884413,0), (10902719,1766295153410288,0), (15665519,1894782460733663,1), (40159919,105447182503163,0), (43561919,809755616707538,1), 
  (48324719,938242924030913,1), (53427719,922774949634038,1), (58530719,907306975237163,1), (107519519,1616358921589913,0), (114663719,737159256871538,1), (159910319,885858050740163,1), 
  (163992719,1302255921504038,0), (179641919,1111896716593163,1), (194610719,1209448075122788,0), (195291119,921537511682288,1), (201414719,474203692124663,0), (232032719,381395845743413,1), 
  (242238719,350459896949663,1), (280000919,1522313637256913,0), (282382319,514626665215163,1), (286464719,931024535979038,1), (315721919,1414037816478788,0), (325927919,1383101867685038,0), 
  (328309319,375414895643288,1), (331030919,1367633893288163,0), (333072119,503902202966663,0), (334432919,2071942327492538,0), (337154519,920300073730538,0), (374916719,2092153814037788,0), 
  (389545319,189799202880788,0), (409276919,415837868733788,1), (436152719,1906538121275288,0), (448399919,1011870482160038,0), (466770719,1813730274894038,1), (470512919,230222175971288,0), 
  (481399319,2055236915143913,1), (516099719,234965688119663,1), (516780119,2090916376086038,0), (522903719,1643582556528413,0), (531748919,44606483208788,1), (546717719,142157841738413,0), 
  (562366919,2095659888234413,1), (579376919,1329479556442538,0), (589242719,1442498889369038,0), (607953719,2100403400382788,1), (624963719,1334223068590913,0), (637210919,439555429475663,1), 
  (640612919,1143863863680038,1), (649798319,1544793760047038,1), (669529919,1770832425900038,0), (686539919,1004652094108163,1), (691302719,1133139401431538,0), (696405719,1117671427034663,1), 
  (711034319,1359178067284538,0), (750497519,1811255398990538,1), (761383919,1492408886756288,0), (769888919,37388095156913,1), (778393919,726228554964413,1), (788259719,839247887890913,0), 
  (802888319,1080754528140788,1), (844392719,669100169525288,0), (853237919,1213985347612538,1), (875010719,576292323144038,0), (885216719,545356374350288,0), (894742319,802330988997038,1), 
  (897463919,1794549986641913,1), (910731719,468016502365913,0), (929442719,1125921013379663,1), (945091919,935561808468788,0), (946452719,359740681587788,0), (955978319,616715296234538,0), 
  (962101919,169381476676913,1), (971287319,570311373043913,0), (974008919,1562530370688788,1), (975369719,986709243807788,1), (976050119,698798680367288,1), (977410919,122977553486288,0), 
  (1005987719,893901397426538,1), (1008028919,30169707105038,0), (1012791719,158657014428413,0), (1022997719,127721065634663,1), (1032523319,384695680281413,0), (1038646919,2081223112130663,0), 
  (1071986519,836773011987413,0), (1074027719,2116902573072788,0), (1082872919,517926499753163,0), (1091377919,1206766959560663,0), (1109748719,2008626752294663,0), (1144108919,332310806990663,1), 
  (1159077719,429862165520288,0), (1159758119,141951602079788,0), (1165881719,1838479033929038,1), (1174726919,239502960609413,1), (1176087719,1807543085135288,1), (1205344919,146695114228163,0), 
  (1216231319,1971709853400788,1), (1232220719,1637395366769663,0), (1244467919,742727727654413,1), (1246849319,1878902007019538,0), (1267941719,1529119545991538,1), (1280188919,634451906876288,1), 
  (1283590919,1338760341080663,1), (1290394919,603515958082538,1), (1295497919,588047983685663,1), (1298899919,1292356417890038,1), (1312507919,1965728903300663,1), (1326115919,495240137304413,1), 
  (1327476719,2063280261830288,0), (1329517919,1199548571508788,1), (1334280719,1328035878832163,0), (1400619719,1126952211672788,0), (1417969919,216816598160663,0), (1421371919,921125032365038,0), 
  (1431237719,1034144365291538,0), (1445866319,1275651005541413,0), (1480566719,1599241029924038,1), (1481247119,1311330466483538,1), (1496215919,1408881825013163,0), (1497576719,833060698132163,1), 
  (1504720919,2097722284820663,0), (1517988719,771188800544663,1), (1565956919,1912106592058163,1), (1568338319,904419620016413,1), (1572420719,1320817490780288,0), (1584327719,570105133385288,1), 
  (1601677919,1803830771280038,1), (1605079919,364277954077538,0), (1611883919,1772894822486288,1), (1614265319,765207850444538,0), (1616986919,1757426848089413,1), (1618347719,1181605721208413,0), 
  (1623110519,1310093028531788,0), (1655769719,353553491829038,1), (1665975719,322617543035288,1), (1675501319,579592157682038,0), (1681624919,132258338124413,0), (1695232919,805630823535038,0), 
  (1717005719,167937799066538,1), (1722108719,152469824669663,0), (1739458919,1386195462564413,1), (1742860919,2090503896768788,1), (1752726719,59661978288413,0), (1756468919,620015130772538,1), 
  (1767355319,301168618538288,0), (1819065719,2002439562535913,1), (1832673719,531950796539663,0), (1839477719,1940567664948413,1), (1848322919,341591591628788,0), (1859209319,22745079394538,1), 
  (1868054519,567630257481788,0), (1893909719,346335103777163,1), (1898672519,474822411100538,0), (1905816719,1739483997789038,1), (1910919719,1724016023392163,1), (1923166919,829348384276913,0), 
  (1926568919,1533656818481288,0), (1938475919,782944461086288,0), (1939836719,207123334205288,1), (1969093919,690136614705038,1), (1972495919,1394445048909413,0), (1977258719,1522932356232788,1), 
  (1982361719,1507464381835913,0), (1996990319,1748971022085788,0), (2016721919,1975009687938788,0), (2036453519,57187102384913,1), (2038494719,1337316663470288,1), (2043597719,1321848689073413,0), 
  (2047339919,1882201841557538,0), (2055844919,427181049958163,0), (2074215719,1229040842692163,0), (2108575919,1696586148795038,0), (2123544719,1794137507324663,1), (2130348719,1058893124326538,0), 
  (2139193919,1603778302413788,1), (2140554719,1027957175532788,0), (2147698919,148757510814413,1), (2154162719,1701329660943413,0), (2160966719,966085277945288,0), (2189543519,1737009121885538,0), 
  (2196687719,857809457167163,1), (2208934919,2107003069458788,0), (2215398719,1515713968180913,0), (2231047919,1325354763270038,1), (2232408719,749533636389038,0), (2248057919,559174431478163,1), 
  (2254861919,1967791299886913,1), (2263366919,512770508287538,1), (2276974919,1186142993698163,1), (2290582919,1859515479108788,1), (2293984919,419962661906288,0), (2303850719,532981994832788,1), 
  (2307592919,1093335147316913,1), (2308953719,517514020435913,0), (2357942519,1226565966788663,1), (2359983719,362834276467163,1), (2365086719,347366302070288,0), (2377333919,1596559914361913,0), 
  (2382436919,1581091939965038,0), (2414415719,912462966702788,1), (2445033719,819655120321538,0), (2462043719,53474788529663,0), (2469187919,1318136375218163,0), (2475651719,726847273940288,1), 
  (2492661719,2104528193555288,0), (2502187319,217641556795163,1), (2508310919,1914168988644413,1), (2518176719,2027188321570913,0), (2530423919,1132520682455663,1), (2532805319,124833710413913,0), 
  (2548794719,1934380475189663,1), (2553897719,1918912500792788,0), (2563423319,32025864032663,1), (2569546919,1728553295881913,0), (2598463919,211660606695038,1), (2612071919,885033092105663,0), 
  (2615473919,1589341526310038,0), (2629081919,118852760313788,0), (2630442719,1686892884839663,1), (2639968319,1943867499486413,0), (2646091919,1496533679928788,1), (2659699919,26044913932538,1), 
  (2681472719,1532213140870913,1), (2686575719,1516745166474038,1), (2690317919,2077098318958163,0), (2703925919,606609552961913,1), (2707327919,1310917987166288,0), (2731822319,1665443960342663,0), 
  (2735904719,2081841831106538,0), (2751553919,1891482626195663,1), (2766522719,1989033984725288,0), (2782171919,1798674779814413,1), (2790676919,343653988215038,0), (2812789919,1705866933433163,1), 
  (2814150719,1130045806552163,1), (2851912919,158038295452538,1), (2858376719,1710610445581538,0), (2863139519,1839097752904913,1), (2874025919,1520251240670663,0), (2875386719,944430113789663,0), 
  (2900221319,1155000805245788,1), (2902942919,3358551483788,1), (2904303719,1571398676009663,0), (2906344919,707666985688163,0), (2919952919,1381039471098788,0), (2934921719,1478590829628413,1), 
  (2941725719,743346446630288,0), (2950570919,1288231624717538,1), (2951931719,712410497836538,1), (2967580919,522051292925663,1), (2981188919,1195423778336288,0), (3000920519,1421462444189288,1), 
  (3002961719,557730753867788,1), (3008064719,542262779470913,1), (3011806919,1102615931955038,1), (3042424919,1009808085573788,0), (3103660919,824192392811288,1), (3112165919,1513032852618788,1), 
  (3118629719,921743751340913,0), (3145165319,412538034195788,0), (3151288919,2109065466045038,1), (3154010519,957423212283038,0), (3173401919,1327417159856288,1), (3191772719,2129276952590288,1), 
  (3206401319,226922341433288,1), (3212524919,1923449773282538,0), (3225792719,596916289006538,0), (3227833919,1877045850091913,1), (3230555519,725403596329913,0), (3241441919,406557084095663,1), 
  (3256410719,504108442625288,0), (3258451919,1784238003710663,0), (3263214719,1912725311034038,0), (3273420719,1881789362240288,0), (3282946319,2138763976887038,1), (3302677919,220941391333163,0), 
  (3324450719,1727109618271538,1), (3329553719,1711641643874663,1), (3346903919,801506030362538,1), (3350305919,1505814464566913,0), (3360171719,1618833797493413,0), (3374800319,1860340437743288,1), 
  (3378882719,132877057100288,0), (3394531919,2086379103596288,0), (3409500719,40069210719038,1), (3416304719,1448686079127788,0), (3425149919,1993571257215038,1), (3433654919,538550465615663,0), 
  (3455767919,1900763410833788,1), (3457128719,1324942283952788,1), (3469375919,430274644837538,0), (3472777919,1134583079041913,1), (3475499519,2126802076686788,1), (3482643719,1247602411968413,1), 
  (3494890919,352934772853163,0), (3501354719,1905506922982163,1), (3513261719,1154794565587163,0), (3530611919,244658952075038,1), (3534013919,948967386279413,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [2105, 2945, 3365, 4835, 12395, 13445, 14915, 16490, 18065, 33185, 35390, 49355, 50615, 55445, 60065, 60275, 62165, 71615, 74765, 86420, 87155, 88415, 97445, 200555, 206645, 211895, 213365, 214940, 219455, 231635, 234995, 237620, 240245, 243290, 247805, 260615, 263345, 270065, 273215, 276155]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,78),(14,0,13),(6,0,13),(12,0,6),(15,0,4),(11,0,12),(3,0,67),(4,0,61),(7,0,6),(8,0,6),(16,0,3),(17,0,2),(9,0,20),(10,0,18),(13,0,4),(18,0,11),(19,0,1),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,77,31),(14,8,26),(6,150,166),(12,413,422),(15,383,387),(11,63,79),(3,416,518),(4,284,381),(7,199,211),(8,131,143),(16,542,543),(17,144,150),(9,427,457),(10,64,88),(13,485,492),(18,81,94),(19,381,383),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,73,7),(14,12,33),(6,224,244),(12,389,396),(15,290,293),(11,398,415),(3,46,149),(4,143,232),(7,308,312),(8,209,214),(16,230,236),(17,220,224),(9,45,79),(10,395,431),(13,165,170),(18,119,129),(19,562,563),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,57,54),(14,25,60),(6,301,330),(12,310,327),(15,533,537),(11,359,384),(3,500,44),(4,501,49),(7,386,401),(8,187,204),(16,319,326),(17,499,506),(9,197,239),(10,59,105),(13,418,428),(18,254,280),(19,12,14),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,63,62),(14,98,177),(6,177,252),(12,398,435),(15,560,3),(11,333,405),(3,198,559),(4,173,536),(7,125,162),(8,375,412),(16,555,568),(17,151,166),(9,494,22),(10,37,157),(13,158,179),(18,371,440),(19,387,397),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,51,46),(14,107,198),(6,180,262),(12,342,378),(15,331,341),(11,562,39),(3,417,227),(4,101,488),(7,118,153),(8,286,324),(16,373,382),(17,346,360),(9,434,567),(10,563,96),(13,186,208),(18,478,546),(19,260,268),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,35,7),(14,122,221),(6,260,344),(12,266,305),(15,571,15),(11,525,8),(3,283,133),(4,461,301),(7,205,245),(8,264,306),(16,446,461),(17,40,56),(9,587,138),(10,233,377),(13,442,465),(18,12,85),(19,313,320),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,19,70),(14,9,115),(6,264,358),(12,429,13),(15,499,519),(11,572,62),(3,48,536),(4,43,528),(7,446,490),(8,398,441),(16,449,466),(17,41,58),(9,199,364),(10,424,578),(13,204,233),(18,159,236),(19,110,123),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,2,46),(14,152,10),(6,270,11),(12,120,164),(15,439,455),(11,17,118),(3,397,332),(4,214,158),(7,185,232),(8,3,56),(16,452,471),(17,43,59),(9,418,589),(10,21,203),(13,519,551),(18,301,403),(19,506,521),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,13,62),(14,40,257),(6,25,223),(12,275,361),(15,486,523),(11,570,150),(3,372,179),(4,152,531),(7,159,252),(8,388,476),(16,364,395),(17,520,553),(9,404,132),(10,572,309),(13,556,26),(18,545,105),(19,31,46),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,76,46),(14,193,157),(6,320,167),(12,402,34),(15,287,325),(11,513,102),(3,176,23),(4,401,251),(7,294,390),(8,351,451),(16,481,518),(17,53,82),(9,336,92),(10,371,118),(13,89,155),(18,145,316),(19,126,142),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,13,62),(14,197,257),(6,142,78),(12,393,63),(15,312,357),(11,149,423),(3,3,266),(4,3,259),(7,129,267),(8,165,301),(16,68,127),(17,19,66),(9,330,215),(10,469,357),(13,33,117),(18,262,517),(19,24,52),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,78),(14,210,13),(6,0,304),(12,328,6),(15,28,79),(11,547,227),(3,56,344),(4,146,444),(7,417,48),(8,363,505),(16,316,372),(17,245,304),(9,380,272),(10,273,166),(13,196,272),(18,391,34),(19,583,11),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,34,23),(14,258,92),(6,306,275),(12,92,224),(15,90,147),(11,166,473),(3,424,276),(4,493,343),(7,283,435),(8,374,19),(16,239,300),(17,566,45),(9,467,421),(10,188,129),(13,73,175),(18,237,523),(19,346,373),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,72,23),(14,39,164),(6,32,29),(12,314,15),(15,195,265),(11,216,548),(3,403,386),(4,25,10),(7,348,1),(8,86,259),(16,330,391),(17,251,323),(9,449,442),(10,245,240),(13,421,515),(18,82,378),(19,590,22),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,69,54),(14,43,167),(6,250,246),(12,302,8),(15,153,210),(11,382,116),(3,218,207),(4,242,225),(7,141,314),(8,385,35),(16,172,231),(17,293,357),(9,556,554),(10,104,99),(13,542,62),(18,100,402),(19,90,130),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,49,78),(14,62,201),(6,41,47),(12,211,367),(15,307,369),(11,76,421),(3,286,326),(4,465,502),(7,331,501),(8,434,87),(16,525,7),(17,63,121),(9,327,340),(10,94,113),(13,475,581),(18,277,592),(19,335,368),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,34,23),(14,149,92),(6,67,130),(12,201,380),(15,474,550),(11,348,143),(3,60,365),(4,345,69),(7,255,452),(8,155,352),(16,536,31),(17,64,138),(9,398,503),(10,72,184),(13,142,257),(18,579,324),(19,341,378),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,1,62),(14,179,141),(6,77,158),(12,51,229),(15,349,426),(11,437,243),(3,183,587),(4,104,521),(7,229,428),(8,407,102),(16,540,43),(17,65,146),(9,214,357),(10,465,5),(13,226,330),(18,264,40),(19,539,575),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,49,78),(14,161,201),(6,41,193),(12,155,367),(15,322,403),(11,51,524),(3,307,474),(4,226,402),(7,287,12),(8,97,340),(16,92,186),(17,190,281),(9,219,478),(10,239,494),(13,568,128),(18,170,597),(19,18,68),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,41,15),(14,41,83),(6,257,57),(12,340,107),(15,442,529),(11,32,511),(3,249,422),(4,121,309),(7,330,59),(8,83,334),(16,138,224),(17,39,124),(9,6,258),(10,364,29),(13,406,549),(18,235,76),(19,43,103),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,28,31),(14,55,100),(6,115,280),(12,278,52),(15,156,249),(11,427,304),(3,290,524),(4,260,484),(7,117,363),(8,292,26),(16,375,462),(17,266,363),(9,54,321),(10,161,440),(13,558,120),(18,352,190),(19,8,55),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,18,86),(14,138,251),(6,74,290),(12,289,83),(15,427,528),(11,365,295),(3,425,319),(4,290,187),(7,448,215),(8,456,222),(16,110,210),(17,197,300),(9,499,260),(10,406,167),(13,554,135),(18,14,505),(19,433,483),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,39,46),(14,94,86),(6,234,342),(12,203,243),(15,263,466),(11,265,179),(3,366,320),(4,483,441),(7,413,468),(8,376,431),(16,324,530),(17,93,312),(9,210,397),(10,52,243),(13,367,114),(18,163,566),(19,121,233),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,60,7),(14,151,182),(6,36,181),(12,353,423),(15,48,262),(11,284,224),(3,210,334),(4,385,514),(7,62,135),(8,70,139),(16,483,118),(17,61,278),(9,347,590),(10,367,12),(13,407,174),(18,134,571),(19,426,538),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,4,15),(14,205,7),(6,52,229),(12,98,174),(15,17,233),(11,233,201),(3,211,501),(4,585,271),(7,22,103),(8,145,229),(16,102,335),(17,456,92),(9,58,349),(10,22,318),(13,541,301),(18,31,490),(19,364,479),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,75,62),(14,220,30),(6,127,314),(12,25,104),(15,258,475),(11,198,174),(3,79,394),(4,355,93),(7,112,197),(8,120,215),(16,182,408),(17,137,368),(9,207,517),(10,291,586),(13,242,578),(18,173,27),(19,416,533),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,58,38),(14,102,187),(6,131,328),(12,177,254),(15,180,414),(11,240,229),(3,414,208),(4,529,315),(7,357,445),(8,253,343),(16,184,415),(17,139,372),(9,422,150),(10,482,209),(13,562,323),(18,317,181),(19,221,337),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,10,23),(14,16,127),(6,289,151),(12,178,265),(15,43,273),(11,209,220),(3,498,407),(4,243,164),(7,269,372),(8,336,443),(16,352,577),(17,101,341),(9,344,122),(10,3,368),(13,275,38),(18,151,32),(19,131,255),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,52,31),(14,133,69),(6,254,190),(12,32,157),(15,170,417),(11,239,306),(3,172,430),(4,42,318),(7,61,203),(8,242,390),(16,91,345),(17,38,279),(9,28,510),(10,34,529),(13,341,143),(18,104,49),(19,151,278),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,17,15),(14,165,118),(6,120,76),(12,319,5),(15,574,243),(11,500,587),(3,99,463),(4,28,398),(7,344,489),(8,269,424),(16,528,195),(17,75,331),(9,551,477),(10,297,223),(13,545,337),(18,423,385),(19,443,565),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,75,62),(14,65,30),(6,127,98),(12,425,104),(15,272,517),(11,175,276),(3,100,551),(4,125,579),(7,66,227),(8,308,461),(16,343,12),(17,269,539),(9,107,61),(10,418,366),(13,321,122),(18,72,43),(19,112,249),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,47,23),(14,219,204),(6,133,122),(12,65,206),(15,540,214),(11,451,568),(3,101,35),(4,217,157),(7,309,460),(8,344,508),(16,146,403),(17,472,135),(9,246,229),(10,548,523),(13,101,482),(18,310,298),(19,377,507),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,14,46),(14,117,120),(6,217,221),(12,141,291),(15,145,399),(11,455,589),(3,304,323),(4,174,194),(7,124,299),(8,449,108),(16,226,493),(17,159,422),(9,31,38),(10,404,414),(13,118,502),(18,3,6),(19,239,367),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,52,31),(14,29,69),(6,9,44),(12,146,303),(15,567,255),(11,425,582),(3,371,545),(4,485,45),(7,33,221),(8,23,211),(16,394,67),(17,112,384),(9,548,7),(10,525,567),(13,399,235),(18,436,463),(19,146,284),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,2,46),(14,152,10),(6,270,11),(12,427,164),(15,564,267),(11,352,579),(3,82,14),(4,360,281),(7,236,456),(8,289,507),(16,261,533),(17,168,450),(9,544,126),(10,150,339),(13,271,104),(18,451,541),(19,444,578),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,59,23),(14,178,57),(6,205,327),(12,283,36),(15,526,225),(11,104,356),(3,577,594),(4,262,278),(7,111,340),(8,470,195),(16,569,271),(17,87,371),(9,157,358),(10,215,420),(13,105,517),(18,102,197),(19,457,593),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,74,78),(14,250,160),(6,296,99),(12,412,176),(15,162,449),(11,20,297),(3,423,58),(4,223,449),(7,163,406),(8,15,261),(16,275,557),(17,171,462),(9,21,282),(10,124,402),(13,499,348),(18,131,270),(19,448,586),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,40,31),(14,15,215),(6,305,126),(12,249,27),(15,38,328),(11,109,414),(3,554,261),(4,597,304),(7,133,384),(8,262,8),(16,282,565),(17,172,469),(9,437,141),(10,522,227),(13,590,436),(18,439,591),(19,37,203),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,9,38),(14,46,1),(6,97,298),(12,110,339),(15,522,234),(11,35,353),(3,265,74),(4,134,525),(7,317,67),(8,223,485),(16,436,152),(17,130,435),(9,154,487),(10,446,178),(13,537,395),(18,116,276),(19,160,316),(20,0,66),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [276995, 281090, 286865, 291695, 292115, 295055, 296945, 398270, 399845, 400895, 405095, 409295, 409715, 410345, 411815, 432290, 437645, 438695, 441740, 446255, 456965, 457175, 461795, 462215, 464420, 468515, 483320, 484055, 485315, 488990, 494345, 495395, 598295, 598715, 607745, 608795, 610265, 611840, 616355, 622445]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,78),(14,54,13),(6,245,90),(12,71,301),(15,337,56),(11,92,422),(3,103,527),(4,424,247),(7,507,270),(8,355,109),(16,402,112),(17,291,14),(9,579,322),(10,512,258),(13,446,307),(18,186,353),(19,530,80),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,42,86),(14,223,211),(6,329,198),(12,94,336),(15,283,1),(11,335,78),(3,556,495),(4,287,231),(7,325,87),(8,379,140),(16,292,10),(17,177,483),(9,286,78),(10,300,78),(13,489,354),(18,583,167),(19,261,407),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,67,86),(14,145,171),(6,343,249),(12,35,293),(15,415,144),(11,95,481),(3,86,199),(4,156,268),(7,21,320),(8,152,446),(16,104,412),(17,373,94),(9,261,109),(10,222,56),(13,344,238),(18,530,140),(19,128,288),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,16,31),(14,195,254),(6,288,220),(12,245,74),(15,477,209),(11,309,125),(3,453,124),(4,500,167),(7,387,189),(8,159,465),(16,36,351),(17,100,421),(9,352,237),(10,132,23),(13,247,127),(18,382,21),(19,475,25),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,11,7),(14,200,259),(6,359,295),(12,225,53),(15,386,124),(11,50,459),(3,87,338),(4,362,30),(7,487,291),(8,226,22),(16,314,40),(17,183,498),(9,572,464),(10,468,359),(13,479,361),(18,424,71),(19,50,227),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,66,15),(14,227,47),(6,152,108),(12,86,364),(15,304,42),(11,575,397),(3,378,151),(4,489,250),(7,161,470),(8,191,502),(16,469,201),(17,145,465),(9,280,203),(10,392,312),(13,435,325),(18,99,350),(19,172,331),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,45,38),(14,249,77),(6,303,268),(12,450,272),(15,450,181),(11,257,96),(3,455,270),(4,110,520),(7,349,164),(8,231,44),(16,238,548),(17,500,231),(9,67,4),(10,390,330),(13,363,268),(18,275,555),(19,410,567),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,78),(14,54,13),(6,245,90),(12,215,301),(15,393,241),(11,563,354),(3,231,63),(4,490,317),(7,287,380),(8,245,340),(16,16,435),(17,356,201),(9,55,393),(10,569,317),(13,318,366),(18,253,432),(19,199,418),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,69,54),(14,199,167),(6,250,103),(12,366,8),(15,334,174),(11,10,409),(3,590,456),(4,76,539),(7,11,120),(8,368,469),(16,18,440),(17,358,205),(9,256,26),(10,171,533),(13,66,130),(18,408,589),(19,591,224),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,58,38),(14,209,187),(6,251,111),(12,311,411),(15,98,515),(11,237,44),(3,232,137),(4,596,491),(7,4,109),(8,281,392),(16,405,250),(17,561,398),(9,200,569),(10,100,470),(13,94,167),(18,512,91),(19,465,82),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,13,62),(14,252,257),(6,265,148),(12,111,209),(15,306,154),(11,558,386),(3,591,21),(4,272,295),(7,478,86),(8,444,48),(16,211,63),(17,167,21),(9,565,375),(10,423,237),(13,213,273),(18,295,513),(19,534,161),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,55,86),(14,27,63),(6,277,187),(12,352,18),(15,508,365),(11,278,132),(3,346,503),(4,553,105),(7,448,63),(8,91,222),(16,29,465),(17,362,215),(9,328,175),(10,144,587),(13,304,372),(18,101,320),(19,594,237),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,50,62),(14,32,72),(6,347,263),(12,332,454),(15,410,276),(11,13,469),(3,571,136),(4,403,559),(7,34,173),(8,162,295),(16,305,158),(17,443,296),(9,542,400),(10,481,338),(13,547,41),(18,136,363),(19,194,415),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,43,70),(14,38,80),(6,278,197),(12,300,426),(15,279,133),(11,510,366),(3,592,187),(4,473,55),(7,439,54),(8,5,134),(16,420,277),(17,563,416),(9,263,133),(10,76,538),(13,329,401),(18,191,435),(19,471,97),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,28,31),(14,55,100),(6,356,280),(12,227,348),(15,514,376),(11,477,336),(3,446,84),(4,235,466),(7,18,155),(8,495,115),(16,503,359),(17,244,98),(9,430,296),(10,341,216),(13,17,100),(18,336,582),(19,525,156),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,68,70),(14,119,42),(6,61,104),(12,354,79),(15,226,113),(11,462,432),(3,321,566),(4,181,416),(7,104,307),(8,73,266),(16,531,410),(17,258,132),(9,171,244),(10,486,556),(13,256,350),(18,480,207),(19,340,570),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,11,7),(14,44,259),(6,359,80),(12,318,53),(15,461,353),(11,489,496),(3,235,37),(4,196,589),(7,218,418),(8,296,498),(16,69,539),(17,374,259),(9,528,68),(10,67,202),(13,441,559),(18,380,143),(19,10,267),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,78),(14,54,13),(6,0,90),(12,263,6),(15,223,118),(11,123,135),(3,467,295),(4,117,534),(7,210,411),(8,210,419),(16,463,355),(17,0,460),(9,474,20),(10,0,137),(13,466,4),(18,485,246),(19,484,132),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,53,15),(14,213,194),(6,86,188),(12,343,87),(15,401,299),(11,129,154),(3,98,9),(4,65,576),(7,28,248),(8,309,21),(16,544,434),(17,261,155),(9,236,417),(10,453,31),(13,484,27),(18,166,561),(19,345,577),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,5,86),(14,123,135),(6,242,8),(12,346,103),(15,256,149),(11,90,148),(3,171,212),(4,384,425),(7,451,178),(8,402,110),(16,128,21),(17,223,111),(9,168,383),(10,571,195),(13,206,324),(18,594,406),(19,257,495),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,64,46),(14,230,51),(6,128,323),(12,269,55),(15,148,59),(11,164,269),(3,575,329),(4,406,170),(7,168,415),(8,322,72),(16,380,285),(17,470,370),(9,279,11),(10,348,71),(13,586,160),(18,409,263),(19,219,466),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,61,78),(14,233,53),(6,345,179),(12,261,48),(15,104,10),(11,325,443),(3,370,154),(4,33,396),(7,461,219),(8,101,361),(16,216,131),(17,510,411),(9,394,120),(10,219,541),(13,126,277),(18,429,285),(19,317,556),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,12,78),(14,14,124),(6,75,294),(12,41,279),(15,208,129),(11,378,517),(3,352,267),(4,159,66),(7,16,296),(8,332,92),(16,312,213),(17,198,103),(9,370,142),(10,275,39),(13,470,48),(18,259,149),(19,560,226),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,8,54),(14,19,130),(6,145,6),(12,21,258),(15,122,34),(11,113,248),(3,576,489),(4,9,522),(7,122,393),(8,403,164),(16,575,496),(17,272,184),(9,584,362),(10,2,373),(13,140,290),(18,297,185),(19,157,405),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,71,38),(14,168,37),(6,82,319),(12,136,388),(15,480,397),(11,56,204),(3,353,335),(4,254,238),(7,258,24),(8,367,135),(16,115,30),(17,393,307),(9,522,313),(10,394,193),(13,254,402),(18,518,411),(19,241,487),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,27,46),(14,82,236),(6,162,66),(12,162,428),(15,429,345),(11,286,471),(3,216,313),(4,126,221),(7,64,361),(8,391,170),(16,11,511),(17,274,195),(9,230,73),(10,185,17),(13,293,456),(18,293,213),(19,553,217),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,41,15),(14,93,83),(6,135,125),(12,115,415),(15,266,193),(11,592,247),(3,470,415),(4,19,563),(7,97,427),(8,331,157),(16,148,79),(17,400,337),(9,65,43),(10,345,326),(13,154,332),(18,509,497),(19,251,508),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,33,38),(14,231,224),(6,353,346),(12,299,150),(15,385,327),(11,577,234),(3,402,367),(4,497,472),(7,143,474),(8,318,146),(16,188,121),(17,243,181),(9,438,429),(10,475,462),(13,571,191),(18,575,574),(19,276,535),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,20,54),(14,246,248),(6,214,216),(12,235,90),(15,107,46),(11,370,41),(3,452,459),(4,46,51),(7,438,272),(8,13,350),(16,423,362),(17,485,419),(9,488,489),(10,278,281),(13,145,326),(18,89,90),(19,238,499),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,67,86),(14,145,171),(6,227,249),(12,285,148),(15,141,81),(11,275,566),(3,102,214),(4,67,180),(7,154,502),(8,472,314),(16,45,559),(17,289,226),(9,576,25),(10,331,365),(13,516,147),(18,442,462),(19,370,30),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,10,23),(14,73,127),(6,168,225),(12,244,123),(15,375,326),(11,302,29),(3,5,271),(4,85,358),(7,266,123),(8,183,33),(16,166,107),(17,405,351),(9,335,431),(10,516,4),(13,138,336),(18,340,393),(19,38,324),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,85,7),(14,81,143),(6,171,235),(12,197,76),(15,138,86),(11,538,256),(3,243,553),(4,4,303),(7,262,114),(8,90,459),(16,551,505),(17,25,556),(9,271,381),(10,444,549),(13,171,362),(18,447,499),(19,519,192),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,22,23),(14,31,244),(6,118,72),(12,122,247),(15,22,76),(11,282,571),(3,361,140),(4,560,325),(7,426,70),(8,228,381),(16,339,389),(17,467,532),(9,484,401),(10,230,145),(13,432,241),(18,576,538),(19,109,439),(20,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,18,86),(14,35,251),(6,192,144),(12,101,226),(15,495,549),(11,15,298),(3,583,355),(4,414,183),(7,21,175),(8,299,446),(16,22,73),(17,549,20),(9,99,29),(10,553,487),(13,102,471),(18,10,578),(19,300,13),(20,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,8,54),(14,121,130),(6,145,153),(12,109,258),(15,191,264),(11,552,287),(3,141,189),(4,445,482),(7,359,17),(8,464,123),(16,353,413),(17,473,546),(9,545,560),(10,204,217),(13,96,483),(18,258,265),(19,116,447),(20,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,83,38),(14,131,147),(6,147,160),(12,59,210),(15,532,30),(11,185,528),(3,362,441),(4,374,436),(7,349,8),(8,382,44),(16,155,215),(17,79,147),(9,490,511),(10,128,151),(13,123,510),(18,355,375),(19,574,319),(20,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,67,86),(14,145,171),(6,227,249),(12,440,148),(15,198,278),(11,146,503),(3,230,337),(4,136,244),(7,434,105),(8,358,29),(16,232,306),(17,352,426),(9,49,87),(10,393,434),(13,384,217),(18,510,526),(19,27,372),(20,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,50,62),(14,32,72),(6,231,263),(12,135,295),(15,136,202),(11,192,553),(3,586,156),(4,316,474),(7,174,356),(8,483,160),(16,235,313),(17,354,431),(9,249,305),(10,579,44),(13,148,532),(18,53,80),(19,437,176),(20,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,2,46),(14,207,10),(6,27,88),(12,138,308),(15,558,66),(11,156,546),(3,73,354),(4,34,328),(7,80,282),(8,57,256),(16,401,477),(17,322,395),(9,178,274),(10,109,211),(13,427,259),(18,483,535),(19,349,78),(20,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,24,7),(14,5,106),(6,191,284),(12,290,29),(15,343,422),(11,176,590),(3,492,359),(4,523,405),(7,235,449),(8,265,481),(16,560,60),(17,280,365),(9,314,480),(10,426,575),(13,463,297),(18,461,543),(19,44,399),(20,0,165),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [628535, 629165, 630740, 631895, 634520, 640190, 650795, 655415, 657515, 660245, 660665, 662870, 664865, 666965, 675785, 677990, 681770, 683765, 688595, 689015, 693845, 801995, 806195, 807245, 811445, 811865, 814805, 816695, 820895, 827615, 829190, 830345, 834545, 835595, 843155, 844415, 849245, 853865, 858695, 861320]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,44,54),(14,67,208),(6,350,123),(12,449,198),(15,128,204),(11,189,43),(3,315,377),(4,422,477),(7,386,110),(8,474,204),(16,147,233),(17,242,336),(9,460,80),(10,141,362),(13,500,342),(18,434,547),(19,366,113),(20,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,37,62),(14,74,218),(6,281,60),(12,418,170),(15,554,73),(11,83,544),(3,347,418),(4,492,570),(7,285,3),(8,319,43),(16,266,357),(17,364,458),(9,176,411),(10,344,562),(13,285,137),(18,495,1),(19,35,394),(20,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,21,38),(14,217,111),(6,286,73),(12,113,322),(15,489,8),(11,133,594),(3,120,237),(4,78,199),(7,9,260),(8,447,177),(16,268,361),(17,366,459),(9,396,39),(10,539,180),(13,35,458),(18,35,157),(19,446,196),(20,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,9,38),(14,95,1),(6,218,5),(12,274,43),(15,516,40),(11,444,307),(3,257,408),(4,407,558),(7,160,397),(8,501,232),(16,574,86),(17,286,378),(9,388,42),(10,401,53),(13,129,552),(18,146,271),(19,51,404),(20,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,67,86),(14,255,171),(6,227,33),(12,377,148),(15,211,315),(11,121,7),(3,258,484),(4,499,145),(7,389,131),(8,30,278),(16,392,487),(17,487,8),(9,538,213),(10,530,207),(13,480,328),(18,398,544),(19,329,72),(20,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,6,70),(14,49,4),(6,315,154),(12,100,331),(15,94,185),(11,402,312),(3,466,274),(4,554,365),(7,446,201),(8,173,441),(16,284,386),(17,369,478),(9,462,190),(10,514,252),(13,279,144),(18,329,508),(19,450,206),(20,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,66,15),(14,18,47),(6,273,175),(12,253,67),(15,300,405),(11,383,361),(3,369,494),(4,169,279),(7,510,304),(8,463,249),(16,25,141),(17,298,409),(9,520,363),(10,349,191),(13,18,478),(18,127,347),(19,64,427),(20,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,17,15),(14,66,118),(6,357,291),(12,28,298),(15,406,524),(11,433,441),(3,350,19),(4,288,550),(7,68,376),(8,188,490),(16,111,227),(17,570,102),(9,501,387),(10,405,296),(13,364,262),(18,577,208),(19,326,81),(20,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,81,70),(14,85,150),(6,3,309),(12,379,205),(15,512,61),(11,289,301),(3,236,555),(4,139,452),(7,45,365),(8,9,323),(16,317,428),(17,377,501),(9,384,283),(10,269,169),(13,422,311),(18,169,426),(19,53,422),(20,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,51,46),(14,107,198),(6,302,262),(12,240,80),(15,469,25),(11,53,81),(3,147,546),(4,47,446),(7,432,246),(8,200,1),(16,50,165),(17,303,430),(9,585,521),(10,322,263),(13,267,166),(18,431,96),(19,70,441),(20,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,47,23),(14,113,204),(6,12,337),(12,219,60),(15,380,497),(11,385,420),(3,351,177),(4,494,308),(7,25,350),(8,258,68),(16,321,438),(17,379,507),(9,202,146),(10,57,585),(13,497,390),(18,473,132),(19,270,16),(20,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,24,7),(14,5,106),(6,310,284),(12,338,180),(15,164,297),(11,324,369),(3,148,22),(4,151,29),(7,165,486),(8,227,45),(16,431,556),(17,502,47),(9,144,104),(10,448,413),(13,32,512),(18,79,348),(19,347,108),(20,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,2,46),(14,152,10),(6,27,11),(12,20,308),(15,16,135),(11,100,160),(3,121,62),(4,176,114),(7,498,326),(8,425,246),(16,130,257),(17,7,113),(9,568,546),(10,375,355),(13,25,504),(18,260,562),(19,332,96),(20,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,66,15),(14,173,47),(6,35,34),(12,365,213),(15,116,237),(11,565,33),(3,1,597),(4,17,16),(7,480,318),(8,247,74),(16,332,455),(17,383,523),(9,452,451),(10,244,242),(13,81,566),(18,470,162),(19,60,432),(20,0,179),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,58,38),(14,261,187),(6,131,184),(12,386,254),(15,434,570),(11,339,454),(3,324,595),(4,423,94),(7,509,368),(8,119,489),(16,217,370),(17,270,413),(9,189,273),(10,11,95),(13,533,451),(18,98,446),(19,392,163),(20,0,180),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,34,23),(14,149,92),(6,67,130),(12,54,380),(15,218,363),(11,280,408),(3,123,436),(4,83,404),(7,137,505),(8,96,467),(16,347,486),(17,391,543),(9,130,233),(10,412,518),(13,68,574),(18,299,64),(19,472,250),(20,0,181),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,81,70),(14,188,150),(6,3,94),(12,316,205),(15,525,96),(11,259,419),(3,260,105),(4,504,349),(7,2,383),(8,199,62),(16,464,27),(17,516,70),(9,269,424),(10,399,547),(13,513,439),(18,68,443),(19,356,133),(20,0,182),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,59,23),(14,79,57),(6,83,182),(12,452,334),(15,364,509),(11,45,203),(3,239,144),(4,533,433),(7,348,225),(8,389,259),(16,160,309),(17,12,153),(9,108,262),(10,327,498),(13,503,431),(18,247,30),(19,344,124),(20,0,183),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,8,54),(14,121,130),(6,26,153),(12,207,114),(15,432,7),(11,254,453),(3,29,76),(4,280,333),(7,204,92),(8,396,280),(16,84,242),(17,321,477),(9,186,410),(10,250,459),(13,389,331),(18,111,521),(19,88,468),(20,0,184),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,3,31),(14,126,137),(6,100,230),(12,185,93),(15,338,481),(11,591,187),(3,240,289),(4,142,188),(7,310,195),(8,455,346),(16,368,515),(17,397,555),(9,413,34),(10,570,198),(13,60,584),(18,147,568),(19,283,48),(20,0,185),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,37,62),(14,172,218),(6,43,202),(12,408,317),(15,396,552),(11,210,428),(3,31,220),(4,487,96),(7,169,65),(8,462,372),(16,294,448),(17,120,283),(9,498,164),(10,503,163),(13,525,473),(18,4,445),(19,19,409),(20,0,186),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,5,86),(14,175,135),(6,360,84),(12,72,248),(15,251,518),(11,506,114),(3,159,563),(4,56,464),(7,302,503),(8,166,377),(16,269,541),(17,375,69),(9,407,535),(10,535,68),(13,353,476),(18,26,401),(19,158,584),(20,0,215),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,47,23),(14,219,204),(6,12,122),(12,309,60),(15,456,157),(11,228,461),(3,519,445),(4,339,265),(7,266,479),(8,326,33),(16,81,366),(17,1,268),(9,167,339),(10,261,435),(13,460,6),(18,430,209),(19,228,59),(20,0,216),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,35,7),(14,229,221),(6,15,129),(12,257,11),(15,216,493),(11,456,88),(3,160,125),(4,253,212),(7,262,471),(8,238,459),(16,472,171),(17,186,471),(9,110,289),(10,190,370),(13,486,36),(18,533,313),(19,85,532),(20,0,217),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,77,31),(14,8,26),(6,31,166),(12,57,260),(15,428,134),(11,178,435),(3,522,8),(4,532,26),(7,222,454),(8,406,118),(16,286,564),(17,382,81),(9,471,102),(10,511,133),(13,11,163),(18,318,133),(19,162,595),(20,0,218),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,73,7),(14,12,33),(6,105,244),(12,37,241),(15,335,44),(11,509,171),(3,138,233),(4,386,480),(7,322,38),(8,468,202),(16,553,262),(17,463,165),(9,91,315),(10,246,473),(13,266,387),(18,356,176),(19,350,195),(20,0,219),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,41,15),(14,41,83),(6,257,57),(12,340,107),(15,248,529),(11,429,110),(3,438,39),(4,517,109),(7,497,234),(8,435,163),(16,138,422),(17,428,124),(9,402,69),(10,165,427),(13,230,349),(18,41,479),(19,454,307),(20,0,220),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,21,38),(14,61,111),(6,45,215),(12,246,22),(15,391,110),(11,127,416),(3,523,167),(4,141,382),(7,183,421),(8,477,216),(16,489,194),(17,191,486),(9,172,459),(10,158,442),(13,159,291),(18,218,67),(19,92,541),(20,0,221),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,63,62),(14,98,177),(6,62,252),(12,46,270),(15,33,324),(11,448,155),(3,275,50),(4,418,182),(7,142,402),(8,121,395),(16,301,15),(17,388,95),(9,533,253),(10,483,206),(13,263,397),(18,18,484),(19,166,9),(20,0,222),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,77,31),(14,162,26),(6,150,24),(12,167,422),(15,242,538),(11,358,103),(3,142,108),(4,387,357),(7,191,466),(8,184,458),(16,2,302),(17,476,187),(9,399,185),(10,397,189),(13,75,246),(18,54,556),(19,159,4),(20,0,223),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,60,7),(14,52,182),(6,155,40),(12,313,117),(15,172,471),(11,406,161),(3,488,509),(4,562,580),(7,423,208),(8,305,80),(16,5,308),(17,479,189),(9,18,419),(10,584,398),(13,400,570),(18,192,106),(19,551,412),(20,0,224),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,48,7),(14,192,75),(6,87,336),(12,31,286),(15,201,504),(11,117,482),(3,41,97),(4,291,347),(7,62,354),(8,362,139),(16,320,39),(17,394,109),(9,12,423),(10,452,279),(13,491,78),(18,303,215),(19,173,15),(20,0,225),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,3,31),(14,234,137),(6,100,10),(12,273,93),(15,408,142),(11,434,225),(3,391,573),(4,578,153),(7,29,334),(8,17,315),(16,129,432),(17,15,317),(9,367,223),(10,177,35),(13,14,201),(18,110,33),(19,246,95),(20,0,226),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,79,15),(14,245,153),(6,102,23),(12,222,44),(15,169,476),(11,64,464),(3,42,247),(4,496,103),(7,22,327),(8,442,229),(16,520,245),(17,204,519),(9,303,174),(10,106,568),(13,46,231),(18,200,137),(19,106,558),(20,0,227),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,84,23),(14,56,17),(6,339,307),(12,304,145),(15,197,513),(11,42,480),(3,314,162),(4,163,592),(7,269,78),(8,112,443),(16,181,499),(17,440,173),(9,8,543),(10,84,32),(13,345,536),(18,315,288),(19,467,334),(20,0,228),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,71,38),(14,71,37),(6,201,172),(12,242,84),(15,492,232),(11,440,277),(3,364,244),(4,306,172),(7,46,379),(8,317,130),(16,418,154),(17,86,408),(9,59,14),(10,489,441),(13,496,111),(18,448,421),(19,429,298),(20,0,229),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,19,70),(14,112,115),(6,141,143),(12,12,306),(15,557,308),(11,57,523),(3,168,182),(4,62,68),(7,412,256),(8,325,158),(16,349,83),(17,401,143),(9,140,147),(10,407,411),(13,385,1),(18,289,292),(19,181,36),(20,0,230),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,56,70),(14,155,191),(6,228,259),(12,231,96),(15,97,418),(11,105,5),(3,146,282),(4,184,337),(7,484,332),(8,42,404),(16,429,179),(17,91,429),(9,125,169),(10,454,510),(13,172,355),(18,128,158),(19,434,310),(20,0,231),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,4,15),(14,205,7),(6,169,229),(12,1,323),(15,159,487),(11,319,241),(3,528,213),(4,535,219),(7,344,198),(8,52,424),(16,367,109),(17,406,162),(9,205,298),(10,376,476),(13,51,265),(18,593,38),(19,187,47),(20,0,232),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,63,62),(14,98,177),(6,177,252),(12,95,435),(15,435,182),(11,2,534),(3,529,285),(4,41,408),(7,66,441),(8,84,461),(16,173,510),(17,27,359),(9,360,486),(10,506,28),(13,398,37),(18,234,294),(19,452,327),(20,0,233),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [868145, 868565, 880220, 882215, 883685, 887045, 887465, 995615, 996245, 997085, 1000445, 1005065, 1005695, 1007165, 1010315, 1013255, 1019345, 1026065, 1027640, 1032995, 1034045, 1037090, 1041605, 1042865, 1047695, 1052315, 1054415, 1057145, 1059770, 1066595, 1067015, 1070795, 1071845, 1072685, 1074890, 1078670, 1080665, 1084340, 1089695, 1090745]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,76,46),(14,34,157),(6,200,313),(12,443,333),(15,340,105),(11,593,569),(3,281,256),(4,420,390),(7,268,152),(8,290,174),(16,378,139),(17,417,174),(9,267,466),(10,351,546),(13,286,508),(18,283,379),(19,190,61),(20,0,234),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,72,23),(14,39,164),(6,272,29),(12,424,312),(15,239,11),(11,323,296),(3,496,472),(4,264,249),(7,366,249),(8,354,239),(16,61,409),(17,492,250),(9,493,89),(10,82,287),(13,528,187),(18,319,425),(19,375,262),(20,0,235),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,33,38),(14,22,224),(6,237,64),(12,75,2),(15,206,563),(11,539,578),(3,47,360),(4,397,131),(7,416,341),(8,51,480),(16,202,554),(17,35,389),(9,497,201),(10,451,160),(13,302,544),(18,225,383),(19,460,351),(20,0,236),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,12,78),(14,169,124),(6,312,149),(12,199,133),(15,55,400),(11,310,367),(3,25,401),(4,426,211),(7,261,181),(8,243,167),(16,479,254),(17,105,475),(9,319,56),(10,381,108),(13,294,538),(18,415,585),(19,449,338),(20,0,237),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,83,38),(14,185,147),(6,30,238),(12,129,66),(15,298,78),(11,279,340),(3,468,303),(4,197,31),(7,342,274),(8,224,153),(16,552,341),(17,381,164),(9,483,220),(10,42,388),(13,563,243),(18,563,125),(19,503,393),(20,0,238),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,47,23),(14,219,204),(6,256,122),(12,420,356),(15,120,470),(11,535,14),(3,396,327),(4,178,113),(7,111,42),(8,251,195),(16,406,187),(17,427,209),(9,414,184),(10,301,77),(13,197,438),(18,269,465),(19,204,84),(20,0,239),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,42,86),(14,223,211),(6,329,198),(12,395,336),(15,27,382),(11,258,347),(3,26,568),(4,32,572),(7,214,149),(8,316,257),(16,95,459),(17,505,282),(9,35,412),(10,33,416),(13,425,106),(18,304,511),(19,388,280),(20,0,240),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,10,23),(14,226,127),(6,289,81),(12,62,265),(15,445,344),(11,559,34),(3,155,302),(4,193,352),(7,348,76),(8,20,259),(16,70,549),(17,170,68),(9,529,183),(10,66,320),(13,264,107),(18,335,469),(19,511,459),(20,0,267),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,3,31),(14,234,137),(6,219,10),(12,26,237),(15,310,199),(11,463,533),(3,190,342),(4,263,439),(7,240,476),(8,378,106),(16,193,88),(17,287,185),(9,250,513),(10,274,526),(13,40,469),(18,400,532),(19,197,145),(20,0,268),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,81,70),(14,243,150),(6,3,163),(12,444,205),(15,121,20),(11,521,6),(3,17,206),(4,557,162),(7,430,177),(8,506,244),(16,156,54),(17,448,344),(9,96,353),(10,336,589),(13,523,371),(18,482,9),(19,561,513),(20,0,269),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,44,54),(14,11,208),(6,232,53),(12,267,50),(15,510,412),(11,181,273),(3,541,234),(4,543,241),(7,204,458),(8,24,280),(16,6,495),(17,489,385),(9,30,316),(10,576,294),(13,157,589),(18,188,341),(19,271,213),(20,0,270),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,82,54),(14,59,21),(6,318,161),(12,49,280),(15,52,531),(11,232,355),(3,514,341),(4,80,505),(7,271,26),(8,255,14),(16,87,576),(17,175,80),(9,5,341),(10,41,389),(13,493,352),(18,28,196),(19,520,469),(20,0,271),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,75,62),(14,65,30),(6,247,98),(12,17,252),(15,478,388),(11,130,250),(3,542,384),(4,150,5),(7,169,422),(8,99,372),(16,205,113),(17,292,203),(9,323,81),(10,248,583),(13,280,152),(18,92,261),(19,201,155),(20,0,272),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,59,23),(14,79,57),(6,324,182),(12,397,184),(15,152,68),(11,87,231),(3,387,288),(4,512,413),(7,255,10),(8,78,352),(16,290,197),(17,567,480),(9,485,241),(10,505,276),(13,548,411),(18,229,414),(19,259,208),(20,0,273),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,26,62),(14,105,103),(6,334,211),(12,236,42),(15,23,507),(11,184,332),(3,515,507),(4,273,261),(7,229,504),(8,330,102),(16,296,204),(17,568,484),(9,299,105),(10,298,87),(13,50,495),(18,534,124),(19,455,411),(20,0,274),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,81,70),(14,134,150),(6,124,21),(12,97,350),(15,506,425),(11,97,268),(3,226,300),(4,412,486),(7,405,188),(8,291,67),(16,453,374),(17,541,452),(9,27,445),(10,225,46),(13,3,457),(18,199,419),(19,557,522),(20,0,275),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,16,31),(14,195,254),(6,288,220),(12,245,74),(15,291,209),(11,122,313),(3,70,308),(4,310,565),(7,44,360),(8,496,298),(16,36,538),(17,497,421),(9,158,46),(10,536,422),(13,44,505),(18,177,427),(19,277,240),(20,0,276),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,30,86),(14,260,97),(6,18,349),(12,371,208),(15,503,438),(11,31,262),(3,520,363),(4,274,138),(7,95,419),(8,38,371),(16,325,248),(17,4,511),(9,24,570),(10,450,408),(13,443,338),(18,211,500),(19,272,235),(20,0,277),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,13,62),(14,142,257),(6,25,2),(12,73,361),(15,443,372),(11,75,317),(3,272,193),(4,455,371),(7,339,167),(8,168,497),(16,327,252),(17,6,515),(9,226,195),(10,47,14),(13,207,93),(18,360,51),(19,58,20),(20,0,278),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,42,86),(14,70,211),(6,329,340),(12,30,336),(15,101,41),(11,106,387),(3,191,250),(4,469,530),(7,448,288),(8,393,222),(16,443,384),(17,107,55),(9,581,15),(10,236,259),(13,383,295),(18,268,587),(19,352,318),(20,0,279),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,32,70),(14,78,228),(6,331,348),(12,437,287),(15,440,377),(11,341,22),(3,410,521),(4,389,479),(7,439,281),(8,300,134),(16,255,191),(17,310,241),(9,526,558),(10,162,196),(13,412,322),(18,368,87),(19,216,185),(20,0,280),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,85,7),(14,238,143),(6,55,91),(12,61,375),(15,47,555),(11,346,47),(3,40,223),(4,340,519),(7,265,108),(8,408,252),(16,342,281),(17,9,536),(9,290,355),(10,19,80),(13,429,343),(18,60,394),(19,63,32),(20,0,281),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,36,78),(14,146,88),(6,209,274),(12,64,392),(15,460,407),(11,305,40),(3,115,419),(4,52,378),(7,180,32),(8,487,345),(16,500,442),(17,550,493),(9,218,326),(10,139,254),(13,149,64),(18,491,233),(19,572,547),(20,0,282),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,24,7),(14,159,106),(6,71,139),(12,4,329),(15,175,132),(11,111,445),(3,165,517),(4,198,552),(7,465,336),(8,182,39),(16,153,100),(17,196,142),(9,264,390),(10,540,58),(13,289,225),(18,5,359),(19,536,510),(20,0,283),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,58,38),(14,209,187),(6,7,111),(12,212,105),(15,246,194),(11,326,85),(3,549,435),(4,548,448),(7,329,206),(8,193,63),(16,76,35),(17,517,466),(9,356,525),(10,456,25),(13,190,112),(18,467,238),(19,294,273),(20,0,284),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,9,38),(14,256,1),(6,97,226),(12,447,339),(15,356,321),(11,379,168),(3,526,558),(4,84,116),(7,391,286),(8,417,304),(16,167,125),(17,202,161),(9,337,550),(10,515,120),(13,526,462),(18,290,107),(19,542,524),(20,0,285),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,73,7),(14,12,33),(6,105,244),(12,335,241),(15,458,420),(11,238,38),(3,392,497),(4,515,18),(7,375,275),(8,240,133),(16,371,328),(17,17,559),(9,216,454),(10,369,6),(13,588,518),(18,506,308),(19,285,266),(20,0,286),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,43,70),(14,38,80),(6,42,197),(12,204,119),(15,421,384),(11,596,412),(3,298,476),(4,429,12),(7,253,156),(8,430,327),(16,94,56),(17,525,482),(9,428,90),(10,433,89),(13,415,359),(18,153,590),(19,297,279),(20,0,287),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,16,31),(14,195,254),(6,48,220),(12,297,216),(15,123,88),(11,266,94),(3,299,564),(4,527,186),(7,482,395),(8,457,373),(16,491,454),(17,122,89),(9,574,259),(10,552,249),(13,205,153),(18,407,240),(19,555,543),(20,0,288),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,29,15),(14,128,232),(6,69,279),(12,188,132),(15,29,577),(11,260,136),(3,77,533),(4,313,171),(7,179,101),(8,149,77),(16,108,82),(17,531,495),(9,496,240),(10,410,159),(13,76,34),(18,456,321),(19,303,290),(20,0,289),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,25,78),(14,132,240),(6,140,355),(12,173,112),(15,501,473),(11,1,470),(3,278,158),(4,161,37),(7,276,202),(8,219,148),(16,387,360),(17,18,569),(9,113,468),(10,136,502),(13,319,282),(18,494,365),(19,482,474),(20,0,290),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,71,38),(14,168,37),(6,82,319),(12,441,388),(15,227,203),(11,585,479),(3,411,404),(4,591,575),(7,138,81),(8,310,254),(16,509,485),(17,128,106),(9,248,57),(10,121,524),(13,194,162),(18,239,139),(19,369,359),(20,0,291),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,59,23),(14,178,57),(6,83,327),(12,387,334),(15,569,545),(11,218,112),(3,78,93),(4,506,524),(7,132,73),(8,225,171),(16,318,295),(17,333,309),(9,196,9),(10,61,463),(13,221,189),(18,343,241),(19,243,231),(20,0,292),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,50,62),(14,190,72),(6,231,119),(12,341,295),(15,381,358),(11,283,183),(3,493,547),(4,205,245),(7,328,278),(8,357,303),(16,279,259),(17,488,468),(9,37,444),(10,115,537),(13,116,84),(18,428,328),(19,3,589),(20,0,293),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,27,46),(14,82,236),(6,162,66),(12,14,428),(15,166,155),(11,230,138),(3,279,381),(4,459,564),(7,459,410),(8,329,282),(16,396,381),(17,24,10),(9,564,405),(10,519,352),(13,240,214),(18,29,560),(19,87,74),(20,0,294),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,73,7),(14,116,33),(6,105,28),(12,271,241),(15,468,457),(11,212,145),(3,413,51),(4,282,508),(7,333,298),(8,428,394),(16,521,507),(17,133,116),(9,117,580),(10,509,380),(13,91,69),(18,395,325),(19,566,559),(20,0,295),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,51,46),(14,6,198),(6,180,117),(12,409,378),(15,318,303),(11,588,531),(3,395,91),(4,320,2),(7,168,130),(8,104,72),(16,208,200),(17,214,207),(9,539,433),(10,437,332),(13,83,65),(18,584,531),(19,554,549),(20,0,296),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,12,78),(14,169,124),(6,195,149),(12,3,438),(15,352,342),(11,497,460),(3,43,421),(4,342,128),(7,381,367),(8,54,32),(16,411,404),(17,29,22),(9,40,561),(10,497,421),(13,464,453),(18,323,287),(19,94,89),(20,0,297),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,41,15),(14,93,83),(6,135,125),(12,419,415),(15,12,9),(11,527,518),(3,552,486),(4,356,294),(7,493,488),(8,272,267),(16,535,532),(17,140,136),(9,395,374),(10,74,60),(13,80,77),(18,232,222),(19,379,376),(20,0,298),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,30,86),(14,101,97),(6,137,134),(12,360,357),(15,350,347),(11,157,153),(3,197,173),(4,270,248),(7,485,481),(8,192,190),(16,348,346),(17,340,339),(9,333,324),(10,7,1),(13,109,108),(18,331,326),(19,253,252),(20,0,299),(0,0,0)]
] = true := by decide +kernel

private def list22_4 : List ℕ := [1192070, 1192805, 1193645, 1194275, 1194695, 1195535, 1207190, 1211705, 1217795, 1226090, 1229870, 1235540, 1236695, 1240055, 1250765, 1250975, 1252865, 1255595, 1260215, 1265045, 1270295, 1273340, 1279115, 1284365, 1288145, 1289195, 1391255, 1392095, 1392515, 1392725, 1393145, 1401965, 1402595, 1404065, 1407215, 1410155, 1412045, 1422335, 1422965, 1425695]
private lemma col22_ok_4 : checkRows22 orbitTable list22_4 [
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,71,38),(14,168,37),(6,82,319),(12,136,388),(15,294,397),(11,457,411),(3,561,550),(4,58,44),(7,416,194),(8,205,480),(16,115,220),(17,199,307),(9,320,123),(10,197,580),(13,56,227),(18,306,203),(19,26,86),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,63,62),(14,50,177),(6,299,178),(12,325,126),(15,413,521),(11,436,395),(3,478,487),(4,537,547),(7,463,242),(8,194,471),(16,159,267),(17,51,152),(9,106,502),(10,328,123),(13,477,61),(18,384,281),(19,54,122),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,53,15),(14,58,194),(6,86,332),(12,281,87),(15,221,339),(11,504,468),(3,309,345),(4,229,266),(7,157,440),(8,321,98),(16,119,225),(17,200,311),(9,530,343),(10,391,205),(13,378,546),(18,466,362),(19,436,489),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,47,23),(14,64,204),(6,12,266),(12,251,60),(15,87,188),(11,401,363),(3,333,388),(4,311,370),(7,41,337),(8,169,453),(16,237,354),(17,318,432),(9,251,82),(10,577,409),(13,180,327),(18,525,433),(19,120,178),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,42,86),(14,70,211),(6,89,340),(12,228,38),(15,566,103),(11,134,93),(3,562,27),(4,160,215),(7,147,429),(8,234,16),(16,513,41),(17,396,508),(9,476,292),(10,321,140),(13,405,580),(18,570,477),(19,309,361),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,33,38),(14,76,224),(6,237,132),(12,189,2),(15,379,482),(11,194,170),(3,383,469),(4,451,538),(7,342,126),(8,369,153),(16,473,4),(17,557,77),(9,302,137),(10,387,220),(13,315,481),(18,39,564),(19,71,136),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,82,54),(14,59,21),(6,199,161),(12,296,134),(15,346,465),(11,410,446),(3,538,358),(4,588,421),(7,399,217),(8,65,397),(16,24,150),(17,85,213),(9,306,247),(10,149,91),(13,87,278),(18,548,520),(19,165,234),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,33,38),(14,231,224),(6,353,346),(12,299,150),(15,189,327),(11,373,439),(3,15,578),(4,300,269),(7,317,140),(8,150,485),(16,188,323),(17,57,181),(9,232,224),(10,283,268),(13,370,569),(18,366,357),(19,66,141),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,55,86),(14,27,63),(6,156,187),(12,7,315),(15,546,112),(11,392,484),(3,432,588),(4,201,351),(7,462,315),(8,359,208),(16,356,490),(17,23,154),(9,373,426),(10,581,40),(13,409,30),(18,342,367),(19,382,451),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,52,31),(14,242,69),(6,254,333),(12,268,157),(15,130,270),(11,350,487),(3,68,449),(4,348,148),(7,244,116),(8,27,411),(16,55,198),(17,96,239),(9,447,575),(10,97,238),(13,564,211),(18,536,595),(19,179,256),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,12,78),(14,14,124),(6,195,294),(12,89,438),(15,424,576),(11,337,499),(3,204,116),(4,177,98),(7,115,500),(8,116,509),(16,180,333),(17,216,367),(9,1,165),(10,86,265),(13,426,67),(18,284,369),(19,45,135),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,37,62),(14,74,218),(6,281,60),(12,259,170),(15,305,453),(11,18,207),(3,409,491),(4,218,302),(7,174,60),(8,263,160),(16,65,219),(17,99,257),(9,512,139),(10,73,302),(13,236,449),(18,220,334),(19,180,265),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,26,62),(14,212,103),(6,213,354),(12,436,337),(15,333,479),(11,329,529),(3,567,85),(4,556,71),(7,316,212),(8,320,220),(16,385,537),(17,32,182),(9,507,149),(10,542,173),(13,308,539),(18,330,458),(19,396,473),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,76,46),(14,247,157),(6,79,241),(12,262,183),(15,150,311),(11,583,202),(3,483,110),(4,541,155),(7,80,495),(8,347,256),(16,228,393),(17,67,222),(9,441,114),(10,200,466),(13,507,181),(18,50,179),(19,83,174),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,48,7),(14,87,75),(6,326,194),(12,192,137),(15,50,205),(11,54,327),(3,297,229),(4,567,495),(7,308,237),(8,277,214),(16,484,66),(17,308,481),(9,557,332),(10,559,346),(13,317,575),(18,468,52),(19,41,144),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,45,38),(14,89,77),(6,183,51),(12,182,131),(15,575,160),(11,219,498),(3,114,45),(4,190,127),(7,91,30),(8,55,500),(16,336,502),(17,347,528),(9,71,443),(10,436,214),(13,437,115),(18,486,74),(19,152,242),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,26,62),(14,105,103),(6,334,211),(12,91,42),(15,146,323),(11,514,199),(3,192,184),(4,409,395),(7,285,228),(8,103,43),(16,99,270),(17,108,285),(9,439,231),(10,428,228),(13,365,49),(18,66,255),(19,389,478),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,83,38),(14,131,147),(6,271,160),(12,414,362),(15,111,286),(11,263,574),(3,96,163),(4,321,392),(7,160,106),(8,285,232),(16,414,8),(17,44,212),(9,48,469),(10,491,310),(13,220,468),(18,312,540),(19,403,490),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,33,38),(14,176,224),(6,353,276),(12,181,150),(15,215,392),(11,316,52),(3,71,269),(4,447,60),(7,224,187),(8,2,478),(16,501,96),(17,316,494),(9,32,495),(10,544,415),(13,555,252),(18,154,396),(19,49,154),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,68,70),(14,225,42),(6,297,248),(12,400,376),(15,288,464),(11,540,290),(3,442,200),(4,204,551),(7,79,52),(8,10,494),(16,427,32),(17,50,225),(9,115,36),(10,460,379),(13,444,150),(18,13,266),(19,406,502),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,12,78),(14,14,124),(6,312,294),(12,139,133),(15,257,444),(11,490,270),(3,443,349),(4,400,312),(7,35,27),(8,82,75),(16,52,240),(17,437,49),(9,420,385),(10,111,79),(13,585,284),(18,516,187),(19,348,445),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,66,15),(14,173,47),(6,35,34),(12,214,213),(15,437,54),(11,502,293),(3,75,72),(4,354,350),(7,371,370),(8,198,197),(16,134,331),(17,118,325),(9,182,181),(10,566,565),(13,12,305),(18,189,504),(19,202,304),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,4,15),(14,99,7),(6,52,85),(12,158,174),(15,2,192),(11,255,89),(3,195,348),(4,208,383),(7,68,84),(8,475,490),(16,529,145),(17,327,534),(9,161,212),(10,495,550),(13,450,182),(18,138,476),(19,62,177),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,34,23),(14,149,92),(6,67,130),(12,349,380),(15,543,165),(11,211,72),(3,196,511),(4,411,140),(7,25,50),(8,37,68),(16,151,358),(17,126,338),(9,465,571),(10,138,256),(13,2,312),(18,36,397),(19,596,115),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,81,70),(14,188,150),(6,3,94),(12,168,205),(15,274,472),(11,200,82),(3,317,174),(4,236,87),(7,400,443),(8,127,178),(16,272,482),(17,246,461),(9,17,159),(10,127,284),(13,448,193),(18,399,168),(19,485,585),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,69,54),(14,199,167),(6,4,103),(12,116,156),(15,39,238),(11,430,311),(3,572,426),(4,165,35),(7,392,436),(8,46,88),(16,74,291),(17,449,72),(9,553,111),(10,63,224),(13,474,222),(18,502,272),(19,357,461),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,16,31),(14,140,254),(6,165,146),(12,82,370),(15,106,416),(11,107,557),(3,268,175),(4,431,335),(7,374,196),(8,47,383),(16,478,209),(17,149,474),(9,317,281),(10,382,347),(13,274,178),(18,554,228),(19,175,336),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,6,70),(14,148,4),(6,315,300),(12,40,331),(15,484,229),(11,177,26),(3,106,32),(4,129,50),(7,57,394),(8,186,4),(16,437,178),(17,305,52),(9,156,127),(10,445,419),(13,184,70),(18,22,305),(19,544,111),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,2,46),(14,152,10),(6,27,11),(12,20,308),(15,390,135),(11,508,360),(3,306,255),(4,574,510),(7,168,492),(8,250,72),(16,130,450),(17,380,113),(9,368,346),(10,176,152),(13,413,314),(18,69,346),(19,134,301),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,78),(14,154,13),(6,245,233),(12,10,301),(15,348,91),(11,69,526),(3,128,80),(4,202,147),(7,461,293),(8,28,361),(16,550,298),(17,425,163),(9,479,461),(10,43,24),(13,535,433),(18,84,373),(19,232,391),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,82,54),(14,158,21),(6,318,308),(12,445,280),(15,254,572),(11,407,252),(3,331,292),(4,48,7),(7,47,385),(8,94,439),(16,247,563),(17,504,236),(9,97,84),(10,374,360),(13,212,103),(18,122,416),(19,413,571),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,74,78),(14,250,160),(6,58,99),(12,9,324),(15,573,329),(11,180,80),(3,88,291),(4,456,75),(7,83,444),(8,484,338),(16,143,476),(17,387,131),(9,436,506),(10,147,226),(13,71,572),(18,349,95),(19,140,312),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,67,86),(14,255,171),(6,343,33),(12,434,293),(15,433,176),(11,70,580),(3,107,328),(4,526,166),(7,485,338),(8,333,190),(16,263,13),(17,509,252),(9,163,235),(10,350,430),(13,434,347),(18,417,155),(19,417,581),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,51,46),(14,6,198),(6,65,117),(12,351,223),(15,102,430),(11,37,554),(3,560,238),(4,289,573),(7,64,424),(8,312,170),(16,344,89),(17,194,540),(9,312,416),(10,10,103),(13,133,45),(18,567,296),(19,470,34),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,18,86),(14,35,251),(6,74,144),(12,200,83),(15,539,302),(11,128,61),(3,89,447),(4,57,428),(7,36,409),(8,50,433),(16,350,101),(17,197,544),(9,143,260),(10,406,531),(13,219,135),(18,249,17),(19,67,254),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,73,7),(14,68,33),(6,224,317),(12,56,396),(15,454,212),(11,48,3),(3,382,254),(4,191,53),(7,223,90),(8,11,400),(16,508,264),(17,160,503),(9,458,16),(10,334,484),(13,177,92),(18,542,302),(19,183,358),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,52,31),(14,84,69),(6,9,116),(12,421,303),(15,35,370),(11,344,299),(3,458,368),(4,410,326),(7,407,292),(8,59,448),(16,278,37),(17,518,267),(9,227,403),(10,325,501),(13,97,23),(18,115,507),(19,421,588),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,29,15),(14,180,232),(6,189,351),(12,359,277),(15,24,367),(11,77,91),(3,65,273),(4,587,207),(7,15,431),(8,436,337),(16,256,23),(17,84,444),(9,128,408),(10,361,36),(13,251,200),(18,489,314),(19,205,385),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,22,23),(14,189,244),(6,118,285),(12,330,247),(15,451,220),(11,576,595),(3,90,310),(4,59,293),(7,414,335),(8,273,189),(16,376,142),(17,208,564),(9,455,135),(10,555,247),(13,19,553),(18,552,386),(19,480,57),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,80,86),(14,216,24),(6,56,240),(12,196,125),(15,411,184),(11,331,368),(3,580,301),(4,569,283),(7,302,216),(8,454,377),(16,103,458),(17,123,490),(9,66,366),(10,16,329),(13,440,388),(18,193,56),(19,494,73),(20,0,87),(0,0,0)]
] = true := by decide +kernel

private def list22_5 : List ℕ := [1428320, 1433990, 1444595, 1449215, 1449425, 1451315, 1454045, 1454465, 1463495, 1466855, 1471790, 1475570, 1476305, 1482815, 1486595, 1487645, 1588970, 1589705, 1590545, 1590965, 1592435, 1602515, 1605665, 1608605, 1610495, 1614695, 1621415, 1622990, 1628345, 1629395, 1632440, 1633595, 1636955, 1652915, 1657115, 1659215, 1661945, 1665305, 1668035, 1676015]
private lemma col22_ok_5 : checkRows22 orbitTable list22_5 [
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,51,46),(14,107,198),(6,65,262),(12,292,223),(15,114,463),(11,9,60),(3,581,373),(4,70,470),(7,19,455),(8,492,420),(16,498,276),(17,328,97),(9,211,541),(10,142,480),(13,229,185),(18,457,311),(19,168,353),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,77,31),(14,162,26),(6,150,24),(12,19,422),(15,562,351),(11,285,372),(3,203,180),(4,119,95),(7,75,13),(8,117,64),(16,390,175),(17,210,5),(9,134,519),(10,125,521),(13,7,557),(18,388,278),(19,292,477),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,50,62),(14,136,72),(6,110,46),(12,175,149),(15,186,565),(11,267,417),(3,113,379),(4,336,15),(7,142,113),(8,422,395),(16,136,514),(17,134,526),(9,191,95),(10,561,461),(13,334,320),(18,183,130),(19,504,102),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,1,62),(14,179,141),(6,196,158),(12,403,383),(15,309,109),(11,320,493),(3,94,502),(4,460,276),(7,209,192),(8,132,113),(16,214,20),(17,415,211),(9,173,118),(10,20,557),(13,110,98),(18,23,596),(19,164,360),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,85,7),(14,183,143),(6,55,14),(12,391,375),(15,260,64),(11,492,59),(3,482,305),(4,91,503),(7,508,494),(8,432,414),(16,57,445),(17,457,248),(9,276,222),(10,493,432),(13,239,232),(18,44,16),(19,264,453),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,65,31),(14,202,174),(6,204,176),(12,294,284),(15,404,207),(11,188,364),(3,565,437),(4,296,179),(7,191,184),(8,473,458),(16,419,212),(17,218,26),(9,62,23),(10,485,443),(13,173,168),(18,223,198),(19,496,93),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,35,7),(14,229,221),(6,136,129),(12,163,159),(15,371,171),(11,545,140),(3,462,420),(4,210,175),(7,62,56),(8,144,139),(16,149,534),(17,141,542),(9,257,242),(10,545,534),(13,583,579),(18,487,481),(19,509,114),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,32,70),(14,235,228),(6,212,208),(12,144,140),(15,281,84),(11,271,476),(3,95,69),(4,63,39),(7,172,170),(8,213,212),(16,421,223),(17,219,30),(9,481,472),(10,282,272),(13,250,248),(18,527,524),(19,99,302),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,21,38),(14,61,111),(6,164,215),(12,152,172),(15,544,361),(11,213,465),(3,228,465),(4,100,338),(7,496,7),(8,386,409),(16,164,558),(17,148,552),(9,329,415),(10,517,588),(13,244,255),(18,174,210),(19,515,127),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,72,23),(14,91,164),(6,32,101),(12,442,15),(15,366,178),(11,474,137),(3,161,499),(4,82,419),(7,269,306),(8,413,443),(16,17,416),(17,188,16),(9,254,377),(10,172,293),(13,430,452),(18,501,559),(19,212,419),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,19,70),(14,9,115),(6,264,358),(12,429,13),(15,125,519),(11,173,467),(3,440,325),(4,233,133),(7,280,324),(8,49,95),(16,449,274),(17,230,58),(9,406,563),(10,27,192),(13,380,408),(18,351,450),(19,314,516),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,65,31),(14,48,174),(6,204,322),(12,232,284),(15,419,252),(11,159,475),(3,585,589),(4,73,79),(7,145,200),(8,142,207),(16,567,400),(17,350,176),(9,549,152),(10,15,221),(13,258,283),(18,118,214),(19,191,402),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,57,54),(14,181,60),(6,63,185),(12,433,24),(15,542,374),(11,142,458),(3,525,548),(4,555,581),(7,190,247),(8,128,201),(16,28,439),(17,192,28),(9,325,531),(10,146,353),(13,95,134),(18,180,286),(19,222,428),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,74,78),(14,250,160),(6,296,99),(12,106,176),(15,228,71),(11,485,235),(3,570,194),(4,299,516),(7,442,5),(8,415,486),(16,467,304),(17,235,71),(9,86,351),(10,199,467),(13,368,416),(18,194,337),(19,118,330),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,33,38),(14,22,224),(6,237,64),(12,372,2),(15,530,373),(11,478,242),(3,117,427),(4,137,463),(7,313,396),(8,503,81),(16,9,426),(17,355,193),(9,225,534),(10,187,500),(13,249,287),(18,569,117),(19,587,215),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,22,23),(14,31,244),(6,239,72),(12,321,406),(15,296,137),(11,98,483),(3,343,118),(4,54,415),(7,309,388),(8,421,508),(16,398,234),(17,558,392),(9,170,491),(10,114,439),(13,269,316),(18,62,216),(19,462,75),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,63,62),(14,98,177),(6,177,252),(12,95,435),(15,236,182),(11,403,139),(3,126,481),(4,438,206),(7,238,100),(8,438,297),(16,173,117),(17,410,359),(9,162,275),(10,304,425),(13,224,424),(18,37,103),(19,258,526),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,55,86),(14,239,63),(6,38,114),(12,282,166),(15,362,319),(11,380,124),(3,59,428),(4,324,115),(7,284,151),(8,423,287),(16,207,162),(17,254,206),(9,536,72),(10,438,558),(13,59,276),(18,113,172),(19,286,548),(20,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,45,38),(14,249,77),(6,183,268),(12,238,131),(15,167,131),(11,449,191),(3,475,294),(4,21,432),(7,473,351),(8,41,429),(16,176,123),(17,412,361),(9,369,508),(10,504,38),(13,540,188),(18,182,252),(19,42,328),(20,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,41,15),(14,253,83),(6,257,341),(12,218,107),(15,82,36),(11,182,522),(3,104,532),(4,467,286),(7,68,447),(8,107,490),(16,444,397),(17,491,441),(9,582,131),(10,235,372),(13,218,417),(18,227,291),(19,248,512),(20,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,26,62),(14,3,103),(6,334,68),(12,153,42),(15,332,285),(11,141,494),(3,557,412),(4,224,107),(7,159,31),(8,85,476),(16,527,480),(17,179,127),(9,148,295),(10,499,50),(13,472,113),(18,364,454),(19,299,564),(20,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,4,15),(14,99,7),(6,292,85),(12,108,23),(15,359,330),(11,300,120),(3,330,510),(4,185,363),(7,480,382),(8,176,74),(16,71,42),(17,301,260),(9,532,188),(10,65,323),(13,494,164),(18,120,243),(19,573,269),(20,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,57,54),(14,129,60),(6,301,112),(12,410,327),(15,222,190),(11,400,226),(3,454,127),(4,544,209),(7,457,369),(8,427,335),(16,78,51),(17,302,265),(9,359,51),(10,455,143),(13,582,245),(18,418,572),(19,184,464),(20,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,26,62),(14,156,103),(6,93,282),(12,256,186),(15,143,115),(11,314,167),(3,185,530),(4,92,434),(7,129,40),(8,387,301),(16,243,206),(17,262,232),(9,77,392),(10,386,93),(13,531,210),(18,97,250),(19,295,569),(20,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,5,86),(14,175,135),(6,242,84),(12,169,103),(15,292,268),(11,16,472),(3,248,61),(4,298,108),(7,321,241),(8,437,353),(16,14,561),(17,36,13),(9,448,179),(10,378,112),(13,461,139),(18,274,452),(19,529,218),(20,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,47,23),(14,219,204),(6,256,122),(12,420,356),(15,496,470),(11,338,208),(3,10,539),(4,582,509),(7,283,220),(8,79,19),(16,406,383),(17,228,209),(9,208,583),(10,92,479),(13,576,253),(18,75,256),(19,592,293),(20,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,61,78),(14,23,53),(6,345,253),(12,85,48),(15,140,126),(11,244,162),(3,457,593),(4,546,86),(7,331,289),(8,129,87),(16,105,85),(17,313,294),(9,74,514),(10,13,457),(13,386,79),(18,109,327),(19,582,289),(20,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,44,54),(14,166,208),(6,350,269),(12,230,198),(15,75,63),(11,288,215),(3,221,393),(4,130,307),(7,55,20),(8,260,221),(16,106,90),(17,315,297),(9,277,145),(10,212,70),(13,151,404),(18,251,492),(19,395,79),(20,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,74,78),(14,90,160),(6,296,243),(12,195,176),(15,313,301),(11,321,274),(3,131,460),(4,144,475),(7,176,146),(8,479,452),(16,229,218),(17,433,424),(9,44,555),(10,396,308),(13,333,29),(18,161,420),(19,69,371),(20,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,63,62),(14,98,177),(6,299,252),(12,147,126),(15,74,69),(11,556,515),(3,356,143),(4,64,427),(7,169,139),(8,399,372),(16,47,33),(17,51,37),(9,578,502),(10,328,255),(13,357,61),(18,257,529),(19,540,244),(20,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,30,86),(14,260,97),(6,18,349),(12,217,208),(15,250,244),(11,561,536),(3,579,431),(4,11,468),(7,491,475),(8,493,482),(16,124,116),(17,320,314),(9,350,297),(10,186,135),(13,374,82),(18,557,224),(19,398,91),(20,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,18,86),(14,138,251),(6,311,290),(12,394,382),(15,284,280),(11,272,251),(3,132,24),(4,344,222),(7,128,121),(8,40,31),(16,433,430),(17,237,234),(9,342,304),(10,48,9),(13,467,183),(18,61,339),(19,6,315),(20,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,68,70),(14,170,42),(6,174,173),(12,221,220),(15,100,99),(11,532,530),(3,64,54),(4,327,319),(7,405,403),(8,69,67),(16,288,287),(17,276,275),(9,268,266),(10,307,303),(13,88,373),(18,376,78),(19,311,597),(20,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,71,38),(14,71,37),(6,82,172),(12,345,388),(15,534,548),(11,549,36),(3,461,322),(4,549,417),(7,71,119),(8,71,111),(16,157,177),(17,332,345),(9,100,245),(10,333,488),(13,24,339),(18,86,471),(19,209,514),(20,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,26,62),(14,105,103),(6,93,211),(12,142,186),(15,163,179),(11,261,376),(3,225,217),(4,220,216),(7,34,89),(8,233,295),(16,547,571),(17,538,551),(9,463,64),(10,49,253),(13,141,454),(18,488,279),(19,282,580),(20,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,3,31),(14,126,137),(6,100,230),(12,39,93),(15,277,295),(11,131,245),(3,112,166),(4,72,124),(7,18,82),(8,61,115),(16,169,190),(17,335,353),(9,338,559),(10,513,122),(13,198,511),(18,83,496),(19,7,325),(20,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,60,7),(14,151,182),(6,36,181),(12,353,423),(15,230,262),(11,486,23),(3,18,150),(4,584,118),(7,404,469),(8,241,311),(16,483,512),(17,253,278),(9,547,187),(10,564,218),(13,20,346),(18,338,160),(19,17,342),(20,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,25,78),(14,186,240),(6,261,70),(12,187,255),(15,57,83),(11,144,292),(3,544,186),(4,566,203),(7,180,259),(8,268,345),(16,338,369),(17,295,330),(9,482,160),(10,231,507),(13,237,560),(18,58,503),(19,322,29),(20,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,82,54),(14,214,21),(6,199,19),(12,58,134),(15,18,51),(11,505,67),(3,434,164),(4,476,192),(7,43,136),(8,450,25),(16,59,97),(17,217,249),(9,88,391),(10,292,582),(13,63,394),(18,309,165),(19,339,40),(20,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,83,38),(14,28,147),(6,147,17),(12,118,210),(15,520,561),(11,205,424),(3,339,296),(4,594,540),(7,391,499),(8,203,304),(16,1,46),(17,545,3),(9,2,379),(10,590,384),(13,28,376),(18,475,354),(19,291,2),(20,0,152),(0,0,0)]
] = true := by decide +kernel

private def list22_6 : List ℕ := [1677485, 1679690, 1681265, 1685045, 1686095, 1787420, 1790045, 1794245, 1798445, 1799495, 1802540, 1803695, 1804115, 1819235, 1819865, 1821440, 1825220, 1826795, 1836665, 1846115, 1851365, 1853570, 1855565, 1860815, 1863755, 1865645, 1868690, 1872470, 1873205, 1878140, 1879715, 1882655, 1884545, 1986605, 1987445, 1987865, 1988495, 1992695, 1997315, 1999415]
private lemma col22_ok_6 : checkRows22 orbitTable list22_6 [
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,67,86),(14,45,171),(6,227,106),(12,47,148),(15,183,231),(11,172,394),(3,205,201),(4,368,361),(7,477,85),(8,179,293),(16,75,122),(17,221,264),(9,155,552),(10,266,62),(13,299,74),(18,8,515),(19,343,56),(20,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,43,70),(14,196,80),(6,159,54),(12,165,264),(15,556,31),(11,115,349),(3,582,57),(4,13,74),(7,104,230),(8,147,266),(16,199,246),(17,342,386),(9,93,505),(10,55,477),(13,410,203),(18,212,126),(19,423,150),(20,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,27,46),(14,82,236),(6,162,66),(12,307,428),(15,490,536),(11,158,404),(3,340,451),(4,189,297),(7,352,467),(8,271,401),(16,203,249),(17,343,390),(9,294,136),(10,257,83),(13,176,521),(18,361,282),(19,229,545),(20,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,73,7),(14,116,33),(6,105,28),(12,127,241),(15,213,271),(11,147,413),(3,485,119),(4,27,240),(7,218,353),(8,364,498),(16,329,377),(17,463,521),(9,446,315),(10,246,110),(13,22,387),(18,121,65),(19,107,431),(20,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,61,78),(14,125,53),(6,109,39),(12,78,194),(15,553,37),(11,374,46),(3,139,374),(4,542,195),(7,210,346),(8,279,419),(16,135,183),(17,73,119),(9,389,265),(10,170,54),(13,55,419),(18,221,164),(19,568,305),(20,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,16,31),(14,195,254),(6,48,220),(12,297,216),(15,498,88),(11,71,294),(3,505,170),(4,332,590),(7,145,49),(8,294,207),(16,491,62),(17,527,89),(9,378,70),(10,358,45),(13,587,529),(18,195,46),(19,362,147),(20,0,187),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,74,78),(14,90,160),(6,58,243),(12,401,324),(15,196,360),(11,351,586),(3,506,241),(4,430,168),(7,378,300),(8,328,248),(16,299,460),(17,125,290),(9,527,238),(10,490,201),(13,351,310),(18,459,300),(19,21,414),(20,0,188),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,29,15),(14,128,232),(6,69,279),(12,188,132),(15,402,577),(11,65,330),(3,262,129),(4,112,571),(7,344,277),(8,488,424),(16,108,283),(17,329,495),(9,288,52),(10,208,554),(13,459,423),(18,242,123),(19,100,481),(20,0,189),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,71,38),(14,168,37),(6,82,319),(12,441,388),(15,45,203),(11,391,74),(3,33,20),(4,391,380),(7,313,254),(8,137,81),(16,509,93),(17,533,106),(9,63,453),(10,532,324),(13,573,534),(18,45,551),(19,171,552),(20,0,190),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,59,23),(14,178,57),(6,83,327),(12,387,334),(15,378,545),(11,19,303),(3,263,280),(4,314,330),(7,309,243),(8,53,508),(16,318,488),(17,129,309),(9,3,409),(10,458,270),(13,10,565),(18,141,48),(19,28,425),(20,0,191),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,27,46),(14,82,236),(6,162,66),(12,14,428),(15,551,155),(11,27,334),(3,471,584),(4,256,375),(7,124,74),(8,161,108),(16,396,570),(17,404,10),(9,365,198),(10,316,148),(13,31,5),(18,438,344),(19,488,287),(20,0,192),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,14,46),(14,222,120),(6,96,1),(12,179,143),(15,13,177),(11,342,55),(3,36,178),(4,593,135),(7,268,226),(8,218,174),(16,126,307),(17,334,514),(9,361,206),(10,182,30),(13,124,99),(18,549,472),(19,105,493),(20,0,193),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,10,23),(14,226,127),(6,168,81),(12,160,123),(15,485,92),(11,68,390),(3,242,389),(4,437,595),(7,366,323),(8,284,239),(16,399,573),(17,405,11),(9,573,431),(10,516,363),(13,360,336),(18,586,514),(19,296,77),(20,0,194),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,21,38),(14,109,111),(6,286,287),(12,320,322),(15,541,158),(11,24,426),(3,219,222),(4,376,377),(7,342,343),(8,151,153),(16,311,504),(17,299,496),(9,562,566),(10,471,472),(13,392,393),(18,205,206),(19,420,225),(20,0,195),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,14,46),(14,117,120),(6,217,221),(12,288,291),(15,398,21),(11,520,318),(3,246,264),(4,440,462),(7,236,239),(8,504,507),(16,424,38),(17,420,33),(9,284,293),(10,69,75),(13,192,195),(18,267,273),(19,101,500),(20,0,196),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,84,23),(14,2,17),(6,222,236),(12,446,451),(15,336,527),(11,567,377),(3,6,83),(4,22,99),(7,472,483),(8,114,122),(16,425,44),(17,423,34),(9,500,523),(10,271,295),(13,509,514),(18,422,437),(19,501,308),(20,0,197),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,43,70),(14,38,80),(6,159,197),(12,250,264),(15,65,261),(11,555,389),(3,152,316),(4,450,38),(7,347,364),(8,217,230),(16,545,170),(17,547,157),(9,53,112),(10,260,314),(13,369,379),(18,175,201),(19,384,189),(20,0,198),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,27,46),(14,184,236),(6,162,210),(12,407,428),(15,568,187),(11,597,442),(3,508,145),(4,36,257),(7,77,99),(8,339,360),(16,546,174),(17,548,158),(9,252,334),(10,449,528),(13,131,146),(18,322,358),(19,186,579),(20,0,199),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,8,54),(14,19,130),(6,267,6),(12,369,417),(15,77,289),(11,4,501),(3,477,398),(4,369,277),(7,98,148),(8,126,185),(16,260,470),(17,42,247),(9,540,121),(10,153,335),(13,21,57),(18,63,144),(19,374,188),(20,0,200),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,80,86),(14,108,24),(6,293,95),(12,355,432),(15,253,467),(11,264,221),(3,252,444),(4,234,443),(7,21,96),(8,370,446),(16,273,497),(17,48,263),(9,19,270),(10,126,400),(13,270,306),(18,345,493),(19,380,198),(20,0,201),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,24,7),(14,159,106),(6,310,139),(12,102,180),(15,217,448),(11,222,197),(3,253,7),(4,442,200),(7,487,69),(8,445,22),(16,475,120),(17,436,78),(9,309,41),(10,385,98),(13,391,447),(18,245,410),(19,321,138),(20,0,202),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,78),(14,54,13),(6,245,90),(12,215,301),(15,19,241),(11,165,152),(3,38,448),(4,102,513),(7,115,213),(8,416,509),(16,16,244),(17,560,201),(9,243,588),(10,175,520),(13,506,567),(18,464,24),(19,400,220),(20,0,203),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,65,31),(14,202,174),(6,321,176),(12,344,439),(15,431,85),(11,541,542),(3,12,480),(4,122,8),(7,453,39),(8,93,206),(16,289,524),(17,54,277),(9,83,440),(10,101,464),(13,498,561),(18,47,226),(19,386,207),(20,0,204),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,9,38),(14,256,1),(6,338,226),(12,88,190),(15,395,67),(11,491,519),(3,13,49),(4,323,367),(7,408,14),(8,172,288),(16,494,144),(17,439,90),(9,382,192),(10,356,168),(13,58,125),(18,550,150),(19,323,149),(20,0,205),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,64,46),(14,20,51),(6,128,37),(12,399,55),(15,320,547),(11,418,466),(3,311,439),(4,458,583),(7,80,207),(8,124,256),(16,64,315),(17,399,62),(9,101,537),(10,289,116),(13,9,85),(18,219,449),(19,430,263),(20,0,206),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,43,70),(14,38,80),(6,278,197),(12,300,426),(15,462,133),(11,108,169),(3,385,574),(4,77,252),(7,273,398),(8,180,307),(16,420,77),(17,169,416),(9,473,331),(10,285,134),(13,522,15),(18,405,25),(19,65,497),(20,0,207),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,11,7),(14,200,259),(6,359,295),(12,381,53),(15,72,317),(11,119,190),(3,16,277),(4,24,285),(7,88,233),(8,283,426),(16,506,168),(17,446,104),(9,234,129),(10,130,26),(13,543,42),(18,88,332),(19,527,355),(20,0,208),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,57,54),(14,237,60),(6,301,258),(12,193,327),(15,368,49),(11,99,196),(3,157,540),(4,453,230),(7,464,107),(8,380,18),(16,49,297),(17,565,229),(9,386,308),(10,119,51),(13,403,490),(18,453,112),(19,408,245),(20,0,209),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,49,78),(14,110,201),(6,157,121),(12,384,69),(15,488,161),(11,84,186),(3,92,479),(4,341,149),(7,0,158),(8,365,6),(16,80,340),(17,403,76),(9,166,103),(10,262,194),(13,260,335),(18,519,178),(19,438,274),(20,0,210),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,83,38),(14,28,147),(6,30,17),(12,368,66),(15,245,494),(11,388,512),(3,357,312),(4,498,454),(7,9,186),(8,7,177),(16,519,192),(17,453,114),(9,301,285),(10,107,90),(13,216,296),(18,381,77),(19,531,365),(20,0,211),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,66,15),(14,173,47),(6,35,34),(12,68,213),(15,173,436),(11,431,564),(3,135,134),(4,90,88),(7,264,420),(8,125,302),(16,523,196),(17,454,117),(9,516,515),(10,306,305),(13,530,52),(18,537,230),(19,333,170),(20,0,212),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,34,23),(14,203,92),(6,186,206),(12,373,81),(15,93,354),(11,357,507),(3,433,534),(4,213,305),(7,433,102),(8,89,270),(16,98,363),(17,414,88),(9,228,255),(10,232,264),(13,487,8),(18,202,528),(19,442,281),(20,0,213),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,14,46),(14,222,120),(6,335,1),(12,276,448),(15,240,500),(11,49,206),(3,516,66),(4,435,577),(7,118,305),(8,136,324),(16,451,133),(17,180,447),(9,13,60),(10,229,280),(13,420,524),(18,390,114),(19,76,518),(20,0,214),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,47,23),(14,163,204),(6,133,50),(12,239,206),(15,316,108),(11,322,452),(3,215,375),(4,106,275),(7,94,51),(8,138,100),(16,265,53),(17,472,255),(9,376,229),(10,548,403),(13,228,482),(18,444,70),(19,498,390),(20,0,241),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,37,62),(14,172,218),(6,281,202),(12,202,170),(15,127,491),(11,393,516),(3,52,245),(4,399,1),(7,297,263),(8,276,236),(16,222,19),(17,46,418),(9,204,76),(10,8,474),(13,121,382),(18,522,148),(19,275,167),(20,0,242),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,33,38),(14,176,224),(6,353,276),(12,181,150),(15,32,392),(11,126,246),(3,259,464),(4,246,457),(7,391,358),(8,342,304),(16,501,293),(17,110,494),(9,425,287),(10,342,213),(13,358,53),(18,565,184),(19,458,354),(20,0,243),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,27,46),(14,184,236),(6,283,210),(12,154,121),(15,459,259),(11,21,151),(3,284,513),(4,322,545),(7,290,250),(8,196,156),(16,34,407),(17,233,31),(9,151,33),(10,543,417),(13,156,414),(18,15,248),(19,143,23),(20,0,244),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,68,70),(14,225,42),(6,297,248),(12,400,376),(15,95,464),(11,343,495),(3,53,390),(4,6,359),(7,253,231),(8,348,327),(16,427,221),(17,434,225),(9,509,432),(10,267,179),(13,261,527),(18,413,73),(19,210,104),(20,0,245),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,19,70),(14,9,115),(6,22,358),(12,171,161),(15,200,14),(11,396,573),(3,28,512),(4,132,20),(7,319,311),(8,66,60),(16,516,322),(17,115,513),(9,492,456),(10,315,286),(13,16,303),(18,244,539),(19,463,363),(20,0,246),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,83,38),(14,28,147),(6,30,17),(12,70,66),(15,314,117),(11,249,447),(3,504,450),(4,568,518),(7,303,295),(8,410,405),(16,132,517),(17,522,319),(9,371,354),(10,174,156),(13,72,356),(18,455,135),(19,200,98),(20,0,247),(0,0,0)]
] = true := by decide +kernel

private def list22_7 : List ℕ := [2002145, 2002565, 2007395, 2011595, 2017685, 2018315, 2019890, 2021045, 2030495, 2049395, 2052020, 2054015, 2062205, 2064095, 2064935, 2070920, 2076590, 2081105, 2082995]
private lemma col22_ok_7 : checkRows22 orbitTable list22_7 [
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,53,15),(14,58,194),(6,325,332),(12,385,390),(15,275,80),(11,11,217),(3,399,429),(4,478,511),(7,179,182),(8,76,77),(16,441,251),(17,438,238),(9,577,586),(10,241,251),(13,488,215),(18,108,412),(19,214,117),(20,0,248),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,49,78),(14,62,201),(6,41,47),(12,363,367),(15,168,559),(11,345,551),(3,30,81),(4,331,379),(7,276,279),(8,141,148),(16,137,526),(17,524,326),(9,194,209),(10,560,573),(13,169,445),(18,142,460),(19,401,306),(20,0,249),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,84,23),(14,104,17),(6,339,16),(12,130,145),(15,235,62),(11,560,195),(3,400,2),(4,89,267),(7,132,150),(8,154,171),(16,58,457),(17,240,60),(9,278,345),(10,492,551),(13,43,340),(18,2,333),(19,153,39),(20,0,250),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,39,46),(14,144,86),(6,352,59),(12,374,404),(15,446,269),(11,281,537),(3,181,473),(4,372,81),(7,93,127),(8,313,341),(16,456,280),(17,445,256),(9,50,153),(10,210,313),(13,161,455),(18,404,152),(19,223,129),(20,0,251),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,60,7),(14,206,182),(6,155,255),(12,77,117),(15,224,58),(11,291,584),(3,4,490),(4,255,154),(7,251,301),(8,12,58),(16,48,447),(17,402,227),(9,180,348),(10,527,85),(13,199,501),(18,374,156),(19,528,440),(20,0,252),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,53,15),(14,213,194),(6,86,188),(12,45,87),(15,89,483),(11,193,488),(3,34,543),(4,334,239),(7,144,193),(8,366,418),(16,161,562),(17,535,348),(9,504,85),(10,117,299),(13,550,288),(18,441,217),(19,211,125),(20,0,253),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,36,78),(14,96,88),(6,92,203),(12,191,234),(15,26,423),(11,236,543),(3,376,336),(4,507,471),(7,381,437),(8,491,32),(16,163,566),(17,537,349),(9,124,300),(10,319,508),(13,300,39),(18,588,377),(19,5,523),(20,0,254),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,25,78),(14,241,240),(6,20,138),(12,358,416),(15,53,452),(11,550,253),(3,535,531),(4,237,228),(7,16,72),(8,36,92),(16,474,303),(17,451,271),(9,119,307),(10,183,383),(13,381,136),(18,93,498),(19,230,137),(20,0,255),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,10,23),(14,73,127),(6,49,225),(12,347,430),(15,219,70),(11,223,581),(3,287,569),(4,123,394),(7,450,23),(8,275,356),(16,492,334),(17,455,288),(9,177,475),(10,154,447),(13,47,377),(18,389,231),(19,236,148),(20,0,256),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,67,86),(14,255,171),(6,107,33),(12,326,453),(15,6,441),(11,163,28),(3,405,55),(4,481,120),(7,302,425),(8,237,377),(16,522,379),(17,464,324),(9,311,193),(10,102,574),(13,520,309),(18,372,307),(19,247,169),(20,0,257),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,39,46),(14,144,86),(6,113,59),(12,431,99),(15,282,139),(11,438,308),(3,406,130),(4,586,292),(7,19,171),(8,274,420),(16,337,189),(17,74,530),(9,470,372),(10,234,131),(13,298,90),(18,20,580),(19,505,435),(20,0,258),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,18,86),(14,35,251),(6,192,144),(12,101,226),(15,119,549),(11,214,101),(3,380,169),(4,14,388),(7,362,506),(8,466,105),(16,22,468),(17,156,20),(9,291,217),(10,155,81),(13,292,86),(18,204,171),(19,492,424),(20,0,259),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,17,15),(14,114,118),(6,357,361),(12,151,298),(15,5,447),(11,86,25),(3,109,122),(4,353,373),(7,497,166),(8,499,163),(16,388,258),(17,512,376),(9,310,318),(10,340,343),(13,375,202),(18,387,392),(19,537,476),(20,0,260),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,83,38),(14,131,147),(6,147,160),(12,59,210),(15,151,30),(11,381,328),(3,188,251),(4,561,40),(7,183,355),(8,34,216),(16,155,26),(17,273,147),(9,94,116),(10,337,354),(13,313,132),(18,573,581),(19,182,119),(20,0,261),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,74,78),(14,139,160),(6,296,316),(12,16,176),(15,535,409),(11,450,399),(3,11,111),(4,258,364),(7,373,37),(8,175,349),(16,114,572),(17,433,306),(9,518,555),(10,396,429),(13,234,29),(18,42,59),(19,550,486),(20,0,262),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,10,23),(14,73,127),(6,168,225),(12,405,123),(15,60,511),(11,375,362),(3,537,209),(4,346,23),(7,377,58),(8,235,440),(16,365,241),(17,83,554),(9,10,98),(10,181,277),(13,209,13),(18,7,55),(19,517,456),(20,0,263),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,35,7),(14,122,221),(6,260,344),(12,124,305),(15,505,389),(11,58,73),(3,153,596),(4,393,227),(7,423,134),(8,384,80),(16,253,140),(17,562,442),(9,524,75),(10,164,311),(13,577,396),(18,553,19),(19,33,576),(20,0,264),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,74,78),(14,36,160),(6,58,170),(12,128,324),(15,355,247),(11,30,66),(3,224,202),(4,111,97),(7,345,53),(8,460,181),(16,417,310),(17,529,407),(9,450,47),(10,290,478),(13,281,119),(18,370,474),(19,546,491),(20,0,265),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,53,15),(14,58,194),(6,207,332),(12,33,233),(15,502,394),(11,315,371),(3,293,318),(4,329,366),(7,22,257),(8,510,229),(16,185,72),(17,284,178),(9,221,435),(10,288,496),(13,223,54),(18,558,57),(19,193,139),(20,0,266),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3 ++ (list22_4 ++ (list22_5 ++ (list22_6 ++ (list22_7)))))))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (forall_append (checkRows22_sound orbitTable_ok col22_ok_3) (forall_append (checkRows22_sound orbitTable_ok col22_ok_4) (forall_append (checkRows22_sound orbitTable_ok col22_ok_5) (forall_append (checkRows22_sound orbitTable_ok col22_ok_6) (checkRows22_sound orbitTable_ok col22_ok_7)))))))

set_option maxRecDepth 4096 in
private def list23 : List ℕ := [3995, 8195, 21005, 27095, 36545, 39170, 41795, 64895, 65315, 67520, 69515, 77705, 80435, 92090, 93245, 93665, 96605, 98495, 199820, 201395, 201815, 202025, 203285, 210845, 211265, 216095, 225545, 244445, 249065, 258515, 265970, 272795, 278045, 284870, 285605, 295895, 399005, 413390, 414545, 419795, 430085, 430715, 447515, 452345, 459065, 471245, 471665, 476495, 477335, 479540, 490565, 597455, 598925, 599345, 600185, 612995, 613415, 637145, 655625, 673055, 687440, 692795, 795905, 797165, 797375, 797795, 808715, 826985, 854075, 863315, 865415, 872345, 873395, 885890, 995195, 1025435, 1028795, 1031420, 1038245, 1079405, 1203095, 1204145, 1208345, 1213595, 1232495, 1241315, 1246145, 1256015, 1268405, 1277120, 1280585, 1390520, 1401545, 1406795, 1424540, 1458665, 1460765, 1479035, 1485755, 1595795, 1599995, 1600415, 1604090, 1605245, 1626770, 1638215, 1649765, 1655120, 1662365, 1667195, 1670240, 1674020, 1674755, 1680845, 1788155, 1789625, 1822595, 1827845, 1830890, 1835405, 1841495, 1850945, 1857665, 1860395, 1874465, 1883495, 1985870, 1989335, 1997945, 2000990, 2039945, 2044775, 2046665, 2049815, 2056115, 2058845, 2067140, 2071655, 2072915, 2074385, 2077745]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [1370, 3575, 12815, 17645, 22895, 33815, 40745, 44840, 45995, 74345, 78545, 79595, 82640, 89885, 202445, 216515, 221345, 232265, 233840, 239195, 253895, 258725, 263765, 267965, 278885, 288335, 290540, 400265, 400475, 401735, 414965, 417905, 423995, 433445, 436070, 442895, 466415, 474605, 475445, 486785, 490145, 493505, 596720, 603545, 608165, 618245, 636095, 641345, 644705, 645965, 669695, 670115, 673895, 674945, 682505, 685235, 691955, 795170, 796745, 798635, 806615, 810290, 832970, 838640, 839795, 855965, 859115, 871505, 874235, 876440, 880955, 890405, 891245, 892295, 993620, 994355, 995825, 1004645, 1008740, 1009895, 1015145, 1052525, 1057565, 1061765, 1063865, 1069955, 1082135, 1085495, 1085915, 1088855, 1194065, 1198895, 1203515, 1205615, 1208765, 1223885, 1224515, 1227245, 1231445, 1258220, 1262315, 1265465, 1269245, 1271135, 1277855, 1282790, 1283945, 1287305, 1393985, 1397345, 1405640, 1416245, 1429895, 1430945, 1435145, 1438505, 1439765, 1456670, 1463915, 1467695, 1468745, 1469585, 1477565, 1481240, 1482395, 1591175, 1591595, 1601045, 1620785, 1624145, 1643045, 1647665, 1647875, 1652495, 1666145, 1684205, 1788995, 1789415, 1790885, 1798865, 1800965, 1807055, 1808945, 1813145, 1832045, 1846325, 1848215, 1864595, 1866485, 1875935, 1879295, 1988075, 1996895, 2005505, 2023670, 2025245, 2026295, 2029340, 2033855, 2035115, 2044565, 2059265, 2063045, 2078165, 2081945]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([1370, 2105, 2945, 3365, 3575, 3995, 4835, 8195, 12395, 12815, 13445, 14915, 16490, 17645, 18065, 21005, 22895, 27095, 33185, 33815, 35390, 36545, 39170, 40745, 41795, 44840, 45995, 49355, 50615, 55445, 60065, 60275, 62165, 64895, 65315, 67520, 69515, 71615, 74345, 74765, 77705, 78545, 79595, 80435, 82640, 86420, 87155, 88415, 89885, 92090, 93245, 93665, 96605, 97445, 98495] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([1370, 2105, 2945, 3365, 3575, 3995, 4835, 8195, 12395, 12815, 13445, 14915, 16490, 17645, 18065, 21005, 22895, 27095, 33185, 33815, 35390, 36545, 39170, 40745, 41795, 44840, 45995, 49355, 50615, 55445, 60065, 60275, 62165, 64895, 65315, 67520, 69515, 71615, 74345, 74765, 77705, 78545, 79595, 80435, 82640, 86420, 87155, 88415, 89885, 92090, 93245, 93665, 96605, 97445, 98495] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([3995, 8195, 21005, 27095, 36545, 39170, 41795, 64895, 65315, 67520, 69515, 77705, 80435, 92090, 93245, 93665, 96605, 98495, 199820, 201395, 201815, 202025, 203285, 210845, 211265, 216095, 225545, 244445, 249065, 258515, 265970, 272795, 278045, 284870, 285605, 295895, 399005, 413390, 414545, 419795, 430085, 430715, 447515, 452345, 459065, 471245, 471665, 476495, 477335, 479540, 490565, 597455, 598925, 599345, 600185, 612995, 613415, 637145, 655625, 673055, 687440, 692795, 795905, 797165, 797375, 797795, 808715, 826985, 854075, 863315, 865415, 872345, 873395, 885890, 995195, 1025435, 1028795, 1031420, 1038245, 1079405, 1203095, 1204145, 1208345, 1213595, 1232495, 1241315, 1246145, 1256015, 1268405, 1277120, 1280585, 1390520, 1401545, 1406795, 1424540, 1458665, 1460765, 1479035, 1485755, 1595795, 1599995, 1600415, 1604090, 1605245, 1626770, 1638215, 1649765, 1655120, 1662365, 1667195, 1670240, 1674020, 1674755, 1680845, 1788155, 1789625, 1822595, 1827845, 1830890, 1835405, 1841495, 1850945, 1857665, 1860395, 1874465, 1883495, 1985870, 1989335, 1997945, 2000990, 2039945, 2044775, 2046665, 2049815, 2056115, 2058845, 2067140, 2071655, 2072915, 2074385, 2077745] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([1370, 3575, 12815, 17645, 22895, 33815, 40745, 44840, 45995, 74345, 78545, 79595, 82640, 89885, 202445, 216515, 221345, 232265, 233840, 239195, 253895, 258725, 263765, 267965, 278885, 288335, 290540, 400265, 400475, 401735, 414965, 417905, 423995, 433445, 436070, 442895, 466415, 474605, 475445, 486785, 490145, 493505, 596720, 603545, 608165, 618245, 636095, 641345, 644705, 645965, 669695, 670115, 673895, 674945, 682505, 685235, 691955, 795170, 796745, 798635, 806615, 810290, 832970, 838640, 839795, 855965, 859115, 871505, 874235, 876440, 880955, 890405, 891245, 892295, 993620, 994355, 995825, 1004645, 1008740, 1009895, 1015145, 1052525, 1057565, 1061765, 1063865, 1069955, 1082135, 1085495, 1085915, 1088855, 1194065, 1198895, 1203515, 1205615, 1208765, 1223885, 1224515, 1227245, 1231445, 1258220, 1262315, 1265465, 1269245, 1271135, 1277855, 1282790, 1283945, 1287305, 1393985, 1397345, 1405640, 1416245, 1429895, 1430945, 1435145, 1438505, 1439765, 1456670, 1463915, 1467695, 1468745, 1469585, 1477565, 1481240, 1482395, 1591175, 1591595, 1601045, 1620785, 1624145, 1643045, 1647665, 1647875, 1652495, 1666145, 1684205, 1788995, 1789415, 1790885, 1798865, 1800965, 1807055, 1808945, 1813145, 1832045, 1846325, 1848215, 1864595, 1866485, 1875935, 1879295, 1988075, 1996895, 2005505, 2023670, 2025245, 2026295, 2029340, 2033855, 2035115, 2044565, 2059265, 2063045, 2078165, 2081945] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h23 hrem q hq
  have hq' : q % 198450 ∈ ([1370, 2105, 2945, 3365, 3575, 3995, 4835, 8195, 12395, 12815, 13445, 14915, 16490, 17645, 18065, 21005, 22895, 27095, 33185, 33815, 35390, 36545, 39170, 40745, 41795, 44840, 45995, 49355, 50615, 55445, 60065, 60275, 62165, 64895, 65315, 67520, 69515, 71615, 74345, 74765, 77705, 78545, 79595, 80435, 82640, 86420, 87155, 88415, 89885, 92090, 93245, 93665, 96605, 97445, 98495] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
