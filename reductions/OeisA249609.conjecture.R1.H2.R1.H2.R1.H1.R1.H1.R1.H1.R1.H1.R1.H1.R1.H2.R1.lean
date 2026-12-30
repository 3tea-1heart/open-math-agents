import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 3240*q + 209 on 52 classes mod 198450.
   Unconditionally proves 282/572 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (135 finite column-23 checks) and H2 (155 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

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
private def orb1 : Orbit := (3556553, 2777043, [
  (360,2130397,0), (720,1483751,0), (1080,837105,1), (1440,190459,0), (1800,3100366,0), (2160,2453720,1), 
  (2520,1807074,0), (2880,1160428,1), (3240,513782,1), (3600,3423689,0), (3719,2945577,0), (3960,2777043,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 7700646836, [
  (6480,5081730536,0), (6599,4776899068,1), (7560,1284301901,0), (14040,8748213356,0), (14159,6610140478,0), (15120,4950784721,1), 
  (21600,2331868421,1), (21719,8443381888,1), (22680,8617267541,1), (29160,5998351241,1), (29279,193795543,1), (30240,2200922606,0), 
  (36720,9664834061,1), (36839,2027036953,0), (37800,5867405426,0), (44280,3248489126,0), (44399,3860278363,0), (45360,9533888246,0), 
  (51840,6914971946,1), (51959,5693519773,1), (52920,3117543311,1), (59400,498627011,0), (59519,7526761183,0), (60480,6784026131,1), 
  (66960,4165109831,0), (67079,9360002593,0), (68040,367681196,1), (74520,7831592651,0), (74639,1110416248,1), (75600,4034164016,0), 
  (82080,1415247716,1), (82199,2943657658,0), (83160,7700646836,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 96341998831, [
  (154019,152841121703,1), (366300,138652507456,0), (397919,244463691203,0), (421859,70499312153,0), (547859,327305188403,0), (897419,158993402453,1), 
  (1180919,197877199328,0), (1216800,12669005581,0), (1248300,260834038081,1), (1423800,103669434331,1), (1531919,40712595578,0), (1571519,347260106078,1), 
  (1815419,79596392453,0), (1839359,264918296528,1), (2248859,201321686528,0), (2324700,159178214581,0), (2350919,272805658703,0), (2495819,316632018203,1), 
  (2587680,278537398756,1), (2598419,33009900578,1), (2634300,42220691206,0), (2713680,193338679381,0), (2835000,155445370081,1), (3176100,286652879206,1), 
  (3272519,221276604203,0), (3280680,348873866881,1), (3438180,152553896881,0), (3516300,164402221831,0), (3540359,138934794653,0), (3629819,112880922578,0), 
  (3685500,29461868206,1), (3691800,7237618081,0), (3768419,107938359953,0), (4009619,178659962828,1), (4026600,160669377331,0), (4258800,162772805581,0), 
  (4293119,217543759703,1), (4650419,109148078078,0), (4674359,294469982153,0), (4690019,56409305453,0), (4933800,193953907456,1), (4933919,148031874953,0), 
  (4957859,333353779028,1), (5083859,230873372153,0), (5103000,59013553831,1), (5109300,36789303706,1), (5185919,302357344328,0), (5330819,346183703828,0), 
  (5443200,296049179581,1), (5548680,252442050631,0), (5710619,52676460953,1), (5784300,67970405581,0), (6067919,303567062453,0), (6294600,64237561081,1), 
  (6391019,289712086703,1), (6520500,88565239456,0), (6526800,66340989331,1), (6850919,256980570578,1), (6860700,325600865206,0), (6886919,176373842453,0), 
  (7123680,85673766256,0), (7134419,295864367453,1), (7371000,321868020706,1), (7377300,299643770581,0), (7525019,85960991078,1), (7712100,93789246706,0), 
  (7768919,177583560578,1), (7792859,3619181528,0), (7918859,260425057778,1), (8052300,330824872456,0), (8268419,92113271828,1), (8278200,355152550831,1), 
  (8304419,11506543703,1), (8545619,82228146578,1), (8667180,30026732506,0), (8788500,351419706331,1), (8942519,280379975453,0), (9186419,12716261828,1), 
  (9210359,198038165903,0), (9226019,319263772328,0), (9234180,185561920006,1), (9391680,348528233131,1), (9438300,112211525581,0), (9469800,1090274956,0), 
  (9583319,210868090703,0), (9645300,203211954331,0), (9963119,276647130953,0), (9969419,325416053078,1), (10005419,244809324953,1), (10212300,358747141831,1), 
  (10242180,222544731256,0), (10546200,258720734581,1), (10643519,154396473578,1), (10855800,141763211206,0), (11037359,328860540278,0), (11056500,254987890081,1), 
  (11062800,232763639956,0), (11139419,41058229328,1), (11386919,160548754328,0), (11396700,132737232706,1), (11659680,252096416881,1), (11664119,150663629078,1), 
  (11737800,263944741831,1), (12021419,42267947453,1), (12045359,227589851528,0), (12061019,348815457953,1), (12248100,260211897331,0), (12328859,266473648403,0), 
  (12352680,322432885006,0), (12454859,163993241528,1), (12480300,262315325581,1), (12588300,137961239956,0), (12804419,354967738703,0), (12814200,162288918331,1), 
  (12840419,274361010578,1), (13077180,281648102506,1), (13081619,345082613453,1), (13330800,136331823706,0), (13438919,236686931828,0), (13722419,275570728703,0), 
  (13746359,101606349653,1), (14155859,38009739653,1), (14231700,191840603956,0), (14257919,109493711828,1), (14505419,228984236828,0), (14541300,74883080581,1), 
  (14742000,188107759456,1), (14748300,165883509331,1), (14896019,19080860453,1), (15139919,110703429953,1), (15163859,296025334028,0), (15179519,57964657328,1), 
  (15345180,185216286256,1), (15423300,197064611206,1), (15536819,308855258828,0), (15916619,15348015953,0), (16159500,217659445081,1), (16195680,59232784381,1), 
  (16200119,54231812828,0), (16499700,95408787706,1), (16597019,252383641703,0), (16809300,337737547456,1), (16840800,226616296831,0), (16990859,67561425278,1), 
  (17016300,69451693081,1), (17340419,258535922453,1), (17350200,328711568956,1), (17351100,222883452331,1), (17613180,88784470006,1), (17623919,297419719328,0), 
  (17860500,324978724456,1), (17866800,302754474331,1), (17974919,140255115578,1), (17998859,325577019653,0), (18298019,126400139828,1), (18306180,159120938131,1), 
  (18433800,99003378706,1), (18541800,333935576206,0), (18655319,18004458203,0), (18757919,93668623703,1), (18767700,358263254581,1), (18793919,13061895578,1), 
  (19030680,118336155631,0), (19041419,132552420578,0), (19108800,130184480581,1), (19278000,354530410081,0), (19284300,332306159956,0), (19392419,334674099953,0), 
  (19619100,126451636081,1), (19699859,199593517778,1), (20185200,28528657081,0), (20211419,207480879953,0), (20469600,468134206,0), (20494800,270857416831,1), 
  (20574180,62689121881,1), (20695500,24795812581,1), (20701800,2571562456,1), (20849519,117068028578,1), (21035700,261831438331,0), (21036600,156003321706,1), 
  (21093419,208690598078,0), (21117359,34726219028,1), (21133019,155951825453,1), (21141180,218224309381,1), (21546000,258098593831,0), (21552300,235874343706,0), 
  (21628919,42613581203,0), (21773819,86439940703,1), (21870119,113335184078,1), (21887100,30019819831,0), (21912300,300409102456,0), (21991680,92240807506,1), 
  (22113000,54347498206,1), (22119300,32123248081,1), (22153619,152218980953,0), (22227300,267055445581,0), (22963500,287650279456,1), (23046419,237032565578,1), 
  (23293919,356523090578,0), (23303700,165399622081,1), (23304600,59571505456,0), (23566680,284758806256,1), (23644800,296607131206,1), (23814000,161666777581,0), 
  (23952359,64277904653,1), (24211919,277126080578,0), (24235859,103161701528,0), (24259680,355095274381,1), (24361859,681294653,1), (24495300,170623629331,1), 
  (24711419,191655791828,0), (24747419,111049063703,1), (24984180,314310491881,1), (25062300,326158816831,1), (25345919,73374984953,1), (25385519,20636212328,1), 
  (25572600,322425972331,0), (25669019,59520009203,1), (25677180,25360676881,0), (25779359,195100279028,0), (25912800,200175314956,0), (26128919,26788493078,1), 
  (26406119,16903367828,1), (26423100,196442470456,1), (26649000,220770148831,0), (26803019,215055196703,1), (26989200,98519491456,0), (26990100,351977657956,0), 
  (27086519,253938993578,0), (27252180,217878675631,1), (27582419,140600749328,0), (27823619,211322352203,1), (27829919,260091274328,0), (28066500,250321834456,1), 
  (28107119,250206149078,1), (28180800,103743498706,0), (28464419,141810467453,0), (28488359,327132371528,1), (28504019,89071694828,0), (28716300,11113653706,1), 
  (28771859,6729885278,0), (28917000,124338332581,1), (29241119,46455053453,1), (29257200,2087675206,1), (29524619,85338850328,0), (29530919,134107772453,0), 
  (29767500,357641113831,1), (29881919,336229451828,0), (29905859,162265072778,1), (29921519,283490679203,1), (30108600,129562339831,1), (30133800,40665339331,1), 
  (30165419,15826965578,1), (30189359,201148869653,1), (30205019,322374476078,0), (30448800,7311682456,1), (30562319,213978794453,1), (30598859,137552259653,0), 
  (30664919,289642959953,0), (30700919,209036231828,0), (30942119,279757834703,1), (30984300,273968120581,1), (31185000,27906516331,1), (31339019,118623380453,0), 
  (31582919,210245949953,0), (31606859,36281570903,0), (31622519,157507177328,1), (31732859,293087447153,1), (31788180,25015043131,1), (31979819,49111495703,0), 
  (32263319,87995292578,1), (32359619,114890535953,1), (32401800,303519806206,1), (32481180,95351511256,1), (32602500,57458201956,0), (32608800,35233951831,0), 
  (32756519,313042364828,1), (32942700,294493827706,0), (33024359,230700555278,1), (33205680,54566728756,1), (33283800,66415053706,0), (33433859,167103945278,0), 
  (33459300,268536733081,1), (33535919,238587917453,0), (33680819,282414276953,1), (33819419,277471714328,0), (33898680,124903196881,1), (34056180,287869510006,0), 
  (34060619,348193317203,1), (34134300,299717834956,0), (34417919,239797635578,0), (34457519,187058862953,0), (34669800,207087989956,1), (34851359,2236646528,1), 
  (34870500,320312668831,1), (34953419,73720618703,0), (35098319,117546978203,1), (35194619,144442221578,1), (35200919,193211143703,0), (35211600,92233894831,1), 
  (35236919,112604415578,1), (35484419,232094940578,0), (35721000,194329166956,0), (35835419,74930336828,1), (36087300,236639675581,0), (36142859,299136037778,0), 
  (36158519,61075361078,0), (36288000,349864354456,0), (36515819,311965962578,0), (36654419,307023399953,0), (37292519,216610548578,1), (37478700,101630195206,0), 
  (37536419,308233118078,1), (37576019,255494345453,1), (37584180,58023066256,1), (37741680,220989379381,0), (37819800,232837704331,1), (37933319,147098663828,0), 
  (38045700,257165382706,1), (38216819,185982460703,1), (38308680,17238283756,1), (38319419,261646626203,0), (38556000,253432538206,1), (38562300,231208288081,0), 
  (38710019,51743249828,1), (38896200,131181880831,1), (38953919,143365819328,1), (38977859,328687723403,1), (39001680,87574751881,0), (39159180,250541065006,1), 
  (39205800,14224357456,0), (39350819,341517648203,0), (39406500,127449036331,1), (39412800,105224786206,1), (39634319,21115161953,1), (39730619,48010405328,0), 
  (39772800,169759544956,1), (39852180,320877533131,1), (39973500,282984223831,0), (39979800,260759973706,0), (40009680,124557563131,1), (40087800,136405888081,0), 
  (40313700,160733566456,1), (40371419,337784803703,1), (41164200,34750064581,0), (41190419,210591583703,1), (41269680,350429218756,1), (41431619,281313186578,1), 
  (41437919,330082108703,0), (41674500,31017220081,0), (41812859,358239409028,0), (41828519,120178732328,1), (42096359,37836922778,1), (42222359,294642799028,1), 
  (42469319,50666847578,0), (42505859,333526595903,0), (42571919,126331013078,1), (42844680,183660934381,0), (42849119,116445887828,0), (42855419,165214809953,0), 
  (42922800,195509259331,1), (43098300,38344655581,1), (43206419,8050206203,1), (43246019,314597716703,0), (43432200,297604531456,1), (43513859,232255907153,1), 
  (43639859,129775500278,0), (43695180,57677432506,0), (43773300,69525757456,0), (43886819,245085831953,0), (43923359,168659297153,1), (43999200,93853435831,0), 
  (44025419,240143269328,1), (44272919,347511203,1), (44283600,65792912956,1), (44515800,67896341206,1), (44849700,327156217081,1), (44850600,221328100456,0), 
  (44947019,188614214828,0), (45112680,87229118131,1), (45159300,210198693706,0), (45214859,106272405278,1), (45360000,323423372581,0), (45366300,301199122456,0), 
  (45587819,119102330078,1), (45726300,6447598081,1), (45805680,157565586256,0), (45927000,119672276956,0), (45963180,320531899381,0), (45967619,184881370328,0), 
  (46324919,76485688703,0), (46348859,261807592778,0), (46364519,23746916078,1), (46576800,239750379331,1), (46608419,115369485578,0), (46632359,300691389653,0), 
  (46777500,352975058206,1), (47005319,313521314453,1), (47223180,187117271881,0), (47380680,350083585006,0), (47391419,68782993703,0), (47628000,226991556331,0), 
  (47634300,204767306206,1), (47742419,270904673078,1), (47766359,96940294028,0), (47994300,269302064956,0), (48049859,135824090903,0), (48065519,257049697328,1), 
  (48073680,61133770006,1), (48309300,235948408081,1), (48459359,72227480903,1), (48525419,224318181203,0), (48535200,260276086456,0), (48798180,20348987506,1), 
  (48844800,143318563081,0), (49051800,234318991831,0), (49467359,330243075278,1), (49648680,253651768756,0), (49726800,265500093706,1), (49952700,289827772081,1), 
  (49978919,338130437453,0), (50215680,49900673131,1), (50220119,49565757203,1), (50237100,261767249206,0), (50262300,172870248706,0), (50463000,286094927581,1), 
  (50469300,263870677456,1), (50884859,165375776528,0), (50900519,286601382953,0), (50908680,120237141256,0), (51144300,295051779331,1), (51168359,204259573403,1), 
  (51257819,178205701328,1), (51294359,101779166528,1), (51319800,137887175581,0), (51643919,292753663703,1), (51654600,291318934831,0), (51679800,202421934331,1), 
  (51880500,315646613206,1), (51886800,293422363081,1), (51921119,282868538453,1), (51994800,169068277456,1), (52278419,174472856828,0), (52302359,508477778,0), 
  (52483680,312755140006,1), (52530300,76438432456,1), (52561800,324603464956,0), (52561919,213356653703,1), (52711859,296198150903,1), (52958819,52222199453,0), 
  (53055119,79117442828,0), (53061419,127886364953,1), (53071200,67412453956,0), (53072100,320870620456,0), (53097419,47279636828,0), (53334180,186771638131,0), 
  (53412300,198619963081,0), (53581500,63679609456,0), (53719859,194927462153,1), (53947800,105990118081,0), (53979419,48489354953,0), (54003359,233811259028,0), 
  (54019019,355036865453,1), (54148500,219214796956,0), (54154800,196990546831,0), (54412859,170214649028,1), (54751680,216323323756,0), (54756119,312420224078,0), 
  (54798300,339292899331,1), (54999000,93231295081,1), (55339200,330266920831,1), (55340100,224438804206,0), (55396919,242908339328,1), (55420859,68943960278,0), 
  (55680300,102188146831,0), (55932419,76831322453,1), (56169180,245875009381,0), (56173619,147552925328,0), (56179919,196321847453,1), (56215800,9558301831,0), 
  (56416500,122782980706,0), (56570519,345704754203,0), (56814419,78041040578,0), (56854019,25302267953,1), (57019680,119891507506,0), (57097800,131739832456,0), 
  (57267000,356085761956,0), (57273300,333861511831,0), (57591119,341971909703,1), (57597419,31454548703,0), (57608100,128006987956,0), (57633419,310134103703,0), 
  (57712680,190227975631,0), (57834000,152334666331,1), (57870180,353194288756,1), (57874619,21569423453,0), (57948300,5756330581,0), (58437180,149443193131,0), 
  (58483800,272412768706,0), (58684500,26351164456,0), (58690800,4126914331,1), (58912319,150209367578,1), (59008619,177104610953,1), (59014919,225873533078,0), 
  (59024700,263386790206,0), (59050919,145266804953,1), (59287680,23459691256,1), (59365800,35308016206,1), (59541300,237429695581,1), (59649419,107592726203,1), 
  (59689019,54853953578,0), (59876100,31575171706,0), (59932919,146476523078,0), (59972519,93737750453,1), (60329819,344628351953,1), (60366359,268201817153,0), 
  (60432419,61006234328,1), (60442200,292938475831,1), (60468419,339685789328,1), (60705180,53011376881,1), (60709619,51121109078,1), (60783300,64859701831,0), 
  (60952500,289205631331,0), (60958800,266981381206,0), (61292700,166954973956,1), (61293600,61126857331,1), (61350419,340895507453,0), (61374359,166931128403,0), 
  (61747319,179761053203,1), (61849919,255425218703,0), (61859700,322490161456,0), (61885919,174818490578,0), (62030819,218644850078,0), (62133419,294309015578,0), 
  (62144100,294429638581,1), (62169300,205532638081,0), (62524019,84405639203,0), (62767919,176028208703,1), (62791859,2063829653,1), (62807519,123289436078,0), 
  (62973180,315865843756,1), (63019800,79549136206,0), (63051300,327714168706,1), (63075359,40947626528,0), (63220500,192773815081,0), (63226800,170549564956,1), 
  (63544619,80672794703,1), (63561600,323981324206,1), (63586919,48834988703,0), (63793800,326084752456,0), (63823680,189882341881,0), (63901800,201730666831,1), 
  (64127700,226058345206,1), (64225019,317708420453,0), (64390680,345417529381,1), (64437300,109100821831,1), (64468800,357265854331,0), (64468919,50044706828,1), 
  (64968419,323860701203,1), (65004419,243253973078,1), (65241180,219434027506,1), (65251919,3458214953,1), (65319300,231282352456,0), (65488500,96341998831,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 67717475443, [
  (57899,55681177784,0), (142200,306935531443,0), (341399,253210865909,1), (425700,342708624568,0), (510300,275823556318,1), (551819,107602279709,1), 
  (624899,91454270909,1), (806220,240622240168,1), (835319,305131967834,0), (992819,295108589084,1), (1049400,277694916193,1), (1118700,230550472693,1), 
  (1191899,127227364034,1), (1276319,133351994084,1), (1288019,196252398959,0), (1332900,313468009318,1), (1344719,307615593209,0), (1417500,246582941068,0), 
  (1559700,126514713943,0), (1559819,330881682209,1), (1628219,145858998209,1), (1786619,57761892959,0), (1911719,343388686334,0), (1940220,24428329543,1), 
  (2252700,14356562068,1), (2286720,147992395168,0), (2422019,267798585209,1), (2478719,19875496334,0), (2551500,30389030443,0), (2693700,269607086443,1), 
  (2705519,106041990209,1), (2778300,202722018193,0), (2989019,303571678334,0), (3074220,167520702043,0), (3206700,9270808318,1), (3239399,356209723409,1), 
  (3522899,194453128409,1), (3685500,173481402943,0), (3806399,32696533409,0), (3814319,207934819709,0), (3827700,53413175818,1), (4097819,46178224709,0), 
  (4961700,196505548318,1), (5329800,165393573193,1), (5342220,94419163918,1), (5444399,215882420909,0), (5625720,130192257043,1), (5654700,84347396443,1), 
  (5938319,267803522834,1), (6011399,251655514034,1), (6294899,89898919034,0), (6379319,96023549084,1), (6505319,303576615959,0), (6578399,287428607159,1), 
  (6606119,182190042959,0), (6608700,79261642693,0), (6662819,293553237209,0), (6892200,115034735818,0), (7145399,323201700284,0), (7229700,123404010193,1), 
  (7229819,329326330334,0), (7241519,32940452084,1), (7298219,144303646334,1), (7355819,177593114084,0), (7371000,279245330443,1), (7456619,56206541084,1), 
  (7513319,167569735334,0), (7796819,5813140334,1), (7808519,68713545209,0), (7893720,57090718918,0), (8023619,91979634209,1), (8092019,266243233334,0), 
  (8206200,47018951443,1), (8342399,318881278409,0), (8350319,134833281584,1), (8647200,302269475818,1), (8659019,302016326459,1), (8942519,140259731459,0), 
  (9160200,41933197693,0), (9340200,190111323943,0), (9639000,206143792318,0), (9759899,228670869659,1), (9767819,44622872834,1), (9865800,19190496943,1), 
  (10508220,107553246418,0), (10773000,349236164818,1), (10791720,143326339543,1), (10999800,162282869443,0), (11056500,25722974818,1), (11283300,198055962568,0), 
  (11295720,127081553293,0), (11428200,328117942693,1), (11891700,152782878943,1), (11891819,104491575959,0), (11907000,133042254193,1), (12049200,12974027068,0), 
  (12248399,285873255284,1), (12332819,291997885334,0), (12417300,341148335068,1), (12458819,140264669084,1), (12531899,124116660284,1), (12559619,18878096084,1), 
  (12562200,111924032068,1), (12713220,305947018918,0), (12742319,337794357209,1), (12845700,147697125193,0), (12956400,343019694943,1), (13098899,159889753409,0), 
  (13183200,156066399568,0), (13183319,166014383459,0), (13195019,228914788334,1), (13251719,340277982584,1), (13324500,311907719818,0), (13466700,191839492693,1), 
  (13466819,4257788459,0), (13693619,90424282334,0), (13750319,201787476584,1), (13762019,264687881459,1), (13847220,89753108293,1), (13977119,287953970459,1), 
  (13979700,290789497693,0), (14329019,300460974584,0), (14373900,162598877443,1), (14385719,52537885709,1), (14458500,95713809193,1), (14870819,7294427834,1), 
  (14896019,336234067709,1), (14981220,232845480793,0), (15146399,29585829659,1), (15154319,204824115959,0), (15293700,222773713318,1), (15327720,356409546418,1), 
  (15507900,305691249943,1), (15592500,238806181693,1), (15819300,51852886318,1), (16004819,78840614084,1), (16247700,217687959568,1), (16427700,6579802693,1), 
  (16461720,140215635793,0), (16641900,89497339318,0), (16745220,175988728918,1), (17236800,230718351943,1), (17351399,248544810284,1), (17381700,1494048943,1), 
  (17775900,232589711818,0), (17845319,300465912209,0), (17860500,165704643568,1), (17918399,284317903409,0), (18002700,45636416443,0), (18128819,138709317209,1), 
  (18144000,201477736693,1), (18370800,14524441318,0), (18515700,144586421443,0), (18666720,338609408293,1), (18695819,174482410334,1), (18799200,180359514568,0), 
  (18853319,164459031584,0), (18909900,16395801193,0), (18979200,328537640818,0), (18979319,12725815334,1), (19013220,102887190793,0), (19080119,250625525459,1), 
  (19136819,2702436584,1), (19148519,65602841459,1), (19205219,176966035709,1), (19262819,210255503459,0), (19278000,344570109193,0), (19420319,200232124709,1), 
  (19432019,263132529584,1), (19504800,157616813818,0), (19647119,286398618584,0), (19703819,38475529709,0), (19715519,101375934584,0), (19800720,122415497668,0), 
  (19987319,236005217834,0), (19999019,298905622709,1), (20257319,167495670959,1), (20339219,248512221959,0), (20532899,189787072784,1), (20622719,86755626959,1), 
  (20824319,203268764084,0), (21391319,239041857209,1), (21666899,261333259034,0), (21674819,77285262209,1), (21772800,84515275693,1), (22068720,49313959543,0), 
  (22201200,250350348943,0), (22415220,172878025168,1), (22595400,122159728693,0), (22680000,55274660443,0), (22822200,294492716443,0), (22963500,91047753568,0), 
  (23190300,263380741318,1), (23202720,192406332043,1), (23304899,85232863409,1), (23335200,34156438318,1), (23515200,182334564568,0), (23729400,265252101193,1), 
  (23798700,218107657693,1), (23814000,198367032943,0), (23871899,121005956534,0), (24082319,334683653459,0), (24155399,318535644659,0), (24239819,324660274709,0), 
  (24365819,172927058459,1), (24469200,177248810818,0), (24523319,162903679709,1), (24649319,11170463459,1), (24750119,249070173584,1), (24752700,213021903943,1), 
  (24932700,1913747068,0), (24966720,135549580168,1), (25005899,192552142784,1), (25033619,87313578584,0), (25090200,221391178318,1), (25158719,13654088834,1), 
  (25231500,17946215443,1), (25442219,211183776959,1), (25657319,234449865959,0), (25669019,297350270834,1), (25754220,155077887043,0), (25884119,320616359834,1), 
  (25886700,356114276443,0), (25940819,72693270959,0), (26009219,246956870084,0), (26066700,145006119568,1), (26100720,278641952668,1), (26202899,188231720909,0), 
  (26210819,4183724084,0), (26486399,26475125909,1), (26507700,40970360818,1), (26519519,171366768959,1), (26576219,282729963209,0), (26592300,333371575693,1), 
  (26769899,224004814034,1), (26803019,9610173959,0), (27020700,139920365818,1), (27061319,237486505334,1), (27200700,288098492068,0), (27336899,259777907159,0), 
  (27344819,75729910334,1), (27499500,304130960443,0), (27641700,184062733318,1), (27726300,117177665068,1), (28022220,81976348918,1), (28154700,283012738318,0), 
  (28334700,71904581443,0), (28633500,87937049818,1), (28775700,327155105818,1), (28917000,123710142943,0), (29156220,225068721418,1), (29288700,66818827693,1), 
  (29786220,25119597043,1), (29825399,316980292784,0), (29909700,110961195193,1), (30108899,155223697784,1), (30319319,9615111584,0), (30420119,247514821709,0), 
  (30422700,209911200193,1), (30476819,358878015959,1), (30573720,44647903918,0), (30602819,207144799709,1), (30703619,85758226709,1), (30706200,245684293318,0), 
  (30816900,81720579943,0), (30959399,29240195909,0), (31043819,35364825959,1), (31100400,117493673068,1), (31327200,289826660818,0), (31622519,134038323959,1), 
  (31679219,245401518209,1), (31894319,268667607209,1), (31906019,331568012084,1), (31962719,83644923209,0), (32020200,177668508943,1), (32156399,24919774034,1), 
  (32164319,200158060334,0), (32234400,260586045568,0), (32246219,281174611334,1), (32447819,38401465334,0), (32461200,73632750193,1), (32545800,6747681943,1), 
  (32731319,235931153459,1), (32841720,330832648918,1), (33014819,74174558459,0), (33154200,320760881443,1), (33368400,44392134943,0), (33573899,293995648409,1), 
  (33581819,109947651584,1), (33595200,216725122693,0), (33679800,149840054443,0), (34259220,150411831418,1), (34288200,104566970818,0), (34587000,120599439193,1), 
  (34813800,292932426943,1), (35097300,328705520068,0), (35109720,257731110793,0), (35211899,117895252784,0), (35393220,293504203918,0), (35636400,330576879943,1), 
  (35778899,153668345909,1), (35989319,8059759709,0), (36004500,299464904818,0), (36062399,351198034034,0), (36146700,179396677693,1), (36345899,189441439034,1), 
  (36376200,242573589568,1), (36527220,77310293293,0), (36713819,33809474084,1), (36839819,241362540959,1), (36940619,119975967959,0), (37138500,83270994193,1), 
  (37224119,317505656084,1), (37280819,69582567209,1), (37292519,132482972084,1), (37349219,243846166334,0), (37365300,255603981943,1), (37507619,155749061084,1), 
  (37564319,267112255334,0), (37576019,330012660209,1), (37661220,220402665793,1), (37847819,105355660334,1), (37859519,168256065209,1), (37916219,279619259459,1), 
  (38143019,6499470209,1), (38187900,293248434943,0), (38199719,117862664459,1), (38272500,226363366693,0), (38414700,106295139568,0), (38483219,315392352584,0), 
  (38676899,256667203409,0), (38684819,72619206584,1), (38795220,4208755168,1), (38927700,205245144568,1), (38968319,270148894709,1), (39107700,353423270818,1), 
  (39251819,108392299709,0), (39535319,305921987834,0), (39548700,249387512068,1), (39633300,182502443818,0), (39818819,144165392834,0), (40212720,183074220793,0), 
  (40275720,270865193293,1), (40559220,306638286418,1), (40767300,325594816318,1), (40824000,189034921693,0), (41195700,132143606443,0), (41448899,152112994034,0), 
  (41674500,296354201068,1), (41693220,90444375793,1), (41942819,204034095959,1), (42015899,187886087159,0), (42100200,212059067068,0), (42226319,42277500959,1), 
  (42299399,26129492159,0), (42329700,275235978943,1), (42480720,109972682668,1), (42509819,239807189084,1), (42582899,223659180284,0), (42610619,118420616084,0), 
  (42667319,229783810334,0), (42723900,147045358693,0), (42793319,78050594084,1), (42866399,61902585284,0), (42950700,319378346443,0), (42962519,130927620209,0), 
  (43007400,182818451818,1), (43019219,242290814459,1), (43092000,115933383568,1), (43177619,154193709209,1), (43234200,355151439568,0), (43302719,80534219459,0), 
  (43318800,288266371318,1), (43463700,59042068318,0), (43517819,103800308459,0), (43529519,166700713334,0), (43586219,278063907584,1), (43614720,253065055168,0), 
  (43869719,116307312584,1), (43927200,242993287693,1), (44063399,57582163409,0), (44071319,232820449709,0), (44096519,202473806459,1), (44153219,313837000709,0), 
  (44226000,259025756068,1), (44380019,40717211459,0), (44436719,152080405709,1), (44638319,268593542834,1), (44663519,238246899584,1), (44748720,36871144543,0), 
  (44881200,237907533943,1), (44913899,290884944659,1), (45095220,160435210168,1), (45205319,304366635959,1), (45488819,142610040959,0), (45502200,282049901443,0), 
  (46409400,252809286193,1), (46636200,65855990818,1), (46777500,221697311068,0), (47004300,34744015693,1), (47016720,323055889543,1), (47402399,348087330284,0), 
  (47628000,329016590443,0), (47770200,208948363318,1), (47969399,24574140284,1), (48252899,222103828409,0), (48283200,307898368318,0), (48337319,228228458459,1), 
  (48434220,142635072043,0), (48463319,76495242209,0), (48536399,60347233409,0), (48620819,66471863459,1), (48746700,132563304568,0), (48819899,257876921534,0), 
  (48847619,152638357334,0), (48904200,352040735818,0), (48916019,326901956459,1), (48972719,78978867584,0), (49030319,112268335334,1), (49045500,148595772943,1), 
  (49131119,350168045459,1), (49272300,320928760693,1), (49417200,91704457693,1), (49471319,299774644709,1), (49698119,26654855459,1), (49766519,200918454584,0), 
  (49823219,312281648834,1), (49880700,275655677068,1), (49914720,50005227043,1), (50106719,150525053834,0), (50179500,291688145443,0), (50300399,91799904659,0), 
  (50308319,267038190959,1), (50321700,171619918318,0), (50333519,236691547709,1), (50591819,105281595959,0), (50617019,74934952709,0), (50702220,69533533918,1), 
  (51014700,59461766443,0), (51048720,193097599543,1), (51158819,141054689084,1), (51228900,142379303068,1), (51442319,338584377209,1), (51540300,247827222568,1), 
  (52362900,285471675568,0), (52447500,218586607318,1), (52589700,98518380193,1), (52731000,254359700443,1), (52957800,67406405068,1), (53102700,197468385193,1), 
  (53282700,345646511443,0), (53355899,184775383409,0), (53566200,22133321443,0), (53566319,39166797209,0), (53581500,2392696693,1), (53639399,23018788409,1), 
  (53723700,241610752693,0), (53849819,236696485334,0), (54091800,210498777568,0), (54206399,58791881534,1), (54234119,312839600459,1), (54236700,340560757693,1), 
  (54290819,64916511584,1), (54489899,256321569659,1), (54520200,17047567693,0), (54574319,262446199709,0), (54700319,110712983459,0), (54801119,348612693584,0), 
  (54869519,163590009584,0), (54914400,248143230568,1), (54926219,274953203834,1), (54983819,308242671584,1), (55084619,186856098584,1), (55141200,61189935193,0), 
  (55141319,298219292834,0), (55153019,1833414584,1), (55225800,353591150068,1), (55436519,199363102709,0), (55493219,310726296959,1), (55521720,318389833918,1), 
  (55651619,222629191709,0), (55654200,160139940193,1), (55708319,333992385959,0), (55720019,37606507709,0), (55868220,82667616418,0), (56003519,235136195834,1), 
  (56060219,346499390084,1), (56133000,324350534818,1), (56261819,103726244084,0), (56359800,137397239443,0), (56570519,270909288959,0), (56820899,323547334034,0), 
  (56968200,92124155818,1), (57104399,161790739034,1), (57112319,337029025334,1), (57182400,175041692443,1), (57395819,175272430334,0), (57493800,280489611943,1), 
  (57789720,245288295793,0), (57922200,87038402068,0), (58073220,281061388918,1), (58102200,235216528318,0), (58419720,45339171418,1), (58543200,131180769568,0), 
  (58684500,287022089818,1), (58923720,29094385168,0), (59056200,230130774568,1), (59450400,101940154318,0), (59519700,54795710818,1), (59535000,35055086068,0), 
  (59553720,188431543918,0), (59592899,218993124659,1), (59677200,274273142068,1), (59818500,70828179193,1), (59876399,57236529659,1), (59960700,310046235193,0), 
  (59960819,63361159709,0), (60086819,270914226584,1), (60341220,207959850793,1), (60370319,109157631584,1), (60443399,93009622784,0), (60471119,347057341709,0), 
  (60527819,99134252834,1), (60653700,197888083318,0), (60811319,296663940959,1), (60952500,213920551693,0), (61324200,157029236443,1), (61390019,36051155834,1), 
  (61446719,147414350084,0), (61475220,351052223293,1), (61607700,192802329568,1), (61673519,233580843959,0), (61787700,340980455818,1), (61821720,115330005793,1), 
  (61923899,286218889034,0), (61931819,102170892209,1), (62001900,64611709318,0), (62086500,357012924193,1), (62215319,299700580334,1), (62228700,236944697068,0), 
  (62240519,269353937084,1), (62313300,170059628818,1), (62524019,107597342084,0), (62609220,134858312668,0), (62741700,335894702068,1), (62774399,160235387159,1), 
  (62921700,124786545193,1), (62955720,258422378293,1), (63057899,357765075284,1), (63065819,173717078459,0), (63135900,207704081818,1), (63220500,140819013568,0), 
  (63349319,11960483459,1), (63362700,20750786443,1), (63743220,277950685168,1), (64026720,313723778293,1), (64269900,350796454318,1), (64354500,283911386068,1), 
  (64373220,78001560793,0), (64581300,96958090693,1), (64864800,132731183818,0), (65160720,97529867668,0), (65189700,51685007068,1), (65488500,67717475443,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1058696914275, 877076855999, [
  (6480,67831719299,1), (22680,162112706099,0), (29160,411564483674,0), (45360,505845470474,1), (51840,755297248049,0), (51959,238813515112,1), 
  (68040,849578234849,0), (74520,40333098149,0), (90720,134614084949,0), (97200,384065862524,0), (113400,478346849324,0), (119880,727798626899,0), 
  (136080,822079613699,0), (142560,12834476999,1), (142679,926279043862,0), (158760,107115463799,0), (165240,356567241374,1), (181440,450848228174,0), 
  (187920,700300005749,0), (204120,794580992549,0), (210600,1044032770124,0), (210719,912529733287,1), (226800,79616842649,0), (233280,329068620224,0), 
  (255960,672801384599,0), (278640,1016534148974,0), (294840,52118221499,1), (301320,301569999074,1), (301439,541298347762,0), (317520,395850985874,1), 
  (324000,645302763449,1), (340200,739583750249,1), (346680,989035527824,0), (369360,274071377924,1), (369479,527549037187,0), (392040,617804142299,0), 
  (408240,712085129099,1), (414720,961536906674,0), (430920,1055817893474,0), (437400,246572756774,0), (453600,340853743574,0), (460080,590305521149,1), 
  (460199,156317651662,1), (498960,1028319272324,1), (505440,219074135624,1), (521640,313355122424,0), (528239,142568341087,1), (544320,657087886799,0), 
  (550800,906539664374,1), (567000,1000820651174,1), (573480,191575514474,1), (589680,285856501274,1), (618840,879041043224,1), (618959,830033869837,0), 
  (635040,973322030024,1), (641520,164076893324,0), (657720,258357880124,0), (664200,507809657699,1), (686880,851542422074,1), (686999,816284559262,0), 
  (703080,945823408874,1), (709560,136578272174,0), (725760,230859258974,0), (732240,480311036549,0), (754920,824043800924,1), (771120,918324787724,0), 
  (777600,109079651024,0), (777719,445053173737,0), (793800,203360637824,1), (800280,452812415399,1), (816480,547093402199,0), (822960,796545179774,0), 
  (839160,890826166574,1), (845640,81581029874,1), (845759,431303863162,0), (861840,175862016674,0), (868320,425313794249,0), (884520,519594781049,0), 
  (891000,769046558624,1), (913680,54082408724,0), (929880,148363395524,0), (936479,60072477637,0), (952560,492096159899,0), (959040,741547937474,0), 
  (975240,835828924274,0), (981720,26583787574,0), (997920,120864774374,0), (1004400,370316551949,1), (1004519,46323167062,0), (1020600,464597538749,1), 
  (1027080,714049316324,0), (1043280,808330303124,1), (1049760,1057782080699,1), (1065960,93366153224,0), (1072440,342817930799,0), (1088640,437098917599,1), 
  (1095120,686550695174,1), (1095239,733788695812,1), (1117800,1030283459549,0), (1140480,315319309649,0), (1163160,659052074024,0), (1163279,720039385237,0), 
  (1179360,753333060824,1), (1185840,1002784838399,1), (1202040,38368910924,0), (1208520,287820688499,1), (1224720,382101675299,0), (1231200,631553452874,0), 
  (1247400,725834439674,1), (1253880,975286217249,1), (1253999,348807999712,1), (1270080,10870289774,0), (1276560,260322067349,0), (1292760,354603054149,0), 
  (1299240,604054831724,0), (1315440,698335818524,1), (1321920,947787596099,1), (1322039,335058689137,1), (1338120,1042068582899,1), (1344600,232823446199,1), 
  (1360800,327104432999,0), (1367280,576556210574,0), (1383480,670837197374,0), (1389960,920288974949,1), (1406160,1014569961749,1), (1412640,205324825049,0), 
  (1412759,1022524217887,0), (1428840,299605811849,0), (1435320,549057589424,0), (1451520,643338576224,0), (1458000,892790353799,0), (1474200,987071340599,0), 
  (1480680,177826203899,1), (1480799,1008774907312,0), (1496880,272107190699,0), (1503360,521558968274,0), (1519560,615839955074,1), (1526040,865291732649,1), 
  (1542240,959572719449,1), (1548720,150327582749,1), (1564920,244608569549,1), (1571400,494060347124,1), (1571519,637543521787,1), (1587600,588341333924,1), 
  (1594080,837793111499,1), (1610280,932074098299,1), (1616760,122828961599,1), (1632960,217109948399,1), (1639559,623794211212,1), (1655640,560842712774,0), 
  (1662120,810294490349,1), (1678320,904575477149,0), (1684800,95330340449,1), (1701000,189611327249,0), (1707480,439063104824,0), (1723680,533344091624,0), 
  (1730160,782795869199,1), (1730279,252562825687,1), (1746360,877076855999,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 598470739399, [
  (121619,683332083662,0), (267419,70612322162,1), (733979,481198553987,1), (972000,333172148149,1), (1142219,705729150662,0), (2308619,115406456162,0), 
  (2332800,392897660149,0), (2551500,710456074399,0), (2673000,407829038149,0), (2673119,739324751162,1), (2818919,126604989662,0), (3402000,747784519399,0), 
  (3523500,445157483149,0), (3693719,761721818162,1), (3839519,149002056662,0), (4884300,504882995149,0), (5103000,822441409399,0), (5224500,519814373149,0), 
  (5224619,795317418662,0), (7654500,934426744399,1), (7776119,851310086162,0), (7921919,238590324662,1), (8388479,649176556487,0), (8942519,260987391662,0), 
  (9987300,728853665149,0), (10327500,743785043149,0), (10939979,705169223987,1), (12514619,339377126162,1), (12538800,840839000149,1), (12757500,80538565024,1), 
  (12879119,963295421162,0), (13608000,117867010024,1), (14045519,372972726662,0), (15066119,395369793662,1), (15309000,192523900024,0), (15430500,967755713149,0), 
  (15576419,406568327162,0), (16159500,229852345024,0), (16281000,1005084158149,0), (16597019,428965394162,0), (16791300,1027481225149,0), (17617619,451362461162,0), 
  (17982000,1882198774,1), (18594479,873147226487,1), (18832500,39210643774,0), (19342800,61607710774,0), (20169119,507355128662,0), (20193300,98936155774,1), 
  (20412000,416494570024,1), (20533500,113867533774,1), (21145979,929139893987,1), (21384000,151195978774,0), (21700019,540950729162,1), (21894300,173593045774,1), 
  (22720619,563347796162,1), (22744800,210921490774,1), (22963500,528479905024,1), (23085000,225852868774,0), (23230919,574546329662,0), (23697479,985132561487,0), 
  (23935500,263181313774,1), (25272119,619340463662,0), (25296300,322906825774,1), (25515000,640465240024,0), (25782419,630538997162,0), (26248979,1041125228987,1), 
  (26365500,677793685024,1), (26803019,652936064162,1), (27823619,675333131162,0), (27847800,434892160774,1), (28066500,752450575024,1), (28188000,449823538774,0), 
  (28188119,221392576787,1), (29208719,243789643787,0), (29548800,509549050774,0), (30739500,561808873774,1), (30739619,277385244287,0), (30885419,742524332162,0), 
  (31351979,75251714612,0), (31468500,901764355024,1), (31906019,764921399162,1), (32926619,787318466162,1), (33169500,976421245024,1), (33291000,673794208774,0), 
  (33291119,333377911787,0), (33903479,131244382112,1), (34020000,1013749690024,1), (35478119,843311133662,1), (35502300,770848165774,1), (36454979,187237049612,0), 
  (37009019,876906734162,1), (38053800,882833500774,0), (38272500,122533065649,1), (38394000,897764878774,1), (38539919,910502334662,1), (39123000,159861510649,0), 
  (40824000,234518400649,0), (40945500,1009750213774,1), (40945619,501355914287,1), (41674500,271846845649,1), (43132619,1011289136162,1), (43156800,28945321399,1), 
  (43375500,346503735649,0), (43497119,557348581787,0), (44226000,383832180649,0), (44347500,81205144399,1), (44517719,579745648787,0), (44663519,1044884736662,0), 
  (45927000,458489070649,0), (46048619,613341249287,1), (46660979,411207719612,1), (47409300,215587546399,1), (48478500,570474405649,1), (48600119,669333916787,0), 
  (48745919,56614155287,1), (49212479,467200387112,1), (49329000,607802850649,1), (49766519,79011222287,0), (51151500,379832704399,0), (51151619,725326584287,0), 
  (51880500,719788185649,0), (52002000,417161149399,1), (52512300,439558216399,0), (53338619,157400956787,0), (53362800,476886661399,1), (53581500,794445075649,0), 
  (53703000,491818039399,1), (53703119,781319251787,0), (53848919,168599490287,1), (54432000,831773520649,1), (54553500,529146484399,1), (54723719,803716318787,1), 
  (55914300,588871996399,0), (56133000,906430410649,1), (56254619,837311919287,1), (56400419,224592157787,0), (57105000,641131819399,0), (57275219,859708986287,0), 
  (58441619,269386291787,1), (58465800,700857331399,0), (58806000,715788709399,0), (58806119,893304586787,1), (58951919,280584825287,1), (59418479,691171057112,0), 
  (60993119,325378959287,0), (61017300,812842666399,0), (61236000,52542231274,0), (61357500,827774044399,1), (61357619,949297254287,0), (61969979,747163724612,1), 
  (62208000,865102489399,0), (62378219,971694321287,0), (62524019,358974559787,1), (62718300,887499556399,0), (63544619,381371626787,0), (63568800,924828001399,0), 
  (63787500,164527566274,1), (63909000,939759379399,0), (64521479,803156392112,0), (64638000,201856011274,0), (64929719,1027686988787,0), (65075519,414967227287,1), 
  (66096119,437364294287,1), (66339000,276512901274,1), (66460619,1061282589287,0), (66606419,448562827787,0), (67072979,859149059612,0), (67311000,11214310024,1), 
  (67627019,470959894787,1), (68671800,70939822024,0), (68890500,388498236274,1), (69012000,85871200024,1), (69012119,39416407412,1), (69157919,504555495287,0), 
  (69741000,425826681274,0), (69862500,123199645024,0), (70032719,61813474412,0), (70178519,526952562287,1), (71223300,182925157024,1), (71442000,500483571274,1), 
  (71563500,197856535024,1), (71709419,560548162787,1), (72175979,971134394612,1), (72414000,235184980024,1), (72584219,117806141912,0), (72730019,582945229787,0), 
  (73750619,605342296787,1), (74727479,1027127062112,0), (74965500,347170315024,0), (76302119,661334964287,0), (76326300,406895827024,1), (76812419,672533497787,1), 
  (78027300,481552717024,1), (78853619,717327631787,0), (78877800,518881162024,0), (79096500,836439576274,0), (79218000,533812540024,1), (79218119,263387077412,0), 
  (79830479,61253547737,0), (79947000,873768021274,1), (81405119,773320299287,0), (81429300,630866497024,1), (81769500,645797875024,1), (81769619,319379744912,0), 
  (82936019,806915899787,0), (83130300,705523387024,1), (84199500,1060410246274,1), (84321000,757783210024,0), (84321119,375372412412,1), (84466919,840511500287,0), 
  (85487519,862908567287,1), (86532300,854837167024,0), (86751000,94536731899,1), (86872500,869768545024,0), (86872619,431365079912,0), (87484979,229231550237,0), 
  (87601500,131865176899,0), (87893219,453762146912,1), (88039019,918901234787,0), (89059619,941298301787,0), (89083800,966822502024,1), (89302500,206522066899,0), 
  (89424000,981753880024,1), (89569919,952496835287,1), (90036479,285224217737,1), (90590519,974893902287,1), (91635300,948987649,0), (91854000,318507401899,1), 
  (91975500,15880365649,0), (91975619,543350414912,1), (92121419,1008489502787,0), (92587979,341216885237,0), (92704500,355835846899,1), (92826000,53208810649,1), 
  (93142019,1030886569787,1), (94186800,112934322649,0), (94405500,430492736899,1), (94527000,127865700649,0), (94527119,599343082412,0), (95139479,397209552737,0), 
  (95256000,467821181899,0), (96957000,542478071899,0), (97807500,579806516899,1), (98099219,677732816912,0), (98245019,65013055412,1), (99508500,654463406899,1), 
  (99630000,351836370649,1), (99630119,711328417412,0), (100242479,509194887737,1), (100359000,691791851899,0), (100796519,121005722912,0), (102181500,463821705649,1), 
  (102181619,767321084912,0), (102793979,565187555237,1), (103348019,176998390412,0), (104368619,199395457412,0), (104392800,560875662649,0), (104611500,878434076899,0), 
  (104733000,575807040649,1), (104733119,823313752412,1), (104878919,210593990912,1), (105462000,915762521899,1), (105583500,613135485649,0), (105753719,845710819412,1), 
  (105899519,232991057912,1), (106093800,635532552649,1), (106920119,255388124912,1), (107163000,990419411899,1), (107284500,687792375649,0), (107284619,879306419912,0), 
  (107430419,266586658412,1), (107896979,677172890237,0), (108135000,725120820649,0), (108305219,901703486912,0), (108451019,288983725412,0), (109471619,311380792412,0), 
  (109495800,784846332649,0), (109714500,24545897524,1), (109836000,799777710649,0), (109836119,935299087412,1), (110448479,733165557737,1), (110686500,837106155649,1), 
  (111002519,344976392912,0), (112387619,991291754912,0), (112533419,378571993412,0), (112999979,789158225237,0), (113116500,173859677524,1), (113238000,949091490649,0), 
  (113554019,400969060412,1), (113748300,971488557649,0), (114574619,423366127412,0), (114939000,1023748380649,0), (114939119,1047284422412,0), (115551479,845150892737,1), 
  (115668000,285845012524,0), (115789500,1061076825649,1), (116105519,456961727912,0), (117369000,360501902524,1), (118102979,901143560237,0), (118219500,397830347524,1), 
  (118511219,47815307537,1), (118851300,117600378274,1), (119701800,154928823274,0), (120042000,169860201274,0), (120042119,81410908037,0), (120187919,546549995912,0), 
  (120771000,509815682524,1), (120892500,207188646274,1), (121062719,103807975037,0), (121208519,568947062912,1), (122593619,137403575537,0), (122739419,602542663412,1), 
  (123322500,621801017524,1), (123954300,341571048274,1), (125023500,696457907524,1), (125145119,193396243037,1), (125290919,658535330912,0), (126311519,680932397912,1), 
  (126505800,453556383274,0), (127356300,490884828274,1), (127575000,808443242524,1), (127696500,505816206274,1), (127696619,249388910537,0), (128425500,845771687524,1), 
  (128717219,271785977537,1), (128863019,736925065412,0), (130248119,305381578037,0), (130860479,103248048362,1), (130977000,957757022524,0), (131608800,677527053274,1), 
  (132435119,815314799912,0), (132678000,1032413912524,0), (132799500,729786876274,1), (132945419,826513333412,0), (133411979,159240715862,1), (133528500,1069742357524,0), 
  (133820219,383771312537,0), (135010800,826840833274,1), (135229500,66540398149,1), (135351119,417366913037,0), (135963479,215233383362,1), (136080000,103868843149,1), 
  (136371719,439763980037,1), (137781000,178525733149,0), (137902500,953757546274,1), (137902619,473359580537,1), (138048419,938498668412,1), (138514979,271226050862,0), 
  (138631500,215854178149,0), (138753000,991085991274,1), (138923219,495756647537,1), (140332500,290511068149,1), (140454000,1065742881274,0), (140454119,529352248037,0), 
  (141066479,327218718362,0), (141474719,551749315037,0), (141620519,1016888402912,0), (142665300,84937988899,0), (142884000,402496403149,1), (143151419,1050484003412,1), 
  (143617979,383211385862,1), (143734500,439824848149,0), (144026219,607741982537,1), (144172019,1072881070412,1), (144366300,159594878899,0), (145192619,17419288037,0), 
  (145216800,196923323899,1), (145435500,514481738149,0), (145557000,211854701899,1), (145557119,641337583037,1), (146407500,249183146899,0), (146723519,51014888537,1), 
  (147744119,73411955537,0), (147987000,626467073149,1), (148108500,323840036899,0), (148108619,697330250537,1), (148720979,495196720862,1), (149275019,107007556037,0), 
  (149469300,383565548899,0), (150295619,129404623037,0), (150538500,738452408149,1), (150660000,435825371899,1), (150660119,753322918037,0), (151272479,551189388362,1), 
  (151510500,473153816899,1), (151826519,163000223537,0), (152020800,495550883899,1), (152871300,532879328899,1), (153090000,850437743149,1), (153211500,547810706899,1), 
  (153211619,809315585537,1), (153823979,607182055862,0), (154378019,218992891037,0), (155398619,241389958037,1), (155422800,644864663899,0), (155641500,962423078149,0), 
  (155763000,659796041899,0), (155763119,865308253037,0), (155908919,252588491537,0), (156375479,663174723362,1), (156613500,697124486899,1), (156783719,887705320037,0), 
  (156929519,274985558537,1), (158193000,1074408413149,0), (158314500,771781376899,0), (158314619,921300920537,0), (158926979,719167390862,1), (159043500,33878008774,1), 
  (159335219,943697987537,0), (159481019,330978226037,0), (159675300,831506888899,0), (160501619,353375293037,1), (160525800,868835333899,0), (160744500,108534898774,1), 
  (160866000,883766711899,0), (160866119,977293588037,0), (161478479,775160058362,0), (161716500,921095156899,1), (163053119,409367960537,0), (163077300,980820668899,0), 
  (163296000,220520233774,0), (163417500,995752046899,0), (163417619,1033286255537,1), (164029979,831152725862,1), (164146500,257848678774,1), (164268000,1033080491899,1), 
  (164438219,1055683322537,0), (165604619,465360628037,0), (165628800,14947154524,1), (165847500,332505568774,1), (165969119,11420073662,1), (166114919,476559161537,1), 
  (166581479,887145393362,0), (166819500,67206977524,0), (168156119,521353295537,0), (168520500,141863867524,1), (169132979,943138060862,1), (169881300,201589379524,0), 
  (170707619,577345963037,1), (170731800,238917824524,1), (170950500,556476238774,1), (171072000,253849202524,1), (171072119,123405408662,0), (171684479,999130728362,1), 
  (172238519,610941563537,0), (173283300,350903159524,1), (173502000,668461573774,0), (173623500,365834537524,1), (173623619,179398076162,1), (174235979,1055123395862,0), 
  (174352500,705790018774,0), (174644219,201795143162,0), (176053500,780446908774,1), (176787479,33257213987,0), (178386300,574873829524,1), (178872419,756522499037,1), 
  (179338979,89249881487,1), (179455500,929760688774,1), (179577000,627133652524,1), (181156500,1004417578774,0), (181278119,347376078662,0), (182007000,1041746023774,1), 
  (182444519,834912233537,1), (182638800,761516054524,0), (183465119,857309300537,0), (183489300,798844499524,1), (183708000,38544064399,0), (183829500,813775877524,1), 
  (183829619,403368746162,1), (184441979,201235216487,0), (184680000,851104322524,1), (184996019,890904901037,0), (185190300,873501389524,0), (186016619,913301968037,1), 
  (186259500,150529399399,1), (186381119,459361413662,1), (186526919,924500501537,0), (186993479,257227883987,1), (187547519,946897568537,0), (187741800,985486724524,1), 
  (188811000,262514734399,0), (188932500,1037746547524,1), (188932619,515354081162,1), (189544979,313220551487,1), (189953219,537751148162,1), (191119619,1025287303037,0), 
  (191484000,71873033149,0), (191484119,571346748662,1), (191629919,1036485836537,0), (192213000,411828514399,0), (192650519,1058882903537,1), (194035500,183858368149,1), 
  (194035619,627339416162,1), (194181419,14619654662,1), (194764500,523813849399,1), (194886000,221186813149,1), (195202019,37016721662,0), (196222619,59413788662,0), 
  (196246800,280912325149,0), (196465500,598470739399,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 3079197697276, [
  (1304219,1408122767363,0), (3039239,1199270117588,1), (3504060,967527563626,0), (4139100,856910938276,1), (6407219,2695954119863,1), (7541100,2574019408276,1), 
  (7711200,2659874831776,1), (8142239,2487101470088,1), (8942519,102204894488,1), (9242219,177839434238,0), (11510219,750208924238,0), (14288400,590323626901,0), 
  (17860500,2393287520401,1), (18348239,1829187626963,0), (18937919,2624719003988,1), (19205219,2692176836738,1), (19765739,2186918558213,1), (21364560,281617386751,1), 
  (21716219,92295081113,0), (21999600,171000761401,0), (22210319,216989862863,0), (23451239,3117018979463,0), (24040919,678973808363,1), (24551219,807756943613,1), 
  (25401600,1888109231401,0), (25571700,1973964654901,1), (29143919,1966805160863,1), (29302560,2132486118001,0), (29654219,2095588296113,1), (29971739,1529004715088,0), 
  (31906019,2663869432613,0), (32148900,3137989998151,1), (32416319,2792652567863,0), (34514219,88517797988,1), (35074739,2816836067588,1), (35721000,1707377343526,1), 
  (37875600,639161675776,1), (39225060,2829283758001,1), (39349919,1308891317738,0), (39617219,1376349150488,0), (39860100,2718667132651,1), (42112019,2005955589488,0), 
  (42622319,2134738724738,1), (43432200,1288054478026,0), (47163060,1446575941126,0), (50009400,2452079821276,0), (52318019,1348041746363,0), (53581500,1021467166651,1), 
  (57085560,2143373581126,0), (57421019,2635873098863,1), (57720600,2032756955776,0), (57720719,2711507638613,0), (58038239,2144924057588,1), (59988719,50300580488,0), 
  (62580719,704437140488,1), (62823719,765762442988,1), (63141239,199178861963,0), (65091719,1338131932988,1), (67683719,1992268492988,1), (67926719,2053593795488,1), 
  (68244239,1487010214463,1), (71442000,335556989776,1), (72519419,3212642012738,0), (73029719,107848599863,1), (73347239,2774841566963,1), (73596600,2500917870151,1), 
  (74946060,1457463404251,1), (75581100,1346846778901,0), (77889719,1334354649863,1), (78132719,1395679952363,0), (78450239,829096371338,1), (78983100,3063955248901,0), 
  (79153200,3149810672401,1), (82135739,1759196792588,1), (82884060,74755587376,1), (82992719,2622186002363,0), (87828419,608982973988,0), (88338719,737766109238,1), 
  (89302500,2883223361026,1), (90590519,1306047245738,0), (91100819,1434830380988,1), (91457100,1815007693276,1), (93198719,1964272159238,0), (93441600,660936602026,0), 
  (95693519,2593878598238,0), (96843600,2378045072026,0), (97013700,2463900495526,1), (100744560,2622421958626,1), (100796519,648133402613,1), (101306819,776916537863,1), 
  (103590900,394349290651,0), (107163000,2197313184151,0), (108467219,2583968784863,0), (109317600,1129097516401,0), (110202239,2375116135088,0), (110667060,85643050501,0), 
  (111302100,3208602973276,1), (114704100,1692134895151,1), (116105519,1278050911988,1), (116405219,1353685451738,0), (120408239,1717202291963,0), (121451400,2942015661901,1), 
  (121825739,2074933223213,1), (125023500,1511403007276,0), (126100919,566988473363,1), (126368219,634446306113,0), (127178100,443187339526,1), (128527560,2633309421751,0), 
  (128879219,1268141098613,0), (129162600,2522692796401,1), (129373319,1392835880363,0), (132031739,1417019380088,1), (135717239,2347119801338,0), (136306919,3142651178363,0), 
  (136817219,37857765488,0), (139069019,606138901988,0), (139311900,2256105485026,0), (141677219,1264363815488,0), (142884000,825492830401,1), (145038600,2990853710776,1), 
  (146388060,1947399244876,0), (146512919,2484737335238,1), (147023100,1836782619526,1), (149275019,3181801606988,0), (149785319,77008194113,1), (150425100,320314541401,0), 
  (150595200,406169964901,1), (154326060,564691428001,0), (154378019,1236056411363,1), (154888319,1364839546613,0), (157172400,1570195308151,0), (160744500,139582653526,1), 
  (164248560,1261489068001,0), (164584019,578142568238,0), (164883600,1150872442651,1), (165201239,87193526963,0), (167151719,1226146597988,1), (168285600,2867980912651,1), 
  (168455700,2953836336151,1), (168886739,1017293948213,0), (169687019,1865973920738,1), (169743719,1880283157988,0), (172186560,3112357799251,0), (172254719,2513977950488,0), 
  (174846719,3168114510488,1), (175089719,3229439812988,0), (175407239,2662856231963,0), (177357719,568232754863,0), (178605000,2687249024776,1), (179682419,1154911482113,0), 
  (180192719,1283694617363,1), (180510239,717111036338,0), (180759600,1619033357026,1), (182109060,575578891126,1), (182744100,464962265776,0), (182954819,1980758889113,1), 
  (185052719,2510200667363,0), (185295719,2571525969863,0), (185613239,2004942388838,1), (186316200,2267926159276,1), (188057819,35013693488,0), (190155719,564455471738,1), 
  (190398719,625780774238,1), (190716239,59197193213,0), (192650519,1194061910738,0), (192893400,198374954401,0), (193160819,1322845045988,1), (195258719,1852286824238,0), 
  (196465500,2001338847901,0), (197753519,2481893263238,1), (198620100,933123180151,0), (199969560,3123245262376,1), (200604600,3012628637026,0), (202856519,536148067613,1), 
  (203366819,664931202863,0), (204006600,1496160558901,0), (207959519,1823979420113,1), (210753900,2746041325651,0), (213062519,3111810772613,1), (214326000,1315428671026,1), 
  (216480600,247213003276,0), (217365239,317385604463,1), (217830060,2437335085501,1), (218165519,1166065576988,0), (218465219,1241700116738,1), (220733219,1814069606738,0), 
  (221867100,810250382026,1), (222037200,896105805526,1), (222468239,1605216956963,1), (223268519,2453896929488,1), (223325219,2468206166738,1), (223885739,1962947888213,0), 
  (225768060,1054627268626,0), (228428219,522460971113,1), (228671219,583786273613,0), (232186500,629518494151,0), (233531219,1810292323613,1), (233774219,1871617626113,1), 
  (234091739,1305034045088,0), (234341100,2794879374526,0), (235690560,1751424908626,1), (236325600,1640808283276,0), (237777239,2235134466338,0), (238366919,3030665843363,0), 
  (238634219,3098123676113,0), (239727600,124340205151,1), (243469919,1084920647738,0), (243737219,1152378480488,0), (246474900,1374220971901,0), (248572919,2372752000238,0), 
  (248840219,2440209832988,0), (249083219,2501535135488,1), (249400739,1934951554463,0), (251845319,3198599407238,1), (252201600,2108969197651,0), (253551060,1065514731751,1), 
  (253675919,427006804613,0), (254186100,954898106401,1), (256438019,1124071076363,0), (256948319,1252854211613,1), (257588100,2672006576401,0), (257758200,2757861999901,1), 
  (258778919,1714838157113,1), (262051319,2540685564113,0), (264108719,3059906458613,0), (264335400,688310795026,1), (266644019,466157233238,0), (267907500,2491274688526,0), 
  (270062100,1423059020776,0), (271411560,379604554876,0), (271747019,1753988585738,1), (272046600,268987929526,1), (275618700,2071951823026,0), (276850019,3041819938238,1), 
  (279349560,2230473286126,1), (279417719,456247419863,0), (282195900,2400618151,1), (282252719,1171709282363,0), (282570239,605125701338,0), (284520719,1744078772363,1), 
  (285768000,1805364511651,0), (286255739,1535226122588,0), (287112719,2398215332363,0), (287673239,1892957053838,1), (287922600,737148843901,1), (289907100,2816654300776,0), 
  (292458719,513795439238,0), (293309100,1300186222651,0), (293479200,1386041646151,1), (297210060,1544563109251,0), (297318719,1740301489238,1), (297561719,1801626791738,0), 
  (297879239,1235043210713,1), (300056400,2550066989401,0), (300323819,2498691063488,1), (302421719,3028132841738,0), (302982239,2522874563213,0), (303628500,1119454334776,0), 
  (304916519,424162732613,1), (305783100,51238667026,1), (307132560,2241360749251,0), (307524719,1082387646113,0), (307767600,2130744123901,0), (310019519,1711994085113,1), 
  (311169600,614276045776,1), (312360419,2302761165863,1), (317916900,1864156812526,0), (322793219,1702084271738,0), (323643600,2598905038276,1), (324528239,1493231621963,0), 
  (324993060,1555450572376,0), (325328519,2341911594488,0), (325628100,1444833947026,0), (325628219,2417546134238,0), (327896219,2989915624238,0), (329200200,14221292401,0), 
  (330431519,396166398863,1), (335777400,1178246635651,1), (335834219,1759632291113,0), (336151739,1193048710088,0), (339349500,2981210529151,0), (339837239,2123149131338,1), 
  (340937219,3047463643613,0), (341504100,1912994861401,1), (342853560,869540395501,0), (343205219,386256585488,0), (343488600,758923770151,1), (343699319,510951367238,0), 
  (345529919,972935312738,1), (346357739,535134866963,0), (346890600,2476032240151,1), (348802319,1798782719738,0), (350791560,2720409126751,0), (350900219,2328224497988,1), 
  (351143219,2389549800488,1), (353395019,2957830936988,0), (353637900,492336458776,1), (353905319,3086614072238,0), (356003219,382479302363,1), (356563739,3110797571963,0), 
  (359008319,1140868876613,1), (359364600,1227084684526,0), (361349100,73013593276,1), (364111319,2428700229113,0), (364751100,1790122063276,1), (364921200,1875977486776,1), 
  (365941919,2890684174613,0), (371271719,1002175927988,0), (371498400,3040002830026,0), (375070500,1609390175401,1), (378109739,2081154630713,1), (378574560,2731296589876,0), 
  (378910019,2929834603238,1), (379209600,2620679964526,1), (379527239,2438885561963,1), (382611600,1104211886401,1), (382781700,1190067309901,1), (386512560,1348588773001,1), 
  (386580719,1632093437363,1), (389172719,2286229997363,0), (389358900,2354092653151,0), (389415719,2347555299863,0), (389733239,1780971718838,1), (391683719,2919924789863,0), 
  (394275719,340484801738,1), (394836239,3068803071338,1), (395085600,3088840878901,1), (396435060,2045386413001,1), (397070100,1934769787651,1), (397280819,1098874375988,0), 
  (398521739,765326944463,1), (399939239,1123057875713,0), (400472100,418301709526,0), (400642200,504157133026,1), (402383819,2386705728488,0), (403624739,2053158296963,1), 
  (404214419,2848689673988,1), (404373060,662678596126,1), (404724719,2977472809238,0), (406976519,312177397613,1), (407219400,1668182476276,1), (409317419,902944478363,1), 
  (409827719,1031727613613,0), (410145239,465144032588,0), (412589819,1728791885363,1), (417182519,2887840102613,1), (418332600,2965968080776,0), (418502700,3051823504276,0), 
  (422285519,942094906988,1), (424853219,1590098936738,1), (428652000,2785236192901,0), (429956219,2877930289238,1), (430806600,1717020525151,0), (432156060,673566059251,1), 
  (432791100,562949433901,0), (435059219,932185093613,1), (436193100,2280057903901,1), (436363200,2365913327401,1), (437594519,1572012416363,0), (437651219,1586321653613,1), 
  (440094060,2524434790501,0), (440162219,2220016446113,1), (441897239,2011163796338,1), (442940400,296362122526,0), (445265219,274271250488,0), (446512500,2099326016026,1), 
  (447000239,65418600713,0), (447857219,928407810488,1), (448417739,423149531963,1), (448667100,1031110348276,1), (450862319,1686797384738,0), (452692919,2148781330238,0), 
  (453203219,2277564465488,1), (454053600,1594147727026,0), (454223700,1680003150526,1), (455965319,2974628737238,0), (457795919,203036134613,0), (457954560,1838524613626,0), 
  (458063219,270493967363,1), (458623739,2998812236963,0), (460558019,900100406363,0), (462898919,1490867487113,0), (463166219,1558325319863,1), (463409219,1619650622363,0), 
  (463726739,1053067041338,1), (464373000,1413415839151,0), (466527600,345200171401,1), (467877060,2535322253626,1), (468512100,2424705628276,1), (471274319,370969698488,1), 
  (471914100,908237550151,1), (472084200,994092973651,1), (473104919,832953643988,0), (475815060,1152614436751,1), (475867019,1530017915738,1), (478661400,2158118316901,0), 
  (482233500,727505662276,0), (484388100,2892866542651,0), (486690239,381155031338,1), (489774600,222327373276,1), (489944700,308182796776,1), (491176019,2159935425113,0), 
  (491232719,2174244662363,1), (491475719,2235569964863,0), (491793239,1668986383838,1), (493743719,2807939454863,0), (496521900,1472208140026,1), (496578719,289824769238,1), 
  (496896239,2956817736338,1), (500094000,41595485401,1), (501681719,1577656121738,0), (501999239,1011072540713,0), (502248600,2206956365776,1), (503598060,1163501899876,0), 
  (504233100,1052885274526,1), (504443819,2274720393488,0), (506541719,2804162171738,0), (507102239,2298903893213,1), (507635100,2769993744526,1), (510787739,3229004314463,1), 
  (511536060,3014370631126,1), (511644719,858416976113,1), (514382400,786297963151,1), (516747719,2146248328613,0), (517308239,1640990050088,1), (519752819,2904637902863,1), 
  (520109100,1521046188901,0), (521458560,477591723001,0), (522093600,366975097651,1), (524345519,830109571988,1), (524855819,958892707238,0), (525495600,2084083567651,1), 
  (526686419,1420876652738,1), (529396560,2328460454251,0), (529448519,2117940924488,1), (534551519,172195728863,1), (535815000,1903351679776,0), (537119219,820199758613,0), 
  (539319060,3025258094251,0), (539954100,2914641468901,0), (539954219,1535661621113,1), (542222219,2108031111113,1), (543356100,1398173390776,1), (544814219,2762167671113,1), 
  (545057219,2823492973613,0), (547257060,1642550277376,0), (547325219,162285915488,1), (550103400,2648054157526,0), (550477739,311164196963,0), (553675500,1217441502901,0), 
  (554163239,1241264618213,1), (555263219,2165579130488,1), (555580739,1598995549463,0), (555830100,149225835151,1), (557179560,2339347917376,1), (557531219,2737948620488,0), 
  (557814600,2228731292026,0), (558025319,2862643402238,0), (559266239,2529095970713,0), (560366219,219833934863,0), (560683739,2886826901963,1), (561216600,712263213901,0), 
  (561386700,798118637401,0), (565469219,1507665287363,0), (567721019,2075946423863,0), (567963900,1962143980651,1), (568231319,2204729559113,0), (570061919,2666713504613,1), 
  (570329219,2734171337363,1), (570572219,2795496639863,1), (575040060,1653437740501,0), (575164919,720968308988,0), (577927019,1418032580738,1), (578437319,1546815715988,0), 
  (579077100,26353037026,0), (582978060,270729923626,1), (583030019,2705863933238,1), (583540319,2834647068488,0), (585597719,120291414863,1), (585824400,1276233803776,0), 
  (588133019,760118737613,1), (589396500,3079197697276,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 2089452072724, [
  (1798319,2323384095887,1), (2240460,1162720099249,0), (2762219,1061371584512,0), (4082400,3192507622474,0), (4746719,745635153887,1), (5103000,1851483235849,0), 
  (5461139,1408028410412,1), (8885700,551031313849,1), (8942519,2480163564887,0), (9906419,1218151053512,1), (10659600,2454648692974,1), (12117719,34839347012,1), 
  (12446460,686782425499,0), (12968100,1654086863599,0), (13399139,145082687912,0), (14288400,2716569948724,1), (19091700,75093640099,0), (19658819,2715332768387,1), 
  (20412000,1137576725224,1), (20622719,1453320257012,0), (20906100,206054267974,0), (22607219,1137583826387,1), (23321639,1799977082912,1), (24194700,3070701351349,1), 
  (24494400,2240632274974,0), (26803019,2872112237387,1), (27766919,1610099726012,0), (28277100,940180352974,0), (29597400,2002663438099,0), (29978219,426788019512,0), 
  (31112100,2963693142349,1), (33380100,702211516099,0), (37519319,3107281440887,0), (38483219,1845268929512,1), (38726100,2762608364224,1), (40467719,1529532498887,0), 
  (40512960,994742096749,0), (41182139,2191925755412,0), (41930460,389710217374,1), (43829100,2524639527349,1), (44663519,30484361762,1), (45615960,756773259874,1), 
  (47838719,818736692012,1), (49120139,928980032912,1), (53581500,1207567559599,0), (55379819,265653565262,0), (55821960,280835586124,1), (56343719,2237217602012,1), 
  (58328219,1921481171387,0), (59042639,2583874427912,1), (59138100,1810733016724,1), (60924960,42866749249,0), (62342460,2671411417999,1), (62467200,2902723348849,1), 
  (62524019,422433034262,1), (62766900,2072654272474,1), (63787500,731629885849,1), (65699219,1210685364512,0), (66549600,772202350474,0), (66980639,1320928705412,0), 
  (67570200,2664754511974,1), (68890500,493661048974,1), (71652600,534233513599,1), (72972900,1596716598724,1), (73993500,255692212099,0), (74204219,2629166274512,0), 
  (76188719,2313429843887,1), (76755600,296264676724,0), (76903139,2975823100412,1), (79096500,17723375224,0), (83178900,1120778924974,0), (83559719,1602634037012,0), 
  (84199500,3013331086474,0), (84693600,2081808629224,0), (87982200,1712879164474,0), (89796600,1843839792349,1), (91100819,1049550910262,1), (92064600,2815934714224,1), 
  (92064719,3021114947012,0), (92307600,1880723851099,1), (94763639,134195224787,1), (97410600,1642755014224,0), (98245019,1206330379262,0), (99208919,3177894416012,0), 
  (100002600,1367902118599,0), (101420219,1994582709512,0), (102701639,2104826050412,0), (107616600,1166817340474,0), (108961319,1441499582762,0), (109403460,2632527621124,1), 
  (111245400,1428738596224,1), (111909719,3097327188887,0), (115923960,1789526904874,1), (116105519,1598279051762,1), (116348400,1190769759349,0), (117822600,690879666724,0), 
  (119280719,2386531382012,1), (119609460,2156589947374,0), (120131100,3123894385474,0), (120562139,2496774722912,1), (122472000,2845353083974,1), (126254700,1544901161974,0), 
  (126821819,1833448255262,0), (127575000,2607384247099,0), (127785719,571435743887,0), (130484639,918092569787,1), (132678000,2369415410224,1), (133172100,1437892952974,0), 
  (133966019,1990227724262,1), (134929919,728215212887,1), (135440100,2409987874849,1), (136460700,1068963488224,0), (136760400,238894411849,0), (137141219,2778480054512,1), 
  (137781000,2131446573349,1), (138275100,1199924116099,0), (138422639,2888723395412,1), (142572960,2702518455499,1), (143378100,961955279224,0), (144682319,2225396927762,1), 
  (145646219,963384416387,1), (145889100,998839337974,1), (147630719,647647985762,0), (147675960,2464549618624,0), (148481100,723986442349,0), (150992100,760870501099,0), 
  (151826519,2382176396762,1), (152778960,2226580781749,0), (152790419,1120163885387,0), (157881960,1988611944874,1), (159299460,1383580065499,1), (160744500,2677375081474,1), 
  (161198100,284932827349,0), (162542819,2617345600262,1), (163506719,1355333088887,1), (165491219,1039596658262,1), (165847500,2439406244599,1), (166205639,1701989914787,0), 
  (166301100,46963990474,1), (168087960,1512674271124,0), (169630200,1138954322599,1), (169687019,2774125069262,1), (169929900,308885246224,0), (170650919,1512112557887,0), 
  (172862219,328800851387,0), (173712600,2242009872349,1), (174143639,439044192287,0), (175032900,70916409349,1), (176053500,1963468570849,1), (178815600,2004041035474,1), 
  (179836200,663016648849,1), (180403319,3009294272762,0), (181367219,1747281761387,1), (181650600,793977276724,1), (183351719,1431545330762,0), (183918600,1766072198599,0), 
  (188511419,1904061230387,0), (190341900,2590586446849,0), (190722719,720749523887,0), (191362500,1249562060224,0), (192004139,830992864787,1), (194124600,1290134524849,0), 
  (194367600,354923661724,1), (195145200,3182686686349,1), (196154460,1820633942374,1), (196959600,80070766099,1), (198263819,167666397137,0), (199227600,1052165687974,0), 
  (199227719,2139230433887,0), (201212219,1823494003262,0), (201926639,2485887259787,1), (205408019,324445866137,1), (206360460,1344696268624,1), (206371919,2296009902887,1), 
  (207165600,2837709640474,0), (209676600,2874593699224,0), (209864639,1222941537287,0), (211463460,1106727431749,1), (212880960,501695552374,1), (214326000,1795490568349,0), 
  (214779600,2636624862349,1), (217088219,2531179106387,1), (219072719,2215442675762,1), (219787139,2877835932287,0), (222191100,1598094196099,0), (223268519,716394538637,0), 
  (223511400,2660577281224,0), (224232419,2687958575387,1), (224532000,1319552894599,1), (226443719,1504646868887,0), (227294100,1360125359224,1), (227725139,1614890209787,0), 
  (228189960,3021365589874,0), (228314700,19100972599,0), (232397100,1122156522349,1), (233417700,3014708683849,1), (233984819,951563742137,0), (234738000,843615220849,1), 
  (234948719,2923127778887,0), (236933219,2607391348262,0), (238520700,2776739846974,0), (240335100,2907700474849,0), (242603100,646218848599,1), (243923400,1708701933724,0), 
  (244304219,1896595541387,1), (244944000,367677547099,0), (245585639,2006838882287,1), (249735960,938749429249,0), (252809219,81499903262,0), (253052100,2468646859849,0), 
  (254838960,700780592374,0), (255508139,428156729162,1), (255644100,2193793964224,1), (256256460,95748712999,1), (258155100,2230678022974,0), (258989519,1500291883637,0), 
  (259941960,462811755499,0), (259953419,238279372262,1), (262164719,2288544213887,0), (263446139,2398787554787,0), (265044960,224842918624,1), (267907500,913606055224,0), 
  (268361100,1754740349224,1), (269705819,1735461087137,0), (271989900,2016661604974,1), (272654219,157712145137,0), (273010500,675637218349,1), (275250960,2982481792999,0), 
  (276850019,1892240556137,1), (277092900,1778692768099,1), (277813919,630228044762,0), (278113500,437668381474,1), (278567100,1278802675474,1), (281306639,2790736227287,0), 
  (281771460,2139481076749,1), (281896200,2370793007599,0), (282195900,1540723931224,0), (285978600,240272009224,1), (287298900,1302755094349,0), (287566319,2127409759637,0), 
  (288319500,3195307255849,0), (288530219,865397248262,0), (290514719,549660817637,0), (291081600,2303172349,1), (292401900,1064786257474,1), (294710519,2284189228637,0), 
  (295674419,1022176717262,1), (296184600,2997910883599,0), (297504900,826817420599,0), (297885719,3072441558887,0), (298525500,2719369582099,0), (299019600,1787847124849,0), 
  (299167139,3182684899787,0), (303317460,56864916124,0), (304122600,1549878287974,0), (305426819,2519358432137,0), (306633600,1586762346724,0), (312571019,2676137901137,0), 
  (313523460,2814503790499,1), (313534919,1414125389762,1), (315746219,230813683262,1), (318626460,2576534953624,1), (321489000,31721542099,1), (323729460,2338566116749,1), 
  (324251219,1649294593262,1), (325146960,1733534237374,0), (326592000,3027329253349,0), (326950139,1995951419162,0), (329354100,3067901717974,0), (330431519,3068086573637,1), 
  (332148600,396918162349,1), (333606719,622762355762,0), (333935460,1862628442999,1), (334888139,733005696662,0), (336798000,2551391579599,0), (341147819,69679229012,0), 
  (341901000,2313422742724,1), (344096219,1725506835137,0), (344663100,2353995207349,0), (349255919,2198022734762,1), (350786700,775001983849,1), (351086400,3178509455599,0), 
  (351467219,1014711028262,1), (352107000,1837485068974,0), (352601100,905962611724,1), (354869100,1878057533599,0), (355112100,942846670474,1), (355889700,537033146974,1), 
  (357704100,667993774849,0), (359972219,2433191938262,0), (360215100,704877833599,0), (363419460,1565556234874,1), (365318100,466908996724,1), (366152519,618407370512,1), 
  (367104960,1932619277374,1), (367116419,2589971407262,1), (368522460,1327587397999,1), (369327719,1406659700762,0), (370421100,228940159849,0), (370609139,1516903041662,0), 
  (372207960,1694650440499,1), (373625460,1089618561124,1), (375524100,3224547871099,0), (376868819,853576574012,0), (377310960,1456681603624,0), (377832719,2825140610762,1), 
  (379152900,252892578724,1), (379817219,2509404180137,1), (384013019,1010356043012,1), (384255900,14923741849,1), (384976919,2981920079762,0), (385276500,1907475903349,0), 
  (387188219,1798608373262,0), (387516960,980743929874,1), (388469639,1908851714162,0), (389358900,3010531453099,0), (390379500,1669507066474,0), (394729319,1245525246512,1), 
  (395482500,1431538229599,1), (395693219,3217089283262,1), (397677719,2901352852637,1), (398244600,1472110694224,1), (399564900,2534593779349,1), (400585500,1193569392724,1), 
  (402837419,140292204137,0), (403347600,1234141857349,0), (404368200,3126694018849,1), (405048719,2190557045762,0), (406182600,24078098599,1), (406330139,2300800386662,0), 
  (408693600,60962157349,1), (410480460,1526672437999,0), (411285600,3019685809849,1), (413553600,758204183599,0), (413553719,375461407637,0), (413796600,3056569868599,0), 
  (415538219,59724977012,0), (417000960,683671721749,1), (420686460,1050734764249,1), (420697919,532240876637,1), (422909219,2582505718262,1), (424190639,2692749059162,0), 
  (425789460,812765927374,0), (428652000,1501529063974,1), (430450319,2029422591512,0), (430892460,574797090499,1), (431414219,767410080137,0), (433398719,451673649512,0), 
  (433755000,1263560227099,1), (436517100,1304132691724,1), (437537700,3196684853224,0), (437594519,2186202060512,1), (437837400,2366615776849,0), (438858000,1025591390224,1), 
  (440769719,2974454390762,1), (441620100,1066163854849,0), (442051139,3084697731662,1), (442515960,2727404085499,1), (448043400,1890678103099,1), (449274719,1159358752637,1), 
  (451259219,843622322012,0), (451973639,1506015578537,0), (452846700,2482778342599,1), (453146400,1652709266224,1), (455455019,2578150733012,0), (457949700,2244809505724,1), 
  (458249400,1414740429349,1), (459270000,73716042724,0), (459764100,2375770133599,0), (459911639,243069856037,0), (462032100,114288507349,1), (464061960,644787924874,0), 
  (464867100,2137801296724,0), (466171319,2813319936512,0), (467135100,3109896218599,0), (467135219,1551307425137,1), (467378100,2174685355474,0), (469834139,1897964251037,1), 
  (469970100,1899832459849,1), (473315519,2970099405512,0), (475685460,2797394919874,0), (476490719,524775187637,0), (477584100,1698747681724,1), (477772139,635018528537,0), 
  (479370960,3164457962374,1), (480788460,2559426082999,0), (482687100,1460778844849,1), (484031819,3205268609012,0), (484473960,2926489125499,1), (484995719,1943256097637,1), 
  (487790100,1222810007974,0), (490098600,422248178599,1), (491119200,2314800340099,0), (491176019,128471529887,1), (491418900,1484731263724,1), (492139919,2100035566637,0), 
  (492893100,984841171099,1), (495632639,1026967201037,0), (496097460,1845519572374,0), (496521900,1246762426849,1), (497542500,3139314588349,0), (500304600,3179887052974,0), 
  (501325200,1838862666349,0), (501624900,1008793589974,1), (501892319,363640733387,0), (502645500,2901345751474,1), (502856219,2335204770137,0), (503139600,1969823294224,1), 
  (504840719,2019468339512,1), (505555139,2681861596037,1), (506428200,1600893829474,1), (508242600,1731854457349,0), (509036519,520420202387,1), (510000419,2491984239137,1), 
  (510510600,2703949379224,1), (512211719,1308672532637,1), (513493139,1418915873537,0), (515613600,2465980542349,0), (516634200,1124956155724,1), (519752819,755589405887,1), 
  (520716719,2727153442637,1), (520959600,1292800842349,1), (522701219,2411417012012,0), (522746460,2758511122999,0), (523415639,3073810268537,1), (523551600,1017947946724,1), 
  (526062600,1054832005474,1), (526897019,912368874887,0), (527860919,2883932911637,0), (528654600,779979109849,0), (529266960,1915510406749,1), (530072219,1700621205137,0), 
  (531353639,1810864546037,0), (532952460,2282573449249,0), (535815000,2971336585849,1), (537613319,1147538078387,0), (538055460,2044604612374,1), (538577219,3119102115137,1), 
  (539472960,1439572732999,0), (540561719,2803365684512,1), (540918000,2733367748974,1), (541276139,232182392912,0), (541371600,340925494849,0), (543680100,2773940213599,0), 
  (544575960,1201603896124,0), (545721419,42305036012,0), (546474600,102956657974,1), (548783100,2535971376724,0), (549678960,963635059249,0), (549803700,1194946990099,1), 
  (551124000,2257430075224,1), (553886100,2298002539849,0), (555206400,126909076849,0), (555473819,1539486750887,1), (556227000,2019461238349,0), (556437719,277474239512,0), 
  (556721100,1087938781099,1), (558422219,3195314357012,1), (558989100,2060033702974,0), (559136639,624131065412,0), (560009700,719009316349,0), (561824100,849969944224,0), 
  (562618019,1696266219887,1), (564092100,1822064866099,0), (565793219,2484518550137,1), (566927100,612001107349,0), (567074639,2594761891037,1), (571224960,2114595446749,0), 
  (573334319,1931435423387,1), (576282719,353686481387,0), (576997139,1016079737912,0), (577133100,136063433599,1), (579644100,172947492349,0), (580478519,2088214892387,0), 
  (582236100,3131671144849,1), (582848460,1033625893624,1), (583653719,2876467222637,0), (584747100,3168555203599,1), (584935139,2986710563537,0), (586533960,1400688936124,0), 
  (587951460,795657056749,0), (589396500,2089452072724,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 4473595854124, [
  (572519,8691821837,1), (1382519,9468564118712,0), (1801019,1511680183712,1), (1871100,1938061227499,1), (2138519,13627056581837,0), (2233019,1886223728087,1), 
  (2360340,11684127157099,0), (2651519,7941504834962,0), (2989019,6044716191212,0), (3402000,13875697938499,1), (3839519,12474540842462,0), (4252500,12723182199124,0), 
  (4690019,4892200451837,1), (4824900,9278536995124,0), (5540519,11322025103087,1), (5675400,8126021255749,0), (5762340,7074064199599,0), (6053400,2943070357624,1), 
  (6391019,3739684712462,1), (6612840,5921548460224,1), (6974100,9035131833124,0), (7654500,8113119241624,1), (8416019,6371117891837,1), (9266519,12800942543087,1), 
  (9927900,2363442558874,0), (10865340,158969763349,0), (10967519,11648426803712,0), (10980900,12946945488874,0), (11156519,2178926138087,1), (11226600,3272553136249,1), 
  (12757500,1198024805374,0), (13330019,12383071339337,0), (14180400,10613028903874,0), (15233400,7184366791999,1), (15408900,4277562266374,1), (15479100,11522139481249,1), 
  (15711300,8538500572999,1), (15881519,3648215209337,1), (15968340,7256040368974,0), (16083900,6031851052624,1), (16691519,13108087506212,1), (16732019,10078039860587,1), 
  (17010000,9447611150374,0), (17542019,5525747115587,0), (17582519,2495699469962,1), (18392519,11955571766837,0), (18432900,4850450206999,1), (18708840,8213100222724,1), 
  (18811019,3998687831837,1), (19148519,2101899188087,0), (19243019,4373231376212,0), (19661400,12527148611374,1), (19963800,2775921876124,0), (20511900,11374632871999,1), 
  (20814300,1623406136749,1), (20849519,949383448712,1), (20944019,3220715636837,1), (20984519,190667991212,1), (21362519,9275996743712,1), (21700019,7379208099962,1), 
  (22113000,2532516714124,0), (22550519,13809032751212,0), (22685400,13100036551999,0), (23401019,6226692360587,0), (23535900,11947520812624,0), (23913900,6764569914499,1), 
  (24588900,8518858700749,1), (24764400,5612054175124,1), (24834600,12856631389999,1), (25952519,11504001272462,1), (26276519,1275785149337,1), (26365500,10782103059124,1), 
  (26803019,3921660881837,0), (27127019,7705609800587,0), (27316019,12248274176837,0), (27788400,6184942115749,1), (27977519,123269409962,0), (29016900,13861640520124,1), 
  (29319300,4110413784874,1), (29678519,12982918712462,0), (29691900,1603764264499,1), (29867519,3513418046837,0), (32040900,422363418874,1), (32891519,6135222857462,1), 
  (33269400,8099061823249,0), (33742019,12565047508712,1), (33828840,11077539925849,1), (34592519,4982707118087,1), (35443019,11412531769337,1), (35718840,13187115518974,0), 
  (35721000,12116594967874,1), (36158519,4588906836212,1), (36253019,6860239024337,1), (36293519,3830191378712,0), (36569340,12034599779599,1), (36671519,12915520131212,1), 
  (37009019,11018731487462,1), (37103519,13290063675587,1), (37522019,5333179740587,1), (37592100,9581060341249,1), (37859519,3436391096837,1), (37954019,5707723284962,0), 
  (37994519,2677675639337,1), (38372519,11763004391837,1), (38710019,9866215748087,0), (38804519,12137547936212,1), (39223019,4180664001212,1), (39560519,2283875357462,0), 
  (39655019,4555207545587,1), (39695519,1525159899962,0), (40411019,8713700008712,1), (40545900,2909371066999,0), (41261519,1131359618087,0), (41483340,704898271474,0), 
  (41774400,10586069471374,0), (41844600,3818481644374,0), (42076800,834842736124,1), (42112019,7561184269337,1), (42333840,13564547573974,0), (42436019,11345133188087,0), 
  (42449400,12340358257624,0), (42624900,9433553731999,0), (44137019,10192617448712,0), (44798400,11158957411999,1), (44987519,2610277058087,1), (45648900,10006441672624,0), 
  (45838019,9040101709337,1), (46027019,13582766085587,1), (46097100,12068067989374,0), (46586340,7801968877099,1), (46877400,3670975035124,0), (46947600,10915552249999,1), 
  (47539019,7887585969962,1), (47552400,5425263821374,0), (48478500,8841023919124,1), (49051019,2192405854337,1), (49901519,8622230505587,0), (50177340,7606512991474,0), 
  (50838840,2039390180224,1), (50954400,815200863874,1), (51432300,2169334644874,0), (51689340,886874440849,0), (51804900,13674850166374,1), (52412519,2917422021212,0), 
  (52731000,3078445222249,0), (53303519,6317199026837,0), (53579340,2996450033974,1), (53581500,1925929482874,0), (54019019,13505739135587,1), (54113519,1764906281837,0), 
  (54153900,12493449320749,1), (54154019,12747023678087,0), (54429840,1843934294599,1), (55382400,6157982683249,0), (55814519,612390542462,0), (56232900,5005466943874,1), 
  (56233019,6667671649337,1), (56535300,9266405250499,1), (56570519,4770883005587,0), (56665019,7042215193712,0), (56705519,4012167548087,1), (57421019,11200707656837,0), 
  (57556019,10441992199337,1), (57934019,5515155909962,1), (58271519,3618367266212,1), (58406400,6730870623874,0), (58682340,10093520639599,0), (59122019,10048191917462,1), 
  (59343840,4526397828349,0), (59937300,4656342292999,0), (59972519,2465851526837,0), (60194340,3373882088974,1), (60555600,6487465461874,0), (60787800,3503826553624,1), 
  (60823019,8895676178087,0), (61160400,997177033249,0), (62086500,4412937130999,0), (62848019,11527109357462,0), (62934840,4330941942724,1), (63698519,3944768966837,0), 
  (63957600,1877402504374,1), (64446840,11623468433974,1), (64562400,10399279117624,1), (64808100,724886764999,1), (65399519,2792253227462,1), (65412900,9246763378249,1), 
  (65588519,7334917603712,1), (66439019,13764742254962,0), (66911400,9217878271999,0), (67761900,8065362532624,0), (67762019,3526897763087,1), (68699340,5860889737099,1), 
  (68990400,1729895895124,0), (69292800,5990834201749,1), (69463019,2374382023712,0), (69665400,3484184681374,1), (70591500,6899944779124,0), (71123519,4251913929962,0), 
  (71442000,5747429039749,1), (71542019,10307195036837,1), (71879519,8410406393087,1), (71974019,10681738581212,0), (72014400,2302783835749,1), (72014519,7651690935587,0), 
  (72392519,2724854646212,1), (72865019,69350544962,0), (72951840,98311040224,1), (73242900,9979482240124,1), (73313100,3211894413124,0), (73545300,228255504874,1), 
  (73580519,7257890653712,1), (73675019,9529222841837,0), (74395800,13087904807374,0), (74525519,1946882451212,0), (74566019,12928999847462,1), (74944019,8002163558087,0), 
  (75281519,6105374914337,1), (75694500,13997015384749,0), (75794519,419823167462,1), (76266900,10552370180749,0), (76982519,4952859174962,1), (78054840,7195381645849,0), 
  (78157019,1154467703087,0), (78416100,10308965018749,1), (78683519,3800343435587,0), (79096500,9386952427249,1), (79534019,10230168086837,1), (79858019,1951963712,0), 
  (80384519,2647827696212,0), (80897519,10974440991212,1), (81369900,3637275744499,1), (81818100,5698902061249,1), (82307340,1432802948974,0), (82598400,11313974148874,0), 
  (82668600,4546386321874,1), (82900800,1562747413624,0), (83273400,13068262935124,1), (83449019,2239584861212,1), (84199500,2471857990999,0), (84299519,8669409512462,0), 
  (85898340,1237347063349,1), (86473019,4861389671837,1), (86559840,9682389293974,1), (86850900,5551395451999,1), (88174019,3708873932462,1), (88452000,10721444335999,1), 
  (88984019,13168746229337,1), (89024519,10138698583712,0), (89302500,9568928596624,1), (89874900,6124283392624,1), (89875019,2556358193087,0), (90725519,8986182844337,0), 
  (90812340,3919810597099,1), (91103519,4059346554962,1), (91441019,2162557911212,0), (91535519,4433890099337,0), (91778400,1543105541374,0), (91954019,10489171206212,0), 
  (92386019,10863714750587,1), (92704500,4958865639124,0), (93142019,1010042171837,0), (93277019,251326714337,1), (94403340,3724354711474,0), (95064840,12169396942099,1), 
  (95355900,8038403100124,0), (95693519,6287351083712,0), (95915340,11016881202724,1), (96017519,10071300002462,1), (96206400,6885887360749,0), (96957000,13208451984124,1), 
  (97394519,5134835344337,1), (97718519,8918784263087,0), (97807500,12055936244749,0), (98245019,11564659995587,1), (98379900,8611291040749,0), (98569019,1336443872462,1), 
  (98655840,11973941056474,0), (99230400,7458775301374,1), (99678600,9520401618124,1), (100167840,5254302505849,1), (100458900,1123308663874,1), (100529100,8367885878749,0), 
  (100761300,5384246970499,0), (101120519,6613752784337,1), (101133900,2877597450124,0), (101309519,11156417160587,0), (102160019,3574076769962,0), (102632400,2848712343874,0), 
  (102908340,6211362359599,1), (103010519,10003901421212,1), (104333519,13778221971212,0), (104420340,13503888850849,1), (104535900,12279699534499,1), (104711400,9372895008874,1), 
  (105270840,12351373111474,1), (105994019,1643588835587,0), (106312500,530778850999,0), (106844519,8073413486837,1), (106885019,5043365841212,0), (107160840,448783662724,1), 
  (107163000,13390428153499,1), (107600519,12231905949962,1), (107735400,9945782949499,0), (107735519,11473190492462,1), (108451019,4649565559337,0), (108672840,7741310153974,1), 
  (108963900,3610316311999,1), (108964019,12976178854337,1), (109266300,7871254618624,1), (109301519,11079390210587,1), (109396019,13350722398712,0), (109638900,5364605098249,0), 
  (109814400,2457800572624,0), (109814519,5393838463712,0), (110246519,5768382008087,0), (111002519,9926874471212,1), (111853019,2344534080587,1), (112263840,7545854268349,1), 
  (112703519,8774358731837,0), (112838400,3030688513249,0), (113286600,5092314829999,1), (113518800,2108675921749,0), (113554019,1192018341212,1), (114369300,956160182374,0), 
  (114404519,7621842992462,0), (114817500,3017786499124,0), (115579019,3823451520587,0), (115668000,1865270759749,0), (116105519,6469327253087,0), (116240400,12432790597624,0), 
  (116429519,10253276171837,1), (116618519,783775506212,0), (117090900,11280274858249,0), (117539100,13341901174999,0), (118389600,12189385435624,0), (118621800,9205746527374,0), 
  (118981019,1518420041837,0), (118994400,6699097006999,0), (119920500,10114857104749,1), (120492900,6670211900749,1), (120871019,4908568678712,1), (121343400,5517696161374,1), 
  (121343519,2253064577462,0), (121619340,8880346177099,0), (122194019,8682889228712,0), (122571900,13194394565749,0), (123131340,2160707626474,0), (124173000,4352278407874,1), 
  (124745519,13960198140587,0), (125023500,3199762668499,0), (125123519,9033361851212,0), (125461019,7136573207462,0), (125595900,13767282506374,0), (126446519,12807682401212,1), 
  (126824400,7431815868874,1), (126824519,7880846111837,1), (127126800,11692754175499,0), (127297019,5225342010587,1), (127499400,9186104655124,1), (127674900,6279300129499,1), 
  (127977300,10540238436124,1), (128107019,673049265587,0), (128147519,11655166661837,0), (128957519,7102873916837,0), (129276000,11449349013499,1), (129376019,13158155023712,1), 
  (129848400,8004703809499,1), (130124340,11367353825224,0), (130564019,3679025989337,1), (131147100,8913814386874,1), (131414519,10108850640587,0), (131738519,13892799559337,1), 
  (131751900,3423525958249,0), (132229800,4777659739249,0), (132602400,2271010218874,1), (132678000,6839286055999,0), (133115519,8956334901212,0), (133439519,12740283819962,0), 
  (133966019,1373994510587,0), (134290019,5157943429337,0), (134951400,1089609373249,0), (135140519,11587768080587,0), (135888840,12897301619599,0), (136179900,8766307777624,0), 
  (136482300,13027246084249,1), (136854900,10520596563874,1), (137030519,965751675587,0), (137781000,13936356661624,0), (139204019,11169896876837,0), (139479840,12701845733974,1), 
  (140054519,3587556486212,1), (140141340,7134722922724,1), (140256900,5910533606374,0), (140502600,10248306295624,0), (141107400,4758017866999,0), (141715019,5465088392462,1), 
  (141755519,2435040746837,1), (142033500,8173777964749,1), (142881840,8091782776474,0), (142884000,7021262225374,1), (142984019,3938029108712,0), (143321519,2041240464962,1), 
  (143456519,1282525007462,1), (143732340,6939267037099,1), (144685019,2785513369337,0), (145157519,130009268087,1), (145244340,219628486474,1), (145535519,9215338020587,0), 
  (145837800,349572951124,0), (145967519,9589881564962,0), (146286000,2411199267874,0), (146723519,13748374028087,1), (147136500,1258683528499,1), (149612400,7245025515124,1), 
  (150125519,11443342549337,1), (150449519,1215126426212,0), (150976019,3861002158712,0), (151826519,10290826809962,0), (152150519,62610686837,1), (153001019,6492435338087,0), 
  (153190019,11035099714337,1), (153260100,6972735246874,1), (153749340,2706636134599,1), (153851519,12922259989337,0), (154040400,12587807334499,1), (154110600,5820219507499,0), 
  (154702019,5339919598712,1), (154715400,329931078874,1), (155641500,3745691176624,1), (156213900,301045972624,1), (156214019,13656904524962,0), (156592019,8730068235587,1), 
  (157915019,12504388785587,1), (158001840,10956222479599,0), (158117400,9732033163249,0), (158363100,57640810624,1), (158595300,11086166944249,0), (158765519,4922048394962,1), 
  (158852340,9803706740224,1), (158967900,8579517423874,1), (159894000,11995277521624,0), (160844519,12854861408087,0), (161182019,10958072764337,0), (161276519,13229404952462,0), 
  (161695019,5272521017462,0), (162127019,5647064561837,1), (162167519,2617016916212,0), (162615600,8307227155624,0), (163018019,9046841567462,0), (163104840,4041128043349,1), 
  (163220400,2816938726999,1), (163396019,4120005278087,0), (164246519,10549829929337,1), (164584019,8653041285587,1), (164678519,10924373473712,1), (164719019,7894325828087,0), 
  (164997000,5080183085374,0), (165097019,2967489538712,1), (165434519,1070700894962,1), (165845340,4998187897099,0), (166285019,7500525546212,1), (166419900,483022141999,1), 
  (166868100,2544648458749,1), (167135519,13930350197462,0), (167357340,12290714388349,0), (167472900,11066525071999,1), (167950800,12420658852999,1), (168310019,10131958725587,1), 
  (168323400,9914009332624,0), (168399000,470120127874,0), (168836519,12777834458087,1), (169687019,5195494067462,0), (169821900,9885124226374,1), (170011019,8979442986212,1), 
  (170200019,13522107362462,1), (170861519,1397102595587,0), (171050519,5939766971837,1), (171120600,10794234803749,0), (171609840,6528135691474,0), (171712019,7826927246837,1), 
  (171725400,5303946375124,1), (171900900,2397141849499,0), (171901019,12369591623087,1), (171971100,9641719064374,0), (172562519,244586856212,0), (173602019,11217075883712,1), 
  (174350340,7485195545224,1), (174924900,2970029790124,0), (175775519,7409056043087,0), (175862340,765556994599,0), (175977900,13553532720124,1), (176153400,10646728194499,0), 
  (176223600,3879140367499,0), (176455800,895501459249,1), (176626019,13838880694337,0), (176712840,13625206297099,0), (176828400,12401016980749,1), (177436019,9286587949337,1), 
  (177476519,6256540303712,1), (178327019,12686364954962,0), (179042519,5862740021837,0), (179137019,8134072209962,0), (179555519,177188274962,0), (179893019,12292564673087,1), 
  (180028019,11533849215587,0), (180406019,6607012926212,1), (180476100,12128726712499,0), (180838019,6981556470587,0), (180878519,3951508824962,1), (180965340,7862627600224,0), 
  (181256519,13036837577462,0), (181594019,11140048933712,0), (181688519,13411381121837,0), (182444519,3557708543087,1), (182579519,2798993085587,0), (183295019,9987533194337,1), 
  (183429900,5457037438249,0), (184145519,2405192803712,1), (184280400,4304521698874,0), (184960800,3382509107374,1), (185217840,2100048903349,0), (185333400,875859586999,0), 
  (185508900,11981220103249,0), (185846519,1252677064337,1), (186170519,5036625983087,1), (186259500,4291619684749,1), (187021019,11466450634337,1), (187110000,3139103945374,0), 
  (187547519,100161324962,1), (187682400,13706623783249,0), (188060519,8426774619962,0), (188722019,10313934894962,0), (188981100,603569318749,1), (189470340,10349635248349,0), 
  (189572519,2731594504337,0), (189585900,9125445931999,0), (189761400,6218641406374,0), (190436400,7972930192624,0), (191362500,11388690290374,0), (191935019,3466239039962,0), 
  (192210840,11306695102099,0), (192313019,12551567792462,0), (192785400,6791529346999,1), (192785519,9896063691212,1), (193722840,4587056551474,1), (194084100,7700639924374,1), 
  (194486519,8743547951837,1), (194688900,2210351495749,0), (195296519,4191255206837,0), (195337019,1161207561212,1), (195615000,5626111593499,1), (196187519,7591032212462,1), 
  (196463340,5544116405224,1), (196465500,4473595854124,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 2500296966653, [
  (499500,1146548320403,0), (620579,8179296846964,0), (702119,9002946023314,0), (850500,195265487903,0), (877500,122089885403,0), (945000,13951315921028,0), 
  (1350000,12853681883528,1), (2200500,10548650404778,1), (2646000,9341252963528,1), (3221219,5589304166689,0), (4279619,13496505718939,1), (5130119,12343989979564,1), 
  (5621400,1277301568028,1), (6471900,12984435131153,0), (7303619,57228617689,0), (7473719,13838890511689,0), (7613579,3373778003839,0), (8154000,8425595095403,1), 
  (8154119,12916877920189,0), (8324219,12686374772314,0), (8532000,7401136660403,1), (8772419,2737573910314,1), (9004500,6120563616653,1), (9212400,5557111477403,1), 
  (9382500,5096105181653,0), (9382619,6581411282689,1), (9450000,4913166175403,0), (10057619,10337437932064,0), (10206000,2864249305403,1), (10233000,2791073702903,1), 
  (10300500,2608134696653,1), (10705500,1510500659153,1), (10913400,947048519903,1), (11151000,303103217903,0), (11556119,8306814962689,1), (12174419,12139675994689,1), 
  (13024919,10987160255314,1), (13378079,4903725798214,0), (13459619,5727374974564,0), (13635119,818832585814,0), (14126400,6251316864278,1), (14976900,3946285385528,0), 
  (16597019,6146594149939,0), (16659119,1391720526439,0), (16829219,1161217378564,0), (16969079,4708269912589,0), (17447519,4994078410564,1), (17630579,13153312143214,1), 
  (17860500,10143296080403,0), (17887500,10070120477903,1), (17887619,9068418930814,0), (18360000,8789547434153,0), (18562619,12824445580189,1), (18567900,8226095294903,0), 
  (18711000,7838264601653,1), (18738119,7915903191439,0), (18805500,7582149992903,1), (19561500,5533233122903,1), (20061000,4179484476653,1), (20371079,98206955089,0), 
  (20412000,3228201644153,1), (20506500,2972087035403,1), (21221579,12957856257589,0), (21262500,923170165403,0), (21529919,13474167903439,0), (21700019,13243664755564,1), 
  (21762119,8488791132064,0), (22113000,12630303728528,1), (22733579,6238217706964,0), (23481900,8920300681778,1), (24332400,6615269203028,0), (25164119,3878728174564,1), 
  (25182900,4310237724278,0), (25952519,7481086058689,0), (26014500,2056429167278,1), (26014619,2726212435189,0), (26632919,6559073467189,1), (26803019,6328570319314,0), 
  (26865000,13763562730403,1), (27216000,12812279897903,0), (27243000,12739104295403,0), (27715500,11458531251653,1), (27918119,146772447064,1), (28066500,10507248419153,1), 
  (28093500,10434072816653,0), (28917000,8202216940403,1), (29011500,7946102331653,1), (29416619,12128314519564,0), (29586719,11897811371689,0), (29767500,5897185461653,0), 
  (29862000,5641070852903,0), (30034919,1949010509689,1), (30205019,1718507361814,1), (30267119,10975798780189,0), (30885419,796494770314,1), (31055519,565991622439,1), 
  (31238579,8725225355089,0), (31495619,4640332142689,1), (32837400,11589284499278,1), (33687900,9284253020528,0), (34457519,9968093706814,0), (34519619,5213220083314,0), 
  (35491079,2962646658214,1), (35721000,3774130152278,0), (35748000,3700954549778,1), (35748119,12889918487689,0), (36220500,2420381506028,0), (36341579,1810130918839,1), 
  (36423119,2633780095189,0), (36571500,1469098673528,1), (36598500,1395923071028,1), (36598619,11737402748314,0), (36666000,1212984064778,1), (37071000,115350027278,1), 
  (37278900,13564062929903,0), (37921500,11822483590403,1), (38272500,10871200757903,1), (38772119,13462806428314,0), (38942219,13232303280439,0), (39560519,3052999270564,0), 
  (39973500,6261137800403,0), (40491900,4856166232403,0), (40594079,10059717263839,0), (40675619,10883366440189,0), (41526119,9730850700814,1), (42192900,246103274903,0), 
  (43024500,12004459759778,1), (43334579,11016777117589,0), (43813019,11302585615564,1), (43875119,6547711992064,1), (44045219,6317208844189,1), (44846579,4297138566964,1), 
  (45103619,212245354564,1), (45778619,3968272003939,1), (45927000,4138082491028,0), (46021500,3881967882278,1), (46634400,2220881705528,0), (47447219,1707145886689,1), 
  (47895419,5770510066564,0), (48297719,554630147314,1), (48745919,4617994327189,1), (48916019,4387491179314,1), (49099079,12546724911964,0), (49180619,13370374088314,1), 
  (50031119,12217858348939,1), (51839579,13503784765714,1), (52758000,13648985142278,0), (53168519,12637077524314,1), (53230500,12368412098528,1), (53351579,6784146215089,1), 
  (53438400,11804959959278,0), (53608500,11343953663528,0), (54081000,10063380619778,0), (54202079,5631630475714,1), (54288900,9499928480528,0), (55139400,7194897001778,1), 
  (55282500,6807066308528,0), (55377000,6550951699778,1), (56133000,4502034829778,1), (56227500,4245920221028,1), (56802719,3041637795439,1), (57834000,13904136914153,0), 
  (58454579,13881216820714,0), (58536119,692700955189,1), (59202900,10194133867403,1), (60885000,5635293831653,1), (60903900,5584070909903,0), (61055219,11291224140439,0), 
  (61503419,1342423278439,1), (61905719,10138708401064,1), (62524019,13971569433064,1), (62586000,1025230874153,0), (62707079,8118638123839,1), (62793900,461778734903,0), 
  (62964000,772439153,1), (62964119,4033744911439,0), (63436500,12732364437278,1), (63639119,7789771560814,1), (63814500,11707906002278,0), (63882000,11524966996028,1), 
  (64287000,10427332958528,0), (64638000,9476050126028,0), (64732500,9219935517278,0), (65137500,8122301479778,1), (65137619,5759148591439,1), (65583000,6914904038528,0), 
  (65755919,9592009623439,0), (66606419,8439493884064,0), (66959579,2356059426964,1), (67041119,3179708603314,0), (67707900,1155984121778,1), (67891619,2027192863939,0), 
  (68558400,12863117684903,1), (69700079,3313119280714,0), (70410719,12625716049189,1), (71212079,10605645771964,1), (71442000,5047963337903,1), (71469000,4974787735403,0), 
  (71941500,3694214691653,0), (72144119,10276779208939,0), (72149400,3130762552403,1), (72319500,2669756256653,1), (72387000,2486817250403,1), (72792000,1389183212903,0), 
  (73143000,437900380403,0), (73237500,181785771653,0), (73952579,11562705625714,0), (73993500,12145033943528,0), (74844000,9840002464778,0), (75281519,10695998384314,1), 
  (75343619,5941124760814,1), (75694500,7534970986028,0), (76212900,6129999418028,0), (76315079,3690551335714,0), (76396619,4514200512064,0), (77063400,3824967939278,1), 
  (77247119,3361684772689,1), (77913900,1519936460528,0), (78745619,1331061803314,1), (79363919,5163922835314,0), (79534019,4933419687439,1), (79596000,10973261466653,1), 
  (79717079,13092653420089,0), (80384519,3780903948064,0), (80567579,11940137680714,1), (80649119,12763786857064,1), (80824619,7855244468314,1), (81297000,6363198509153,0), 
  (81742500,5155801067903,0), (82355400,3494714891153,1), (82498500,3106884197903,1), (83349000,801852719153,1), (83443500,545738110403,1), (83848619,8428132408939,1), 
  (84820079,6177558983839,1), (84901619,7001208160189,1), (85077119,2092665771439,0), (85752119,5848692420814,1), (86418900,6493951756778,1), (87269400,4188920278028,1), 
  (88271219,2435050564189,1), (88479000,910653286028,0), (88719419,6498414744064,1), (88889519,6267911596189,1), (88951500,13642245284153,1), (89159400,13078793144903,1), 
  (89329500,12617786849153,0), (89923079,13274629589464,0), (90247500,10129816364153,0), (90652500,9032182326653,1), (91003500,8080899494153,0), (91854000,5775868015403,0), 
  (92353619,10915140057064,1), (92663579,219524401339,0), (92704500,3470836536653,1), (93204119,9762624317689,0), (93555000,1165805057903,0), (94073400,13772998531778,0), 
  (94257119,8335700068939,0), (94432619,3427157680189,0), (95774400,9162935574278,1), (96606000,6909127017278,1), (96606119,5152561360189,0), (96776219,4922058212314,1), 
  (97394519,8754919244314,1), (98245019,7602403504939,1), (98307000,2299064059778,1), (98509619,2573121372064,1), (98685000,1274605624778,1), (98685119,11676744025189,0), 
  (99157500,14006197622903,0), (99360119,1420605632689,0), (99365400,13442745483653,1), (99603000,12798800181653,1), (100008000,11701166144153,1), (100359000,10749883311653,1), 
  (100453500,10493768702903,0), (100858500,9396134665403,1), (101028719,13171644557314,0), (101304000,8188737224153,1), (101476919,3222843695314,0), (101709119,12249631965814,1), 
  (101879219,12019128817939,1), (102060000,6139820354153,1), (102327419,2070327955939,0), (102497519,1839824808064,1), (103612619,9670191977689,1), (104279400,124785828653,1), 
  (105899519,11241926892439,1), (105961500,9578110834778,1), (106131719,6256550121064,1), (106339500,8553652399778,1), (106579919,10319914300939,1), (107163000,6321796523528,0), 
  (107190000,6248620921028,1), (107662500,4968047877278,0), (107783579,3083964104464,1), (108108000,3760650436028,0), (108720900,2099564259278,0), (108864000,1711733566028,0), 
  (108958500,1455618957278,1), (109673579,5193539697589,0), (109714500,13418867129153,1), (110214119,724474572064,0), (110524079,4041023958214,0), (110832419,4557335604064,1), 
  (111002519,4326832456189,0), (111064619,13584123874564,1), (111415500,8808804171653,0), (111442619,8401172976439,1), (111933900,7403832603653,1), (113634900,2793769646153,1), 
  (114466500,539961089153,1), (114485400,488738167403,1), (114636719,8743557769189,0), (115084919,12806921949064,0), (115255019,12576418801189,0), (115317119,7821545177689,1), 
  (115438079,6723487491964,1), (115487219,7591042029814,1), (115695000,11222636217278,0), (116105519,11423903061814,1), (116167500,9942063173528,1), (116288579,5570971752589,0), 
  (116370119,6394620928939,1), (116375400,9378611034278,0), (116518500,8990780341028,1), (116613000,8734665732278,1), (117369000,6685748862278,1), (117868500,5332000216028,0), 
  (118219500,4380717383528,0), (119337419,7044343252189,1), (119507519,6813840104314,0), (119569619,2058966480814,0), (119739719,1828463332939,1), (119920500,13782819467903,0), 
  (120187919,5891827512814,0), (120541079,13820558097589,1), (120622619,632042232064,1), (120798119,9735664885189,0), (121289400,10072816421153,0), (121473119,13491691534564,0), 
  (123760019,1051261407439,1), (123822119,10308552825814,1), (123992219,10078049677939,1), (124132079,13625102211964,1), (124440419,129248815939,0), (124610519,13910910709939,0), 
  (124672500,903913427903,0), (124793579,8057979400714,0), (125023500,13964795637278,1), (125050619,3973086188314,1), (125523000,12611046991028,1), (125644079,6905463661339,0), 
  (125874000,11659764158528,0), (125901119,2820570448939,0), (125968500,11403649549778,0), (126724500,9354732679778,0), (127534079,9015039254464,0), (127575000,7049701201028,1), 
  (128074619,4545974128939,1), (128384579,7862523515089,1), (128692919,8378835160939,0), (128925119,3393458389564,1), (129303119,12222672533314,0), (129794400,1034666675528,0), 
  (129978119,1966534140814,1), (130153619,11070156793939,0), (130644900,12741800238653,1), (132327000,8182960202903,1), (132637079,2099944818214,1), (133115519,2385753316189,1), 
  (133177500,5877928724153,0), (133177619,11643044734564,0), (133298579,10544987048839,1), (133347719,11412541586689,1), (133555500,4853470289153,0), (133966019,1233237576814,1), 
  (134149079,9392471309464,1), (134379000,2621614412903,1), (134406000,2548438810403,0), (134406119,5307578097064,1), (134878500,1267865766653,1), (135081119,9063604746439,1), 
  (135229500,316582934153,1), (135324000,60468325403,1), (135729000,12974999329778,0), (136080000,12023716497278,0), (136889579,10349531163214,0), (136930500,9718685018528,1), 
  (137197919,10865842809064,1), (137430119,5880466037689,0), (137781000,7413653539778,0), (138401579,3629892612589,0), (138658619,13557164442064,0), (140000400,1398619014278,1), 
  (140850900,13105752577403,0), (141620519,4872760964314,0), (141682500,10851944020403,0), (142300919,3950748372814,1), (142471019,3720245224939,0), (142654079,11879478957589,1), 
  (142911000,7522454106653,0), (143734500,5290598230403,1), (143761500,5217422627903,1), (143829000,5034483621653,0), (144234000,3936849584153,1), (144585000,2985566751653,0), 
  (145435500,680535272903,0), (145530000,424420664153,1), (145935119,8367473685814,0), (146105219,8136970537939,0), (146553419,12200334717814,0), (146723519,11969831569939,0), 
  (146906579,6116900260714,0), (147163619,2032007048314,1), (147654900,8677665789278,0), (147838619,5788033697689,0), (148014119,879491308939,1), (148505400,6372634310528,1), 
  (149355900,4067602831778,1), (150187619,2604894988939,1), (150206400,1762571353028,1), (150976019,6207252873064,1), (151038119,1452379249564,0), (151656419,5285240281564,1), 
  (151826519,5054737133689,0), (151888500,11215896359153,0), (152009579,13213970866339,1), (152239500,10264613526653,0), (152266500,10191437924153,0), (152266619,9129077653939,0), 
  (152941619,12885104303314,1), (153090000,7959582047903,1), (153117000,7886406445403,0), (153589500,6605833401653,1), (153797400,6042381262403,0), (154035000,5398435960403,0), 
  (154440000,4300801922903,1), (155460719,9471462446689,0), (155908919,13534826626564,1), (156079019,13304323478689,1), (156262079,7451392169464,1), (156343619,8275041345814,1), 
  (157010400,11346649606778,0), (157194119,7122525606439,1), (157860900,9041618128028,0), (159481019,8694260521189,0), (159543119,3939386897689,0), (159853079,7255936283839,1), 
  (160161419,7772247929689,1), (160514579,1688813472589,0), (160744500,1226463781028,1), (160771619,11616085302064,0), (161451900,13321428037403,0), (161622119,10463569562689,1), 
  (162445500,10628565865403,0), (162540000,10372451256653,0), (162945000,9274817219153,0), (163296000,8323534386653,0), (163795619,12188973242689,1), (163965719,11958470094814,0), 
  (164146500,6018502907903,1), (164584019,1779166084939,1), (164767079,9938399817589,0), (164997000,3713471429153,0), (165515400,2308499861153,0), (166365900,3468382403,1), 
  (166549619,8457017515189,0), (167216400,11710601945528,1), (168358079,9742943931964,1), (168836519,10028752429939,0), (168898500,7151761909778,1), (169019579,4175821120714,0), 
  (169276500,6127303474778,0), (169516919,9106739838439,1), (169687019,8876236690564,0), (169870079,3023305381339,0), (169951619,3846954557689,0), (170100000,3895447598528,1), 
  (170802119,2694438818314,1), (171450000,236667473528,1), (171657900,13685380376153,0), (171801000,13297549682903,0), (171895500,13041435074153,1), (172300619,663815848939,0), 
  (172470719,433312701064,1), (172610579,3980365235089,0), (172651500,10992518204153,1), (172746000,10736403595403,1), (173089019,4266173733064,1), (173151119,13523465151439,0), 
  (173939519,3113657993689,1), (174122579,11272891726339,1), (174379619,7187998513939,1), (175054619,10944025163314,1), (175721400,2672452199903,1), (176863079,12229951580089,0), 
  (177403500,12125777206028,1), (177403619,7760886454564,1), (177781500,11101318771028,1), (178254000,9820745727278,1), (178375079,5510313029464,0), (178461900,9257293588028,0), 
  (178605000,8869462894778,1), (178632000,8796287292278,1), (178632119,1425419817064,1), (179104500,7515714248528,1), (179225579,4357797290089,1), (179312400,6952262109278,1), 
  (179482500,6491255813528,0), (179550000,6308316807278,0), (179955000,5210682769778,1), (180306000,4259399937278,0), (180805500,2905651291028,1), (181115579,6467372883214,0), 
  (181156500,1954368458528,1), (181656119,1998307757689,0), (182007000,13661502021653,0), (182274419,5831168789689,0), (182444519,5600665641814,0), (182627579,13759899374464,1), 
  (182857500,11356470542903,0), (186218579,13564443488839,1), (186526919,68590092814,0), (186697019,13850251986814,0), (186759119,9095378363314,0), (187609500,12489729544778,0), 
  (187817400,11926277405528,0), (187960500,11538446712278,1), (187987500,11465271109778,1), (187987619,2759911725814,1), (188055000,11282332103528,0), (188460000,10184698066028,0), 
  (188662619,6515938375189,1), (188667900,9621245926778,0), (188811000,9233415233528,0), (188905500,8977300624778,0), (190161000,5574635108528,1), (190512000,4623352276028,0), 
  (190606500,4367237667278,0), (190779419,8318176437814,1), (191362500,2318320797278,0), (191629919,7165660698439,1), (191800019,6935157550564,0), (192240119,11009498070814,0), 
  (193581900,10315451313653,1), (195202019,2325094593064,1), (195264000,5756611277903,0), (195264119,11582386011439,0), (195574079,886770355714,0), (196114500,3451579799153,1), 
  (196322400,2888127659903,0), (196465500,2500296966653,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 20326061460937, [
  (889499,13922847353531,0), (2512739,15888536604056,0), (3406860,5117359777762,0), (4485899,11028559707281,0), (4937879,14823022804706,1), (6089580,1344733820662,0), 
  (6162599,16155088364531,0), (6468660,11777687576887,0), (7863480,24620352436912,1), (8636339,22548864403181,0), (9394380,15339567798787,0), (9530460,18438015376012,1), 
  (10410120,17749278902587,1), (10925280,6058783160662,1), (12004319,19906570423856,1), (13471920,24409606701712,1), (13744080,5384604780787,0), (15347999,13534631525531,1), 
  (16533720,5848037425462,1), (18127919,1345001147606,0), (21189719,17286113584856,0), (21325799,23038986886031,0), (21471480,6580448179537,1), (23002380,22521560616787,1), 
  (24387599,13758202247906,0), (24494400,23164889703187,1), (24839579,17552665345331,1), (26025300,13884105065062,0), (26064180,3959991340537,1), (27313319,23946441383981,0), 
  (27595080,19901103777787,1), (27901379,8271880707206,1), (29125980,10620319139662,0), (29976599,14032033055156,0), (30375119,14665656745856,0), (30511199,20418530047031,1), 
  (30618000,11263648226062,0), (30656880,1339534501537,0), (31599839,15997722305681,1), (32148900,1982863587937,0), (32187899,323161628906,1), (33038399,4751248417031,1), 
  (33572999,11137745408906,1), (36950580,24838723840162,1), (37086660,2715274342012,0), (37086779,5651423868206,0), (38238480,8223433023037,0), (38617560,18656386779262,1), 
  (39769380,24164545460287,0), (40148460,9375602141137,0), (41373299,22924601865281,0), (41543280,22218267001162,0), (41679360,94817503012,1), (42559020,24627978104962,0), 
  (42831180,5602976184037,1), (43074180,12937482363037,0), (43210260,16035929940262,1), (44153219,10734971487356,1), (44362080,21544088621287,1), (44435099,13643817227156,1), 
  (47423880,2982519345037,0), (47496899,4363032589031,0), (48682620,12726736627837,1), (50213520,3445951989712,0), (50276819,17395299286481,0), (50412899,23148172587656,0), 
  (53620380,13459147381912,1), (55112400,14102476468312,1), (55151280,4178362743787,1), (56400419,24055627085606,1), (56536499,4586603311406,0), (56682180,20119475181037,0), 
  (56988479,8381066408831,1), (58174200,20762804267437,1), (58213080,10838690542912,0), (59462219,14774842447481,0), (59705100,11482019629312,0), (59743980,1557905904787,0), 
  (62125499,4860434118656,1), (62524019,5494057809356,1), (62660099,11246931110531,1), (62805780,8218233703912,1), (63748739,6826123369181,0), (64297800,8861562790312,0), 
  (65187299,20801546555906,1), (65721899,1966146472406,0), (66810539,22767235806431,1), (67398599,7092675129656,1), (69099480,6495525967162,1), (69235560,9593973544387,1), 
  (69872339,13486451168306,1), (70387380,15102132225412,1), (70460399,23033787566906,1), (71918280,5821347587287,1), (73692180,3875069128162,1), (74980080,12481675386412,1), 
  (75223080,19816181565412,0), (75359160,22914629142637,1), (76302119,1563372550856,0), (76510980,3200890748287,1), (78041880,19142003185537,1), (79300620,3664323392962,1), 
  (79645799,20413330727906,0), (80831520,19605435830212,0), (82362420,10324651192087,0), (82425719,8223700349981,1), (85623599,4695789013031,1), (86075579,8490252110456,1), 
  (88549319,14884028149106,0), (88831080,1776277308037,0), (89137379,24431364547706,0), (89774039,16216093708931,0), (90323100,2419606394437,1), (90361980,17717389745287,0), 
  (91212599,4969619820281,1), (91854000,18360718831687,1), (91892880,8436605107162,1), (92835839,6935309070806,1), (93384900,9079934193562,1), (93423780,24377717544412,0), 
  (94672919,21544355948231,1), (94808999,2075332174031,1), (95897639,22876421508056,1), (97870799,18016444611281,1), (100397999,2349162981281,0), (101384460,16472672746762,1), 
  (102021239,4314852231806,0), (102609299,13862188630406,0), (102915360,7191888108637,1), (104446260,23133000545887,1), (105598080,3419262151537,1), (105671099,4581403992281,0), 
  (105841080,10753768330537,0), (106856820,13163479434337,0), (107508060,4571431269637,1), (108387720,3882694796212,1), (108451019,17613670689731,1), (108659880,10079589950662,0), 
  (108732899,20522516429531,0), (109918620,19823807233462,0), (110190780,798805312537,1), (111449520,10543022595337,1), (111721680,16739917749787,1), (111794699,11241731791406,1), 
  (112980420,1262237957212,0), (114710699,4804974714656,0), (114856499,1960947153281,0), (117636419,14993213850731,1), (119410200,2637977797687,0), (120299699,5078805521906,1), 
  (120979980,8654976510412,1), (122472000,9298305596812,0), (123760019,21653541649856,0), (123896099,2184517875656,0), (124041780,15315304309537,0), (124984739,22985607209681,1), 
  (125533800,15958633395937,0), (125572680,6034519671412,1), (126423299,11739133321031,1), (126821819,12372757011731,1), (126957899,18125630312906,1), (127064700,6677848757812,1), 
  (130471679,12639308772206,1), (131108339,4424037933431,0), (131696399,13971374332031,0), (133397280,20252924371912,1), (134170139,20365150370681,0), (134758199,4690589693906,0), 
  (134928180,10972139733787,0), (135608699,9118676482031,1), (136216080,19578745992037,1), (136459080,1691355095662,0), (136595160,4789802672887,0), (137231939,11084365732556,0), 
  (137746980,10297961353912,1), (137989980,17632467532912,0), (138126060,20730915110137,1), (139005720,20042178636712,0), (140536620,10761393998587,1), (140599919,8442071753231,1), 
  (140881799,11350917493031,0), (141051780,24292795332037,1), (143661719,24383184190481,1), (145129320,8140937159587,1), (146723519,15102399552356,0), (146859599,20855272853531,0), 
  (147005399,18011245292156,0), (149785319,5821614914231,1), (149921399,11574488215406,0), (151559100,9516677000062,1), (153128880,15533675712787,0), (154071839,23094792911306,0), 
  (154620900,16177004799187,0), (155510399,11848319022656,0), (156151800,6896220161062,0), (156496979,22029279111956,1), (157721580,12913218873787,0), (158572199,2567534384531,0), 
  (159106799,8954031376406,0), (159213600,13556547960187,0), (159252480,3632434235662,1), (159558779,12748494473831,0), (160744500,4275763322062,1), (160783499,14080560033656,1), 
  (161633999,18508646821781,0), (162168599,24895143813656,1), (162620579,3467709835706,1), (163845299,4799775395531,1), (164151360,14288958714262,1), (164695799,9227862183656,1), 
  (166834080,10516332757162,1), (167077080,17850838936162,1), (168744060,11668501875262,1), (171154620,1698980763712,1), (171426780,7895875918162,1), (172748819,24492369892106,0), 
  (172957680,23836988355412,0), (173200680,5949597459037,1), (174216420,8359308562837,0), (174488580,14556203717287,1), (175810619,15211585253981,0), (176092499,18120430993781,0), 
  (177278220,15019636361962,0), (178809120,5738851723837,0), (178872419,5930800615856,1), (179008499,11683673917031,0), (179154299,8839646355656,1), (181934219,21871913053106,1), 
  (182070299,2402889278906,1), (182522279,6197352376331,1), (183746880,6471262477912,0), (184597499,11957504724281,1), (184996019,12591128414981,1), (185132099,18344001716156,1), 
  (185277780,22412374915162,0), (186220739,13923193974806,0), (186769800,23055704001562,1), (186808680,13131590277037,0), (188193899,9063217078031,0), (189282539,4642409336681,1), 
  (189831600,4494134725312,1), (190721099,18617832523406,1), (191119619,19251456214106,1), (191362500,20435247162562,0), (191707679,3576895537331,1), (192344339,20583521773931,1), 
  (192893400,11154462524437,0), (192932399,4908961097156,0), (193782899,9337047885281,1), (194317499,15723544877156,0), (195406139,11302737135806,1), (196300260,21167657916637,0), 
  (197831279,10237223336456,0), (198467939,2021952497681,0), (199055999,11569288896281,0), (200756880,15448753500412,1), (201529739,17963064934931,0), (202044780,24055359758662,1), 
  (202117799,2288504258156,1), (206637480,21434902919662,0), (207896220,5957223127087,0), (208168380,12154118281537,1), (210958020,12617550926212,0), (211021319,21981098754731,0), 
  (215856900,23274075404812,0), (215895780,13349961680287,1), (217732979,12966865877081,1), (218369639,4751595038306,0), (220206719,19360641915731,0), (220488480,10729504841287,0), 
  (222019380,1448720203162,0), (223268519,10079857277606,1), (223511400,2092049289562,1), (223856579,19627193676206,0), (225931799,165448948781,1), (226466399,6551945940656,1), 
  (228143099,11678474597906,0), (229528199,22493058377906,1), (230616839,18072250636556,1), (231374880,6386340265537,1), (232055399,6825776747906,1), (232905780,22327452702787,0), 
  (234193680,5712161885662,1), (234266699,18338802397031,0), (235452420,15456379168462,0), (236103660,6864331003762,1), (236983320,6175594530337,1), (237498480,19706995863787,1), 
  (238514220,22116706967587,0), (238786380,3091705046662,1), (241576020,3555137691337,0), (243170219,12809499818231,0), (243452099,15718345558031,0), (246232019,3528715180106,1), 
  (246820079,13076051578706,0), (248005800,4930877531812,1), (248044680,20228660882662,1), (248895299,18836203926656,0), (249429899,803843156,0), (250518539,20801893177181,0), 
  (251957099,9555419288531,1), (252355619,10189042979231,1), (252491699,15941916280406,0), (252598500,2310420692812,1), (254168280,8327419405537,1), (255417419,908258341106,1), 
  (255553499,6661131642281,1), (257191200,24911860929187,1), (258080699,16215747087656,0), (258615299,22602244079531,0), (259067279,1174810101581,0), (259703939,18181436338181,1), 
  (261142499,6934962449531,0), (261677099,13321459441406,1), (261992880,22545824106037,1), (262129079,17115922538831,1), (262765739,8900651700056,1), (263280780,5930533288912,0), 
  (263353799,18447988098656,0), (263523780,13265039467912,1), (263659860,16363487045137,0), (264204299,22876074886781,0), (264811680,21871645726162,0), (265054680,3984254829787,0), 
  (265190760,7082702407012,1), (266342580,12590861088037,1), (266415599,9167203460531,0), (266585580,19925367267037,1), (267873480,3310076449912,0), (268116480,10644582628912,0), 
  (269404380,19251188887162,1), (269477399,25108315897781,1), (270663120,3773509094587,1), (270935280,9970404249037,1), (275319119,3637900881731,0), (275455199,9390774182906,0), 
  (278380919,19579013318981,0), (278662680,11166247647787,1), (280154700,11809576734187,1), (281044199,9664604990156,1), (281724480,17826575446912,0), (282667439,11630294240681,1), 
  (283216500,18469904533312,0), (283255380,8545790808787,0), (284105999,383820352031,1), (284747400,9189119895187,1), (285092579,10564780441331,0), (286278300,25130232332437,1), 
  (287848080,5925333969787,0), (288154379,1283995803206,1), (289340100,6568663056187,1), (290764199,13430645143031,1), (293291399,22985260588406,1), (294277979,7944323602331,0), 
  (294914639,24950949838931,1), (295502699,9276389162156,0), (295672680,20143738670287,1), (296353199,13704475950281,0), (297203580,10862954032162,0), (297976439,15670165200806,1), 
  (298734480,1582169394037,0), (299750220,3991880497837,0), (300401460,20621729408512,0), (301281120,19932992935087,1), (301344419,13027871221481,1), (301553280,907991014162,0), 
  (301626299,15936716961281,0), (301796280,8242497193162,0), (303084180,16849103451412,0), (304342920,1371423658837,0), (304688099,6655932323156,1), (307604099,219175246406,0), 
  (307749899,22597044760406,1), (310811580,18044946850162,1), (313591619,1126629744356,1), (313727699,6879503045531,0), (313834500,9407491298437,1), (313873380,24705274649287,0), 
  (314816339,2458695304181,1), (315365400,126706660312,0), (315404280,15424490011162,0), (316254899,16434118490906,0), (316653419,17067742181606,1), (316896300,16067819097562,0), 
  (317241479,1393181504831,1), (318466080,22084817810287,0), (319316699,7153333852781,1), (319715219,7786957543481,0), (319851299,13539830844656,0), (320939939,9119023103306,0), 
  (321489000,13447362258562,0), (321527999,18666359501906,0), (322378499,23094446290031,0), (322913099,4259046206531,1), (323365079,8053509303956,1), (324589799,9385574863781,1), 
  (324895860,23460557650762,0), (326426760,14179773012637,0), (327063539,15779350902431,1), (327578580,19687931693662,1), (327957660,4898988374512,0), (329352480,17741653234537,1), 
  (330640380,1126362417412,1), (330713399,16045902662906,0), (330883380,8460868596412,0), (331019460,11559316173637,0), (331899120,10870579700212,0), (333702180,7786690216537,0), 
  (333775199,6765118024781,1), (335233080,23727802653787,0), (336491820,8250122861212,1), (336555119,19797384722231,0), (336836999,22706230462031,1), (338022720,24191235298462,0), 
  (339616919,10516600084106,0), (342678719,1235815445981,0), (343266779,10783151844581,0), (344452500,345078063562,1), (345740519,17176927883231,0), (345876599,22929801184406,0), 
  (345983400,16286190500812,1), (346965239,18508993443056,0), (347514300,7005405862687,0), (348938399,13649016546281,0), (349045200,22946518299937,1), (349084080,13022404575412,0), 
  (349390379,17443479643706,0), (350027039,9228208804931,1), (350576100,13665733661812,0), (351465599,23203631991656,0), (352107000,4384949023687,0), (352145880,19682732374537,1), 
  (352452179,8162695005581,0), (353637900,20326061460937,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (25221897075375, 22529324933347, [
  (850500,22978199484472,0), (2483579,17558973852536,1), (8607179,24219301651661,1), (11668979,14938517013536,1), (18983279,2576269240661,0), (20854379,12318060174536,0), 
  (26025300,16087368537472,0), (29087100,22747696336597,1), (36061200,11295329410597,1), (40756079,15047702715161,1), (43817879,5766918077036,1), (49941479,12427245876161,0), 
  (51132179,18626567379536,1), (56643300,7024955302597,0), (59705100,13685283101722,1), (63379379,6725325902411,1), (63617400,20794485451972,0), (64297800,11064826262722,1), 
  (69741000,8893243974847,1), (71271900,24834356412097,0), (72904979,5876103778661,0), (75966779,21817216215911,1), (85152179,19196759376911,1), (89404679,16115296242161,1), 
  (90323100,4622869866847,1), (92466479,6834511604036,1), (93384900,11283197665972,1), (96446700,17943525465097,1), (103420800,6491158539097,1), (105053879,21926401917536,0), 
  (108115679,12645617279411,1), (111177479,3364832641286,1), (112368179,9564154144661,1), (115429979,283369506536,0), (117301079,10025160440411,0), (118491779,16224481943786,1), 
  (124002900,2220784431097,1), (124615379,22884809742911,0), (127064700,8881112230222,0), (127915200,9329986781347,1), (128595600,24822224667472,1), (129446100,49202143222,1), 
  (131079179,6094475181911,1), (132507900,6709529942347,0), (134038800,22650642379597,1), (137202779,12754802981036,0), (140264579,3474018342911,0), (143326379,19415130780161,1), 
  (144517079,392555208161,1), (153702479,22993995444536,0), (154620900,18380268271597,0), (156151800,9099483633472,1), (156764279,13713210806411,0), (157682700,25040596070722,0), 
  (160064100,16208685983722,1), (163125900,22869013782847,1), (163228079,22144773320786,0), (167718600,20248556943847,1), (169351679,3583204044536,0), (172413479,19524316481786,0), 
  (175475279,10243531843661,0), (176665979,16442853347036,0), (181598879,16903859642786,0), (183708000,18598639674847,1), (185238900,9317855036722,0), (186769800,37070398597,0), 
  (188300700,15978182835847,0), (189831600,6697398197722,1), (191974979,20482724307161,1), (192213000,23087385186097,0), (193743900,13806600547972,1), (198336600,11186143708972,1), 
  (198438779,3692389746161,1), (204562379,10352717545286,1), (207624179,1071932907161,1), (210685979,17013045344411,0), (213747779,7732260706286,1), (215856900,255441801847,0), 
  (218000279,4650797571536,0), (218918700,6915769600972,1), (220449600,22856882038222,0), (221062079,20591910008786,0), (221980500,13576097400097,0), (223511400,4295312761972,1), 
  (224123879,11311125370661,0), (224361900,4744187313097,0), (228954600,2123730474097,1), (236711279,1181118608786,1), (239773079,17122231046036,0), (245896679,23782558845161,1), 
  (247087379,4759983273161,0), (251067600,13794468803347,0), (252598500,4513684165222,1), (255660300,11174011964347,0), (257191200,1893227326222,0), (259572600,18283214314597,1), 
  (261103500,9002429676472,0), (262736579,10571088948536,1), (268860179,17231416747661,1), (271921979,7950632109536,1), (273112679,14149953612911,1), (274983779,23891744546786,0), 
  (278045579,14610959908661,0), (280154700,14012840206597,0), (283216500,20673168005722,1), (284747400,11392383367597,1), (286278300,2111598729472,0), (288421679,18189824573036,1), 
  (289340100,8771926528597,1), (291823679,10680274650161,0), (293252400,15881128878847,0), (294783300,6600344240722,0), (297947279,17340602449286,0), (305261579,4978354676411,0), 
  (312303600,20891539408972,0), (313834500,11610754770847,0), (314446979,2357897837411,1), (315365400,2329970132722,1), (316896300,18271082569972,1), (318427200,8990297931847,0), 
  (321489000,15650625730972,1), (327034379,17449788150911,1), (328463100,4198258804972,1), (330096179,8169003512786,1), (336219779,14829331311911,0), (339281579,5548546673786,1), 
  (346595879,18408195976286,0), (349045200,25149781772347,1), (352107000,6588212496097,0), (353637900,22529324933347,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (42036495125625, 19331269511933, [
  (558900,17374592414558,1), (559019,16457608932454,0), (1069319,20133527553829,1), (1288019,9698494069954,0), (3960900,38362510615808,0), (7654500,3499342776308,1), 
  (8723819,33235811748829,0), (9472140,8467465510883,0), (10035900,9783586492058,0), (11494019,41180371371829,0), (11615400,22530583880183,0), (13826819,27958502836954,0), 
  (15867900,27747234068933,0), (15868019,625682196829,0), (16597019,35903062459954,1), (17398800,7766250671558,0), (18419519,19005275303704,1), (19148519,12246160441204,1), 
  (22963500,13871984430683,1), (23522400,11915307333308,1), (23522519,13727966391829,0), (26803019,25348444636204,0), (26924400,32903225534558,1), (30734640,34550716454633,1), 
  (31176900,38119875723308,1), (31687319,30506169208204,0), (31906019,20071135724329,0), (33728519,3173348568079,0), (34457519,38450728831204,1), (36741600,2189114356808,0), 
  (38272500,24244626085058,1), (38831400,22287948987683,1), (39341819,1571958277579,0), (39560519,33173419919329,1), (40090140,29212748819633,0), (40362300,2306965590308,1), 
  (40653900,30528869800808,1), (44444819,38331144491329,0), (45927000,8412699349433,1), (46043640,2886862983383,1), (46486019,10998323851204,1), (46996319,14674242472579,1), 
  (47215019,4239208988704,1), (48016800,28511533980308,1), (48308400,14696943065183,1), (49887900,27443940453308,0), (53581500,34617267739433,1), (53698140,29091431373383,0), 
  (54140519,24100608046204,1), (54650819,27776526667579,0), (54869519,17341493183704,1), (57542400,11612013717683,1), (59705100,38766324401183,1), (61352640,13259504637758,0), 
  (62305319,40878810862579,1), (63325800,38884175634683,1), (63617400,25069584719558,0), (65196900,37816582107683,1), (67408319,35601501950704,1), (68890500,2953414268183,1), 
  (69007140,39464073027758,1), (69449519,8268681310579,1), (69959819,11944599931954,1), (70178519,1509566448079,1), (70708140,7921537002758,1), (70980300,23052248899058,1), 
  (72001019,26648274417454,0), (75014100,7102470929933,0), (75062819,6667291020079,0), (77103900,27201305560808,1), (78926400,35442226373933,1), (82668600,33307039319933,1), 
  (84316140,7800219556508,0), (84758519,34473249700579,1), (85268819,38149168321954,0), (86580900,19610299638308,0), (88039019,4057232819329,0), (90323100,17475112584308,0), 
  (91854000,39530624312558,0), (93142019,40816419033079,0), (93671640,2462251921508,1), (94235400,3778372902683,1), (95693519,17159517014329,0), (95814900,16525370290808,1), 
  (97977600,1643185848683,1), (99508500,23698697576933,0), (99625140,18172861210883,0), (101326140,28666820311508,0), (101889900,29982941292683,1), (103469400,693443555183,0), 
  (105680819,17039932674454,1), (107163000,7866770841308,0), (107722019,31743607159954,0), (108232319,35419525781329,1), (108980640,12834893575883,0), (109544400,14151014557058,1), 
  (113335319,30142216869454,0), (115376519,2809396229329,0), (115886819,6485314850704,1), (116105519,38086776492454,1), (116907300,12133678736558,1), (117198900,40355582947058,0), 
  (117928019,21188989336204,1), (118657019,14429874473704,1), (118778400,11066085209558,0), (120989819,1208005938829,0), (122588640,12713576129633,0), (123030900,16282735398308,0), 
  (123031019,15911680424329,1), (123760019,9152565561829,0), (124561800,38338247126558,0), (124853400,24523656211433,1), (125582519,34291273531204,0), (126311519,27532158668704,1), 
  (128595600,22388469157433,0), (130685400,450808662683,0), (130685519,29013964619329,0), (131195819,32689883240704,0), (131414519,22254849756829,1), (132216300,22506320390933,1), 
  (133966019,40634442863704,1), (136250100,6556542421808,0), (139598640,33580176884633,1), (140891519,18459346795579,0), (141620519,11700231933079,1), (143904600,32761110811808,0), 
  (143953319,40514858523829,0), (145552140,7254291048383,1), (145994400,10823450317058,1), (145994519,13182037883704,1), (146504819,16857956505079,1), (147253140,17748250149008,1), 
  (147525300,32878962045308,1), (149396400,31811368518308,0), (153090000,38984695804433,0), (153206640,33458859438383,1), (153649019,26284322078704,0), (154159319,29960240700079,0), 
  (154378019,19525207216204,0), (156200519,2627420059954,0), (156929519,37904800323079,0), (161303400,21196091971433,1), (161303519,39386606273704,1), (161813819,1026029769454,1), 
  (162032519,32627491411204,0), (164705400,147515047058,0), (166868100,27301825730558,0), (168399000,7320842333183,1), (168957900,5364165235808,1), (169468319,14128313964454,1), 
  (169687019,3693280480579,1), (170216640,12288965067758,0), (170488800,27419676964058,0), (170780400,13605086048933,1), (172238519,22072873587454,1), (174571319,8851005052579,1), 
  (176053500,33525410723183,0), (176170140,27999574357133,0), (176612519,23554679538079,0), (177341519,16795564675579,1), (178434900,39809654438933,0), (179164019,41934272644954,1), 
  (179893019,35175157782454,1), (183708000,17693483987558,1), (183824640,12167647621508,1), (184267019,36656963733079,0), (184996019,29897848870579,1), (187547519,6240946851829,1), 
  (189831600,21842540649308,0), (191479140,38372216011508,1), (191921519,7722752802454,0), (192431819,11398671423829,0), (192650519,963637939954,0), (195323400,20892798355808,1), 
  (199133640,22540289275883,0), (199575900,26109448544558,0), (199576019,20825036997454,1), (200086319,24500955618829,0), (200305019,14065922134954,0), (200834640,33034248376508,0), 
  (201106800,6128465147183,0), (202127519,39204630104329,1), (202977900,5060871620183,1), (205189319,19223646706954,1), (206671500,12234198906308,1), (207230519,33927321192454,1), 
  (207959519,27168206329954,0), (209052900,18518442622058,1), (209782019,10270419173704,0), (210511019,3511304311204,1), (210632400,31265440010183,0), (212795100,16383255568058,1), 
  (214442640,32912930930258,1), (215614019,40270490524954,0), (216415800,16501106801558,1), (220498319,3391719971329,0), (221980500,22606840560683,1), (222539400,20650163463308,1), 
  (223049819,21771313078204,1), (223268519,11336279594329,1), (223798140,27574963295258,1), (224361900,28891084276433,1), (225091019,36474987563704,0), (225820019,29715872701204,1), 
  (229751640,1249077459008,1), (230193900,4818236727683,0), (230194019,31197678651829,0), (230923019,24438563789329,0), (231452640,11743036559633,0), (232745519,7540776633079,1), 
  (235807319,29596288361329,1), (237289500,32979482215058,0), (237406140,27453645849008,0), (237848519,2263467721204,0), (238577519,37540847984329,1), (239379300,11041821720308,0), 
  (239670900,39263725930808,0), (241250400,9974228193308,0), (245502900,15190878382058,1), (245503019,15365751916204,0), (246013319,19041670537579,0), (246232019,8606637053704,1), 
  (248904900,36178796583308,0), (251067600,21296612141183,1), (253157400,41395446772058,0), (253157519,28468036111204,1), (254688300,21414463374683,0), (254979900,7599872459558,0), 
  (256438019,40088514355579,0), (260253000,27520197133808,0), (260369640,21994360767758,1), (260812019,41570320306204,0), (261322319,3209743801954,0), (261541019,34811205443704,0), 
  (262070640,32488319868383,1), (262342800,5582536639058,1), (263363519,17913418287454,1), (264213900,4514943112058,0), (266376600,31669253795558,1), (267907500,11688270398183,1), 
  (269195519,5876994513079,1), (269997300,31787105029058,1), (271018019,31015702482454,0), (271747019,24256587619954,1), (271868400,30719511502058,1), (274031100,15837327059933,1), 
  (275562000,37892838788183,0), (275678640,32367002422133,1), (276121019,25738393570579,1), (276631319,29414312191954,1), (276850019,18979278708079,0), (278672519,2081491551829,0), 
  (281734319,24137003280079,0), (283216500,22060912052558,1), (283333140,16535075686508,0), (283775400,20104234955183,1), (283775519,38840677765579,1), (284285819,480101261329,1), 
  (284504519,32081562903079,1), (285597900,28345155768308,1), (287056019,8424660884329,0), (289340100,26209968714308,0), (289388819,37239287475079,0), (290987640,703148950883,1), 
  (291429900,4272308219558,0), (291430019,9906466834954,0), (291940319,13582385456329,0), (292159019,3147351972454,1), (292960800,26327819947808,1), (294831900,25260226420808,0), 
  (296994600,10378041978683,1), (298525500,32433553706933,1), (298642140,26907717340883,1), (299084519,23008751029954,1), (299594819,26684669651329,0), (300343140,37401676441508,1), 
  (300906900,38717797422683,1), (302365019,34629229274329,1), (306180000,16601626971308,1), (306296640,11075790605258,1), (306739019,36111035224954,1), (307468019,29351920362454,0), 
  (309290519,12454133206204,1), (313834500,769700235683,0), (313951140,37280358995258,1), (314393400,40849518263933,1), (314903819,10852742915704,0), (315122519,417709431829,1), 
  (315924300,20868534866558,0), (317795400,19800941339558,0), (321489000,26974268625683,1), (322048019,20279108489329,0), (322777019,13519993626829,1), (323306640,31942391360258,1), 
  (323578800,5036608130933,0), (323870400,33258512341433,0), (324599519,38658701596204,0), (327612600,31123325287433,1), (327661319,18677718198829,0), (329143500,11142341890058,0), 
  (329702519,33381392684329,0), (330431519,26622277821829,1), (330961140,16110464624633,1), (331524900,17426585605808,1), (332983019,2965375803079,1), (333104400,30173582993933,1), 
  (336798000,37346910280058,0), (336914640,31821073914008,1), (337356900,35390233182683,1), (338887800,15409249785308,1), (339179400,1594658870183,1), (340637519,16067659998079,0), 
  (342921600,41495966941808,0), (342970319,2845791463204,1), (344452500,21514983544433,0), (344569140,15989147178383,0), (345011400,19558306447058,1), (346542300,41613818175308,1), 
  (348413400,40546224648308,0), (352107000,5683056808808,0), (352223640,157220442758,0), (352665900,3726379711433,1), (352666019,30651750143704,0), (354488400,11967300524558,1), 
  (355217519,6994848124954,1), (356067900,24714297912683,1), (359761500,31887625198808,1), (359878140,26361788832758,1), (360320519,1717539213079,1), (361049519,36994919476204,0), 
  (365885100,36036681860558,1), (367416000,16055698463183,1), (367974900,14099021365808,1), (367975019,14819823408079,1), (368485319,18495742029454,1), (368704019,8060708545579,0), 
  (369797400,22339942178933,0), (370526519,33199416514954,1), (373588319,13218433117579,1), (375629400,40303589755808,1), (375629519,27922107603079,0), (376139819,31598026224454,0), 
  (376358519,21162992740579,0), (377451900,6508015443308,0), (378181019,4265205584329,1), (383284019,41024391798079,0), (383794319,2663815293829,0), (384013019,34265276935579,1), 
  (385106400,32712583833308,0), (386564519,10608374916829,1), (390938519,12090180867454,0), (392760900,16880657097683,0), (394219019,23710659111829,1), (398593019,25192465062454,0), 
  (399322019,18433350199954,0), (401873519,36812943306829,1), (401994900,13795727750183,0), (404157600,40950038433683,1), (405688500,20969055036308,0), (405805140,15443218670258,0), 
  (406247400,19012377938933,0), (406757819,41970667878829,0), (406976519,31535634394954,0), (408799019,14637847238704,0), (409528019,7878732376204,0), (411812100,25118111698058,1), 
  (413901900,3180451203308,1), (415432800,25235962931558,0), (415724400,11421372016433,1), (416453519,27740131433704,1), (417182519,20981016571204,0), (419466600,9286184962433,0), 
  (421114140,25815860324633,1), (421556519,22462822521829,1), (422066819,26138741143204,1), (422285519,15703707659329,1), (423378900,37625940406433,0), (424108019,40842415628704,0), 
  (424837019,34083300766204,0), (427121100,35490753352433,0), (428652000,15509769955058,1), (428768640,9983933589008,0), (429210900,13553092857683,1), (429211019,35565106716829,0), 
  (429721319,39241025338204,1), (430469640,20477892689633,1), (432491519,5149089835579,0), (436306500,41714338345058,0), (436423140,36188501979008,0), (436865400,39757661247683,1), 
  (436865519,6630895786204,1), (440267400,18709084323308,0), (443961000,25882411609433,1), (444077640,20356575243383,0), (444519900,23925734512058,1), (444520019,19733179981204,0), 
  (445030319,23409098602579,0), (445249019,12974065118704,1), (446050800,3944751114683,0), (447071519,38112773088079,1), (447800519,31353658225579,1), (451732140,4524648507758,1), 
  (452174519,32835464176204,1), (452903519,26076349313704,0), (453705300,30149319504683,1), (455576400,29081725977683,0), (457739100,14199541535558,1), (459386640,30729216897758,1), 
  (459828900,34298376166433,1), (459829019,3901253245579,0), (460558019,39178633508704,1), (461087640,41223175998383,1), (462380519,22280846352454,0), (463109519,15521731489954,0), 
  (465393600,40404109925558,1), (468212519,10244422578079,0), (470035019,35383130547454,0), (470764019,28624015684954,0), (473096819,15402147150079,0), (475137900,2634522695183,0), 
  (475648319,33781740256954,0), (475867019,23346706773079,1), (476396640,9559322527133,0), (476960400,10875443508308,1), (480702600,8740256454308,1), (480751319,28504431345079,1), 
  (482233500,30795768182558,1), (482792400,28839091085183,0), (482792519,1171610704954,1), (483302819,4847529326329,1), (483521519,36448990968079,1), (484323300,8858107687808,1), 
  (484614900,37080011898308,1), (488357100,34944824844308,1), (489888000,14963841446933,1), (490004640,9438005080883,1), (490446900,13007164349558,0), (490447019,14273894899954,1), 
  (490957319,17949813521329,0), (491176019,7514780037454,0), (492269400,21248085162683,0), (492998519,32653488006829,0), (493848900,33995082550808,0), (497542500,41168409836933,0), 
  (498101400,39211732739558,0), (498611819,31052097716329,0), (498830519,20617064232454,1), (499923900,5416158427058,0), (500653019,3719277076204,1), (501382019,38996657339329,1), 
  (503666100,3280971373058,0), (503714819,25774788804454,0), (505197000,25336483101308,1), (505313640,19810646735258,0), (505755900,23379806003933,0), (505756019,40478463289954,0), 
  (506266319,2117886785704,0), (506485019,33719348427454,0), (509157900,2331229079558,0), (511320600,29485539763058,1), (512968140,3978719999633,0), (513410519,11544252359329,0), 
  (513920819,15220170980704,1), (514139519,4785137496829,0), (514669140,14472679100258,0), (515232900,15788800081433,1), (515962019,29923845466204,0), (516691019,23164730603704,0), 
  (518975100,13653613027433,0), (520506000,35709124755683,0), (522323640,40677247490258,1), (522887400,41993368471433,0), (524345519,36267014798704,0), (524466900,12703870733933,0), 
  (528160500,19877198020058,0), (528277140,14351361654008,1), (528719400,17920520922683,0), (529229819,41424739370704,0), (529448519,30989705886829,0), (535815000,4045271284433,1), 
  (536373900,2088594187058,1), (536374019,8814609818704,0), (537103019,2055494956204,1), (538925519,27194202925579,0), (539654519,20435088063079,0), (541987319,7213219528204,0), 
  (544028400,28293162577058,1), (544028519,21916894013704,0), (544757519,15157779151204,1), (545559300,8312179179683,0), (545850900,36534083390183,1), (547430400,7244585652683,0), 
  (551124000,14417912938808,1), (551240640,8892076572758,1), (552412019,28260063346204,1), (554234519,11362276189954,0), (554963519,4603161327454,0), (558895140,35096644962758,1), 
  (559337400,38665804231433,1), (560066519,41362347541204,0), (561159900,4870229918933,1), (562739400,17617227307058,0), (564902100,2735042864933,1), (566549640,19264718227133,0), 
  (566992019,19187251473079,0), (567721019,12428136610579,1), (568250640,29758677327758,1), (569543519,37566844579954,1), (570393900,1785300571433,0), (572556600,28939611254933,1), 
  (572605319,17585861182579,1), (574087500,8958627857558,0), (574646400,7001950760183,1), (574646519,32289535668079,0), (575156819,35965454289454,1), (575375519,25530420805579,0), 
  (576468900,15242871573308,1), (577927019,1873518786829,1), (580211100,13107684519308,1), (580259819,30688145377579,0), (581742000,35163196247558,1), (582811319,7031243358829,0), 
  (583030019,38632705000579,0), (583559640,40131318982133,1), (583831800,13225535752808,0), (584123400,41447439963308,1), (585581519,14975802981829,1), (589396500,19331269511933,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (54970801318125, 47550841007266, [
  (4584719,9061507861358,1), (5378519,6322222139108,0), (8553719,50335880568233,0), (8942519,9729331517858,1), (10206000,32082866610391,0), (12749519,35856798893483,1), 
  (14045519,47090438907233,0), (14612519,45133806248483,1), (16151400,4137770595016,1), (17807040,11034636307291,0), (19148519,29480744978483,0), (20687519,8463941670983,0), 
  (24996719,48564334782608,0), (25790519,45825049060358,0), (26357400,43640597516266,1), (28463400,34340926462516,0), (28965719,34867906171358,0), (30893400,48981675855016,0), 
  (30893519,28215355131608,0), (34068719,17258212242608,0), (34457519,31622464510358,1), (35024519,29665831851608,1), (36741600,13854453705766,0), (45408719,33096360385733,0), 
  (46202519,30357074663483,1), (46947600,53357280627016,0), (49377719,19399931774483,0), (53573519,4920850099733,0), (54869519,16154490113483,1), (59972519,53515597502858,1), 
  (71672040,5746439932291,1), (71717519,52250207655983,1), (73940040,8416979101666,1), (74892719,41293064766983,0), (76775040,25497853392916,0), (79043040,28168392562291,1), 
  (79088519,26813983092233,1), (79493400,11971855796266,0), (81878040,45249266853541,0), (81923400,26612605188766,1), (92874600,11236796500141,0), (95693519,40189342637858,0), 
  (99500519,11346008695358,1), (100796519,22579648709108,0), (106644719,41663238513233,0), (112266000,42315526596016,0), (115716719,10357115973233,0), (117369000,7096138738516,0), 
  (119912519,50848835616608,0), (121208519,7111674312233,1), (122472000,26847552199141,0), (126311519,44472781701608,1), (127850400,39462922380016,0), (128417400,53873257501891,1), 
  (130073040,5799321896041,0), (132953400,4243534522516,0), (133520400,18653869644391,1), (135176040,25550735356666,1), (138011040,42631609647916,0), (138056519,43207391854733,0), 
  (140324519,35380861219733,1), (140729400,29105612051266,1), (141620519,46614501233483,0), (142187519,44657868574733,0), (143904600,43838527152016,1), (145832400,48857025511891,0), 
  (146723519,29004807304733,0), (147241800,15570851157766,0), (152344800,35322264618391,0), (152571719,48088397108858,0), (153365519,45349111386608,1), (154110600,28370552755141,0), 
  (162032519,31146526836608,0), (163296000,19946455929766,1), (167135519,13536832907858,1), (167702519,11580200249108,1), (168399000,39697869390391,0), (172983719,32620422711983,1), 
  (173502000,4478481532891,0), (178880519,12271443060983,0), (181103040,38401052547916,1), (182055719,1314300171983,1), (186206040,3181664690416,0), (186656400,41955929242516,1), 
  (187547519,53039659829108,1), (188114519,51083027170358,0), (189086400,1625877316891,1), (191759400,6736541385016,0), (193395719,17152448315108,1), (194189519,14413162592858,1), 
  (198271800,48172581809641,1), (200037600,41220869946391,1), (202467719,40817127093233,1), (206663519,26338045418483,1), (207959519,37571685432233,1), (208526519,35615052773483,1), 
  (214601519,53915989514108,0), (223268519,39713404964108,1), (228371519,22103711035358,0), (228938519,20147078376608,1), (229635000,1860824327266,0), (230477400,9135116169391,1), 
  (233474519,4494017106608,0), (235013519,38448015117233,1), (235580400,28886529630016,0), (237236040,35783395342291,1), (239322719,23577606910733,1), (240116400,34227607968766,0), 
  (240116519,20838321188483,1), (242339040,564007484791,1), (242789400,39338272036891,0), (245219400,53979021429391,0), (247442040,20315420945416,1), (247487519,50372897942858,0), 
  (247892400,4118884179391,1), (248783519,6635736638483,1), (249350519,4679103979733,0), (251067600,18851799280141,1), (256170600,38603212740766,0), (259507800,10335536746516,0), 
  (260528519,5370346791608,1), (261273600,3383824883266,0), (263703719,49384005220733,1), (264610800,30086950207141,1), (265631519,42731454180983,0), (268806719,31774311291983,0), 
  (269195519,46138563559733,0), (273002519,17295229617233,1), (274298519,28528869630983,0), (280146719,47612459435108,0), (280940519,44873173712858,0), (285998040,10743785506666,0), 
  (286043400,47077925160016,0), (286043519,27263479784108,0), (288266040,13414324676041,1), (289607519,30670589162858,0), (291101040,30495198967291,1), (291713400,26268872424391,0), 
  (293369040,33165738136666,0), (293819400,16969201370641,1), (294710519,13060895234108,1), (295277519,11104262575358,0), (298922400,36720614831266,0), (300558719,32144485038233,1), 
  (301352519,29405199315983,0), (305434800,23185853937766,0), (306455519,11795505387233,1), (307200600,16234142074516,1), (309630719,838362498233,1), (310019519,15202614765983,0), 
  (310537800,42937267398391,1), (312303600,35985555535141,0), (315122519,52563722155358,0), (321489000,27561458709766,0), (326073719,54037618030733,1), (326867519,51298332308483,1), 
  (330431519,54705441687233,0), (331695000,12093484312891,0), (334238519,25862107744733,0), (336798000,31844897773516,0), (337073400,24708854493766,1), (339296040,46016055327916,1), 
  (340637519,19486053829733,0), (342131040,8126128301041,0), (342176400,44460267954391,0), (342176519,53440051840358,0), (344399040,10796667470416,1), (347279400,9240880096891,0), 
  (347279519,35830357911608,0), (347846400,23651215218766,1), (349502040,30548080931041,1), (349952400,14351544165016,0), (356513519,19671140702858,1), (358230600,48835872726391,0), 
  (360158400,53854371086266,0), (361049519,4018079432858,1), (361616519,2061446774108,0), (368436600,33367898329516,0), (371773800,5100222335266,0), (375062519,49896960269108,1), 
  (375969719,46766348015108,0), (376358519,6159798964733,1), (381461519,43520906354108,0), (382028519,41564273695358,0), (382725000,44695214964766,0), (387309719,7633694840108,0), 
  (388103519,4894409117858,0), (393206400,22091197288141,1), (393773400,36501532410016,1), (395429040,43398398122291,0), (396381719,31298373618233,0), (398309400,41842610748766,0), 
  (398876400,1282144552516,1), (400532040,8179010264791,1), (400577519,16819291943483,1), (400982400,46953274816891,1), (402440519,26096299298483,1), (406085400,11733886959391,0), 
  (413618519,26787542110358,0), (414363600,46218215520766,0), (417700800,17950539526516,1), (420989519,1351317546608,1), (422803800,37701952987141,0), (428133719,31668547364483,0), 
  (428652000,2574730837891,1), (428927519,28929261642233,0), (434030519,11319567713483,1), (437205719,362424824483,0), (437594519,14726677092233,0), (438858000,42077557759141,0), 
  (441401519,40854144467858,0), (443264519,50131151822858,0), (444236400,54692927940016,1), (446459040,21029327456041,0), (447800519,34478090552858,0), (449339400,19473540082516,0), 
  (449906400,33883875204391,0), (451562040,40780740916666,1), (452012400,24584204150641,1), (454442400,39224953543141,1), (456665040,5561353059166,0), (457115400,44335617611266,0), 
  (457617719,39865251745733,1), (459500040,22642227350416,0), (461768040,25312766519791,1), (461813519,25386170070983,0), (462218400,9116229753766,0), (463109519,36619810084733,0), 
  (463676519,34663177425983,0), (468779519,17053483497233,0), (470496600,43600558315141,1), (473833800,15332882320891,1), (475599600,8381170457641,0), (478029719,24397277348858,1), 
  (479957519,17744726309108,0), (482225519,9918195674108,1), (484088519,19195203029108,1), (484785000,54927874950391,0), (487328519,47279303063483,1), (494472719,22625731563233,0), 
  (495266519,19886445840983,1), (500369400,52075270734391,0), (500369519,2276751912233,1), (503544719,46290410341358,0), (503933519,5683861290983,0), (505472400,16855882876891,0), 
  (506039400,31266217998766,1), (507695040,38163083711041,0), (507740519,31811328666608,0), (508145400,21966546945016,1), (510575400,36607296337516,1), (511142400,51017631459391,1), 
  (520781519,41779578833483,1), (523956719,30822435944483,0), (524345519,45186688212233,1), (524863800,47934612972766,1), (526629600,40982901109516,0), (528152519,16343354269733,1), 
  (529448519,27576994283483,0), (529966800,12715225115266,1), (535296719,46660584087608,0), (535815000,32558804284141,1), (536090519,43921298365358,0), (540918000,52310217744766,1), 
  (544757519,29718713815358,0), (546021000,17090829887266,1), (548564519,875379872858,0), (549860519,12109019886608,1), (550427519,10152387227858,1), (551124000,36842243347891,0), 
  (551399400,29706200068141,0), (553622040,51013400902291,1), (556502400,49457613528766,0), (556502519,28453323968483,1), (557069400,8897147332516,1), (561605400,14238225671266,1), 
  (561605519,10843630039733,1), (564278400,19348889739391,1), (564780719,54857288468858,0), (568931040,326038647916,0), (569381400,39100303200016,1), (570272519,51611846807858,0), 
  (570839519,49655214149108,1), (572556600,53833218300766,0), (574484400,3880915342516,0), (575942519,32045520220358,1), (582017519,50346456960983,0), (591948000,29941147078516,1), 
  (597051000,49692560539141,0), (607532400,27088542862516,1), (610707719,6311645746358,1), (611096519,20675898014108,1), (612635400,46839956323141,0), (613202400,6279490126891,1), 
  (615308400,51950620391266,1), (617738400,11620568465641,1), (625514400,36482645994391,0), (626923800,3196471640266,0), (627944519,1800814238483,1), (631119719,45814472667608,0), 
  (632026800,22947885100891,0), (633792600,15996173237641,0), (636611519,42569031006608,0), (642459719,6681819492608,0), (642978000,7572076412266,1), (648081000,27323489872891,0), 
  (651531719,30346498270733,1), (651920519,44710750538483,0), (653184000,47074903333516,0), (657023519,27101056609733,1), (657590519,25144423950983,1), (658287000,11855515476016,1), 
  (658562400,4719472196266,0), (662126519,9491362680983,1), (663665400,24470885656891,0), (664232400,38881220778766,1), (665888040,45778086491041,1), (666338400,29581549725016,0), 
  (668723040,7888159464166,0), (668768400,44222299117516,1), (668768519,25835666762858,1), (671441400,49332963185641,1), (673826040,27639572924791,0), (676544400,14113575328141,1), 
  (677046719,52239631263233,0), (677435519,11633082212858,0), (681647400,33864988788766,1), (683056800,578814434641,1), (683105519,47037556943483,0), (684822600,48597903889516,0), 
  (688159800,20330227895266,0), (689180519,10367692365983,1), (692355719,54381350795108,1), (693262800,40081641355891,1), (694283519,47728799755358,0), (696551519,39902269120358,0), 
  (698414519,49179276475358,1), (702950519,33526215205358,0), (703517519,31569582546608,0), (704214000,24705832667266,1), (709317000,44457246127891,0), (714695519,32260825358483,1), 
  (715262400,16512150112516,1), (717870719,21303682469483,1), (718259519,35667934737233,1), (719798400,21853228451266,1), (722021040,43160429285416,1), (722066519,6824600794733,0), 
  (722471400,26963892519391,1), (723362519,18058240808483,1), (723929519,16101608149733,0), (724856040,5270502258541,1), (727124040,7941041427916,0), (730004519,34402544890358,1), 
  (730749600,6477419762641,0), (734086800,33180545086516,0), (738282719,5835708072608,0), (738671519,20199960340358,1), (742478519,46327427715983,0), (743774519,2590266411608,0), 
  (744292800,17712570689641,0), (744341519,633633752858,0), (750141000,37556149858516,0), (754725719,4064162286983,0), (755519519,1324876564733,0), (758694719,45338534993858,1), 
  (760347000,22088175461641,0), (762890519,30859453319108,1), (764186519,42093093332858,0), (764753519,40136460674108,0), (765450000,41839588922266,1), (766292400,49113880764391,0), 
  (767948040,1039945158541,1), (769289519,24483399404108,1), (771395400,13894492906891,0), (773051040,20791358619166,0), (775931519,40827703485983,0), (778154040,40542772079791,1), 
  (781034519,23218009557233,0), (783257040,5323384222291,1), (783707400,44097648774391,1), (784209719,12260866668233,0), (786882600,3859762557016,1), (788810400,8878260916891,0), 
  (790268519,7058792348483,1), (791985600,23611176017641,1), (795322800,50314301341516,0), (797088600,43362589478266,0), (799518719,14402586200108,1), (805010519,11157144539108,1), 
  (805577519,9200511880358,1), (806274000,34938492652891,0), (808817519,37284611914733,1), (810680519,46561619269733,0), (816755519,9891754692233,1), (821858400,32085888436891,1), 
  (821858519,47252862081608,0), (822425400,46496223558766,1), (825422519,50659971460358,1), (826916040,15503162244166,1), (826961400,51837301897516,0), (827528400,11276835701266,0), 
  (829184040,18173701413541,1), (830525519,33050277531608,1), (831092519,31093644872858,1), (832019040,35254575704791,0), (832631400,31028249161891,0), (834287040,37925114874166,0), 
  (836373719,52133867335733,0), (837167519,49394581613483,1), (837912600,36461493208891,1), (845445719,20827744795733,1), (849641519,6348663120983,0), (850937519,17582303134733,1), 
  (851504519,15625670475983,1), (857304000,12569421986641,0), (861888719,19056199010108,0), (862407000,32320835447266,0), (867510000,52072248907891,0), (870053519,45851490042233,1), 
  (872613000,16852861050391,0), (873455400,24127152892516,1), (875111040,31024018604791,0), (877946040,48104892896041,1), (880214040,50775432065416,1), (882300719,3588224613233,0), 
  (883049040,12885505038541,0), (883094519,848938890983,1), (883661400,8659178495641,0), (885317040,15556044207916,1), (888197400,14000256834391,0), (888197519,38210046280358,1), 
  (890465519,30383515645358,0), (891761519,41617155659108,1), (892328519,39660523000358,0), (894045600,33843836003266,0), (897382800,5576160009016,1), (899148600,53595249463891,1), 
  (904251600,18375861606391,0), (906681719,29394622923233,0), (908609519,22742071883483,0), (911784719,11784928994483,1), (913437000,9951764781016,1), (915980519,52276648637858,1), 
  (918540000,29703178241641,1), (923124719,27623077137608,1), (928976040,25735822229791,0), (929021400,7099160565016,0), (929021519,7274097486608,0), (932196719,51287755915733,0), 
  (934691400,41260909147516,1), (936347040,48157774859791,1), (936797400,31961238093766,1), (937688519,48042314254733,1), (939227400,46601987486266,1), (939794400,6041521290016,1), 
  (941450040,12938387002291,0), (947003400,16493263696891,0), (948412800,38177890660891,1), (952608719,35819781518858,0), (953515800,2958502803391,1), (958100519,32574339857858,1), 
  (958667519,30617707199108,0), (964467000,42553495432891,1), (964742519,48918643939733,1), (969845519,31308950010983,0), (973020719,20351807121983,1), (973409519,34716059389733,1), 
  (974673000,27085521036016,0), (978512519,17106365460983,0), (980051400,39700891216891,1), (983615519,54467472850358,0), (985109040,23118165024166,0), (985154400,4481503359391,1), 
  (985154519,33450669542858,0), (985721400,18891838481266,0), (990257400,24232916820016,1), (990257519,15840975614108,0), (990824400,38643251941891,1), (992480040,45540117654166,1), 
  (995315040,7650190627291,0), (998924519,1638391064108,1), (999491519,54652559723483,0), (1003136400,13875606491266,1), (1004027519,38999498453483,1), (1004545800,35560233455266,0), 
  (1010669519,373001217233,1), (1011414600,48359935052641,1), (1019336519,41141217985358,1), (1020600000,39935838227266,0), (1025703000,4716450369766,0), (1030806000,24467863830391,0), 
  (1036139040,749094357916,1), (1036184400,37083234011266,0), (1036751400,51493569133141,1), (1039359719,11308991320733,0), (1041242040,20500507818541,0), (1041287400,1863846153766,0), 
  (1043510040,23171046987916,0), (1045418519,6106917000983,0), (1046957400,36025594736266,0), (1052238600,41458838783266,0), (1054166400,46477337143141,1), (1056596519,6798159812858,0), 
  (1059771719,50811818241983,1), (1060160519,10205269191608,0), (1062444600,25990864386391,0), (1065263519,47566376580983,0), (1065781800,52693989710266,1), (1076214719,49040272456358,1), 
  (1076733000,37318181021641,1), (1077008519,46300986734108,0), (1080183719,35343843845108,1), (1080572519,49708096112858,0), (1084379519,20864762170358,1), (1086242519,30141769525358,1), 
  (1089437040,36021364179166,0), (1092272040,53102238470416,1), (1092884400,48875911927516,0), (1094990400,39576240873766,0), (1099643040,20553389782291,1), (1100093400,4356853016266,0), 
  (1100595719,19875869448233,0), (1102478040,37634264073541,1), (1102523400,18997602408766,0), (1105698719,2266175519483,1), (1106087519,16630427787233,0), (1106654519,14673795128483,1), 
  (1108371600,38841181577641,1), (1111190519,53991535176608,0), (1111757519,52034902517858,1), (1117832519,15365037940358,1), (1121007719,4407895051358,1), (1121914800,50076332504641,1), 
  (1122935519,52726145329733,0), (1126499519,1162453390358,0), (1132866000,34700523816016,1), (1138244519,54867864861608,1), (1148405040,50484581264791,0), (1149017400,46258254721891,0), 
  (1150718519,11821946369108,0), (1151123400,36958583668141,0), (1156226400,1739195810641,0), (1157862719,42139176186983,0), (1158656519,39399890464733,0), (1159401600,16472110911391,0), 
  (1161329400,21490609271266,0), (1163759519,21790196535983,1), (1164504600,36223524372016,1), (1166934719,10833053646983,0), (1167323519,25197305914733,1), (1171130519,51324773290358,0), 
  (1172426519,7587611985983,0), (1178793000,47550841007266,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 25841969757229, [
  (194400,29937300121354,1), (194519,3477664704827,0), (437519,75514231181702,0), (874800,4569822110479,1), (942840,41734208594704,0), (1701000,2124409015354,1), 
  (1895400,6219739379479,1), (1895519,31320018619202,1), (2138519,23954316525452,0), (2575800,60254529939229,1), (2643840,18016647852829,1), (3596400,61904447208229,0), 
  (3596519,59162372533577,0), (4082400,32441638833229,0), (4276800,36536969197354,1), (4344840,73701355681579,0), (5103000,34091556102229,1), (5297400,38186886466354,0), 
  (5297519,7602457877327,0), (5540519,236755783577,1), (5977800,12819408455479,0), (6045840,49983794939704,1), (6998400,14469325724479,1), (6998519,35444811791702,1), 
  (7241519,28079109697952,1), (7678800,68504116284229,0), (8505000,66058703189104,1), (8699400,70154033553229,1), (8699519,63287165706077,1), (9185400,40691225178229,0), 
  (9447840,2548673455954,1), (9525600,67708620458104,0), (10206000,42341142447229,1), (10400400,46436472811354,1), (10400519,11727251049827,0), (10643519,4361548956077,0), 
  (11080800,21068994800479,0), (11226600,43991059716229,0), (12101400,22718912069479,0), (12101519,39569604964202,0), (12587400,72658372265104,1), (12927600,20273498974354,0), 
  (13608000,74308289534104,0), (13802400,78403619898229,1), (13802519,67411958878577,0), (14045519,60046256784827,1), (14550840,10798259800954,1), (15503400,54686059156354,0), 
  (15503519,15852044222327,1), (15746519,8486342128577,0), (16183800,29318581145479,1), (17204400,30968498414479,0), (17204519,43694398136702,1), (17952840,42765406887829,0), 
  (18711000,3155607308479,0), (18905400,7250937672604,1), (18905519,71536752051077,0), (19148519,64171049957327,0), (20606400,62935645501354,1), (20606519,19976837394827,1), 
  (20849519,12611135301077,0), (21092400,33472837126354,0), (21354840,74732553974704,0), (21432600,60490232406229,0), (22307519,47819191309202,1), (22550519,40453489215452,0), 
  (23055840,51014993232829,0), (23814000,11405193653479,0), (24008400,15500524017604,1), (24008519,75661545223577,1), (24251519,68295843129827,1), (24834600,13055110922479,0), 
  (25709400,71185231846354,0), (25709519,24101630567327,1), (25952519,16735928473577,0), (26195400,41722423471354,1), (26457840,3579871749079,1), (27216000,43372340740354,0), 
  (27410519,51943984481702,0), (27653519,44578282387952,0), (27896400,18004862729479,1), (28158840,59264579577829,1), (28236600,45022258009354,0), (28917000,19654779998479,1), 
  (29111400,23750110362604,1), (29111519,384069825452,0), (29354519,72420636302327,0), (29859840,35547018835954,1), (30812400,32549620729,1), (30812519,28226423739827,0), 
  (31055519,20860721646077,0), (31492800,54067340180479,0), (31560840,11829458094079,0), (32513400,55717257449479,0), (32513519,56068777654202,1), (32756519,48703075560452,1), 
  (33339600,53271844354354,0), (34020000,27904366343479,1), (34214519,4508862997952,1), (34457519,76545429474827,0), (35040600,29554283612479,0), (35721000,4186805601604,1), 
  (35915400,8282135965729,1), (35915519,32351216912327,0), (36158519,24985514818577,0), (36401400,58221596161354,1), (36595800,62316926525479,0), (37422000,59871513430354,0), 
  (37616400,63966843794479,0), (37616519,60193570826702,0), (37859519,52827868732952,1), (38102400,34504035419479,1), (39317519,8633656170452,1), (39560519,1267954076702,1), 
  (39803400,10786474677604,1), (40065840,52046191525954,1), (40143600,37803869957479,1), (40824000,12436391946604,1), (41018400,16531722310729,0), (41018519,36476010084827,1), 
  (41261519,29110307991077,1), (41504400,66471182506354,1), (41766840,28328630784079,1), (41844600,14086309215604,1), (42525000,68121099775354,1), (42719400,72216430139479,1), 
  (42719519,64318363999202,1), (42962519,56952661905452,0), (43205400,42753621764479,1), (43399800,46848952128604,0), (43467840,4611070042204,1), (43545600,69771017044354,0), 
  (44420400,48498869397604,0), (44420519,12758449342952,1), (44663519,5392747249202,0), (44906400,19036061022604,1), (45168840,60295777870954,0), (45246600,46053456302479,1), 
  (45927000,20685978291604,0), (46121400,24781308655729,0), (46121519,40600803257327,1), (46364519,33235101163577,0), (46801800,78816099215479,1), (46869840,36578217129079,1), 
  (46947600,22335895560604,0), (47628000,76370686120354,1), (48065519,61077455077952,0), (48308400,51003208109479,1), (48570840,12860656387204,1), (49329000,52653125378479,1), 
  (49523400,56748455742604,0), (49523519,16883242515452,1), (50009400,27285647367604,0), (51224400,33030895000729,1), (51224519,44725596429827,0), (51467519,37359894336077,0), 
  (51972840,44827803474079,1), (52050600,30585481905604,0), (52731000,5218003894729,0), (52925400,9313334258854,1), (52925519,72567950344202,1), (53168519,65202248250452,0), 
  (53411400,59252794454479,0), (53751600,6867921163729,0), (54432000,60902711723479,1), (54626519,21008035687952,1), (54869519,13642333594202,0), (55112400,35535233712604,0), 
  (55374840,76794950560954,1), (55452600,62552628992479,0), (56133000,37185150981604,0), (56327400,41280481345729,1), (56327519,48850389602327,0), (56570519,41484687508577,0), 
  (57075840,53077389819079,1), (58028400,17562920603854,0), (58028519,76692743516702,1), (58514400,67502380799479,1), (58708800,71597711163604,1), (58776840,29359829077204,1), 
  (58854600,15117507508729,0), (59535000,69152298068479,0), (59729400,73247628432604,0), (59729519,25132828860452,1), (59972519,17767126766702,0), (60215400,43784820057604,0), 
  (60409800,47880150421729,0), (61236000,45434737326604,1), (61430519,52975182774827,1), (61673519,45609480681077,1), (62110800,24162589679854,1), (62178840,61326976164079,1), 
  (63131400,25812506948854,1), (63374519,73451834595452,1), (63879840,37609415422204,0), (63957600,23367093853729,1), (64638000,77401884413479,1), (64832400,2094946206979,1), 
  (65075519,21891919939202,1), (65318400,52034406402604,1), (65512800,56129736766729,0), (66339000,53684323671604,1), (66533400,57779654035729,1), (66533519,57099975947327,1), 
  (67019400,28316845660729,0), (67281840,69576562509079,0), (67359600,55334240940604,1), (68234519,5540061291077,1), (68477519,77576627767952,1), (68720400,4599284918854,1), 
  (68982840,45859001767204,0), (69935400,10344532551979,0), (69935519,33382415205452,0), (70178519,26016713111702,0), (70683840,22141441025329,1), (70761600,7899119456854,1), 
  (71442000,61933910016604,1), (71636400,66029240380729,1), (71636519,61224769119827,1), (71879519,53859067026077,1), (72316800,40661762369854,0), (73337400,42311679638854,0), 
  (73337519,9664854463577,1), (73580519,2299152369827,1), (74017800,16944201627979,0), (74085840,54108588112204,1), (75038400,18594118896979,0), (75038519,37507208377952,0), 
  (75281519,30141506284202,0), (75718800,72628909456729,1), (75864600,16148705801854,0), (76545000,70183496361604,0), (76739400,74278826725729,1), (76739519,65349562292327,1), 
  (76982519,57983860198577,1), (77487840,6673466628454,0), (77565600,71833413630604,0), (78440400,50561265983854,0), (78440519,13789647636077,0), (78926400,21098457608854,0), 
  (79120800,25193787972979,1), (79947000,22748374877854,1), (80141519,41632001550452,0), (80384519,34266299456702,1), (80627400,76783165437604,0), (80889840,38640613715329,0), 
  (81648000,78433082706604,0), (81842400,3126144500104,1), (81842519,69474355464827,1), (82668600,680731404979,1), (83349000,54715521964729,1), (83543519,17914440808577,1), 
  (83786519,10548738714827,0), (84029400,29348043953854,0), (85244400,35093291586979,0), (85244519,45756794722952,0), (85487519,38391092629202,1), (85730400,5630483211979,1), 
  (85992840,46890200060329,1), (86751000,7280400480979,1), (86945400,11375730845104,0), (87188519,66233446543577,1), (87693840,23172639318454,0), (88452000,62965108309729,0), 
  (88646400,67060438673854,1), (88646519,22039233981077,0), (88889519,14673531887327,0), (89132400,37597630298854,1), (89394840,78857347147204,0), (90153000,39247547567854,0), 
  (90347519,49881587895452,1), (90590519,42515885801702,1), (90833400,13880069556979,0), (91027800,17975399921104,1), (91173600,40897464836854,1), (92048519,77723941809827,0), 
  (92291519,70358239716077,0), (92534400,69564777385729,0), (93749519,26164027153577,1), (93992519,18798325059827,1), (94429800,49942547007979,0), (94497840,7704664921579,1), 
  (95256000,47497133912854,0), (95450400,51592464276979,0), (95450519,54006381067952,1), (95693519,46640678974202,1), (96198840,63389372750329,1), (97151519,2446466411702,0), 
  (97394519,74483032888577,0), (97831800,2507425524229,0), (97899840,39671812008454,1), (98852400,4157342793229,1), (98852519,30288820326077,1), (99095519,22923118232327,1), 
  (99338400,54096802988854,0), (99600840,15954251266579,1), (99678600,1711929698104,1), (100359000,55746720257854,1), (100553400,59842050621979,1), (100553519,58131174240452,0), 
  (100796519,50765472146702,0), (101233800,34474572611104,1), (101301840,71638959095329,1), (102060000,32029159515979,0), (102254519,6571259584202,1), (102497519,78607826061077,0), 
  (103761000,8311598774104,0), (103955400,12406929138229,0), (103955519,34413613498577,0), (104198519,27047911404827,0), (104441400,62346389333854,1), (104703840,24203837611579,0), 
  (105656519,62255967412952,0), (105899519,54890265319202,1), (106142400,38628828591979,1), (106482600,65646223871854,0), (107357519,10696052756702,1), (107600519,3330350662952,0), 
  (107843400,14911267850104,0), (108105840,56170984698454,1), (108183600,41928663129979,1), (108864000,16561185119104,0), (109058400,20656515483229,0), (109058519,38538406671077,0), 
  (109301519,31172704577327,1), (109806840,32453423956579,1), (110759400,76341223311979,0), (110759519,66380760585452,1), (111002519,59015058491702,1), (111245400,46878414936979,1), 
  (111439800,50973745301104,1), (111507840,8735863214704,1), (111585600,73895810216854,0), (112460400,52623662570104,0), (112460519,14820845929202,1), (112703519,7455143835452,0), 
  (113140800,27256184559229,1), (113208840,64420571043454,1), (114161400,28906101828229,0), (114161519,42663199843577,1), (114647400,78845562023854,1), (114909840,40703010301579,0), 
  (114987600,26460688733104,1), (115862400,5188541086354,1), (115862519,70505553757952,0), (116348400,55128001281979,0), (116610840,16985449559704,1), (117369000,56777918550979,1), 
  (117563519,18945639101702,1), (117806519,11579937007952,1), (118311840,72670157388454,1), (118389600,58427835819979,0), (119264519,46787993016077,0), (119507519,39422290922327,0), 
  (120012840,48952596646579,0), (120090600,34710275078104,0), (120771000,9342797067229,0), (120965400,13438127431354,1), (120965519,74630346930452,0), (121208519,67264644836702,1), 
  (121645800,67472917991104,0), (121713840,25235035904704,0), (122472000,65027504895979,0), (122666400,69122835260104,0), (122666519,23070432274202,0), (122909519,15704730180452,1), 
  (123152400,39660026885104,0), (123346800,43755357249229,0), (123414840,1517475162829,0), (123492600,66677422164979,1), (124173000,41309944154104,0), (124367400,45405274518229,1), 
  (124367519,50912786188577,0), (124610519,43547084094827,0), (125115840,57202182991579,0), (125193600,42959861423104,1), (125874000,17592383412229,0), (126068400,21687713776354,0), 
  (126311519,71389438009202,0), (126554400,71627173971979,1), (127575000,73277091240979,1), (127769400,77372421605104,0), (127769519,27195225446702,1), (128012519,19829523352952,1), 
  (128255400,47909613230104,0), (128595600,74927008509979,1), (129276000,49559530499104,0), (129470519,55037579361077,1), (129956400,24192052488229,1), (130218840,65451769336579,0), 
  (130977000,25841969757229,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 95878902628627, [
  (3003480,7841951476477,0), (11566800,71906575249627,1), (20679419,101626453820951,1), (22963500,63123192141127,1), (25966980,101195726365852,0), (26919659,21189867365726,0), 
  (31614419,63801407186576,0), (35016300,49800803436502,0), (39268800,48405652804627,0), (39560519,15296959069451,1), (39677159,82151884106351,1), (40799819,32028368013701,0), 
  (42865200,51549507768877,1), (42976980,95615123838352,0), (49883159,4812012121976,1), (53338619,30692142998576,1), (57129419,59615955290951,0), (57639600,47422981490002,1), 
  (62524019,125028589202576,1), (64239480,88639370678977,1), (65828700,18793797281377,0), (66606419,68870743333451,1), (72846659,114543642255101,0), (77541300,35849297117752,0), 
  (77541419,31045696699076,1), (81249480,83058768151477,0), (85604159,49396173618851,0), (95766300,119948283964627,1), (99265619,124045917887951,0), (100504800,3093586630252,1), 
  (102511980,76083014992102,0), (103056419,26860244803451,0), (118875600,2110915315627,0), (122229119,107668062644201,0), (122472000,5254770279877,0), (123468419,124399471588451,1), 
  (125475480,43327304504602,0), (131414519,75895023471326,0), (132653819,92626432415576,0), (135496919,19737177602201,1), (138777300,116646716320252,0), (141737159,65410076523851,1), 
  (142373700,119790571284502,0), (142485480,37746701977102,1), (145192619,91290207400451,1), (146431919,108021616344701,0), (148983419,120214019692826,1), (154378019,59517168227576,0), 
  (154494659,262607887601,0), (157488300,85286156464627,0), (160744500,118807899969877,0), (161740800,83891005832752,1), (164700659,49032221280101,1), (172797300,105485511265252,1), 
  (177049800,104090360633377,0), (181423919,113090952491576,1), (186711480,124124723707102,0), (192358919,75265905857201,1), (194910419,87458309205326,1), (195760800,72729800777752,1), 
  (200013300,71334650145877,0), (203609700,74478505110127,0), (206671500,53296478994877,1), (210583800,82279216904002,1), (210627659,16276510792601,0), (214083119,42156641669201,0), 
  (215322419,58888050613451,1), (223268519,10383602496326,1), (224507819,27115011440576,0), (224983980,111568368020227,0), (227350919,80335242004076,1), (233547300,49523506416502,1), 
  (233591159,126008140925726,0), (240837419,54702598717826,1), (246232019,120115232629451,0), (246348659,60860672289476,1), (247471319,10737156196826,1), (250314419,63957386760326,0), 
  (256510800,16767795929002,1), (256554659,109630285681976,0), (260010119,9400931181701,0), (261249300,26022583971502,1), (263256480,99012012333352,1), (264845700,29166438935752,1), 
  (269195519,103737377385701,0), (269312159,44482817045726,1), (271819800,36967150729627,1), (273277919,47579531516576,1), (279620100,25039912656877,0), (282973619,119132561314826,1), 
  (286219980,66256301845852,0), (286764419,21946888230326,1), (292159019,87359522141951,0), (293398319,104090931086201,1), (294783300,4211440242127,1), (295269300,14861378916502,1), 
  (299521800,13466228284627,0), (302481659,76874575194476,0), (303118200,16610083248877,0), (305937119,102754706071076,0), (306180000,121537542510502,0), (307176419,119486115015326,1), 
  (309727919,5569032986576,1), (315122519,70981666898201,1), (317892600,12483556970002,0), (318232800,108215153805877,0), (319204919,14823821029076,1), (321489000,15627411934252,0), 
  (322485300,106820003174002,0), (325445159,60496719950726,0), (326081700,109963858138252,1), (333541800,2305023229627,1), (341502480,48119343631477,0), (348408659,44118864706976,0), 
  (351864119,69998995583576,1), (356019300,85008859444627,0), (356505300,95658798119002,1), (371372159,27741009463226,1), (376066919,70352549284076,0), (378618419,82544952632201,0), 
  (382725000,96424831136752,1), (383721300,61507936999627,0), (387317700,64651791963877,0), (388095419,91799740674701,0), (394335659,11363154219476,0), (399030300,81707291800252,1), 
  (399030419,53974694040326,1), (401581919,66167097388451,0), (402626700,84851146764502,0), (402738480,2807277457102,1), (405688500,63669120649252,0), (406976519,5470245923201,1), 
  (408691980,101741654873977,1), (411058919,75421885430951,1), (417299159,121094784352601,0), (421993800,48951581312752,1), (421993919,37596838796576,0), (429940019,115201876056326,0), 
  (431179319,5823799623701,1), (432564300,59896148070877,1), (440364600,47968909998127,0), (443961000,51112764962377,0), (446964480,89185299187102,0), (447508919,33411386900951,1), 
  (456013800,37790376257752,0), (456985919,42666174943451,0), (460266300,36395225625877,0), (463226159,88339073865101,0), (463328100,15213199510627,1), (463862700,39539080590127,0), 
  (466924500,18357054474877,1), (467920919,4841128309076,0), (475983659,23191605228851,0), (478637100,35412554311252,0), (479949419,26288319699701,0), (483229800,3639515138377,1), 
  (485236980,76628943500227,0), (489645119,97841349497951,0), (490884419,114572758442201,0), (493800300,14584081896502,1), (498538800,23838869939002,0), (498830519,66068310325076,0), 
  (500069819,82799719269326,1), (502246980,71048340972727,1), (505197000,5800698788002,0), (508200480,43873233012727,0), (512608619,81463494254201,1), (513847919,98194903198451,0), 
  (516763800,107937856785877,0), (517249800,118587795460252,1), (521794019,49690455081326,1), (521910659,116545380118226,1), (523033319,66421864025576,1), (525210480,38292630485227,1), 
  (525876419,119642094589076,0), (528160500,99154473677377,0), (532116659,39205508133851,0), (539362919,94009451302826,0), (539873100,116209973513752,1), (543469500,119353828478002,0), 
  (544465800,84436934340877,0), (544757519,33312599837576,1), (546472980,31316877325852,0), (548062200,87580789305127,0), (548839919,103264239345326,0), (555080159,22827652890101,1), 
  (555522300,106031439773377,0), (563371200,107780144105752,0), (566433000,86598117990502,1), (567721019,16934744593826,1), (567837659,83789669630726,1), (571803419,86886384101576,1), 
  (582738419,49061337467201,1), (586334700,75024433618252,0), (590684519,556889350076,0), (591923819,17288298294326,1), (593308800,82825145412127,0), (594766919,70508528857826,0), 
  (601007159,116181427779476,0), (605701919,32683482223451,0), (607708980,112114296528352,0), (608253419,44875885571576,1), (613764659,51033959143226,1), (616758300,60719373599002,0), 
  (621010800,59324222967127,1), (623970659,99803572535726,1), (624072600,38142196851877,1), (624607200,62468077931377,0), (624718980,106533694000852,0), (627426119,125683703412326,0), 
  (627669000,41286051816127,0), (639381600,58341551652502,0), (639721800,27963663111502,0), (645981480,99557940841477,1), (647570700,29712367443877,1), (650389619,109305848168576,0), 
  (651628919,126037257112826,0), (654544800,37513079237752,1), (655030800,48163017912127,1), (659283300,46767867280252,0), (659575019,77532808995701,1), (660814319,94264217939951,0), 
  (662345100,25585841165002,0), (663657419,21374963126576,1), (665941500,28729696129252,0), (669897659,67047862048226,0), (674592419,109659401869076,1), (682246800,14012156792752,0), 
  (685843200,17156011757002,1), (692817300,24956723550877,1), (700107419,105473949973451,1), (704214000,16173340442377,1), (705502019,44777098508201,1), (705618659,111632023545101,0), 
  (707217480,54245874667102,1), (708806700,110509786646377,1), (709584419,114728738015951,1), (720519300,1455801105877,0), (720519419,76903691381576,0), (723581100,106383260367502,1), 
  (724227480,48665272139602,0), (727177500,109527115331752,0), (728465519,28399243264451,1), (728582159,95254168301351,0), (738744300,85554787952752,1), (742243619,43794427193576,0), 
  (747079200,97953430959502,0), (747190980,15909561652102,1), (751429019,12021388020701,1), (754053300,105754142753377,0), (761751659,1536441073226,1), (766446419,44147980894076,0), 
  (774392519,121753018153826,0), (774509159,62498457813851,1), (777502800,83648370940252,0), (784715159,111268071206351,1), (785351700,85397075272627,0), (785463480,3353205965227,1), 
  (788170619,11038716706076,1), (789409919,27770125650326,1), (791416980,102287583382102,1), (797356019,105375162910076,0), (803722500,84414403958002,1), (808426980,96706980854602,1), 
  (815289300,60442076579002,1), (820027800,69696864621502,0), (820319519,88997307666326,1), (823735980,116906335655227,1), (824401919,32839461797201,0), (826686000,51658693470502,1), 
  (829689480,89731227695227,1), (837888419,7206818510951,0), (838252800,27686366091502,0), (849649500,18902982983002,0), (853605659,62134505475101,1), (864958500,39102337783627,0), 
  (865954800,4185443646502,0), (866246519,56241597178826,0), (866363159,123096522215726,1), (869551200,7329298610752,0), (870328919,83751309701,1), (876525300,15130010404627,1), 
  (876569159,45756650231351,1), (881263800,24384798447127,0), (883815419,100560593400326,0), (887922000,6346627296127,0), (890449319,56595150879326,1), (899532659,29378794987601,0), 
  (899974800,119133723968377,1), (902988119,55258925864201,1), (904227300,117738573336502,1), (906234480,64618516321477,0), (906778919,84182738156576,1), (912173519,23485886691326,1), 
  (913412819,40217295635576,0), (914797800,2573654717752,0), (922598100,116755902021877,1), (926194500,119899756986127,0), (927190919,55612479564701,1), (929197980,31862805833977,0), 
  (929742419,67804882912826,1), (935253659,73962956484476,1), (936376319,23839440391826,0), (937761300,95927429607127,1), (938247300,106577368281502,0), (946207980,26282203306477,0), 
  (948915119,22503215376701,0), (952161480,125216580723352,0), (952705919,51427027669076,1), (958217159,57585101240726,0), (962182919,60681815711576,1), (964467000,107343401299252,0), 
  (976519800,94021012594627,0), (981064019,100461806336951,1), (982303319,117193215281201,1), (983834100,71443835847502,0), (985146419,44303960467826,0), (987430500,74587690811752,0), 
  (991386659,89976859389476,1), (996081419,6478913833451,0), (1005266819,100815360037451,1), (1008109919,27926105224076,1), (1010394000,41831980324252,1), (1014350159,73599004145726,0), 
  (1019044919,116210543966576,1), (1026699300,27114440987752,0), (1028230319,84437504793701,1), (1028706480,100103869349602,0), (1031073419,11548249980326,1), (1037269800,38059007745877,0), 
  (1037313659,57221148901976,1), (1037755800,48708946420252,0), (1042008300,47313795788377,0), (1045070100,26131769673127,0), (1045604700,50457650752627,1), (1048666500,29275624637377,1), 
  (1049954519,51328240605701,0), (1051669980,67348158862102,0), (1060277159,40843293658226,0), (1060719300,15953235932752,1), (1063732619,66723424534826,0), (1064971800,14558085300877,1), 
  (1066978980,87547513662727,0), (1072918019,34950385361951,0), (1075542300,25502652059002,0), (1086696119,50345569291076,1), (1090486919,79269381583451,0), (1095881519,18572530118201,0), 
  (1095998159,85427455155101,1), (1098505800,118856426948377,0), (1098991800,3396880245877,1), (1103244300,2001729614002,0), (1106204159,8087583170726,0), (1106840700,5145584578252,0), 
  (1109659619,33967714047326,1), (1110898919,50699122991576,1), (1118845019,2194674874451,1), (1122927419,72146314382201,0), (1126207800,95355504503377,1), (1128214980,42235447488352,1), 
  (1129167659,117819213303851,1), (1129915980,16455490160227,1), (1133862419,34321267747826,0), (1136778300,106300071261502,1), (1141808519,111926305007576,1), (1144578600,94372833188752,0), 
  (1151178480,9479737000852,0), (1152131159,101441358060101,1), (1155586619,1212003559826,0), (1159377419,30135815852201,0), (1160227800,84194299448377,0), (1164480300,82799148816502,0), 
  (1164772019,95548449763826,0), (1168076700,85943003780752,0), (1168854419,39390603894701,0), (1178550119,110943633692951,0), (1179789419,1565557260326,0), (1182340919,13757960608451,0), 
  (1191040200,53187293293252,0), (1191817919,23012748650951,0), (1198500300,71637943761502,0), (1202752919,111297187393451,0), (1205304419,123489590741576,1), (1205814600,49060767014377,1), 
  (1206349200,73386648093877,0), (1206460980,117452264163352,0), (1209411000,52204621978627,0), (1211938319,79524148220576,0), (1220977800,28232294599627,1), (1224477119,78187923205451,0), 
  (1225716419,94919332149701,0), (1227723480,110476511003977,1), (1228267919,107111735497826,0), (1229312700,40630937606377,0), (1233779159,113269809069476,1), (1236286800,48431649400252,0), 
  (1247683500,39648266291752,1), (1248679919,78541476905951,0), (1250686980,77720800516477,0), (1251231419,90733880254076,1), (1256626019,30037028788826,0), (1259736300,26325877587127,1), 
  (1266948659,19552081841351,0), (1270404119,45432212717951,0), (1271643419,62163621662201,0), (1273650480,44965090028977,0), (1274194919,74356025010326,1), (1282359600,23948055640627,1), 
  (1282699800,119679652476502,1), (1283671919,83610813052826,1), (1285956000,27091910604877,0), (1286952300,118284501844627,1), (1290660480,39384487501477,1), (1293367619,29054357474201,1), 
  (1294606919,45785766418451,0), (1297522800,3119583225877,0), (1302261300,12374371268377,1), (1302553019,123390803678201,0), (1305323100,117301830530002,0), (1308919500,120445685494252,0), 
  (1311922980,32408734342102,0), (1316331119,12676502230451,0), (1320121919,41600314522826,1), (1325224800,105728146157752,1), (1325633159,47758388094476,1), (1328821200,108872001122002,1), 
  (1329598919,50855102565326,1), (1331883000,87689975006752,0), (1335839159,96528001486976,0), (1340533919,13030055930951,1), (1343085419,25222459279076,0), (1348480019,90635093190701,1), 
  (1349719319,107366502134951,0), (1350195480,19852378655227,0), (1351784700,76116290634502,1), (1358802659,80150146243226,0), (1359244800,94566941102752,1), (1363497300,93171790470877,0), 
  (1366559100,71989764355627,1), (1370155500,75133619319877,1), (1371560159,15002677606976,1), (1372682819,90988646891201,0), (1375525919,18099392077826,0), (1382208300,61811230615252,1), 
  (1385221619,89652421876076,1), (1386460919,106383830820326,0), (1388467980,7296022968352,1), (1389012419,118576234168451,1), (1390168980,107625551017102,0), (1394407019,57879382703201,0), 
  (1394523659,124734307740101,0), (1395646319,74610791647451,0), (1398489419,1721536834076,0), (1411431480,100649797857727,1), (1418609819,58232936403701,1), (1419994800,38604936254002,0), 
  (1420480800,49254874928377,0), (1427795100,26677698181252,0), (1428441480,95069195330227,1), (1432387919,73628120332826,0), (1434394980,67894087370227,0), (1434939419,85820523680951,0), 
  (1440334019,25123672215701,0), (1444416419,95075311723451,1), (1446700500,50020907946127,0), (1451293200,18247868773252,1), (1451404980,62313484842727,1), (1458267300,26048580567127,0), 
  (1467379919,78697456479701,1), (1469664000,17265197458627,0), (1472667480,55337731683352,1), (1473620159,124370355401351,1), (1477075619,24141000901076,0), (1478314919,40872409845326,1), 
  (1481230800,119402355456502,1), (1481716800,3942808754002,1), (1486377659,59222886765101,1), (1487500319,9099370672451,0), (1490343419,62319601235951,0), (1492627500,110618972348002,1), 
  (1500039119,7763145657326,1), (1501278419,24494554601576,1), (1504340100,1564986807502,1), (1507936500,4708841771752,1), (1509224519,102099591861326,1), (1512529200,99045287975752,1), 
  (1519503300,106845999769627,0), (1519547159,91614644913851,1), (1524241800,116100787812127,1), (1524241919,8116699357826,0), (1530900000,98062616661127,1), (1542466800,74090289282127,1), 
  (1542952800,84740227956502,1), (1545966119,101116920546701,0), (1547205300,83345077324627,0), (1555151519,69343881373826,0), (1555268159,10089321033851,0), (1556390819,86075290318076,0), 
  (1557775800,94289644082752,1), (1559233919,13186035504701,1), (1565474159,58858934426351,1), (1565576100,82362406010002,0), (1568929619,84739065302951,1), (1572175980,123578795198977,0), 
  (1572720419,113662877595326,0), (1578115019,52966026130076,1), (1580739300,61533933595252,1), (1588437659,42481079182601,1), (1588539600,49606695522502,0), (1589074200,73932576602002,0), 
  (1591893119,68361210059201,1), (1603848600,69806050323127,0), (1607445000,72949905287377,0), (1612037700,41176866114502,0), (1612149480,85242482183977,0), (1614856619,51983354815451,1), 
  (1624042019,20210315642576,0), (1625281319,36941724586826,0), (1626812100,37050339835627,0), (1627458480,105441836984602,0), (1633411980,78266729024602,1), (1634364659,9725368695101,0), 
  (1639059419,52336908515951,0), (1642461300,26871806095252,1), (1646713800,25476655463377,1), (1648244819,20563869343076,0), (1651087919,73784099906576,0), (1653372000,7438484312377,1), 
  (1657284300,36421222221502,1), (1664574419,48151456620326,1), (1665084600,24493984148752,1), (1668681000,27637839113002,0), (1669969019,113564090531951,1), (1671208319,4186014099326,1), 
  (1671684480,65710373337727,1), (1674051419,57406244662826,0), (1691644500,120991614002377,1), (1694171819,113917644232451,0), (1694647980,32954662850227,0), (1703211300,97019286623377,1), 
  (1703697300,107669225297752,1), (1707949800,106274074665877,0), (1707949919,3203342784701,0), (1709956980,53154017650852,1), (1711546200,109417929630127,0), (1711657980,27374060322727,1), 
  (1715896019,80808380044451,0), (1718520300,117218641424002,1), (1726218659,70323433096976,0), (1729674119,96203563973576,0), (1729917000,108435258315502,0), (1730913419,112934972917826,1), 
  (1732920480,20398307163352,0), (1733464919,125127376265951,0), (1738859519,64430524800701,1), (1738976159,5175964460726,1), (1741483800,84462930936502,0), (1742941919,8272678931576,0), 
  (1746222300,93717718979002,1), (1749182159,53945577853226,0), (1749818700,96861573943252,1), (1761823019,48052669556951,1), (1765905419,118004309064701,1), (1768189500,95878902628627,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 54100611701614, [
  (6488100,90152690514364,0), (8675100,112223800199989,1), (9039600,10811080666864,0), (11080919,41439085155707,1), (12004319,64314356199332,0), (15843719,59867205241082,0), 
  (22919760,53364388113514,0), (22963500,96683035335364,0), (23498219,66964275846707,1), (29451600,6625628771239,0), (31638600,28696738456864,1), (32148900,113716004788864,0), 
  (45927000,13155973592239,1), (47215019,96960880985207,0), (54602100,71279162090614,1), (54869519,104057951590832,0), (55340939,71266192490732,1), (62524019,111155022196457,1), 
  (66193200,74757506585239,1), (77565600,113861585724364,0), (78075900,72771366679489,0), (79023719,98428822084832,0), (81604260,120149642274139,0), (88549319,9175576878707,0), 
  (89156700,117339930218989,0), (91810260,55002173637889,1), (92388719,4728425920457,0), (96203819,16272647484332,0), (100043219,11825496526082,0), (100893600,55031289824989,1), 
  (103858319,23369718089957,0), (114817500,14793759116614,1), (123492600,72916947614989,0), (128960219,24624487105457,1), (131414519,48919172270207,1), (135083700,76395292109614,1), 
  (136614719,31721557711082,0), (137737260,14057535528514,0), (140259719,29095901552957,1), (146820600,14086651715614,0), (147194939,30321554381357,0), (153998939,92678721753857,1), 
  (155568719,43290042764207,0), (158047200,118977715743364,0), (160744500,99958606384114,0), (164170919,57271011891332,1), (167232600,9901199819989,1), (169419600,31972309505614,1), 
  (169929900,116991575837614,0), (180403319,94340424146207,1), (183664260,99222382796014,0), (183708000,16431544640989,0), (184242719,89893273187957,0), (188057819,101437494751832,1), 
  (191897219,96990343793582,1), (192383100,74554733139364,1), (192893400,33464514094489,1), (206627760,15695321052889,1), (206671500,59013968274739,0), (208430939,87098119226357,1), 
  (215614019,877463555207,1), (220814219,109789334372957,1), (223268519,7974534160832,1), (226937700,120615501267739,0), (229591260,58277744686639,1), (230543939,37539942433232,0), 
  (232113719,114260748820457,0), (238198439,44637013038857,1), (238674600,58306860873739,0), (238820400,118629361361989,1), (239768219,121357819426082,0), (245852939,51734083644482,0), 
  (249293819,32104574219957,1), (252554760,100860168320389,1), (252598500,18069330165364,0), (256024919,16326373781957,0), (256948319,39201644825582,1), (261783900,35102299618864,0), 
  (264602819,46298715431207,0), (275562000,60651753799114,0), (282050100,96703832611864,1), (284237100,118774942297489,1), (284601600,17362222764364,0), (289704719,47553484446707,0), 
  (292159019,71848169611457,1), (295828200,122253286792114,0), (298481760,59915530211014,1), (298525500,103234177432864,0), (299813519,78945240217082,0), (300284939,46153481116982,1), 
  (301004219,52024898894207,1), (305013600,13176770868739,1), (305013719,61747625657957,0), (307565100,59944646398114,1), (307710900,120267146886364,1), (308658719,59121969499832,1), 
  (314743439,115607719095107,1), (316313219,66219040105457,0), (318791700,38726225048989,1), (321489000,19707115689739,1), (322397939,122704789700732,1), (327977100,55759194502489,1), 
  (330164100,77830304188114,1), (332569919,87297079838207,0), (337332719,105725199923582,1), (340224419,94394150443832,0), (341755200,81308648682739,0), (344987219,112822270529207,1), 
  (350940600,98341618136239,0), (353127600,120412727821864,0), (361049519,9612319685207,0), (368704019,16709390290832,0), (373904219,125621261108582,0), (380129760,43173722628514,1), 
  (383633939,53371869168857,0), (384013019,30903531502082,0), (384484439,124221257778857,1), (385203719,3983190179207,0), (387682200,40364010573364,1), (389213219,13705916942957,1), 
  (391288439,60468939774482,0), (392858219,11080260784832,1), (396867600,57396980026864,0), (398942939,67566010380107,0), (399054600,79468089712489,1), (399419100,104164855556239,1), 
  (403093260,85756146262264,0), (406597439,74663080985732,1), (409114919,32158300517582,0), (410038319,55033571561207,1), (413877719,50586420602957,1), (421532219,57683491208582,1), 
  (422382600,20637793813114,1), (422528400,80960294301364,1), (425347319,69227712772457,1), (436306500,106509748481614,0), (442794600,16452341917489,0), (444981600,38523451603114,1), 
  (445346100,63220217446864,1), (450449219,70482481787957,1), (453374939,61985407852607,0), (456572700,42001796097739,1), (458103719,77579552393582,0), (459226260,105773524893514,0), 
  (459270000,22982686738489,0), (460558019,101874237558332,0), (461029439,69082478458232,0), (465758219,84676622999207,1), (467833439,5330160453857,1), (468683939,76179549063857,0), 
  (471983760,87393931786639,0), (475487939,12427231059482,1), (477057719,89148037446707,1), (482189760,22246463150389,0), (482233500,65565110372239,0), (488721600,101617189184989,0), 
  (491418900,82598079825739,1), (500968919,117323147785082,1), (502499700,1057157988364,0), (505153260,64828886784139,0), (505731719,9641782493582,1), (513872100,40161237127489,0), 
  (514236600,64858002971239,1), (521794019,32541317026457,1), (526994219,15343702467332,1), (529448519,39638387632082,0), (529919939,6846628531982,0), (534648600,60672551075614,0), 
  (536835600,82743660761239,1), (542303219,29537843678582,1), (544757519,53832528843332,1), (549957719,36634914284207,0), (551124000,67202895896614,1), (557612100,103254974709364,1), 
  (559687439,90495007721357,0), (560163600,23913364861864,0), (560309400,84235865350114,0), (561257219,41106328731707,0), (567341939,97592078326982,1), (570782819,77962568902457,1), 
  (574043760,66466672308514,0), (574622219,73515417944207,1), (577513919,62184368464457,0), (580575600,19727912966239,1), (582276719,80612488549832,1), (582762600,41799022651864,0), 
  (583127100,66495788495614,0), (586801260,48087079201639,1), (589931219,87709559155457,1), (594353700,45277367146489,1), (605726100,84381446285614,0), (611193719,93411479129207,0), 
  (613648019,117706164293957,0), (614119439,84914405193857,0), (618848219,100508549734832,0), (619970760,25522034199139,0), (621302519,124803234899582,1), (622493219,97882893576707,1), 
  (626502719,107605620340457,0), (628689600,854384542489,1), (629199900,85873650874489,1), (630147719,104979964182332,0), (642934260,68104457832889,0), (643886939,42453299006357,0), 
  (646404419,126058003915082,1), (649466100,21365698490614,0), (651653100,43436808176239,0), (652017600,68133574019989,0), (652163400,2346589131364,1), (658821719,25473709229207,1), 
  (661713419,14142659749457,1), (662636819,37017930793082,0), (663244200,46915152670864,0), (665941500,27896043311614,1), (672429600,63948122124364,1), (674981100,110715997653739,0), 
  (675126900,44929012765114,0), (678655260,92307288359764,0), (682538519,55470314367707,1), (688861260,27159819723514,1), (688905000,70478466945364,0), (690193019,62567384973332,0), 
  (695393100,106530545758114,0), (695393219,45369770414207,1), (697847519,69664455578957,0), (701618760,8780226616639,0), (705122939,99229863851357,0), (706692719,49841184861707,1), 
  (709171200,5970514561489,0), (711868500,113060890579114,0), (712777439,106326934456982,0), (718356600,23003484014989,0), (720908100,69771359544364,1), (722001719,64035326072957,1), 
  (728086439,120521075668232,0), (730603919,78016295200082,0), (731527319,100891566243707,0), (732134700,48552938195239,1), (734832000,29533828835989,1), (739181819,107988636849332,1), 
  (741320100,65585907648739,0), (743021219,103541485891082,0), (746836319,115085707454957,0), (755098200,91135361828989,0), (757795500,72116252469739,1), (766980900,89149221923239,1), 
  (770509260,10418012141014,1), (771938219,116340476470457,1), (774392519,14525676258332,0), (780715260,71380028881639,1), (780759000,114698676103489,1), (782047019,21622746863957,1), 
  (782518439,114940473140732,1), (787247100,24641269539364,0), (789798600,71409145068739,1), (789944400,5622160180114,1), (790892219,1799476146707,1), (796976939,58285225741982,1), 
  (798546719,8896546752332,0), (803678760,113962452515389,1), (803722500,31171614360364,0), (806201219,15993617357957,1), (812397600,89294802858739,0), (812907900,48204583813864,1), 
  (814803419,29974586485082,1), (819566219,48402706570457,1), (826642260,30435390772264,0), (826686000,73754037994114,0), (827220719,55499777176082,0), (833174100,109806116806864,0), 
  (834875219,62596847781707,0), (835361100,5767741115614,0), (835725600,30464506959364,1), (835871400,90787007447614,1), (848483219,61201697149832,0), (849605760,73017814406014,1), 
  (849649500,116336461627864,1), (850937519,85496382314582,0), (851408939,52704623214482,1), (856137600,26279055063739,0), (856137719,68298767755457,0), (858592019,92593452920207,1), 
  (862363260,54638221299139,0), (866246519,99690523525832,1), (866717939,66898764425732,0), (867437219,72770182202957,1), (871446719,82492908966707,1), (872569260,115600238039764,1), 
  (872613000,32809399884739,0), (873521939,3146446421357,0), (879101100,68861478697489,0), (881652600,115629354226864,1), (881798400,49842369338239,0), (882746219,86964323414207,1), 
  (883693919,93848221935707,0), (888830939,17340587632607,1), (892879200,94410932877739,1), (895532760,32073176296639,0), (904251600,7405526639989,0), (911420219,7458068461082,0), 
  (915842700,10883871134614,1), (918540000,117974247152239,1), (925028100,27916840588114,1), (927215100,49987950273739,1), (931253760,56276006823514,0), (935137019,37454673599582,0), 
  (940337219,20257059040457,0), (941459760,117238023564139,1), (941503500,34447185409114,0), (942791519,44551744205207,0), (943982219,17631402882332,0), (947991600,70499264221864,1), 
  (950066939,74117152477607,0), (950178600,92570373907489,0), (950688900,51480154862614,0), (950917439,18857055710732,1), (954217260,98858430457264,1), (957721439,81214223083232,0), 
  (959291219,31825544093582,1), (961769700,96048718402114,0), (964467000,77029609042864,1), (966945719,38922614699207,1), (973142100,9043312164364,0), (976471319,75778854869957,1), 
  (983202419,60000654431957,0), (984125819,82875925475582,0), (984733200,12521656658989,1), (987430500,119612032676614,0), (996470100,76322501641864,0), (1004027519,101328309050207,1), 
  (1011682019,108425379655832,0), (1016882219,91227765096707,1), (1019069100,94208159431864,1), (1019807939,82730691161357,0), (1024536719,98324835702332,0), (1026991019,122619520867082,0), 
  (1027462439,89827761766982,0), (1034266439,26075443762607,1), (1039845600,114719473379989,0), (1041920939,33172514368232,0), (1042397100,35377863532489,1), (1043490719,109893320755457,1), 
  (1044438419,116777219276957,0), (1046071260,16969154238514,1), (1049575439,40269584973857,0), (1052092919,123874289882582,0), (1053016319,20640075549332,1), (1053623700,14159442183364,1), 
  (1056321000,121249818200989,1), (1056855719,16192924591082,0), (1060670819,27737146154957,0), (1062809100,31192411636864,1), (1064510219,23289995196707,1), (1064996100,53263521322489,0), 
  (1068325319,34834216760582,1), (1069034760,59551577872264,0), (1079240760,120513594612889,0), (1087959600,95845944956239,0), (1088227019,53286600335207,1), (1088469900,54755725911364,1), 
  (1091998260,102134001506014,1), (1102204260,36986532869764,0), (1102248000,80305180091614,0), (1104007439,34688982446357,0), (1104726719,40560400223582,1), (1108736100,116357258904364,0), 
  (1108736219,50283126987332,0), (1110923100,12318883213114,1), (1111433400,97338149545114,1), (1111661939,41786053051982,0), (1112381219,47657470829207,0), (1118465939,104143220424482,0), 
  (1122514200,15797227707739,0), (1125167760,79568956503514,0), (1126120439,111240291030107,0), (1131699600,32830197161239,0), (1134396900,13811087801989,1), (1141055219,94260701252957,0), 
  (1143946919,82929651773207,0), (1144870319,105804922816832,0), (1148131260,122151380137264,1), (1148175000,39360541982239,0), (1148709719,101357771858582,0), (1152524819,112901993422457,1), 
  (1154663100,75412620794989,0), (1157214600,122180496324364,1), (1160888760,103771787030389,0), (1164772019,124257306391457,0), (1172426519,5244891620207,1), (1172897939,98562617896982,0), 
  (1177626719,114156762437957,1), (1179813600,13956668737489,0), (1187356439,41907370498232,1), (1192935719,2241418272332,1), (1196580719,125725247491082,0), (1202665439,56101511709482,1), 
  (1205182919,13596731241332,0), (1213760819,43569072890582,1), (1217021760,123789165661639,1), (1217065500,40998327506614,1), (1221415319,50666143496207,0), (1223553600,77050406319364,0), 
  (1225254719,46218992537957,0), (1225740600,99121516004989,0), (1229069819,57763214101832,0), (1232909219,53316063143582,1), (1237331700,102599860499614,1), (1239985260,40262103918514,0), 
  (1240029000,83580751140364,0), (1252742760,21882510811639,1), (1262948760,82844527552264,0), (1262992500,53689397239,1), (1264751939,57617979787607,1), (1269480719,73212124328582,0), 
  (1272177900,17086658850739,1), (1273125719,70586468170457,1), (1285912260,125426951186014,1), (1289382419,91664507903207,1), (1292444100,78688191843739,1), (1294995600,125456067373114,1), 
  (1295141400,59669082484489,1), (1297036919,98761578508832,0), (1308875760,41899889442889,1), (1308919500,85218536664739,1), (1315407600,121270615477489,1), (1317594600,17232239786239,0), 
  (1317959100,41929005629989,1), (1318104900,102251506118239,1), (1330716719,3879203796707,1), (1331839260,84482313076639,0), (1333171019,28173888961457,1), (1333642439,121491615238232,0), 
  (1338371219,10976274402332,1), (1344596760,66102719969764,0), (1346025719,18073345007957,0), (1348480019,42368030172707,1), (1349670719,15447688849832,1), (1355755439,71933438445107,1), 
  (1363521600,102397087053739,1), (1363886100,984367520614,1), (1364031900,61306868008864,1), (1364979719,29641830061082,1), (1365927419,36525728582582,1), (1371064439,86127579656357,0), 
  (1377766260,43537674967264,1), (1386995400,103889291642614,0), (1389814319,80692211443082,0), (1390523760,25158081860389,0), (1393653719,76245060484832,0), (1407261600,39381339258739,0), 
  (1409448600,61452448944364,0), (1409716019,99144595017707,0), (1409813100,86149214788114,1), (1421039700,64930793438989,1), (1422570719,89044051064207,0), (1430225100,81963762892489,1), 
  (1432300439,16794659124482,0), (1432922400,62944653533239,0), (1436450760,110322929127889,1), (1439954939,23891729730107,1), (1441524719,100612536117332,0), (1446656760,45175460491639,0), 
  (1446700500,88494107713489,0), (1455375600,20507810834989,0), (1455885900,105527077166989,0), (1457781419,121690575850082,1), (1458704819,18456361516832,1), (1466359319,25553432122457,0), 
  (1469620260,87757884125389,1), (1469664000,4967045970364,0), (1470198719,21106281164207,0), (1474013819,32650502728082,0), (1476152100,41019124783114,0), (1477853219,28203351769832,1), 
  (1478703600,87787000312489,1), (1486261019,44005815697082,1), (1492627500,47549469604114,1), (1493915519,51102886302707,1), (1499115600,83601548416864,0), (1506770219,41002342349207,0), 
  (1508845439,87765365180732,1), (1512893700,109151002597114,0), (1515547260,46813246016014,0), (1516499939,94862435786357,0), (1524154439,101959506391982,1), (1525724219,52570827402332,1), 
  (1534326419,66551796529457,0), (1535857200,25623940853989,0), (1541980919,73648867135082,0), (1546743719,92076987220457,1), (1547229600,64728019993114,0), (1547594100,89424785836864,0), 
  (1547739900,23637800948239,0), (1550558819,103621208784332,0), (1561474260,5868607906639,1), (1561518000,49187255128489,0), (1568006100,85239333941239,1), (1570193100,107310443626864,1), 
  (1570557600,5897724093739,0), (1570703400,66220224581989,1), (1574231760,113598500176639,0), (1578115019,3061177587707,0), (1583315219,111973048405457,1), (1584437760,48451031540389,1), 
  (1590969719,119070119011082,0), (1593666900,108802648215739,0), (1597195260,30071438433514,0), (1600699439,46820727071357,0), (1607401260,91033455174139,0), (1607445000,8242617019114,0), 
  (1608353939,53917797676982,1), (1609923719,4529118687332,0), (1610871419,11413017208832,0), (1616484600,91062571361239,0), (1616630400,25275586472614,1), (1619449319,41385358858082,0), 
  (1627711200,69844150012114,0), (1630364760,7506393431014,0), (1630408500,50825040652864,1), (1630943219,44035278505457,1), (1634758319,55579500069332,1), (1638597719,51132349111082,0), 
  (1639448100,7535509618114,1), (1647005519,66934813038332,0), (1652205719,49737198479207,1), (1653372000,93407464286614,1), (1659860100,3350057722489,1), (1659860219,56834269084832,1), 
  (1662314519,81128954249582,1), (1667514719,63931339690457,0), (1669969019,88226024855207,0), (1670440439,55434265755107,1), (1675169219,71028410296082,0), (1677244439,117791433127607,1), 
  (1678814219,68402754137957,1), (1682823600,45932481356239,0), (1684898939,124888503733232,0), (1686468719,75499824743582,0), (1695070919,89480793870707,1), (1695994319,112356064914332,1), 
  (1699255260,9144178955389,0), (1699299000,52462826177239,1), (1702725419,96577864476332,0), (1707974100,110586014675614,1), (1712012760,116874071225389,1), (1722218760,51726602589139,0), 
  (1728750600,4987843246864,0), (1730937600,27058952932489,1), (1731205019,18893104323332,1), (1731302100,51755718776239,0), (1731447900,112078219264489,0), (1738859519,25990174928957,1), 
  (1739330939,119307901205732,1), (1745226000,11518188067864,1), (1746514019,33087245534582,0), (1747704719,6166904211707,1), (1751714219,15889630975457,0), (1753901100,69641376566239,0), 
  (1754265600,94338142409989,1), (1755359219,13263974817332,1), (1757939760,75929433116014,1), (1761443939,69749724412607,1), (1763013719,20361045422957,0), (1768189500,54100611701614,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 32182460826317, [
  (121500,34634806346942,0), (2775179,118322511177271,1), (2818919,55709190682546,1), (10327619,68431924581421,0), (11178000,5579277970067,0), (15309000,88959025671317,1), 
  (15430619,119931180514546,1), (16159500,106125444315692,1), (16597019,5592953636671,1), (17131500,125744208480692,0), (17617619,15892804823296,1), (25738679,34795449434146,1), 
  (25782419,98291614316296,1), (30739500,22078450660067,1), (31468500,36792523783817,1), (32440500,56411287948817,1), (38394119,36404118771421,0), (47749500,113187852793817,0), 
  (48745919,14764552573171,0), (52172219,112397367102421,0), (61236000,7069749452567,1), (61357500,9522094973192,0), (62524019,90757800904171,1), (63058500,43854932261942,0), 
  (63544619,101057652090796,0), (69114179,31155926046646,1), (71709419,57346976206921,1), (75135719,28870305359296,1), (76666500,66298659818192,0), (85487519,7230739161046,0), 
  (91854000,120622879142567,1), (92704500,11679812410067,1), (94629179,36433234958521,0), (107163000,51289958610692,0), (107284619,38041904295796,0), (108451019,49813162794796,0), 
  (109471619,60113013981421,1), (122593500,110518868976317,0), (125145119,29125071996421,1), (125995500,53075058176942,1), (132435119,102695437615171,0), (133650000,81463340599442,0), 
  (137781000,38733602923817,1), (147258000,103907068155692,1), (153090000,95510167768817,1), (154378019,8868524685421,1), (155398619,19168375872046,1), (160744500,123898450191317,1), 
  (160968179,75376135204771,1), (163519679,38071020482896,0), (164268000,68906984912567,1), (166989719,73090514517421,1), (171072119,114289919263921,1), (176175000,57017875180067,0), 
  (177876000,91350712468817,0), (179577000,125683549757567,1), (183931679,117958558838521,1), (186526919,18040123621921,0), (191484000,113794440025067,1), (192213000,2399027771942,1), 
  (193185000,22017791936942,0), (199138619,82262113453921,1), (200305019,94033371952921,0), (206793000,44461519493192,0), (209446679,123235867750396,1), (221980500,98785738817567,1), 
  (222102000,101238084338192,1), (222102119,124844537087671,0), (222831000,115952157461942,0), (223268519,10506310209796,0), (224289119,20806161396421,1), (237289500,29452818285692,1), 
  (238140000,46619236930067,0), (246232019,53088733843546,1), (252598500,86229383130692,1), (252822179,119596344362896,0), (255373679,82291229641021,1), (255417419,19677909146296,1), 
  (263776500,59626200274442,1), (268029000,19348808119442,1), (268029119,83899898978296,0), (269195519,95671157477296,1), (270216119,105971008663921,1), (278337179,124873653274771,1), 
  (279085500,116402765119442,1), (285889619,74983066678921,1), (301300679,41346591531646,1), (301344419,104842756413796,0), (306301500,35180734855067,1), (309703500,103846409432567,1), 
  (313834500,61116671756942,1), (313956119,42955260868921,1), (317358000,6125206478192,1), (321489000,89504954179442,0), (324264179,83929015165396,1), (325012500,34513488900692,1), 
  (336919619,85537684502671,1), (338086019,97308943001671,0), (344676179,37707068144146,1), (352107000,76948598492567,0), (353929500,113733781301942,0), (362070119,24081732445171,1), 
  (367416000,7615677960692,1), (367537500,10068023481317,0), (369238500,44400860770067,0), (370191179,42984377056021,1), (373661219,78003871090546,0), (382725000,64392242805692,1), 
  (384013019,56364304892296,0), (393198419,22953480195046,0), (396624719,120586294724296,0), (398034000,121168807650692,1), (398155500,123621153171317,0), (399856500,31844505083192,1), 
  (406976519,98946728526046,1), (407997119,109246579712671,0), (413343000,51835887118817,1), (413464500,54288232639442,1), (413566679,39344853668521,0), (416161919,65535903828796,1), 
  (416866500,122953907216942,1), (423670619,78258637727671,0), (424521000,25232704262567,0), (428773500,111064797484442,0), (429940019,15419666782921,1), (436530179,81927277302271,0), 
  (442551719,79641656614921,0), (446634119,120841061361421,0), (453924119,68301941603296,0), (455139000,12676348575692,1), (459270000,96056096276942,1), (462088919,24591265719421,0), 
  (465515219,122224080248671,0), (467046000,787238843192,0), (468747000,35120076131942,1), (470448000,69452913420692,0), (474700619,88813255551421,1), (475867019,100584514050421,0), 
  (482233500,55111458167567,1), (485052419,67173689353171,0), (492561119,79896423252046,1), (493411500,28508275311317,0), (497542500,111888023012567,0), (497664000,114340368533192,1), 
  (498393000,2944956280067,1), (498830519,17057452307296,1), (499851119,27357303493921,0), (513702000,59721521125067,1), (514674000,79340285290067,1), (521794019,59639875941046,0), 
  (528282000,101784012846317,1), (528384179,38001083521,1), (529011000,116498085970067,1), (529983000,10007364758192,1), (530935679,88842371738521,0), (530979419,26229051243796,0), 
  (534405719,123861865773046,0), (538488119,38951785142671,1), (543469500,29998746793817,0), (543591000,32451092314442,0), (544757519,102222299574796,1), (551347679,42620424717271,1), 
  (553899179,5315309995396,1), (558778500,86775311638817,0), (558900000,89227657159442,0), (560601000,123560494448192,0), (574087500,17442391106942,0), (574209000,19894736627567,1), 
  (574311179,85202848351021,0), (574938000,34608809751317,1), (576862679,47897733629146,1), (589518000,76671301472567,0), (589518119,49506402966421,0), (591705119,71577512652046,1), 
  (603296219,125499651297421,0), (604827000,7338380940692,0), (607378619,40589570667046,1), (612481619,92088826600171,0), (614668619,114159936285796,1), (615883500,104392337940692,1), 
  (620136000,64114945785692,1), (626259719,41972589554296,0), (635323500,118439165110067,1), (635445119,8561764857046,1), (642978000,20717962155692,0), (643099500,23170307676317,1), 
  (643201679,86840633875396,0), (643828500,37884380800067,1), (644800500,57503144965067,1), (645753179,49535519153521,1), (645796919,113031684035671,1), (649223219,84555013188046,0), 
  (658287000,77494527000692,1), (658408500,79946872521317,1), (658408619,51144188490796,0), (659137500,94660945645067,1), (659575019,62915446989796,0), (660109500,114279709810067,1), 
  (661810500,22503061721942,1), (673596000,8161606468817,1), (673717500,10613951989442,0), (675418500,44946789278192,0), (676269119,42227356191421,1), (682538519,105497870623546,1), 
  (688905000,64938171313817,0), (689026500,67390516834442,0), (689755500,82104589958192,1), (691680179,8590881044146,0), (695150219,43610375078671,1), (699232619,84809779825171,0), 
  (704335500,124167081679442,1), (704335619,10199550381421,0), (705064500,12771669426317,1), (705502019,21970808880421,0), (714643679,51173304677896,0), (714687419,114669469560046,1), 
  (719644500,54834161147567,0), (720373500,69548234271317,0), (734832000,109158380471942,1), (734953500,111610725992567,0), (735055679,4951357656646,1), (745159619,43865141715796,1), 
  (746010000,82555197615692,1), (750141000,39825459940067,1), (750262619,95364397648921,1), (752449619,117435507334546,0), (753664500,110943480038192,1), (760570679,10228666568521,0), 
  (764040719,45248160603046,0), (765450000,96602024785067,0), (768123119,86447565349546,0), (768973500,41610559506317,0), (774392519,23608594404796,1), (775413119,33908445591421,1), 
  (776628000,69998841928817,0), (780880500,29721449773817,0), (783577919,116307255084421,1), (788535000,58109732196317,1), (790236000,92442569485067,0), (796189619,54419759539546,1), 
  (798376619,76490869225171,1), (799591500,29054203819442,0), (805545000,23109648953192,1), (807246000,57442486241942,1), (809967719,4303522493671,0), (819031500,43101030988817,0), 
  (819882000,60267449633192,1), (821340119,119073292858921,0), (822555000,114219051086942,1), (826909679,49171566814771,1), (834340500,99877595833817,0), (835191000,117044014478192,0), 
  (836163000,10553293266317,0), (842116619,13475121430171,0), (844303619,35546231115796,0), (849649500,30544675301942,1), (849771000,32997020822567,0), (850500000,47711093946317,1), 
  (851472000,67329858111317,1), (852424679,54448875726646,1), (852468419,117945040608796,0), (859977119,4558289130796,0), (864958500,87321240146942,1), (865080000,89773585667567,0), 
  (865080119,56057545063921,0), (865809000,104487658791317,1), (866781000,124106422956317,0), (867267119,78128654749546,0), (872836679,8226928705396,1), (875388179,97031299360396,1), 
  (875431919,34417978865671,1), (880267500,17988319615067,1), (881118000,35154738259442,0), (882940619,47140712764546,1), (888043619,98639968697671,0), (889210019,110411227196671,0), 
  (890230619,120711078383296,0), (895576500,74764884460067,0), (895698000,77217229980692,0), (898351679,13504237617271,0), (898395419,77000402499421,1), (899100000,19773419181317,1), 
  (901821719,48523731651796,0), (905904119,89723136398296,0), (910885500,5431963928192,1), (912173519,26884165453546,1), (918763679,93391775972896,1), (921315179,56086661251021,1), 
  (922063500,104938266448817,1), (926194500,62208528773192,0), (926316000,64660874293817,1), (929718000,7217063494442,1), (935137019,69466589087296,0), (936157619,79766440273921,1), 
  (944278679,98669084884771,0), (950980500,58049073473192,0), (952681500,92381910761942,1), (956812500,49652173086317,1), (956934119,100277754222046,0), (958100519,112049012721046,0), 
  (965317500,95206874153192,0), (967242179,15142023141646,0), (967990500,23048990230067,1), (970712219,50161517176171,1), (979897619,16750692478921,1), (980626500,25873953621317,1), 
  (981064019,28521950977921,1), (981598500,45492717786317,1), (982084619,38821802164546,1), (990249419,121220611657546,0), (995085000,65484099821942,0), (995935500,82650518466317,1), 
  (996907500,102269282631317,1), (997758119,7833860179546,1), (1002861119,59333116112671,1), (1004027519,71104374611671,1), (1005048119,81404225798296,1), (1010394000,122260664666942,1), 
  (1012216500,32936362099442,0), (1013169179,100306870409146,1), (1013212919,37693549914421,0), (1016639219,9216879066796,0), (1025703000,52927744135067,1), (1025824500,55380089655692,1), 
  (1025824619,101915539746421,0), (1026553500,70094162779442,0), (1026991019,113686798245421,1), (1036176419,80275973548171,1), (1039602719,51799302700546,0), (1043685119,92998707447046,1), 
  (1048788119,18388478003296,1), (1049954519,30159736502296,0), (1056544679,96667347021646,0), (1059139919,122858397181921,1), (1059844500,111489408546317,1), (1062566219,94381726334296,0), 
  (1071630000,97147953293192,1), (1071751500,99600298813817,0), (1072918019,72742160136046,0), (1079508179,13140285278521,0), (1082808000,70544770436942,0), (1086939000,27815032761317,0), 
  (1090462500,98933052859442,1), (1094715119,103553325270796,1), (1095881519,115324583769796,1), (1096902119,125624434956421,1), (1098117000,1211849905067,1), (1105066919,81913759072546,1), 
  (1111725000,23655577461317,0), (1113426000,57988414750067,0), (1117557000,15258677074442,0), (1121080500,86376697172567,1), (1125211500,43646959496942,1), (1126062000,60813378141317,1), 
  (1135539119,11109431228296,1), (1136389500,17043776640692,1), (1140520500,100423524341942,0), (1140642119,62608687161421,0), (1141371000,117589942986317,1), (1141808519,74379945660421,1), 
  (1142343000,11099221774442,0), (1142829119,84679796847046,0), (1150950179,103582441457896,0), (1155829500,31090603810067,1), (1155951000,33542949330692,1), (1156680000,48257022454442,1), 
  (1163605619,105191110795171,0), (1164772019,116962369294171,1), (1165792619,1152735103921,0), (1171138500,87867168655067,1), (1172961000,124652351464442,1), (1173913679,20055379714771,1), 
  (1173957419,83551544596921,0), (1181466119,96274278495796,0), (1186447500,18534248123192,1), (1186569000,20986593643817,0), (1186569119,21664049052046,0), (1187735519,33435307551046,1), 
  (1194325679,99942918070396,0), (1196877179,62637803348521,1), (1200347219,97657297383046,0), (1201756500,75310812968192,0), (1201878000,77763158488817,0), (1204429619,12747216752671,0), 
  (1210699019,76017731184796,1), (1211719619,86317582371421,0), (1217065500,5977892436317,0), (1217916000,23144311080692,0), (1219840679,105220226982271,1), (1220589000,77095912534442,0), 
  (1223310719,14130235639921,0), (1232496000,65206802801942,0), (1232496119,106828896319546,1), (1235898000,7762992002567,0), (1240252679,58998279961021,0), (1247683500,119531022126317,0), 
  (1247805000,121983367646942,1), (1251207000,64539556847567,1), (1255459619,23301834576421,1), (1257646619,45372944262046,1), (1258861500,92927839270067,0), (1263114000,52650447115067,0), 
  (1269237719,99295082907421,0), (1274170500,23594918738192,1), (1278301500,106974666439442,0), (1279589519,77655516709171,1), (1285956000,9253463485067,1), (1286077500,11705809005692,0), 
  (1288731179,106858012506646,0), (1289479500,80371483583192,0), (1292201219,15768021164296,1), (1296283619,56967425910796,0), (1297134000,108759766005692,0), (1301386500,68482373850692,0), 
  (1302115500,83196446974442,0), (1311694679,23330950763521,1), (1311738419,86827115645671,1), (1317424500,13863526442567,0), (1318396500,33482290607567,1), (1319247119,99549849544546,0), 
  (1325516519,36710878599796,0), (1326537119,47010729786421,1), (1331883000,53473672643192,1), (1332004500,55926018163817,0), (1332106679,103218489119146,1), (1333705500,90258855452567,0), 
  (1334658179,65913374397271,1), (1334701919,3300053902546,1), (1342210619,16022787801421,1), (1347313619,67522043734546,1), (1349500619,89593153420171,1), (1357621679,108495798031021,0), 
  (1357665419,45882477536296,1), (1361091719,17405806688671,1), (1362501000,40917316956317,0), (1362622500,43369662476942,0), (1370277119,110104467368296,1), (1371443519,121875725867296,1), 
  (1377810000,97693881801317,1), (1378660500,114860300445692,0), (1380585179,24968736287896,0), (1393240500,30813306790067,1), (1395427619,48648515310796,0), (1403548679,67551159921646,1), 
  (1404297000,1757778413192,1), (1411101119,17660573325796,0), (1416204119,69159829258921,1), (1418391119,91230938944546,0), (1423737000,15804605582567,0), (1423858500,18256951103192,1), 
  (1429982219,19043592213046,0), (1431513000,46645233525692,1), (1433214000,80978070814442,1), (1439046000,72581170427567,1), (1439167619,111742252892671,0), (1440334019,123513511391671,0), 
  (1441354619,7703877201421,1), (1446700500,100969452850067,1), (1448523000,11645150282567,1), (1449475679,26606521812271,0), (1457028119,102825420593296,0), (1462009500,31636532318192,1), 
  (1462131000,34088877838817,1), (1462131119,28215191149546,1), (1462860000,48802950962567,1), (1463297519,39986449648546,1), (1463832000,68421715127567,1), (1464318119,50286300835171,1), 
  (1479141000,125198279972567,0), (1479991619,19298358850171,1), (1486261019,82568873282296,0), (1492627500,19080176631317,1), (1492749000,21532522151942,0), (1493478000,36246595275692,0), 
  (1495446419,49158048585046,0), (1507936500,75856741476317,1), (1508058000,78309086996942,0), (1508787000,93023160120692,1), (1518366179,28244307336646,1), (1518409919,91740472218796,1), 
  (1523245500,6523820944442,1), (1525068000,43309003753817,1), (1531021619,29852976673921,0), (1532188019,41624235172921,1), (1538554500,63300385789442,1), (1538676000,65752731310067,1), 
  (1539405000,80466804433817,0), (1541329679,70826730970396,0), (1541373419,8213410475671,1), (1544799719,105846225004921,1), (1548882119,20936144374546,0), (1549732500,36697202933192,0), 
  (1557387000,65085485355692,1), (1569294000,53196375623192,0), (1571845619,63518568008296,0), (1580350500,24140847246317,0), (1584481500,107520594947567,1), (1587256679,29882092861021,0), 
  (1587300419,93378257743171,0), (1588005000,52529129668817,0), (1593958500,46584574802567,0), (1595659500,80917412091317,0), (1599790500,38187674415692,0), (1599912119,31490762198296,0), 
  (1607566500,69028302358817,0), (1609267500,103361139647567,0), (1610263919,9851196000046,0), (1617772619,22573929898921,1), (1618623000,39972773981942,0), (1622875619,74073185832046,1), 
  (1623604500,14409454950692,1), (1624576500,34028219115692,1), (1625062619,96144295517671,1), (1626277500,68361056404442,1), (1630632179,26242569473521,1), (1633183679,115046940128521,1), 
  (1638184500,56471946671942,0), (1648026119,12617233774546,1), (1653595679,68824993107271,1), (1655194500,21471863428817,1), (1656147179,31519878385396,0), (1656190919,95016043267546,0), 
  (1668681000,41463245464442,1), (1669531500,58629664108817,1), (1669969019,44899806221671,0), (1670503500,78248428273817,0), (1679110679,74102302019146,1), (1679154419,11488981524421,1), 
  (1684840500,115406228953817,1), (1685812500,8915507741942,0), (1686663119,24211715423296,0), (1692932519,87482229855421,0), (1699299000,28906889777567,1), (1699420500,31359235298192,0), 
  (1700149500,46073308421942,1), (1702074179,116684725652896,1), (1714608000,85683454622567,1), (1714729500,88135800143192,1), (1714729619,118293394990171,1), (1715896019,3955168112296,0), 
  (1716916619,14255019298921,0), (1718131500,30691989343817,0), (1722486179,70462778631646,0), (1728507719,68177157944296,0), (1729917000,16350534090692,0), (1732590119,109376562690796,0), 
  (1737693119,34766333247046,1), (1739880119,56837442932671,1), (1741095000,115856836611317,1), (1748749500,18135633656942,0), (1753002000,103967726878817,1), (1756404000,46523916079442,0), 
  (1762843619,99419866566421,0), (1768189500,32182460826317,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (238206805711875, 39218800221308, [
  (340200,182967842282933,0), (365159,149773912738804,1), (2602800,114345687932183,0), (3389159,21103281274429,0), (4303919,137610355983454,0), (4951800,199444099455308,0), 
  (5090159,23165677860679,0), (5103000,51593179738808,0), (5838480,94665841395833,0), (6760919,167056796131579,0), (7241519,209987381579329,1), (7917480,205576946700833,1), 
  (8262119,68300736103954,0), (8461919,169119192717829,0), (8942519,212049778165579,1), (9963119,70363132690204,0), (10054800,211818478972808,1), (11788319,51402178678204,0), 
  (12808919,147922338914704,1), (13456800,220068065317808,1), (13608000,72217145601308,0), (14509919,149984735500954,0), (15746519,220299364510579,1), (16615919,73135910322829,1), 
  (16966800,122709851865308,1), (16966919,179431175649079,1), (17350200,224215774007933,0), (17571600,7719784423058,1), (18316919,75198306909079,1), (19446480,127664186775833,1), 
  (20293319,61714161609454,1), (21313919,158234321845954,0), (21994319,63776558195704,0), (22100159,43789643723179,0), (23014919,160296718432204,0), (23662800,6610018640933,1), 
  (24715800,167967999174683,1), (25471800,143333817727808,1), (25471919,189743158580329,1), (26076600,28343750285558,1), (26628480,12742865886458,0), (27064800,14859604985933,0), 
  (28798319,72026144540704,1), (29818800,180342378692183,1), (30574800,155708197245308,0), (30605159,54101626654429,0), (31519919,170608701363454,1), (32306159,56164023240679,1), 
  (32319000,117589870498808,0), (34457519,4778921247454,1), (34581600,48967716148058,1), (35677919,202117538097829,0), (35721000,125839456843808,0), (36061200,31381693193558,1), 
  (36456480,168912118500833,1), (37179119,103361478070204,0), (37787159,195146637636304,1), (39004319,84400524058204,1), (39463200,39631279538558,0), (40672800,47857950365933,0), 
  (41559480,181286498018333,1), (41725919,182983080880954,1), (42481919,210367124442829,1), (42962519,15090904178704,1), (43426800,213340724072183,1), (43638480,53990797611458,1), 
  (43831919,106134255702829,1), (43983119,111611064415204,1), (45532919,108196652289079,0), (45927000,150588215878808,1), (46662480,193660877535833,0), (47615159,74725592516929,1), 
  (48189600,81966061528058,1), (48529919,191232667225954,1), (50064480,201910463880833,0), (51931800,233964689934683,1), (52687800,209330508487808,1), (52687919,222741503960329,1), 
  (53071200,72629624918558,1), (53168519,27465283696204,0), (54037919,118508635220329,1), (54189119,123985443932704,1), (54432000,171212181741308,1), (55167480,214284843398333,1), 
  (57034800,8132263740308,0), (57246480,86989142991458,1), (57715319,107086886506954,1), (57821159,87099972034429,1), (58735919,203607046743454,0), (59383800,93230675263433,1), 
  (59972519,35714870041204,0), (60436800,16381850085308,0), (60841919,126758221565329,0), (61192800,229954474350308,1), (61192919,233053486891579,0), (62542919,128820618151579,1), 
  (62785800,101480261608433,0), (62937000,191836147603808,0), (63302159,226082586430054,0), (64519319,115336472851954,1), (65003159,228144983016304,0), (65539800,28756229602808,1), 
  (66326159,97411954965679,0), (66679200,105627970298558,1), (68027159,99474351551929,0), (69697800,12371634500933,1), (70178519,48089249558704,1), (70302600,135588372770558,0), 
  (71047919,139132601082829,0), (71199119,144609409795204,0), (71782200,118002349816058,0), (71807159,236394569361304,1), (72900119,146671806381454,0), (73508159,250160235679,1), 
  (74044800,49380195465308,1), (75405600,147962752288058,1), (75745919,224231012605954,0), (76393800,134478606988433,0), (76545000,224834492983808,0), (77280480,29700348928958,0), 
  (78683519,58401232489954,0), (79147800,61754574982808,1), (79359480,140611454233958,0), (79552919,149444584014079,1), (79704119,154921392726454,0), (79903919,17533043628454,1), 
  (80384519,60463629076204,0), (81253919,151506980600329,0), (81405119,156983789312704,0), (81496800,146852986505933,1), (81648000,237208872501308,1), (82383480,42074728446458,0), 
  (83305800,45369979880933,1), (83910600,168586718150558,1), (84250919,234542995537204,1), (85037159,120098317414429,0), (85050000,7251653134433,1), (88408800,57744359398433,1), 
  (88408919,27845026559704,0), (88792200,159250281541058,1), (88889519,70775612007454,1), (89013600,180961097668058,1), (89758919,161818963531579,0), (90001800,167476952368433,0), 
  (90153000,19626032651933,0), (90518159,20874126098179,0), (90888480,62698694308958,1), (92755800,94752920362808,0), (92755919,6648172756579,1), (93436319,150397214818204,0), 
  (93542159,130410300345679,1), (95104800,179851331885933,1), (95693519,79025198352454,1), (96157800,103002506707808,1), (98263919,172130946462829,1), (98415119,177607755175204,1), 
  (98506800,188100918230933,1), (98658000,40249998514433,1), (99393480,83322660171458,1), (100240319,158646801163204,0), (101941319,160709197749454,0), (102047159,140722283276929,1), 
  (102961919,19022552274079,0), (105418800,98992291123433,0), (105418919,48468992422204,1), (106920119,187919738106454,0), (107119919,50531389008454,1), (107163000,60873964376933,1), 
  (107503200,204623006438558,0), (107898480,103946626033958,1), (109765800,136000852087808,0), (110521800,111366670640933,0), (112114800,221099263610933,1), (112253159,153096662794429,0), 
  (112266000,73248343894433,0), (113001480,116321005551458,1), (114404519,101711560801204,1), (115425119,198231721037704,0), (116008200,225246972301058,1), (117217800,233473643128433,0), 
  (117369000,85622723411933,1), (117734159,53872471478179,1), (118270800,156624817950308,1), (118951319,181333163611954,0), (119026800,131990636503433,1), (119631600,17000569061183,1), 
  (120758159,163408645725679,1), (121672919,41708914722829,0), (124129919,71155354870954,0), (124513200,7664132451683,1), (124610519,114085940318704,0), (125479919,205129291842829,1), 
  (125874000,106246689274433,0), (126609480,149319350931458,0), (127456319,191645146543204,1), (128136600,37624534923683,1), (128688480,22023650524583,0), (129263159,173720628656929,0), 
  (129616200,20038511969183,1), (130177919,52020897654079,1), (132283919,213378878187829,0), (132634800,164988981883433,0), (132634919,81467337802204,0), (133791480,34398030042083,0), 
  (135114480,169943316793958,0), (136445159,76558833926929,0), (136981800,201997542847808,1), (137193480,42647616387083,0), (137662319,204019526060704,1), (139330800,48889148659058,1), 
  (139469159,186095008174429,1), (140217480,182317696311458,0), (141139800,185612947745933,1), (141620519,134709906181204,0), (142296480,55021995904583,0), (142489919,225753257705329,1), 
  (142641119,231230066417704,1), (143249159,84808420271929,1), (143619480,190567282656458,1), (144342119,233292463003954,1), (146167319,214331508991954,1), (146242800,197987327263433,0), 
  (146626200,61286443694183,0), (147835800,69513114521558,1), (148722480,202941662173958,1), (148888919,74707260102829,0), (149644919,102091303664704,1), (150125519,145021889112454,0), 
  (150589800,234995888227808,0), (150801480,75645961767083,0), (150994919,236065240636579,1), (151345919,104153700250954,0), (151826519,147084285698704,1), (152847119,5397640223329,0), 
  (153090000,172243380034433,1), (153455159,97182799789429,0), (153991800,5038668860933,0), (154672319,224643491923204,1), (154778159,204656577450679,0), (156492000,180492966379433,0), 
  (157393919,85019243034079,0), (159094800,17413048378433,0), (159850919,114465683182204,1), (160234200,94284789074183,1), (160331519,157396268629954,1), (161352119,15709623154579,1), 
  (161443800,102511459901558,0), (161595000,192867345896933,1), (164878319,237017871440704,1), (164984159,217030956968179,0), (167135519,165645854974954,1), (167599800,38037014240933,1), 
  (168004919,18482400787204,0), (168355800,13402832794058,0), (168355919,124777666113454,0), (168836519,167708251561204,0), (168960600,136619571063683,1), (169512480,121018686664583,0), 
  (169857119,26021606085829,1), (169948800,123135425764058,0), (170100000,213491311759433,1), (170465159,117806765651929,1), (170835480,18357167704583,1), (172914480,129268273009583,1), 
  (173489159,227342939899429,1), (173842200,127283134454183,1), (176860919,135089649044704,0), (177341519,178020234492454,1), (177465600,157243536926183,1), (178210919,30856780304704,1), 
  (178605000,234115277621933,1), (178970159,128118748583179,1), (181963800,46401178174058,0), (181994159,237654922830679,0), (182908919,115955191827829,0), (183695159,1510513705054,1), 
  (184443480,51355513084583,0), (184609919,118017588414079,1), (186715919,41168763235954,1), (186867119,46645571948329,1), (187066919,147464028562204,0), (187450200,160281479834183,0), 
  (187547519,190394614009954,0), (188568119,48707968534579,0), (188811000,20657230945058,0), (189712800,91659325483433,0), (191073600,190241882306183,0), (192200159,11822496636304,1), 
  (192213000,28906817290058,0), (194815800,104033705000933,0), (195220919,51480746167204,0), (195571919,157776011493454,0), (196052519,200706596941204,1), (196176600,202616261823683,0), 
  (196921919,53543142753454,0), (199578600,210865848168683,0), (200599319,42121394040079,1), (201619919,138641554276579,0), (202267800,201506496041558,1), (202856519,208956183286204,0), 
  (204076800,100023489416558,0), (204557519,211018579872454,0), (204681600,223240227686183,1), (205426919,63855125684704,1), (205578119,69331934397079,1), (205669800,209756082386558,1), 
  (205821000,61905162670058,0), (206186159,161117093963179,1), (206556480,104977824327083,1), (208423800,137032050380933,1), (209104319,52433376971329,1), (209210159,32446462498804,0), 
  (210124919,148953537207829,0), (210772800,222130461904058,1), (210924000,74279542187558,0), (211659480,117352203844583,0), (213062519,221330562803704,1), (214326000,82529128532558,1), 
  (214666200,226278170594183,1), (215061480,125601790189583,0), (216392159,173491473480679,0), (217684800,133021834796558,0), (218068200,234527756939183,1), (219429000,94903508050058,0), 
  (220164480,137976169707083,1), (221567519,231642545734954,1), (222588119,89955900259579,0), (223171200,8695330744808,1), (223268519,233704942321204,1), (224137919,86541488133454,0), 
  (224289119,92018296845829,1), (224532000,107277887567558,0), (224897159,183803456411929,0), (225267480,150350549224583,0), (226220159,53070428361304,1), (227921159,55132824947554,1), 
  (228669480,158600135569583,1), (228835919,171639899656579,1), (230536800,190654361623433,0), (231292800,166020180176558,0), (232642919,96853471064704,1), (232885800,37545967434683,0), 
  (233037000,127901853430058,1), (235299600,59279699079308,1), (235639800,203028741140933,1), (235639919,179889486001579,0), (235851480,43678814680208,1), (236426159,65444807878804,0), 
  (236779200,41693676124808,1), (237988800,49920346952183,0), (239797800,186644146039058,1), (239797919,211398322735954,1), (240278519,16122102471829,1), (240402600,71654078596808,1), 
  (241390800,58169933297183,1), (242277480,191598480949583,1), (243608159,206489818860679,0), (244144800,223652707003433,0), (244356480,64302780542708,0), (244900800,199018525556558,1), 
  (244931159,75756790810054,1), (245284200,62317641987308,0), (245845919,192263865519079,1), (246645000,160900198810058,1), (248302919,221710305667204,0), (248907600,92278044459308,0), 
  (250003919,223772702253454,1), (250047000,169149785155058,1), (250782480,212222446812083,1), (252649800,6069867154058,0), (253330319,106055688213829,0), (254010600,104652423976808,0), 
  (254350919,202575848450329,0), (254998800,91168278677183,1), (255150000,181524164672558,1), (255885480,224596826329583,0), (256051919,204638245036579,1), (257752800,18444246671558,1), 
  (258892200,95315987367308,1), (258989519,38808464920579,1), (260010119,135328625157079,0), (261154800,26693833016558,0), (261835319,116367671145079,1), (262515600,125276389839308,0), 
  (263067480,109675505440208,0), (263503800,111792244539683,0), (263655000,202148130535058,0), (264556919,214950227967829,1), (265793519,47058051265579,0), (266662919,138101402789704,1), 
  (267013919,6189862404079,0), (267397200,115939953229808,0), (268363919,140163799375954,0), (268515119,145640608088329,0), (268758000,214522510052558,1), (269123159,237425767654429,1), 
  (269493480,19388365997708,0), (270340319,126679654076329,1), (271572480,130299471302708,0), (272147159,108755136190054,0), (272500200,128314332747308,1), (276123600,158274735219308,1), 
  (276868919,150475782307204,0), (277111800,144790589919683,1), (277998480,40012331860208,0), (279329159,11593341460054,1), (280546319,139054033593829,0), (282214800,157164969437183,1), 
  (282353159,121129515707554,1), (283101480,52386711377708,0), (284023919,26813828266579,1), (285768000,17563636065683,0), (286108200,161312678127308,0), (286503480,60636297722708,1), 
  (288370800,92690523776558,0), (289051319,149366016525079,1), (289126800,68056342329683,0), (289157159,129379102052554,0), (289731600,191273080599308,0), (290071919,7679371049704,1), 
  (290858159,131441498638804,0), (290871000,29938015583183,0), (293009519,80056396645579,1), (293878919,171099748169704,1), (294710519,82118793231829,1), (296339159,32217307322554,1), 
  (296709480,85385056757708,0), (297631800,88680308192183,1), (298788480,196296162062708,0), (299224800,198412901162183,1), (299363159,141753481570054,1), (300111480,93634643102708,0), 
  (301978800,125688869156558,1), (302383919,181411731100954,1), (302734800,101054687709683,0), (303118200,202560609852308,1), (303339600,224271425979308,0), (304084919,183474127687204,1), 
  (304479000,62936360963183,0), (305214480,106009022620208,0), (306741600,232521012324308,0), (307081800,138063248674058,1), (307081919,28303336912204,1), (307868159,152065464501304,0), 
  (308782919,30365733498454,0), (310019519,100680362508079,1), (310483800,146312835019058,0), (310888919,191723714032204,0), (311239919,59812173646579,0), (312589919,193786110618454,0), 
  (312832800,231411246542183,0), (312984000,83560326825683,0), (315586800,158687214536558,0), (316342800,134053033089683,1), (316373159,162377447432554,1), (316726200,235558955232308,1), 
  (317287919,40677716429704,0), (317935800,5578820347808,1), (318074159,164439844018804,1), (321829200,9726529037933,1), (321854159,63153256116304,0), (322224480,147256954345208,1), 
  (323555159,65215652702554,1), (324091800,179311180399058,1), (324847800,154676998952183,1), (325452600,39686931509933,0), (325792919,50989699360954,0), (326440800,26202786210308,1), 
  (327493919,53052095947204,0), (328249919,80436139509079,0), (328730519,123366724956829,1), (329751119,219886885193329,1), (331452119,221949281779579,1), (331543800,38577165727808,0), 
  (332060159,75527635633804,0), (332596800,199935146261558,1), (333277319,202988327767579,0), (334297919,61301682292204,0), (335084159,185063809881304,1), (335998919,63364078878454,0), 
  (337235519,133678707888079,1), (338455919,92810519026579,0), (338839200,50974460762933,0), (339957119,232261264710829,1), (340048800,59201131590308,1), (340200000,149557017585683,0), 
  (340935480,192629679242708,0), (341782319,213300310698829,1), (342462600,80934863234933,0), (343942200,63348840280433,0), (345151800,71575511107808,1), (345740519,143990690819329,0), 
  (346204800,232933491641558,0), (346609919,235034042343454,0), (346960800,208299310194683,0), (347441519,146053087405579,0), (348117480,77708358353333,1), (348310919,237096438929704,0), 
  (348462119,4366441930204,1), (348553800,79825097452808,0), (349440480,213253645105208,0), (352094159,205687775743804,0), (353656800,92199476970308,1), (353795159,207750172330054,0), 
  (355465800,228923276057183,0), (355465919,113434484889079,0), (355946519,156365070336829,1), (356815919,9201616149079,1), (356967119,14678424861454,1), (357210000,190804949310683,0), 
  (357550200,96347185660433,1), (358668119,16740821447704,0), (360493319,235986673147579,1), (360568800,3090849862808,0), (360952200,104596772005433,0), (361513919,94300027672204,0), 
  (362313000,203179328828183,1), (363048480,8045184773333,0), (364451519,166677053268079,1), (364915800,40099410827183,0), (365320919,19513599080329,1), (365472119,24990407792704,1), 
  (366055200,116971151522933,1), (366152519,168739449854329,0), (367173119,27052804378954,1), (367416000,215553708345683,1), (369073800,23714815725308,1), (369104159,226311741606304,0), 
  (370018919,104612010603454,1), (370230480,131330669595833,0), (370805159,228374138192554,1), (370818000,223803294690683,0), (371553480,28669150635833,0), (371719919,106674407189704,0), 
  (373420800,60723376689683,1), (374657519,179051432785579,0), (375526919,31887978597829,0), (375678119,37364787310204,1), (375921000,236177674208183,0), (376656480,41043530153333,0), 
  (378735480,151954635458333,0), (379310159,479315411929,1), (380224919,116986390120954,0), (381461519,187301019130579,0), (381925800,81347342552183,1), (382330919,40137564942829,1), 
  (382681800,56713161105308,1), (382681919,146432830269079,0), (383162519,189363415716829,0), (383838480,164329014975833,1), (384031919,42199961529079,0), (384183119,47676770241454,1), 
  (386008319,28715816229454,0), (387028800,93721722069683,1), (387240480,172578601320833,1), (387784800,69087540622808,1), (388168200,170593462765433,1), (388729919,127298373052204,1), 
  (389377800,178820133592808,0), (389516159,12853694929429,0), (391667519,199675398648079,1), (392343480,184952980838333,1), (392887919,158807209786579,1), (392931000,39218800221308,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1947014962827281, [
  (10993320,1088816387918606,0), (18370800,1462558004717156,1), (20995319,1361259578683678,0), (24251519,175499392823428,1), (27254999,675265226165203,1), (28955999,791790633288328,1), 
  (30618000,1854207116446031,0), (41611320,996008541537356,0), (48211200,1957415334183656,0), (48988800,1369750158335906,0), (67116719,1396850651200678,0), (72229320,903200695156106,1), 
  (82231319,1268451732302428,1), (85487519,82691546442178,1), (88490999,582457379783953,0), (90191999,698982786907078,0), (90736200,637481518983656,1), (94138319,2084129582164303,1), 
  (97200119,1865103064704553,0), (101146320,1291962451664231,0), (109447200,1771799641421156,1), (110905200,133962123854906,1), (112509119,769970477405803,1), (122472000,1575783577302281,0), 
  (127672319,399888141407428,1), (128352719,1304042804819428,0), (141523200,41154277473656,1), (146723519,2133744951467803,1), (151427999,606174940525828,0), (151972200,451865826221156,1), 
  (162382320,1106346758901731,1), (165035999,1538378197510828,1), (170683200,1586183948658656,1), (182590200,359057979839906,0), (182930400,1977833060387531,0), (183708000,1390167884539781,0), 
  (204703319,1082836039539928,1), (207959519,2040937105086553,1), (213548400,1885025214006281,0), (216610319,1898513889401803,0), (217387800,859307003239031,1), (223268519,945804517787803,0), 
  (223618320,920731066139231,1), (231919200,1400568255896156,0), (240628320,392757540059231,0), (243826200,173442287077406,0), (248005800,766499156857781,0), (250144319,214272448644928,1), 
  (254236320,827923219757981,1), (263995200,1813784143355531,1), (265939319,990028193158678,0), (266133719,23294524758178,0), (269195519,1948129258705303,1), (274784400,1699409521243781,0), 
  (284504519,852996671406553,1), (293155319,710573455721803,1), (301864320,207141847296731,1), (311380319,121464602263678,1), (321489000,972532575824156,0), (326689319,1170193266371803,1), 
  (327369719,2074347929783803,1), (332482320,114334000915481,0), (335135999,327751401382078,1), (336020400,1513793828481281,0), (339082319,1712898196639303,0), (339859800,488075617714031,0), 
  (348743999,1259954658367078,0), (350444999,1376480065490203,0), (354391319,617765609340553,1), (357453119,398739091880803,1), (369700200,982932947180531,1), (370477800,395267771332781,0), 
  (387925319,1077385419990553,0), (400318200,890125100799281,0), (409979999,1167146811985828,1), (415627319,524957762959303,1), (422635320,317480064661106,0), (443961000,601301190299156,1), 
  (449161319,984577573609303,1), (449841719,1888732237021303,0), (453253320,224672218279856,1), (461554200,704509408036781,0), (463012200,1210533141877406,1), (464956319,1760333318123053,0), 
  (468212519,574573132262803,1), (473461200,1621244690624906,1), (474579000,508493343917906,1), (476863319,432149916578053,1), (483871320,131864371898606,1), (486524999,2123067629712703,0), 
  (495234119,1261852063226428,1), (504079200,1528436844243656,0), (505197000,415685497536656,0), (522790200,518893715274281,1), (524248200,1024917449114906,0), (526192319,1667525471741803,0), 
  (526386719,700791803341303,1), (532451999,981531119223328,0), (538099319,339342070196803,1), (547760999,2030259783331453,0), (554866200,932109602733656,1), (556470119,1169044216845178,0), 
  (565655400,817734980621906,0), (575725320,1997302084161731,1), (587428319,1574717625360553,1), (590684519,388957439500303,0), (596273400,724927134240656,0), (599335319,246534223815553,1), 
  (600112800,1843070174880281,1), (608996999,1937451936950203,1), (614644319,1295262887923678,1), (626891400,632119287859406,0), (630730800,1750262328499031,0), (642978000,2141911440227906,0), 
  (653971320,1283712865319231,0), (656624999,912440833583953,1), (660571319,153726377434303,0), (663973319,386777191680553,0), (667229519,1344878257227178,0), (670232999,1844644090568953,0), 
  (675880319,1202455041542428,0), (678942119,983428524082678,1), (684589320,1190905018937981,1), (694105319,613346188084303,0), (704214000,1956295747465406,1), (728465519,1252070410845928,1), 
  (734832000,1863487901084156,0), (745825320,1005289326175481,0), (755487119,1939349341809553,0), (765450000,1770680054702906,1), (771330719,329560417816303,1), (783043200,1873888272440531,0), 
  (786445319,201161498918053,1), (786639719,1378289081924428,0), (789701519,1159262564464678,0), (794950200,646762303621781,1), (798352319,1016839348779928,0), (813661200,1781080426059281,1), 
  (825908400,28868286381281,1), (826686000,1585064361940406,1), (847681319,108353652536803,1), (853940999,1566220551425203,0), (856186200,461146610859281,1), (866246519,2115183382191553,0), 
  (869249999,471087964126453,0), (877959119,1753733649047053,1), (883606320,587654017459856,0), (886804200,368338764478031,1), (890983800,961395634258406,0), (920824319,831223656017428,0), 
  (921601800,868587787877156,1), (930485999,378280117745203,1), (936133319,1879952320125553,1), (948380400,1801498152263156,1), (964467000,1167429053224781,0), (970347719,1099865542780678,0), 
  (975460320,309230478316106,1), (982837800,682972095114656,0), (991721999,285472271363953,0), (995085000,1074621206843531,0), (997369319,1787144473744303,0), (1006078320,216422631934856,1), 
  (1013455800,590164248733406,0), (1030903319,102903032987428,0), (1043296200,1085021578199906,1), (1046698319,878658777501178,0), (1055203200,2001756860788031,0), (1058605319,1694336627363053,0), 
  (1067314320,30806939172356,1), (1073914200,992213731818656,1), (1075372200,1498237465659281,1), (1076976119,380177522604553,0), (1085821200,1908949014406781,0), (1086939000,796197667699781,0), 
  (1092139319,10095186606178,1), (1092819719,914249850018178,1), (1096231320,419568695680481,0), (1105990200,1405429619278031,1), (1108128719,1962978514126303,0), (1111190519,1743951996666553,1), 
  (1119841319,1601528780981803,1), (1129502999,1148585242709578,0), (1136608200,1312621772896781,0), (1147057200,1723333321644281,0), (1147397400,1198247150785031,0), (1157467320,233953002917981,0), 
  (1165768200,713790192674906,0), (1169364719,1870170667745053,0), (1172426519,1651144150285303,0), (1177675200,1630525475263031,1), (1187735519,556011562986553,0), (1190738999,1055777396328328,0), 
  (1199448119,194561829842053,1), (1208633400,1012631458022531,0), (1212472800,2130774498662156,1), (1218703320,48337310155481,1), (1228462200,1034198233753031,0), (1233662519,1558336303904053,1), 
  (1235713320,1664225035482356,1), (1248971519,463203716605303,0), (1251974999,962969549947078,1), (1266331320,1571417189101106,1), (1285956000,192946666221656,0), (1296949320,1478609342719856,1), 
  (1303549319,1323105241838053,0), (1310207519,370395870224053,0), (1316574000,100138819840406,0), (1334167200,203347037578031,1), (1334944800,1759543113137156,0), (1337083319,1782725052488053,0), 
  (1347192000,7330973459156,0), (1352392319,687592465189303,1), (1353072719,1591747128601303,0), (1364785200,110539191196781,0), (1366243200,616562925037406,0), (1371443519,277588023842803,1), 
  (1374446999,777353857184578,0), (1376147999,893879264307703,1), (1376692200,1027274473784906,0), (1377810000,2058384378484781,0), (1383156119,2059999542105178,0), (1396861200,523755078656156,0), 
  (1413628319,594784618808053,1), (1417720320,1588947560084231,0), (1429423319,1370540363321803,1), (1432679519,184780177461553,0), (1435682999,684546010803328,1), (1437928200,841658781022406,1), 
  (1441330319,42356961776803,1), (1450991999,1733274674911453,1), (1456639200,1975976903459906,1), (1458097200,338139385893656,1), (1459701119,872059108425178,1), (1468546200,748850934641156,0), 
  (1469664000,1779960839341031,0), (1474864319,501976772426803,1), (1478956320,1403331867321731,0), (1488715200,245331539512406,1), (1490853719,310998848540053,1), (1496918999,591738164422078,0), 
  (1498619999,708263571545203,1), (1499504400,130956917400656,0), (1502566319,2093410366802428,1), (1503343800,1249099958040281,1), (1509224519,1140700995188428,1), (1512227999,1640466828530203,0), 
  (1519333200,152523693131156,1), (1520937119,779251262043928,0), (1526584320,782550494860481,0), (1530122400,38149071019406,0), (1533961800,1156292111659031,0), (1540192320,1217716174559231,1), 
  (1555151519,2143025736105928,1), (1557202320,689742648479231,0), (1560740400,2089202476045031,1), (1582173119,686443415662678,1), (1613131319,1092116824178053,1), (1618438320,504126955716731,0), 
  (1621091999,522647878782703,1), (1625815800,877868572515281,1), (1628440319,2140845488286178,0), (1631696519,955085302425928,1), (1634699999,1454851135767703,1), (1638063000,1269517684244156,0), 
  (1640347319,812662086741178,0), (1649056320,411319109335481,1), (1658572319,223553233283053,0), (1668681000,1176709837862906,1), (1673881319,1272281897391178,1), (1674561719,32575309396303,0), 
  (1679674320,318511262954231,1), (1692932519,862277456044678,0), (1695935999,1362043289386453,1), (1697636999,1478568696509578,0), (1699299000,1083901991481656,1), (1716892200,1187110209219281,0), 
  (1718350200,1693133943059906,0), (1729917000,991094145100406,0), (1735797719,2083628714421928,1), (1747510200,1094302362838031,1), (1748968200,1600326096678656,0), (1750912319,1955229795523678,1), 
  (1751106719,988496127123178,1), (1754168519,769469609663428,1), (1757171999,1269235443005203,1), (1758872999,1385760850128328,0), (1759417200,2011037645426156,1), (1760535000,898286298719156,1), 
  (1762819319,627046393978678,0), (1769827320,521657326699856,0), (1778128200,1001494516456781,1), (1779586200,1507518250297406,1), (1781190119,1456748540627053,0), (1790375400,1393143628185656,1), 
  (1791153000,805478452337906,1), (1796353319,1086666204628678,0), (1810204200,1414710403916156,0), (1812148319,1862421949142428,0), (1812342719,895688280741928,0), (1824832800,274617571037156,0), 
  (1830713519,1725390427390303,1), (1840822200,1321902557534906,0), (1848073320,1951929359264231,1), (1851271200,1732614106282406,0), (1855450800,181809724655906,0), (1857589319,993858358247428,0), 
  (1876640519,583853916900928,0), (1881344999,1200145157365828,1), (1885291319,441430701216178,0), (1894952999,2132348414350828,1), (1903662119,1271132847864553,0), (1909309320,1766313666501731,0), 
  (1912847400,1021912242660656,0), (1934134319,1949779175974303,1), (1934620319,1676806256379928,1), (1939927320,1673505820120481,0), (1943465400,929104396279406,0), (1949929319,581673669081178,0), 
  (1956188999,2039540567969578,0), (1961836319,1397351518943053,0), (1970545320,1580697973739231,0), (1977145200,398243514978656,0), (1977922800,1954439590537781,0), (1980061319,808242665484928,1), 
  (1990170000,202227450859781,1), (1995370319,1856971329593053,1), (2007763200,305435668597406,1), (2009221200,811459402438031,1), (2014421519,1446966888246553,0), (2017424999,1946732721588328,1), 
  (2019125999,2063258128711453,0), (2019670200,1222170951185531,0), (2020788000,109419604478531,1), (2023072319,1304543672561803,1), (2038381200,212627822216156,0), (2039839200,718651556056781,1), 
  (2041443119,2134245819210178,1), (2051406000,16611758097281,1), (2057286719,524456895216928,0), (2068999200,119819975834906,0), (2070457200,625843709675531,0), (2072401319,396057976318678,1), 
  (2072595719,1573185559325053,0), (2078660999,1853924875207078,1), (2080906200,1036555258423031,0), (2093969999,758792287908328,0), (2099617200,27012129453656,1), (2117842319,1671355636830553,1), 
  (2130235200,2078065534479281,0), (2131693200,440228016913031,0), (2133831719,1480377712943803,1), (2136893519,1261351195484053,0), (2141597999,1877642435948953,1), (2142142200,850939565660531,0), 
  (2152202519,166218608185303,0), (2152552320,1505420498341106,1), (2160853200,1985257688098031,1), (2169562320,977446972261106,1), (2172760200,758131719279281,1), (2176939800,1351188589059656,0), 
  (2179078319,1578547790449303,0), (2194873319,210442283556178,0), (2206780319,1026120133418053,0), (2207557800,1258380742678406,1), (2213438519,73410761804053,1), (2216441999,573176595145828,0), 
  (2230798320,791831279498606,1), (2238175800,1165572896297156,0), (2240314319,1485739944068053,1), (2250423000,1557222008026031,1), (2256109319,117634437174928,1), (2264069999,1692026743186453,0), 
  (2277677999,480368748764578,1), (2279378999,596894155887703,0), (2281041000,1464414161644781,1), (2283325319,1982040951144928,1), (2286387119,1763014433685178,1), (2292034320,606215586736106,0), 
  (2298634200,1567622379382406,1), (2311659000,1371606315263531,1), (2316859319,297799510388053,1), (2317539719,1201954173800053,1), (2329252200,1474814533001156,1), (2330710200,1980838266841781,0), 
  (2338913999,387560902383328,1), (2342277000,1278798468882281,1), (2347623119,1670206587303928,0), (2351569320,902169496862981,1), (2359870200,1382006686619906,0), (2361328200,1888030420460531,0), 
  (2362932119,575074000005178,1), (2371777200,154880717801156,1), (2372895000,1185990622501031,1), (2378775719,1109146327418803,0), (2390488200,1289198840238656,1), (2391946200,1795222574079281,1), 
  (2393890319,980747408520553,0), (2397146519,1938848474067178,0), (2401850999,411278463125203,0), (2415458999,1343481720110203,1), (2424168119,482266153623928,1), (2433013200,2113126276445531,1), 
  (2434131000,1000374929738531,0), (2455126319,887939562139303,0), (2455320719,2065067145145678,1), (2463631200,2020318430064281,0), (2467033319,1703617412001178,1), (2473691519,750908040387178,1), 
  (2482342200,1010775301094906,0), (2498428800,376706202056531,1), (2500567319,19375971244303,1), (2504659320,438130264956731,1), (2514418200,1423991188554281,0), (2516556719,1972259298764428,1), 
  (2525207400,1309616566442531,0), (2529046800,283898355675281,0), (2534927519,658100194005928,0), (2537930999,1157866027347703,0), (2543578319,515676978321178,0), (2546640119,296650460861428,0), 
  (2559664800,191090509294031,1), (2561803319,2070429376269928,0), (2571912000,582739621022906,0), (2577792719,1879451452383178,1), (2582905320,1868402297521106,1), (2586443400,1124000873680031,1), 
  (2599166999,1065058180966453,1), (2604814319,422869131939928,1), (2613523320,1775594451139856,1), (2620900800,5474816531531,0), (2623039319,1977621529888678,0), (2638348319,882488942589928,1), 
  (2650741200,500332145998031,0), (2654143319,1658244687103678,1), (2657399519,472484501243428,1), (2663766000,304316081879156,1), (2669112119,111034768098928,1), (2682817200,913548033457406,1), 
  (2693266200,1324259582204906,1), (2699584319,789681096208678,1), (2711977200,314716453235531,1), (2713435200,820740187076156,0), (2718635519,379676654862178,1), (2723339999,995967895327078,0), 
  (2723884200,1231451735823656,1), (2725002000,118700389116656,1), (2736947999,1928171152312078,1), (2754502200,1138643889442406,0), (2760820319,696873249827428,0), (2773213200,129100760473031,0), 
  (2776615319,1472628994341178,1), (2785460400,520749872201906,1), (2788522319,144445592796178,0), (2795180519,1335597472589053,1), (2812540320,1172343449661731,0), (2816078400,427942025820656,0), 
  (2822056319,604065403446178,1), (2835907200,449508801551156,0), (2837851319,1379821147959928,0), (2838045719,413087479559428,1), (2843158320,1079535603280481,0), (2850535800,1453277220079031,1), 
  (2856416519,1242789626207803,0), (2859419999,1742555459549578,0), (2873776320,986727756899231,0), (2877314400,242326333058156,1), (2881153800,1360469373697781,1), (2883292319,511257557064928,0), 
  (2893401000,1752118485426656,0), (2899281719,320279633178178,1), (2904394320,893919910517981,1), (2917652519,1149981779826553,1), (2922356999,1766273020291453,0), (2924019000,1659310639045406,0), 
  (2942389800,1174853680935281,1), (2959837319,1467178374791803,0), (2972230200,1669711010401781,0), (2978888519,1057173933445303,0), (2981891999,1556939766787078,1), (2985255000,1473694946282906,1), 
  (2987539319,914750717760553,0), (2996248320,615496371374231,1), (3004306200,2082926897861156,1), (3015873000,1380887099901656,0), (3021073319,1374370528410553,0), (3025165320,1004258127882356,1), 
  (3036868319,6265021517428,0), (3044828999,1580657327528953,0), (3045373200,256969348820531,0), (3055783320,911450281501106,0), (3064084200,1391287471258031,1), (3065542200,1897311205098656,0), 
  (3075991200,164161502439281,0), (3076331400,1782936582986906,1), (3096160200,1804503358717406,0), (3098298719,1090584758142553,0), (3106609200,71353656058031,1), (3110011319,729135024998053,1), 
  (3110788800,664410525838406,0), (3117019320,725834588738606,0), (3128382119,1558837171646428,1), (3134029320,197861062658606,0), (3137567400,1597320890224406,0), (3157396200,1618887665954906,0), 
  (3159340319,1964510580161803,0), (3159534719,997776911761303,1), (3162596519,778750394301553,0), (3164647320,105053216277356,0), (3167300999,1395041634766453,1), (3171247319,636327178616803,1), 
  (3189618119,1466029325265178,1), (3195265320,12245369896106,0), (3202642800,385986986694656,0), (3220090319,814401968053,0), (3220576319,1871702733780553,1), (3220770719,904969065380053,0), 
  (3228536999,1302233788385203,1), (3229421400,1318897351080656,0), (3232483319,543519332235553,1), (3242144999,90575793963328,1), (3250854119,1373221478883928,0), (3256501320,1970490928540481,0), 
  (3263878800,200371293932156,1), (3266017319,1003139142885553,1), (3281326319,2051867806993678,1), (3287119320,1877683082159231,1), (3297121319,683762300100553,0), (3303380999,2141629198988953,1), 
  (3309028319,1499440149962428,0), (3316036320,122583587260481,1), (3317737320,1784875235777981,1), (3324337200,602420777017406,1), (3325795200,1108444510858031,0), (3336244200,1519156059605531,1), 
  (3337362000,406404712898531,0), (3342562319,1959059960612428,0), (3343242719,719353372617553,1), (3358357319,590954453719303,0), (3361613519,1549055519265928,0), (3370264319,1406632303581178,1), 
  (3377272320,2080829145904856,0), (3385573200,416805084254906,1), (3398598000,220789020136031,1), (3416191200,323997237873656,1), (3417649200,830020971714281,0), (3419593319,498146607338053,0), 
  (3419787719,1675274190344428,0), (3425852999,1956013506226453,1), (3428438400,715646349602531,0), (3431500319,1313824457199928,1), (3446809200,231189391492406,0), (3448267200,737213125333031,1), 
  (3462895800,1740981543860906,0), (3465034319,1773444267849928,1), (3478885200,644405278951781,1), (3481023719,1582466343963178,0), (3484085519,1363439826503428,0), (3488789999,1979731066968328,1), 
  (3489674400,530030656840031,1), (3499394519,268307239204678,0), (3508045319,125884023519928,1), (3511107119,2050718757467053,0), (3516754320,1181624234299856,0), (3536379000,1947014962827281,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (2143861251406875, 1, [
  (16261679,805391192693588,1), (21432719,1189904412234038,0), (24251519,915929757154913,1), (45927119,1544430385410413,0), (46879679,712583346312338,1), (52731119,809186002412288,1), 
  (77497679,619775499931088,0), (79363919,1177647883950038,1), (83349119,716378156031038,1), (85487519,730314064392413,0), (107163119,1358814692647913,0), (223268519,312678755676788,0), 
  (244944119,941179383932288,1), (245896679,109332344834213,0), (251067719,493845564374663,0), (253886519,219870909295538,1), (275562119,848371537551038,0), (277020119,1150218009352913,0), 
  (278380919,574396882471913,0), (279916679,720832932657338,1), (282366119,113127154552913,0), (307132679,2067577903478588,1), (307638119,1057410162971663,1), (308998919,481589036090663,0), 
  (336798119,662755844788538,0), (337750679,1974770057097338,0), (338256119,964602316590413,1), (339616919,388781189709413,1), (341152679,535217239894838,1), (343602119,2071372713197288,1), 
  (345740519,2085308621558663,1), (368368679,1881962210716088,1), (373539719,122614178849663,0), (374220119,1978564866816038,0), (398034119,477140152026038,1), (402388679,349601547132338,1), 
  (404157719,29806332468413,1), (406976519,1899692928796163,0), (430110119,686178777446663,1), (544757519,1482057620080538,1), (567385679,1278711209237963,1), (567891119,268543468731038,0), 
  (598509119,175735622349788,0), (599869919,1743775746875663,1), (601405679,1890211797061088,1), (603855119,1282506018956663,1), (628621679,1093095516475463,1), (630487919,1650967900494413,0), 
  (634473119,1189698172575413,1), (658287119,1832134709192288,0), (659745119,2133981180994163,1), (661105919,1558160054113163,0), (662641679,1704596104298588,0), (665091119,1096890326194163,1), 
  (667229519,1110826234555538,0), (688905119,1739326862811038,1), (689857679,907479823712963,1), (690363119,2041173334612913,0), (697847519,1018018388174288,0), (720981119,1948365488231663,1), 
  (722341919,1372544361350663,0), (723877679,1518980411536088,1), (728465519,925210541793038,1), (866246519,507575233077413,1), (918540119,1043268014951663,1), (919998119,1345114486753538,0), 
  (927482519,321959540314913,0), (949158119,950460168570413,0), (950616119,1252306640372288,1), (951976919,676485513491288,0), (953512679,822921563676713,1), (955962119,215215785572288,0), 
  (958100519,229151693933663,0), (980728679,25805283091088,1), (981234119,1159498793991038,1), (982594919,583677667110038,0), (985899719,410318502631538,1), (986580119,122407939191038,1), 
  (988718519,136343847552413,1), (1011346679,2076858688116713,1), (1011852119,1066690947609788,0), (1017198119,29600092809788,0), (1041012119,672036629426663,1), (1042470119,973883101228538,1), 
  (1043830919,398061974347538,0), (1047135719,224702809869038,1), (1049954519,2094589406196788,0), (1187735519,1676954097481163,1), (1209411119,161593474329788,0), (1210363679,1473607686638588,0), 
  (1210869119,463439946131663,1), (1212229919,2031480070657538,0), (1218353519,1584146251099913,0), (1240029119,68785627948538,1), (1240981679,1380799840257338,0), (1241487119,370632099750413,1), 
  (1246152719,1765313059797788,1), (1246833119,1477402496357288,1), (1271599679,1287991993876088,0), (1272105119,277824253369163,0), (1276770719,1672505213416538,0), (1302217679,1195184147494838,0), 
  (1304083919,1753056531513788,0), (1310207519,1305722711956163,0), (1331883119,1934223340211663,1), (1333341119,92208560606663,1), (1336237679,1806684735317963,1), (1338006719,1486889520654038,1), 
  (1365319919,1567440838751288,0), (1394071679,916760608351088,0), (1509224519,702471710478038,1), (1531852679,499125299635463,0), (1532358119,1632818810535413,0), (1535254679,1203433733839838,0), 
  (1537023719,883638519175913,1), (1537704119,595727955735413,1), (1539842519,609663864096788,1), (1562470679,406317453254213,0), (1562976119,1540010964154163,1), (1564336919,964189837273163,1), 
  (1570460519,516856017715538,0), (1592136119,1145356645971038,1), (1593088679,313509606872963,1), (1593594119,1447203117772913,0), (1598259719,698022826413413,0), (1598940119,410112262972913,1), 
  (1601078519,424048171334288,1), (1622754119,1052548799589788,0), (1629558119,317304416591663,1), (1653372119,959740953208538,0), (1654324679,127893914110463,1), (1656190919,685766298129413,0), 
  (1684942679,35086067729213,0), (1686808919,592958451748163,1), (1688344679,739394501933588,0), (1690113719,419599287269663,0), (1690794119,131688723829163,0), (1692932519,145624632190538,1), 
  (1715560679,2086139472754838,1), (1716066119,1075971732247913,0), (1852389119,356489951730413,0), (1855207919,82515296651288,1), (1861331519,1779042728500538,0), (1883007119,263682105349163,1), 
  (1884465119,565528577151038,0), (1885825919,2133568701676913,0), (1889130719,1960209537198413,0), (1891949519,1686234882119288,0), (1913625119,170874258967913,1), (1914577679,1482888471276713,1), 
  (1915083119,472720730769788,1), (1920429119,1579491127376663,1), (1922567519,1593427035738038,0), (1944243119,78066412586663,1), (1945195679,1390080624895463,0), (1950366719,1774593844435913,0), 
  (1951047119,1486683280995413,0), (1953185519,1500619189356788,0), (1974861119,2129119817612288,1), (1975813679,1297272778514213,1), (1977679919,1855145162533163,1), (1983803519,1407811342975538,0), 
  (2005479119,2036311971231038,1), (2006431679,1204464932132963,1), (2008297919,1762337316151913,0), (2014421519,1315003496594288,1), (2036097119,1943504124849788,0), (2037555119,101489345244788,0), 
  (2173878119,1525868816134163,0), (2174830679,694021777036088,0), (2180001719,1078534996576538,0), (2204496119,1433060969752913,0), (2205954119,1734907441554788,0), (2208850679,1305522364859213,0), 
  (2210619719,985727150195288,0), (2213438519,711752495116163,0), (2235114119,1340253123371663,1), (2236066679,508406084273588,0), (2237932919,1066278468292538,0), (2239468679,1212714518477963,0), 
  (2241918119,605008740373538,0), (2244056519,618944648734913,0), (2265732119,1247445276990413,0), (2266684679,415598237892338,1), (2267190119,1549291748792288,0), (2268550919,973470621911288,0), 
  (2271855719,800111457432788,0), (2274674519,526136802353663,1), (2297808119,1456483902411038,0), (2300704679,1027098825715463,0), (2303154119,419393047611038,1), (2333091719,614495764670288,0), 
  (2333772119,326585201229788,0), (2357586119,969021737846663,1), (2359044119,1270868209648538,0), (2473691519,2066747052282413,0), (2499721679,423847824237338,0), (2502171119,1960003297539788,1), 
  (2504309519,1973939205901163,1), (2525985119,458578582749788,1), (2527443119,760425054551663,0), (2528803919,184603927670663,1), (2532789119,1867195451158538,1), (2534927519,1881131359519913,1), 
  (2559421919,91796081289413,0), (2560957679,238232131474838,1), (2562726719,2062298168217788,0), (2565545519,1788323513138663,0), (2587221119,272962889987288,0), (2588173679,1584977102296088,0), 
  (2593344719,1969490321836538,0), (2594025119,1681579758396038,0), (2596163519,1695515666757413,1), (2618791679,1492169255914838,0), (2619297119,482001515407913,0), (2620657919,2050041639933788,0), 
  (2623962719,1876682475455288,0), (2624643119,1588771912014788,1), (2648457119,87347197224788,0), (2649915119,389193669026663,0), (2651275919,1957233793552538,0), (2657399519,1509899973994913,1), 
  (2680027679,1306553563152338,1), (2680533119,296385822645413,0), (2795180519,1092264665279288,1), (2817808679,888918254436713,0), (2821210679,1593226688641088,1), (2822979719,1273431473977163,0), 
  (2823660119,985520910536663,0), (2847474119,1627957447153538,0), (2848932119,1929803918955413,1), (2850292919,1353982792074413,1), (2879550119,1836996072574163,1), (2882446679,1407610995878588,1), 
  (2884896119,799905217774163,1), (2887034519,813841126135538,1), (2909662679,610494715292963,0), (2915514119,707097371392913,0), (2939328119,1349533908009788,0), (2940280679,517686868911713,0), 
  (2943682679,1221995303116088,1), (2945451719,902200088452163,1), (2948270519,628225433373038,0), (2972764919,982751406549413,0), (2974300679,1129187456734838,0), (3001516679,332071176149213,0), 
  (3002022119,1465764687049163,1), (3116669519,117782278276163,1), (3141163919,472308251452538,0), (3142699679,618744301637963,0), (3144468719,298949086974038,0), (3147287519,24974431894913,1), 
  (3169915679,1965489272459213,1), (3171781919,379500405071288,1), (3173317679,525936455256713,0), (3199581119,560667213769163,1), (3200533679,1872681426077963,0), (3201039119,862513685571038,0), 
  (3203935679,433128608875463,1), (3205704719,113333394211538,1), (3206385119,1969284082177913,1), (3208523519,1983219990539288,1), (3231151679,1779873579696713,0), (3239141519,1890412144158038,1), 
  (3260817119,375051521006663,1), (3262275119,676897992808538,0), (3263635919,101076865927538,0), (3291435119,282243674625413,0), (3292893119,584090146427288,0), (3295789679,154705069731713,1), 
  (3298239119,1690860543034163,0), (3322053119,189435828244163,1), (3459834119,1915661770935413,0), (3460786679,1083814731837338,0), (3462652919,1641687115856288,0), (3466638119,1180417387937288,1), 
  (3491404679,991006885456088,0), (3493270919,1548879269475038,0), (3496575719,1375520104996538,1), (3521070119,1730046078172913,1), (3527193719,1282712258615288,1), (3527874119,994801695174788,1), 
  (3536379000,1,1)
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

private def list22_0 : List ℕ := [68910, 75600, 75894, 77490, 78360, 85050, 85500, 85920, 86394, 87150, 94794, 94950, 95370, 103950, 104244, 104400, 104820, 105294, 106050, 106710, 113694, 115290, 115500, 122850, 124194, 124740, 125610, 132750, 267360, 283500, 283950, 286260, 292950, 293400, 293820, 294294, 295050, 295710, 302694, 302850]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,11),(2,0,26),(5,0,134),(15,0,277),(6,0,68),(13,0,200),(16,0,68),(11,0,272),(3,0,226),(4,0,236),(7,0,190),(8,0,186),(17,0,63),(18,0,70),(9,0,73),(10,0,78),(14,0,98),(19,0,329),(20,0,42),(21,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,70,111),(15,212,161),(6,18,128),(13,219,438),(16,55,137),(11,349,227),(3,158,11),(4,365,224),(7,4,212),(8,350,79),(17,456,533),(18,473,547),(9,16,152),(10,172,308),(14,213,332),(19,286,62),(20,71,111),(21,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,129,98),(15,137,86),(6,440,60),(13,316,3),(16,447,522),(12,0,90),(3,389,249),(4,251,108),(7,312,35),(8,165,357),(17,374,444),(18,296,380),(9,39,185),(10,122,248),(14,272,389),(19,414,211),(20,303,346),(21,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,22,26),(5,36,158),(15,241,208),(6,214,356),(13,111,341),(16,212,287),(11,135,5),(3,224,135),(4,11,481),(7,188,393),(8,393,129),(17,238,325),(18,238,329),(9,361,515),(10,166,320),(14,146,274),(19,441,249),(20,294,337),(21,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,21,20),(5,130,35),(15,139,111),(6,35,186),(13,512,215),(16,180,262),(11,200,76),(3,333,264),(4,446,386),(7,410,134),(8,227,428),(17,13,89),(18,6,82),(9,61,227),(10,530,142),(14,238,358),(19,289,80),(20,7,55),(21,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,45,15),(15,344,388),(6,50,248),(13,206,456),(16,238,320),(11,120,18),(3,497,53),(4,255,375),(7,415,163),(8,99,320),(17,473,557),(18,477,7),(9,76,299),(10,153,374),(14,448,14),(19,545,388),(20,74,121),(21,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,9,14),(5,150,89),(15,245,286),(6,262,474),(13,102,353),(16,296,380),(11,369,276),(3,32,160),(4,462,40),(7,72,299),(8,336,86),(17,548,71),(18,145,234),(9,134,362),(10,203,433),(14,295,435),(19,355,192),(20,171,212),(21,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,141,47),(15,250,294),(6,368,78),(13,78,336),(16,208,290),(11,184,91),(3,49,189),(4,135,279),(7,166,390),(8,395,152),(17,256,355),(18,219,321),(9,335,11),(10,517,188),(14,529,95),(19,392,234),(20,360,405),(21,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,80,127),(15,287,340),(6,480,188),(13,235,486),(16,386,477),(12,112,82),(3,208,354),(4,440,37),(7,235,459),(8,297,50),(17,188,285),(18,493,26),(9,48,287),(10,24,254),(14,518,89),(19,230,57),(20,177,218),(21,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,5,111),(15,378,49),(6,61,280),(13,84,345),(16,332,423),(11,14,353),(3,8,187),(4,293,467),(7,398,148),(8,412,170),(17,94,189),(18,289,384),(9,523,216),(10,21,260),(14,495,61),(19,185,14),(20,392,434),(21,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,74,54),(15,22,155),(6,16,294),(13,285,26),(16,235,324),(12,120,100),(3,507,328),(4,34,406),(7,172,418),(8,128,370),(17,399,485),(18,308,409),(9,172,476),(10,70,379),(14,167,307),(19,405,288),(20,312,366),(21,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,30,8),(5,121,149),(15,380,121),(6,307,88),(13,89,365),(16,468,563),(11,138,81),(3,362,199),(4,347,182),(7,475,251),(8,82,328),(17,2,98),(18,148,248),(9,196,508),(10,180,496),(14,522,100),(19,60,498),(20,178,223),(21,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,112,102),(15,386,135),(6,414,192),(13,68,348),(16,374,473),(11,370,312),(3,377,223),(4,32,427),(7,91,345),(8,148,388),(17,274,380),(18,224,334),(9,394,159),(10,489,243),(14,200,350),(19,104,538),(20,364,414),(21,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,151,127),(15,233,60),(6,119,488),(13,176,482),(16,9,119),(11,75,51),(3,52,130),(4,41,110),(7,273,64),(8,68,335),(17,497,37),(18,486,35),(9,203,38),(10,114,500),(14,346,504),(19,535,457),(20,82,137),(21,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,49,111),(15,157,383),(6,48,417),(13,273,42),(16,399,508),(12,37,31),(3,280,366),(4,480,3),(7,96,369),(8,343,147),(17,411,508),(18,313,427),(9,233,74),(10,42,443),(14,403,550),(19,120,34),(20,316,373),(21,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,94,47),(15,122,350),(6,342,201),(13,76,379),(16,72,192),(11,329,303),(3,145,233),(4,246,335),(7,400,205),(8,299,97),(17,15,122),(18,153,268),(9,257,98),(10,158,3),(14,198,362),(19,342,270),(20,183,236),(21,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,27,23),(5,85,6),(15,132,360),(6,453,312),(13,53,355),(16,545,90),(11,140,123),(3,161,261),(4,477,23),(7,12,298),(8,359,167),(17,293,401),(18,230,348),(9,448,310),(10,463,306),(14,438,30),(19,379,305),(20,368,424),(21,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,31,82),(15,175,19),(6,54,433),(13,209,511),(16,174,279),(12,96,91),(3,315,434),(4,212,331),(7,88,363),(8,266,69),(17,218,334),(18,500,49),(9,179,29),(10,536,389),(14,427,24),(19,215,146),(20,186,241),(21,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,106,68),(15,261,110),(6,131,19),(13,58,364),(16,117,231),(11,402,387),(3,126,260),(4,73,205),(7,260,54),(8,373,183),(17,126,242),(18,297,412),(9,85,506),(10,531,395),(14,402,552),(19,172,95),(20,402,451),(21,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,50,47),(15,159,20),(6,147,33),(13,475,259),(16,131,249),(11,343,335),(3,225,379),(4,113,270),(7,196,473),(8,406,216),(17,52,166),(18,21,115),(9,246,113),(10,457,317),(14,367,527),(19,539,471),(20,24,85),(21,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,25,15),(15,291,223),(6,89,27),(13,255,55),(16,5,125),(12,105,113),(3,61,407),(4,357,148),(7,18,323),(8,90,384),(17,423,534),(18,319,441),(9,292,228),(10,14,503),(14,58,244),(19,397,361),(20,321,385),(21,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,84,68),(15,4,335),(6,375,325),(13,56,391),(16,334,455),(11,45,73),(3,454,285),(4,123,522),(7,375,204),(8,327,157),(17,301,418),(18,257,391),(9,53,1),(10,79,16),(14,509,121),(19,419,398),(20,313,377),(21,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,80,127),(15,7,340),(6,176,120),(13,46,378),(16,289,407),(11,169,194),(3,460,301),(4,524,351),(7,181,1),(8,125,423),(17,139,266),(18,303,429),(9,154,96),(10,511,454),(14,57,249),(19,435,411),(20,406,459),(21,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,95,82),(15,109,127),(6,203,215),(13,149,505),(16,359,490),(11,24,88),(3,165,206),(4,371,408),(7,123,445),(8,32,347),(17,527,84),(18,494,62),(9,330,343),(10,59,72),(14,251,441),(19,520,529),(20,94,150),(21,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,133,43),(15,54,79),(6,123,150),(13,180,12),(16,515,76),(12,86,101),(3,430,516),(4,559,74),(7,421,270),(8,235,81),(17,247,390),(18,509,76),(9,300,332),(10,483,516),(14,323,510),(19,204,218),(20,196,259),(21,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,58,127),(15,143,177),(6,422,452),(13,44,403),(16,509,69),(11,252,295),(3,228,320),(4,16,102),(7,306,150),(8,75,396),(17,320,443),(18,264,403),(9,117,146),(10,52,89),(14,179,377),(19,142,160),(20,317,387),(21,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,27,23),(5,156,6),(15,43,80),(6,228,265),(13,444,288),(16,480,38),(11,296,365),(3,339,463),(4,448,15),(7,48,381),(8,368,229),(17,80,219),(18,31,146),(9,376,412),(10,409,448),(14,270,462),(19,526,544),(20,36,106),(21,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,15,17),(5,18,60),(15,148,257),(6,462,55),(13,37,418),(16,28,175),(11,47,146),(3,36,349),(4,465,229),(7,187,55),(8,11,355),(17,56,198),(18,170,317),(9,435,549),(10,91,190),(14,327,531),(19,36,93),(20,197,267),(21,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,69,75),(15,146,384),(6,315,24),(13,240,489),(16,263,533),(11,203,388),(3,350,482),(4,455,33),(7,397,141),(8,344,94),(17,321,18),(18,94,378),(9,199,418),(10,49,266),(14,363,209),(19,168,283),(20,114,245),(21,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,115,111),(15,94,99),(6,369,204),(13,445,214),(16,489,227),(11,305,144),(3,290,304),(4,149,172),(7,329,115),(8,448,242),(17,215,505),(18,22,305),(9,278,89),(10,199,19),(14,242,109),(19,154,338),(20,165,320),(21,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,21,20),(5,61,35),(15,385,3),(6,87,435),(13,349,114),(16,548,281),(11,141,394),(3,384,412),(4,356,395),(7,462,256),(8,210,477),(17,304,22),(18,247,548),(9,338,160),(10,249,83),(14,84,528),(19,500,143),(20,277,432),(21,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,21,20),(5,20,35),(15,27,58),(6,396,251),(13,212,516),(16,35,337),(11,157,419),(3,470,1),(4,242,325),(7,258,47),(8,312,109),(17,349,61),(18,100,406),(9,328,175),(10,4,401),(14,264,136),(19,158,353),(20,125,262),(21,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,88,15),(15,238,328),(6,415,323),(13,428,226),(16,97,398),(11,78,367),(3,70,344),(4,43,314),(7,263,70),(8,195,3),(17,232,530),(18,29,325),(9,342,245),(10,177,94),(14,474,365),(19,415,89),(20,170,334),(21,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,9,14),(5,37,89),(15,129,235),(6,117,42),(13,337,125),(16,160,464),(11,331,199),(3,167,452),(4,252,550),(7,391,208),(8,427,250),(17,323,43),(18,252,11),(9,395,311),(10,229,145),(14,322,212),(19,224,450),(20,281,440),(21,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,30,47),(15,138,244),(6,222,143),(13,313,100),(16,62,369),(11,142,2),(3,179,478),(4,490,225),(7,480,301),(8,16,304),(17,12,326),(18,337,78),(9,36,512),(10,540,451),(14,549,454),(19,266,484),(20,462,52),(21,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,126,127),(15,180,285),(6,330,254),(13,465,263),(16,258,556),(12,97,50),(3,338,95),(4,227,546),(7,75,367),(8,386,212),(17,507,253),(18,40,340),(9,318,238),(10,54,524),(14,539,446),(19,86,333),(20,290,444),(21,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,49,111),(15,265,383),(6,426,346),(13,319,113),(16,204,505),(11,405,275),(3,142,476),(4,80,410),(7,245,58),(8,31,321),(17,427,161),(18,401,128),(9,234,157),(10,50,532),(14,519,420),(19,38,292),(20,489,84),(21,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,9,14),(5,150,89),(15,165,286),(6,441,372),(13,197,4),(16,225,517),(11,346,228),(3,242,40),(4,125,484),(7,180,477),(8,62,352),(17,363,85),(18,103,421),(9,388,323),(10,537,464),(14,491,390),(19,422,107),(20,127,272),(21,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,120,54),(15,296,95),(6,367,361),(13,504,335),(16,91,403),(12,106,74),(3,82,68),(4,378,352),(7,3,326),(8,221,60),(17,144,460),(18,419,155),(9,423,419),(10,99,97),(14,194,93),(19,277,542),(20,425,5),(21,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,30,8),(5,11,149),(15,268,66),(6,160,155),(13,324,141),(16,330,78),(11,96,424),(3,501,490),(4,137,130),(7,316,157),(8,176,12),(17,333,67),(18,258,25),(9,451,446),(10,206,200),(14,543,463),(19,485,216),(20,292,449),(21,0,75),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [303270, 304290, 304500, 305160, 312144, 312300, 313950, 321300, 321750, 322170, 323190, 324060, 465810, 472794, 472950, 473844, 474390, 474600, 475260, 482244, 482400, 482820, 484710, 491400, 491694, 491850, 493290, 493500, 494160, 500850, 502950, 510300, 510594, 511170, 520044, 520620, 521094, 521640, 521850, 522510]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,2,102),(15,275,75),(6,258,261),(13,298,119),(16,247,550),(11,333,246),(3,518,521),(4,373,377),(7,407,255),(8,239,77),(17,21,351),(18,342,88),(9,100,101),(10,519,520),(14,231,129),(19,523,259),(20,467,61),(21,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,28,111),(15,10,219),(6,148,161),(13,318,137),(16,419,173),(11,48,385),(3,472,502),(4,133,162),(7,358,207),(8,461,296),(17,19,346),(18,365,107),(9,194,206),(10,149,161),(14,69,538),(19,303,18),(20,415,562),(21,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,25,15),(15,12,223),(6,459,469),(13,306,124),(16,371,120),(11,172,79),(3,480,519),(4,533,6),(7,171,5),(8,255,92),(17,440,185),(18,404,141),(9,294,308),(10,25,40),(14,193,94),(19,322,39),(20,493,96),(21,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,30,8),(5,121,149),(15,298,121),(6,475,491),(13,185,15),(16,387,138),(11,113,20),(3,23,80),(4,18,69),(7,104,430),(8,277,127),(17,382,112),(18,108,438),(9,441,461),(10,514,526),(14,158,63),(19,145,423),(20,130,284),(21,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,93,111),(15,47,324),(6,413,484),(13,494,347),(16,271,23),(12,25,10),(3,414,108),(4,261,512),(7,414,280),(8,437,300),(17,160,484),(18,426,171),(9,490,23),(10,71,150),(14,430,344),(19,540,312),(20,429,15),(21,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,141,47),(15,14,294),(6,200,276),(13,311,155),(16,507,269),(11,283,234),(3,276,534),(4,35,283),(7,248,106),(8,387,261),(17,354,96),(18,266,37),(9,522,46),(10,183,259),(14,227,142),(19,210,521),(20,297,457),(21,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,155,68),(15,151,57),(6,496,85),(13,290,140),(16,541,309),(11,357,301),(3,252,560),(4,413,150),(7,94,438),(8,472,337),(17,453,210),(18,410,158),(9,355,445),(10,5,106),(14,429,348),(19,25,365),(20,497,105),(21,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,12,29),(15,255,239),(6,26,173),(13,390,274),(16,52,382),(11,231,208),(3,522,461),(4,269,207),(7,41,404),(8,371,265),(17,280,34),(18,38,367),(9,530,137),(10,116,263),(14,40,535),(19,122,478),(20,187,363),(21,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,112,102),(15,153,135),(6,241,394),(13,296,168),(16,116,453),(11,49,22),(3,57,7),(4,482,433),(7,176,59),(8,139,30),(17,368,118),(18,273,47),(9,28,198),(10,160,325),(14,458,394),(19,474,291),(20,302,468),(21,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,15,17),(5,103,60),(15,158,147),(6,339,2),(13,271,145),(16,21,355),(11,285,268),(3,72,37),(4,142,112),(7,267,156),(8,204,89),(17,49,398),(18,351,110),(9,232,402),(10,466,92),(14,122,52),(19,511,327),(20,475,80),(21,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,131,68),(15,281,279),(6,229,402),(13,289,166),(16,207,534),(11,3,417),(3,24,18),(4,470,461),(7,222,105),(8,419,311),(17,44,397),(18,376,133),(9,322,500),(10,107,279),(14,534,478),(19,294,100),(20,426,19),(21,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,66,102),(15,188,194),(6,49,219),(13,157,43),(16,176,506),(11,68,58),(3,137,155),(4,346,366),(7,437,340),(8,251,142),(17,409,164),(18,117,466),(9,22,217),(10,460,101),(14,51,553),(19,131,492),(20,140,307),(21,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,24,5),(5,144,22),(15,283,96),(6,126,479),(13,480,251),(16,513,432),(11,391,80),(3,151,178),(4,349,389),(7,310,99),(8,222,9),(17,45,531),(18,185,109),(9,400,229),(10,104,477),(14,154,308),(19,318,233),(20,203,454),(21,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,113,143),(15,31,300),(6,70,470),(13,264,50),(16,392,319),(12,121,23),(3,551,205),(4,45,266),(7,133,425),(8,372,192),(17,417,345),(18,501,432),(9,439,337),(10,213,108),(14,423,27),(19,170,105),(20,502,182),(21,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,4,75),(15,389,272),(6,362,256),(13,71,387),(16,64,558),(11,143,278),(3,403,71),(4,374,42),(7,443,262),(8,331,145),(17,20,512),(18,354,277),(9,469,364),(10,328,217),(14,219,391),(19,386,330),(20,384,60),(21,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,93,111),(15,47,324),(6,75,484),(13,201,520),(16,164,86),(12,29,85),(3,22,268),(4,343,39),(7,128,420),(8,292,106),(17,226,150),(18,121,57),(9,390,290),(10,151,46),(14,447,45),(19,264,206),(20,388,68),(21,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,24,43),(15,130,29),(6,353,264),(13,66,384),(16,154,77),(11,98,253),(3,375,85),(4,362,71),(7,7,307),(8,141,429),(17,297,211),(18,452,381),(9,213,110),(10,262,170),(14,298,475),(19,196,150),(20,494,172),(21,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,19,98),(15,133,35),(6,151,73),(13,52,370),(16,112,32),(11,218,358),(3,381,98),(4,197,472),(7,302,109),(8,408,226),(17,133,55),(18,492,420),(9,313,219),(10,147,56),(14,422,28),(19,213,167),(20,17,261),(21,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,114,75),(15,33,325),(6,171,91),(13,470,268),(16,121,48),(11,162,302),(3,487,216),(4,248,541),(7,241,50),(8,441,258),(17,59,555),(18,193,125),(9,457,377),(10,80,545),(14,392,551),(19,21,536),(20,207,463),(21,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,86,43),(15,169,141),(6,102,86),(13,248,63),(16,1,501),(12,39,102),(3,316,238),(4,499,411),(7,67,380),(8,124,433),(17,430,375),(18,506,444),(9,510,480),(10,191,163),(14,81,279),(19,432,421),(20,508,192),(21,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,26),(5,135,134),(15,136,105),(6,408,380),(13,57,401),(16,250,185),(11,334,86),(3,186,113),(4,259,184),(7,374,211),(8,80,382),(17,33,538),(18,359,294),(9,538,513),(10,298,272),(14,453,64),(19,97,81),(20,390,73),(21,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,9,14),(5,125,89),(15,145,114),(6,8,489),(13,30,376),(16,150,81),(11,145,317),(3,200,136),(4,498,430),(7,466,304),(8,143,454),(17,315,243),(18,439,373),(9,184,162),(10,61,37),(14,118,303),(19,140,129),(20,553,239),(21,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,26),(5,87,134),(15,171,167),(6,207,205),(13,453,282),(16,298,243),(11,348,109),(3,263,250),(4,134,122),(7,169,481),(8,189,26),(17,75,16),(18,200,138),(9,528,524),(10,55,47),(14,46,245),(19,307,302),(20,211,472),(21,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,5,111),(15,378,49),(6,223,280),(13,142,514),(16,352,299),(11,270,60),(3,419,38),(4,504,115),(7,173,24),(8,63,390),(17,536,480),(18,113,68),(9,543,42),(10,228,282),(14,273,466),(19,3,35),(20,276,529),(21,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,59,98),(15,303,365),(6,140,199),(13,231,75),(16,183,118),(12,107,32),(3,101,279),(4,390,7),(7,471,332),(8,339,207),(17,445,396),(18,512,460),(9,20,77),(10,165,225),(14,317,513),(19,159,187),(20,512,201),(21,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,21,20),(5,105,35),(15,273,336),(6,451,498),(13,45,414),(16,416,358),(11,100,307),(3,524,146),(4,144,337),(7,305,162),(8,293,159),(17,48,563),(18,366,309),(9,40,102),(10,274,342),(14,111,311),(19,374,403),(20,396,79),(21,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,22,26),(5,124,158),(15,15,90),(6,442,5),(13,36,410),(16,502,452),(11,50,274),(3,491,159),(4,140,370),(7,348,210),(8,102,446),(17,327,265),(18,463,411),(9,336,406),(10,222,291),(14,201,410),(19,186,221),(20,503,193),(21,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,120,54),(15,18,95),(6,234,305),(13,23,400),(16,457,400),(11,176,393),(3,499,172),(4,547,208),(7,153,11),(8,369,243),(17,163,108),(18,496,446),(9,425,511),(10,105,176),(14,316,515),(19,202,243),(20,30,282),(21,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,21,20),(5,61,35),(15,304,3),(6,246,326),(13,435,293),(16,470,418),(11,116,337),(3,45,292),(4,29,273),(7,92,435),(8,401,270),(17,88,35),(18,205,150),(9,31,118),(10,29,120),(14,289,489),(19,8,50),(20,220,478),(21,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,136,15),(15,119,276),(6,259,398),(13,129,2),(16,525,482),(11,29,284),(3,203,78),(4,396,267),(7,97,452),(8,279,169),(17,547,503),(18,118,81),(9,47,195),(10,204,344),(14,498,147),(19,290,363),(20,280,540),(21,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,93,111),(15,154,324),(6,273,431),(13,11,413),(16,60,17),(11,359,198),(3,273,212),(4,428,354),(7,82,442),(8,119,5),(17,176,132),(18,502,461),(9,492,99),(10,81,237),(14,540,202),(19,465,548),(20,34,298),(21,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,106,68),(15,261,110),(6,304,19),(13,116,14),(16,136,102),(11,235,93),(3,543,120),(4,281,412),(7,20,408),(8,28,407),(17,1,528),(18,124,92),(9,112,345),(10,181,411),(14,168,397),(19,554,117),(20,291,550),(21,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,10,54),(15,192,45),(6,221,444),(13,205,99),(16,521,488),(12,92,46),(3,213,353),(4,154,301),(7,328,239),(8,305,220),(17,469,438),(18,520,488),(9,139,378),(10,126,350),(14,221,450),(19,147,265),(20,522,217),(21,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,46,102),(15,164,25),(6,113,334),(13,519,416),(16,111,66),(11,287,156),(3,92,245),(4,152,316),(7,254,161),(8,323,240),(17,360,324),(18,449,417),(9,370,50),(10,543,220),(14,257,485),(19,401,509),(20,2,270),(21,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,140,111),(15,320,271),(6,257,51),(13,193,118),(16,133,110),(12,14,122),(3,555,396),(4,47,452),(7,261,192),(8,52,467),(17,483,457),(18,526,498),(9,207,525),(10,100,415),(14,457,126),(19,410,4),(20,526,227),(21,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,27,23),(5,23,6),(15,297,253),(6,157,456),(13,503,431),(16,280,259),(11,54,379),(3,420,289),(4,44,471),(7,178,111),(8,71,1),(17,377,347),(18,454,433),(9,422,201),(10,523,281),(14,488,163),(19,111,280),(20,10,279),(21,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,117,82),(15,338,293),(6,266,66),(13,132,59),(16,467,441),(12,70,33),(3,26,466),(4,344,228),(7,250,182),(8,449,378),(17,305,279),(18,142,119),(9,147,475),(10,33,359),(14,481,155),(19,497,112),(20,412,116),(21,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,45,15),(15,37,388),(6,50,351),(13,525,456),(16,458,433),(11,209,108),(3,378,271),(4,367,258),(7,127,63),(8,288,231),(17,373,343),(18,477,451),(9,520,299),(10,153,487),(14,334,14),(19,437,43),(20,518,221),(21,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,42,68),(15,39,2),(6,350,149),(13,509,442),(16,409,383),(11,315,232),(3,386,286),(4,199,94),(7,413,350),(8,85,22),(17,208,182),(18,514,491),(9,66,401),(10,30,365),(14,456,128),(19,454,63),(20,46,315),(21,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,141,47),(15,322,294),(6,368,178),(13,393,336),(16,428,401),(11,265,180),(3,494,408),(4,250,164),(7,351,296),(8,115,55),(17,136,111),(18,219,197),(9,226,11),(10,517,289),(14,421,95),(19,285,446),(20,235,507),(21,0,138),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [529494, 529650, 670950, 671244, 672840, 680400, 680850, 681744, 682290, 683160, 689850, 690144, 690720, 691194, 691950, 692610, 699300, 699594, 699750, 700170, 701190, 702060, 709200, 710094, 710850, 720090, 720300, 727650, 728100, 862710, 869694, 870744, 871290, 871500, 878850, 879300, 879720, 888750, 889644, 890400]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,110,15),(15,67,104),(6,303,167),(13,175,131),(16,308,288),(12,78,57),(3,321,432),(4,501,46),(7,183,136),(8,273,234),(17,495,481),(18,530,516),(9,264,120),(10,73,474),(14,113,382),(19,132,335),(20,531,240),(21,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,2,102),(15,41,75),(6,96,465),(13,517,473),(16,540,527),(11,6,372),(3,194,302),(4,264,382),(7,6,444),(8,233,190),(17,110,91),(18,388,369),(9,293,144),(10,186,39),(14,484,177),(19,350,546),(20,413,124),(21,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,129,98),(15,248,86),(6,468,1),(13,409,249),(16,266,391),(11,82,147),(3,112,215),(4,60,175),(7,232,78),(8,444,290),(17,254,394),(18,206,344),(9,65,94),(10,323,364),(14,161,71),(19,183,469),(20,379,153),(21,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,31,82),(15,175,19),(6,388,433),(13,498,342),(16,83,226),(12,41,63),(3,341,459),(4,506,59),(7,49,385),(8,254,100),(17,154,296),(18,44,163),(9,87,133),(10,258,297),(14,214,123),(19,320,48),(20,45,400),(21,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,91,143),(15,274,134),(6,172,218),(13,310,143),(16,408,538),(11,286,354),(3,173,332),(4,265,425),(7,401,266),(8,8,340),(17,25,158),(18,551,111),(9,409,456),(10,313,376),(14,91,12),(19,344,87),(20,35,391),(21,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,22,26),(5,100,158),(15,382,313),(6,9,110),(13,395,266),(16,438,7),(11,271,371),(3,442,248),(4,513,319),(7,155,29),(8,191,66),(17,270,414),(18,211,358),(9,126,248),(10,296,425),(14,396,321),(19,447,241),(20,383,161),(21,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,48,75),(15,278,220),(6,217,331),(13,304,163),(16,499,71),(11,101,206),(3,546,357),(4,153,553),(7,291,168),(8,422,298),(17,358,486),(18,465,41),(9,186,315),(10,357,481),(14,250,173),(19,260,29),(20,483,269),(21,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,140,111),(15,320,271),(6,438,51),(13,423,299),(16,26,172),(12,19,53),(3,156,5),(4,132,549),(7,446,331),(8,381,268),(17,545,117),(18,227,379),(9,95,240),(10,174,305),(14,473,409),(19,123,463),(20,486,274),(21,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,64,43),(15,21,359),(6,208,337),(13,295,159),(16,18,163),(11,53,163),(3,512,370),(4,145,22),(7,334,217),(8,236,110),(17,36,183),(18,1,127),(9,467,58),(10,290,440),(14,328,263),(19,51,407),(20,39,401),(21,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,4,75),(15,307,272),(6,30,162),(13,164,34),(16,551,132),(11,119,233),(3,63,511),(4,38,486),(7,79,436),(8,57,413),(17,400,529),(18,311,456),(9,177,325),(10,110,244),(14,418,345),(19,452,256),(20,325,119),(21,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,74,54),(15,126,155),(6,43,230),(13,383,281),(16,41,200),(11,31,181),(3,221,291),(4,398,475),(7,84,460),(8,402,306),(17,291,435),(18,217,377),(9,190,397),(10,271,492),(14,53,2),(19,171,543),(20,389,168),(21,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,133,43),(15,54,79),(6,466,150),(13,476,362),(16,434,15),(12,27,75),(3,456,539),(4,284,355),(7,388,290),(8,217,117),(17,181,340),(18,55,190),(9,222,420),(10,216,429),(14,106,47),(19,309,136),(20,57,418),(21,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,9,14),(5,16,89),(15,32,61),(6,359,59),(13,262,151),(16,13,167),(11,102,251),(3,326,423),(4,282,379),(7,309,214),(8,237,134),(17,57,212),(18,537,120),(9,436,105),(10,90,293),(14,148,85),(19,557,394),(20,109,460),(21,0,179),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,110,15),(15,67,104),(6,473,167),(13,412,314),(16,209,349),(12,87,127),(3,493,44),(4,26,129),(7,378,282),(8,131,38),(17,561,147),(18,232,395),(9,167,387),(10,155,371),(14,137,78),(19,399,236),(20,490,286),(21,0,180),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,22,26),(5,36,158),(15,160,208),(6,52,253),(13,270,162),(16,145,301),(11,361,85),(3,293,421),(4,439,9),(7,66,447),(8,252,155),(17,475,53),(18,42,177),(9,78,314),(10,152,382),(14,105,49),(19,351,189),(20,136,487),(21,0,181),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,26),(5,135,134),(15,55,105),(6,71,283),(13,148,51),(16,165,314),(11,304,21),(3,397,554),(4,488,72),(7,0,395),(8,275,186),(17,412,552),(18,318,471),(9,239,464),(10,84,307),(14,77,29),(19,175,561),(20,333,126),(21,0,182),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,49,111),(15,265,383),(6,84,346),(13,367,292),(16,228,377),(11,238,404),(3,563,327),(4,290,61),(7,4,411),(8,156,79),(17,303,455),(18,220,393),(9,250,547),(10,250,550),(14,293,253),(19,433,313),(20,395,181),(21,0,183),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,104,98),(15,195,309),(6,7,272),(13,461,375),(16,37,206),(12,93,11),(3,230,14),(4,174,515),(7,312,244),(8,434,357),(17,196,372),(18,61,208),(9,280,24),(10,193,494),(14,347,300),(19,9,444),(20,62,427),(21,0,184),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,21,20),(5,154,35),(15,163,280),(6,300,69),(13,277,190),(16,282,443),(11,55,239),(3,97,436),(4,500,285),(7,138,69),(8,383,313),(17,392,535),(18,474,71),(9,312,51),(10,301,53),(14,143,96),(19,247,109),(20,492,296),(21,0,185),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,30,8),(5,146,149),(15,170,289),(6,404,174),(13,246,167),(16,194,346),(11,289,39),(3,114,468),(4,170,529),(7,237,167),(8,453,374),(17,70,240),(18,545,132),(9,507,255),(10,64,363),(14,386,338),(19,282,156),(20,113,470),(21,0,186),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,22,26),(5,14,158),(15,290,40),(6,292,74),(13,269,186),(16,366,526),(11,8,196),(3,66,450),(4,496,311),(7,188,114),(8,201,129),(17,64,236),(18,14,157),(9,37,354),(10,245,10),(14,232,187),(19,40,477),(20,54,420),(21,0,187),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,21,20),(5,105,35),(15,197,336),(6,103,403),(13,135,64),(16,336,496),(11,74,264),(3,176,25),(4,369,220),(7,410,346),(8,19,428),(17,424,14),(18,323,484),(9,297,64),(10,58,372),(14,309,282),(19,439,326),(20,338,135),(21,0,188),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,9,14),(5,125,89),(15,295,114),(6,336,187),(13,260,204),(16,456,56),(11,258,25),(3,427,479),(4,391,436),(7,72,16),(8,133,86),(17,404,560),(18,478,83),(9,373,202),(10,277,124),(14,381,351),(19,503,424),(20,495,306),(21,0,189),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,58,127),(15,342,177),(6,46,407),(13,386,339),(16,546,153),(12,71,5),(3,50,122),(4,350,432),(7,235,189),(8,93,50),(17,23,194),(18,242,425),(9,289,128),(10,115,498),(14,39,13),(19,385,308),(20,500,308),(21,0,190),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,140,111),(15,44,271),(6,122,493),(13,238,189),(16,493,103),(11,320,115),(3,406,506),(4,211,302),(7,398,352),(8,213,170),(17,499,105),(18,51,210),(9,208,49),(10,111,507),(14,15,541),(19,340,267),(20,143,505),(21,0,191),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,115,111),(15,179,99),(6,369,309),(13,236,214),(16,149,327),(11,397,230),(3,180,533),(4,268,55),(7,44,15),(8,164,144),(17,99,295),(18,22,182),(9,170,89),(10,199,138),(14,124,109),(19,28,553),(20,64,437),(21,0,192),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,110,15),(15,183,104),(6,168,104),(13,223,203),(16,106,285),(11,89,340),(3,191,549),(4,93,454),(7,327,308),(8,430,409),(17,514,131),(18,56,222),(9,265,200),(10,85,11),(14,252,239),(19,45,10),(20,148,515),(21,0,193),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,126,127),(15,284,285),(6,197,198),(13,333,334),(16,181,363),(11,374,248),(3,447,448),(4,516,517),(7,273,274),(8,334,335),(17,352,525),(18,236,437),(9,430,431),(10,184,185),(14,431,432),(19,148,149),(20,409,205),(21,0,194),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,71,47),(15,186,190),(6,425,428),(13,228,229),(16,245,427),(11,211,66),(3,550,562),(4,156,177),(7,400,403),(8,96,97),(17,426,39),(18,487,102),(9,491,498),(10,233,236),(14,285,286),(19,491,494),(20,504,324),(21,0,195),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,15,17),(5,128,60),(15,182,310),(6,268,386),(13,427,302),(16,465,233),(11,351,306),(3,303,129),(4,147,543),(7,132,9),(8,435,309),(17,100,436),(18,407,161),(9,249,379),(10,197,322),(14,305,514),(19,53,127),(20,423,301),(21,0,225),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,99,29),(15,312,120),(6,202,377),(13,213,94),(16,343,114),(12,109,103),(3,138,154),(4,401,414),(7,439,344),(8,118,15),(17,462,235),(18,135,479),(9,295,485),(10,311,509),(14,10,234),(19,462,560),(20,147,32),(21,0,226),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,22,26),(5,79,158),(15,326,152),(6,206,392),(13,152,38),(16,113,451),(12,20,16),(3,175,220),(4,139,183),(7,434,336),(8,39,410),(17,283,41),(18,335,99),(9,241,432),(10,246,450),(14,31,261),(19,555,101),(20,20,473),(21,0,227),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,8,82),(15,26,243),(6,492,177),(13,16,429),(16,105,442),(11,57,46),(3,535,30),(4,158,222),(7,317,223),(8,351,260),(17,348,106),(18,89,434),(9,55,262),(10,370,20),(14,459,104),(19,489,33),(20,139,23),(21,0,228),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,3,143),(15,28,249),(6,296,483),(13,5,417),(16,54,393),(11,182,170),(3,542,47),(4,563,64),(7,120,19),(8,154,49),(17,187,522),(18,123,470),(9,156,366),(10,242,456),(14,9,236),(19,505,52),(20,219,118),(21,0,229),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,19,98),(15,133,35),(6,322,73),(13,108,21),(16,126,474),(11,33,62),(3,236,510),(4,404,117),(7,68,464),(8,59,456),(17,10,367),(18,324,97),(9,333,45),(10,353,76),(14,188,428),(19,37,188),(20,477,376),(21,0,230),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,24,5),(5,119,22),(15,30,318),(6,38,291),(13,9,450),(16,197,536),(11,290,310),(3,334,58),(4,56,338),(7,206,118),(8,291,219),(17,82,442),(18,8,346),(9,386,106),(10,406,134),(14,38,283),(19,404,537),(20,22,476),(21,0,231),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,26),(5,109,134),(15,38,329),(6,134,399),(13,510,422),(16,99,445),(11,104,127),(3,345,87),(4,291,28),(7,297,220),(8,353,276),(17,369,135),(18,75,428),(9,30,316),(10,159,441),(14,284,508),(19,436,16),(20,195,97),(21,0,232),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,92,75),(15,168,162),(6,80,412),(13,526,468),(16,364,155),(11,59,122),(3,118,99),(4,507,495),(7,126,76),(8,40,465),(17,103,461),(18,15,362),(9,440,256),(10,386,192),(14,278,516),(19,118,304),(20,27,485),(21,0,233),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,28,111),(15,215,219),(6,290,116),(13,123,69),(16,459,254),(12,9,24),(3,287,294),(4,485,492),(7,293,242),(8,481,425),(17,317,90),(18,343,126),(9,368,187),(10,201,17),(14,497,186),(19,541,182),(20,31,488),(21,0,234),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,104,98),(15,299,309),(6,371,209),(13,502,449),(16,402,202),(11,133,205),(3,94,124),(4,336,358),(7,454,406),(8,116,67),(17,216,9),(18,130,495),(9,281,104),(10,198,26),(14,476,159),(19,495,139),(20,228,133),(21,0,235),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [891060, 898044, 899850, 907200, 907494, 908544, 909090, 909960, 917520, 917994, 926394, 926550, 1067850, 1068144, 1068720, 1069950, 1077594, 1078170, 1079190, 1086750, 1088640, 1088850, 1096494, 1098090, 1098960, 1105650, 1105944, 1107750, 1115394, 1115970, 1117200, 1117860, 1124550, 1259610, 1266594, 1266750, 1276200, 1276620, 1277094, 1277850]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,48,75),(15,202,220),(6,389,235),(13,388,343),(16,420,221),(11,77,148),(3,197,239),(4,385,426),(7,397,349),(8,149,94),(17,145,502),(18,423,204),(9,429,266),(10,135,521),(14,445,127),(19,324,507),(20,436,329),(21,0,236),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,24,43),(15,332,29),(6,320,225),(13,170,138),(16,300,98),(12,15,47),(3,27,266),(4,70,304),(7,230,199),(8,301,274),(17,504,318),(18,149,521),(9,479,380),(10,239,143),(14,139,412),(19,176,400),(20,157,67),(21,0,237),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,22,26),(5,79,158),(15,48,152),(6,418,327),(13,492,467),(16,8,378),(11,324,430),(3,425,162),(4,226,518),(7,387,356),(8,333,308),(17,233,29),(18,136,508),(9,346,254),(10,175,98),(14,138,413),(19,222,449),(20,234,141),(21,0,238),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,93,111),(15,154,324),(6,448,431),(13,70,62),(16,82,460),(11,191,319),(3,134,67),(4,76,10),(7,329,322),(8,248,242),(17,47,433),(18,338,137),(9,517,489),(10,275,253),(14,320,32),(19,310,5),(20,491,407),(21,0,239),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,153,98),(15,77,256),(6,358,341),(13,158,150),(16,471,283),(12,80,124),(3,358,306),(4,519,456),(7,154,147),(8,47,44),(17,518,338),(18,154,536),(9,545,527),(10,218,196),(14,378,82),(19,440,162),(20,162,75),(21,0,240),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,131,68),(15,93,279),(6,365,355),(13,95,91),(16,248,49),(12,1,34),(3,399,371),(4,253,230),(7,143,140),(8,445,442),(17,344,141),(18,352,152),(9,487,477),(10,156,146),(14,406,107),(19,530,262),(20,43,509),(21,0,241),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,22,26),(5,56,158),(15,187,373),(6,141,138),(13,490,488),(16,240,39),(11,398,111),(3,201,188),(4,278,263),(7,26,23),(8,281,280),(17,407,205),(18,104,490),(9,309,304),(10,267,264),(14,260,532),(19,466,195),(20,154,70),(21,0,242),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,21,20),(5,154,35),(15,78,280),(6,467,472),(13,359,363),(16,211,10),(11,26,183),(3,308,314),(4,151,169),(7,258,259),(8,107,109),(17,173,549),(18,435,233),(9,10,13),(10,86,93),(14,341,50),(19,315,23),(20,446,352),(21,0,243),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,7,47),(15,196,71),(6,298,360),(13,460,483),(16,236,45),(11,13,192),(3,16,235),(4,400,63),(7,480,21),(8,282,304),(17,421,237),(18,91,480),(9,279,352),(10,68,139),(14,72,374),(19,413,178),(20,209,131),(21,0,244),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,101,127),(15,236,113),(6,411,478),(13,81,106),(16,413,244),(12,55,114),(3,184,411),(4,141,381),(7,75,95),(8,193,212),(17,361,167),(18,356,169),(9,553,75),(10,137,207),(14,59,364),(19,258,2),(20,49,517),(21,0,245),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,97,54),(15,351,317),(6,446,79),(13,128,178),(16,261,80),(12,64,2),(3,477,382),(4,292,195),(7,3,53),(8,13,60),(17,546,393),(18,166,12),(9,114,268),(10,167,319),(14,280,20),(19,427,239),(20,169,98),(21,0,246),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,30,8),(5,146,149),(15,319,289),(6,233,373),(13,472,518),(16,492,322),(11,400,186),(3,340,246),(4,58,536),(7,316,360),(8,447,12),(17,162,556),(18,32,422),(9,140,296),(10,280,444),(14,66,385),(19,90,448),(20,50,524),(21,0,247),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,113,143),(15,140,300),(6,98,416),(13,361,301),(16,220,193),(11,38,373),(3,256,168),(4,416,322),(7,51,470),(8,185,121),(17,312,287),(18,424,399),(9,462,251),(10,428,211),(14,313,287),(19,476,377),(20,9,561),(21,0,273),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,17,127),(15,63,234),(6,25,328),(13,454,385),(16,31,6),(12,28,6),(3,495,405),(4,297,213),(7,354,300),(8,468,398),(17,203,179),(18,239,215),(9,496,284),(10,366,154),(14,373,333),(19,55,504),(20,249,230),(21,0,274),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,24,5),(5,52,22),(15,42,214),(6,430,231),(13,239,173),(16,188,158),(11,105,10),(3,365,298),(4,295,233),(7,278,224),(8,4,420),(17,78,54),(18,164,140),(9,173,516),(10,231,22),(14,411,369),(19,323,220),(20,300,283),(21,0,275),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,72,82),(15,172,349),(6,106,443),(13,245,182),(16,313,293),(11,368,281),(3,331,296),(4,451,419),(7,37,456),(8,21,440),(17,492,474),(18,223,203),(9,360,164),(10,292,112),(14,372,336),(19,106,563),(20,332,318),(21,0,276),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,147,29),(15,206,65),(6,63,454),(13,436,397),(16,214,199),(12,94,76),(3,269,444),(4,186,359),(7,285,253),(8,211,177),(17,220,204),(18,243,228),(9,7,424),(10,341,214),(14,33,17),(19,337,276),(20,254,246),(21,0,277),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,27,75),(15,181,50),(6,460,347),(13,224,187),(16,354,341),(11,291,254),(3,147,336),(4,185,384),(7,209,175),(8,230,197),(17,95,79),(18,167,156),(9,235,108),(10,208,95),(14,65,44),(19,27,525),(20,305,299),(21,0,278),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,51,82),(15,302,189),(6,345,244),(13,242,207),(16,531,518),(11,12,395),(3,107,318),(4,508,171),(7,160,122),(8,450,414),(17,86,76),(18,186,175),(9,324,215),(10,399,283),(14,486,465),(19,366,311),(20,242,233),(21,0,279),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,59,98),(15,23,365),(6,181,135),(13,340,329),(16,559,552),(11,426,409),(3,369,237),(4,191,67),(7,389,373),(8,150,135),(17,339,335),(18,436,430),(9,33,550),(10,383,334),(14,216,207),(19,464,445),(20,21,18),(21,0,280),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,26,143),(15,51,24),(6,390,363),(13,227,220),(16,141,139),(11,213,202),(3,437,355),(4,397,313),(7,87,77),(8,196,188),(17,107,104),(18,194,192),(9,385,358),(10,373,345),(14,151,145),(19,73,58),(20,250,248),(21,0,281),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,24,43),(15,52,29),(6,189,165),(13,218,210),(16,96,92),(11,328,309),(3,446,373),(4,239,155),(7,370,362),(8,466,458),(17,523,520),(18,235,231),(9,482,452),(10,247,227),(14,275,267),(19,94,78),(20,345,342),(21,0,282),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,91,143),(15,82,134),(6,133,183),(13,408,421),(16,553,560),(12,81,88),(3,380,528),(4,530,97),(7,133,152),(8,178,192),(17,250,258),(18,253,260),(9,130,178),(10,288,338),(14,499,505),(19,325,348),(20,258,263),(21,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,157,43),(15,191,252),(6,436,485),(13,216,232),(16,316,321),(11,401,427),(3,217,398),(4,287,468),(7,7,27),(8,411,429),(17,119,129),(18,201,209),(9,437,505),(10,349,412),(14,387,395),(19,354,383),(20,255,256),(21,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,92,75),(15,84,162),(6,242,310),(13,86,110),(16,286,294),(11,28,65),(3,323,540),(4,167,376),(7,241,264),(8,241,258),(17,470,478),(18,523,532),(9,145,221),(10,157,221),(14,469,482),(19,193,228),(20,535,539),(21,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,10,54),(15,292,45),(6,252,376),(13,317,351),(16,342,356),(11,378,7),(3,486,313),(4,540,361),(7,246,279),(8,111,153),(17,376,391),(18,442,455),(9,166,291),(10,330,461),(14,108,134),(19,453,516),(20,33,40),(21,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,64,43),(15,226,359),(6,179,299),(13,394,439),(16,166,186),(12,7,21),(3,163,4),(4,409,254),(7,67,103),(8,389,433),(17,267,290),(18,259,280),(9,192,327),(10,261,402),(14,171,191),(19,30,103),(20,266,273),(21,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,22,26),(5,124,158),(15,323,90),(6,263,406),(13,191,237),(16,444,462),(11,280,345),(3,2,455),(4,12,458),(7,229,268),(8,426,470),(17,550,6),(18,244,262),(9,52,205),(10,202,352),(14,170,195),(19,77,165),(20,354,362),(21,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,40,98),(15,355,204),(6,212,424),(13,382,457),(16,338,361),(12,65,98),(3,498,43),(4,299,402),(7,471,57),(8,140,207),(17,288,313),(18,267,295),(9,253,468),(10,240,465),(14,408,442),(19,316,418),(20,271,285),(21,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,30,8),(5,76,149),(15,333,185),(6,109,317),(13,169,241),(16,486,511),(11,214,300),(3,372,496),(4,296,418),(7,396,458),(8,158,224),(17,157,180),(18,183,216),(9,478,149),(10,121,332),(14,439,472),(19,1,125),(20,323,339),(21,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,97,54),(15,69,317),(6,308,21),(13,174,252),(16,50,74),(11,44,150),(3,337,492),(4,453,49),(7,153,225),(8,175,243),(17,3,27),(18,249,284),(9,115,351),(10,179,416),(14,407,444),(19,360,470),(20,359,371),(21,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,21,20),(5,41,35),(15,357,229),(6,321,40),(13,60,139),(16,63,93),(11,418,99),(3,439,55),(4,505,111),(7,92,165),(8,206,270),(17,496,524),(18,533,9),(9,270,514),(10,117,343),(14,371,414),(19,181,300),(20,543,557),(21,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,110,15),(15,183,104),(6,333,104),(13,286,374),(16,122,159),(11,338,41),(3,41,395),(4,305,98),(7,97,185),(8,78,169),(17,402,429),(18,450,483),(9,288,32),(10,278,35),(14,18,60),(19,442,32),(20,44,65),(21,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,112,102),(15,68,135),(6,414,297),(13,381,348),(16,411,19),(11,308,121),(3,458,77),(4,510,127),(7,437,402),(8,180,142),(17,155,336),(18,48,214),(9,91,529),(10,294,171),(14,464,157),(19,368,15),(20,59,144),(21,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,84,68),(15,211,335),(6,338,286),(13,165,144),(16,292,472),(12,95,35),(3,288,105),(4,194,13),(7,271,257),(8,332,315),(17,509,128),(18,349,527),(9,142,80),(10,417,354),(14,162,440),(19,219,459),(20,358,447),(21,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,27,23),(5,132,6),(15,178,306),(6,130,82),(13,501,485),(16,529,146),(11,61,314),(3,152,530),(4,527,341),(7,98,83),(8,287,272),(17,125,322),(18,188,386),(9,176,109),(10,533,469),(14,520,237),(19,430,128),(20,215,314),(21,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,15,17),(5,103,60),(15,311,147),(6,175,194),(13,491,497),(16,140,329),(11,260,124),(3,488,6),(4,407,497),(7,25,34),(8,35,43),(17,138,342),(18,196,400),(9,237,259),(10,512,535),(14,196,483),(19,157,438),(20,222,326),(21,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,24,5),(5,96,22),(15,316,156),(6,278,306),(13,469,479),(16,43,246),(11,63,355),(3,505,34),(4,84,178),(7,117,125),(8,95,103),(17,415,31),(18,278,475),(9,426,454),(10,252,285),(14,436,153),(19,190,473),(20,410,496),(21,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,40,98),(15,355,204),(6,387,424),(13,88,97),(16,241,425),(12,72,26),(3,109,209),(4,393,494),(7,193,203),(8,476,7),(17,356,532),(18,542,162),(9,153,188),(10,326,362),(14,424,144),(19,12,321),(20,224,331),(21,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,117,82),(15,56,293),(6,471,10),(13,474,484),(16,187,370),(11,330,210),(3,469,33),(4,247,363),(7,353,365),(8,108,123),(17,255,449),(18,341,531),(9,68,107),(10,321,368),(14,398,114),(19,527,281),(20,439,527),(21,0,46),(0,0,0)]
] = true := by decide +kernel

private def list22_4 : List ℕ := [1285494, 1286070, 1287300, 1294650, 1295100, 1295520, 1295994, 1296750, 1297410, 1304100, 1304394, 1304550, 1306860, 1314000, 1314420, 1314894, 1316310, 1458060, 1464750, 1465044, 1465200, 1465620, 1467510, 1474200, 1474494, 1474650, 1476090, 1476300, 1483944, 1484100, 1485540, 1493394, 1493970, 1495860, 1502550, 1503000, 1503894, 1504440, 1512870, 1521744]
private lemma col22_ok_4 : checkRows22 orbitTable list22_4 [
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,34,29),(15,88,13),(6,429,23),(13,136,172),(16,70,275),(12,83,48),(3,400,182),(4,544,306),(7,121,159),(8,295,330),(17,541,175),(18,361,2),(9,267,382),(10,369,478),(14,55,366),(19,205,531),(20,367,464),(21,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,69,75),(15,64,384),(6,315,432),(13,451,489),(16,229,422),(11,261,164),(3,278,74),(4,542,324),(7,46,81),(8,316,345),(17,428,50),(18,285,489),(9,493,56),(10,232,347),(14,92,404),(19,456,246),(20,416,506),(21,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,91,143),(15,198,134),(6,13,114),(13,459,496),(16,351,554),(11,95,1),(3,240,73),(4,131,520),(7,284,319),(8,329,361),(17,273,471),(18,347,546),(9,131,258),(10,295,432),(14,54,368),(19,254,26),(20,445,538),(21,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,104,98),(15,299,309),(6,36,209),(13,32,93),(16,424,67),(11,381,327),(3,508,538),(4,554,14),(7,232,283),(8,244,290),(17,81,307),(18,534,173),(9,303,495),(10,407,44),(14,246,548),(19,339,163),(20,132,229),(21,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,24,5),(5,52,22),(15,200,214),(6,250,439),(13,466,527),(16,487,134),(11,215,154),(3,46,88),(4,187,238),(7,357,417),(8,478,58),(17,169,395),(18,207,431),(9,359,2),(10,458,109),(14,88,415),(19,144,508),(20,232,348),(21,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,26),(5,44,134),(15,207,224),(6,352,37),(13,434,500),(16,394,34),(11,16,390),(3,59,117),(4,422,479),(7,448,33),(8,64,120),(17,441,77),(18,290,499),(9,4,211),(10,209,413),(14,330,75),(19,179,552),(20,421,516),(21,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,145,54),(15,246,266),(6,464,144),(13,65,127),(16,14,234),(12,56,36),(3,219,282),(4,161,235),(7,45,101),(8,439,23),(17,387,17),(18,550,187),(9,277,483),(10,273,488),(14,319,70),(19,562,396),(20,237,353),(21,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,64,43),(15,327,359),(6,45,239),(13,443,508),(16,524,178),(11,282,242),(3,21,115),(4,25,100),(7,215,275),(8,76,136),(17,292,490),(18,350,4),(9,193,405),(10,269,495),(14,294,43),(19,514,352),(20,448,546),(21,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,24,5),(5,9,22),(15,232,267),(6,64,255),(13,332,398),(16,537,195),(11,237,185),(3,127,229),(4,65,173),(7,149,219),(8,104,172),(17,214,431),(18,66,276),(9,348,15),(10,205,424),(14,266,21),(19,343,177),(20,78,180),(21,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,22,26),(5,79,158),(15,48,152),(6,76,327),(13,20,109),(16,30,260),(11,151,128),(3,281,13),(4,434,157),(7,155,238),(8,464,66),(17,102,332),(18,538,184),(9,367,84),(10,387,118),(14,477,243),(19,44,467),(20,138,243),(21,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,138,143),(15,362,74),(6,499,249),(13,107,199),(16,421,73),(12,66,59),(3,520,254),(4,308,50),(7,455,61),(8,264,342),(17,7,231),(18,371,33),(9,392,123),(10,312,48),(14,521,291),(19,194,46),(20,378,479),(21,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,27,75),(15,330,50),(6,295,47),(13,448,10),(16,95,317),(11,403,376),(3,376,125),(4,79,388),(7,291,368),(8,223,298),(17,186,416),(18,213,443),(9,414,150),(10,438,164),(14,324,86),(19,408,279),(20,238,361),(21,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,139,75),(15,363,100),(6,97,378),(13,320,411),(16,151,373),(11,421,412),(3,464,267),(4,514,315),(7,79,170),(8,324,413),(17,230,452),(18,72,293),(9,411,165),(10,182,491),(14,492,268),(19,49,481),(20,87,189),(21,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,26),(5,0,134),(15,76,277),(6,329,163),(13,433,22),(16,273,500),(11,171,189),(3,157,164),(4,531,539),(7,221,320),(8,443,72),(17,200,437),(18,218,457),(9,481,298),(10,410,226),(14,547,339),(19,130,24),(20,247,369),(21,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,9,14),(5,150,89),(15,83,286),(6,441,271),(13,407,4),(16,184,404),(11,407,422),(3,171,195),(4,193,216),(7,309,416),(8,29,134),(17,465,130),(18,298,528),(9,129,501),(10,162,542),(14,233,11),(19,169,68),(20,430,537),(21,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,88,15),(15,123,328),(6,41,384),(13,35,156),(16,362,27),(12,40,49),(3,329,356),(4,503,535),(7,378,2),(8,399,38),(17,410,60),(18,5,221),(9,399,230),(10,230,60),(14,224,1),(19,550,461),(20,252,372),(21,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,26),(5,109,134),(15,108,329),(6,134,497),(13,307,422),(16,323,555),(11,190,216),(3,234,307),(4,399,469),(7,0,116),(8,73,186),(17,245,476),(18,75,307),(9,470,316),(10,159,548),(14,160,508),(19,332,251),(20,93,198),(21,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,30,47),(15,217,244),(6,222,245),(13,92,100),(16,108,485),(11,84,243),(3,247,325),(4,403,491),(7,351,359),(8,45,55),(17,463,284),(18,139,525),(9,301,329),(10,351,378),(14,262,265),(19,510,524),(20,155,355),(21,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,99,29),(15,34,120),(6,238,316),(13,322,346),(16,161,543),(11,432,187),(3,410,119),(4,215,483),(7,355,384),(8,392,421),(17,366,172),(18,64,447),(9,320,403),(10,528,67),(14,471,487),(19,237,278),(20,208,419),(21,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,1,15),(15,347,53),(6,156,240),(13,402,430),(16,544,368),(12,18,77),(3,91,351),(4,91,364),(7,183,213),(8,208,234),(17,260,72),(18,453,270),(9,347,427),(10,467,2),(14,517,533),(19,369,409),(20,455,90),(21,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,46,102),(15,315,25),(6,458,34),(13,217,244),(16,230,40),(11,262,4),(3,509,222),(4,423,136),(7,6,40),(8,163,190),(17,439,262),(18,301,116),(9,375,455),(10,27,125),(14,318,337),(19,20,69),(20,328,514),(21,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,15,17),(5,39,60),(15,321,36),(6,57,136),(13,192,222),(16,129,516),(11,64,257),(3,525,243),(4,88,387),(7,102,130),(8,225,256),(17,134,521),(18,382,191),(9,21,111),(10,331,426),(14,546,7),(19,59,113),(20,499,134),(21,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,2,102),(15,348,75),(6,258,364),(13,79,119),(16,276,104),(11,273,30),(3,31,364),(4,294,77),(7,281,313),(8,267,294),(17,477,310),(18,143,540),(9,365,471),(10,327,442),(14,490,506),(19,240,293),(20,160,365),(21,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,72,82),(15,172,349),(6,279,443),(13,309,354),(16,333,168),(11,197,413),(3,196,153),(4,96,68),(7,287,339),(8,146,199),(17,385,199),(18,67,464),(9,381,552),(10,508,130),(14,133,169),(19,493,22),(20,214,428),(21,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,131,68),(15,93,279),(6,195,355),(13,389,446),(16,157,549),(12,84,12),(3,418,392),(4,555,521),(7,108,164),(8,424,479),(17,276,101),(18,459,288),(9,407,27),(10,445,69),(14,190,223),(19,75,174),(20,461,100),(21,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,27,23),(5,23,6),(15,62,253),(6,495,145),(13,202,261),(16,396,237),(11,17,250),(3,283,259),(4,307,289),(7,419,469),(8,377,432),(17,451,294),(18,306,129),(9,428,57),(10,6,178),(14,542,22),(19,306,393),(20,336,525),(21,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,38,127),(15,201,8),(6,487,152),(13,195,257),(16,483,315),(11,406,207),(3,251,270),(4,300,318),(7,463,39),(8,194,247),(17,142,543),(18,408,229),(9,174,363),(10,499,140),(14,68,97),(19,108,209),(20,452,91),(21,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,34,29),(15,203,13),(6,288,461),(13,183,243),(16,437,272),(11,97,313),(3,262,284),(4,138,160),(7,269,324),(8,462,36),(17,559,406),(18,445,274),(9,269,453),(10,377,12),(14,189,226),(19,133,232),(20,534,166),(21,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,101,127),(15,236,113),(6,236,478),(13,373,463),(16,328,177),(12,8,89),(3,202,428),(4,438,101),(7,38,112),(8,173,253),(17,298,124),(18,467,302),(9,465,180),(10,420,132),(14,425,467),(19,356,479),(20,465,110),(21,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,15,17),(5,152,60),(15,205,87),(6,32,267),(13,188,278),(16,2,410),(11,217,36),(3,64,299),(4,196,441),(7,347,422),(8,126,205),(17,464,319),(18,312,147),(9,497,212),(10,538,238),(14,222,269),(19,6,155),(20,341,536),(21,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,12,29),(15,331,239),(6,26,274),(13,181,274),(16,89,498),(11,173,433),(3,35,309),(4,189,473),(7,392,468),(8,403,10),(17,159,4),(18,414,245),(9,236,509),(10,473,195),(14,301,354),(19,384,513),(20,456,102),(21,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,77,29),(15,369,345),(6,277,90),(13,360,478),(16,504,353),(12,67,22),(3,541,474),(4,321,256),(7,439,65),(8,385,15),(17,308,152),(18,469,320),(9,534,331),(10,396,189),(14,83,149),(19,61,250),(20,471,120),(21,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,114,75),(15,343,325),(6,171,494),(13,147,268),(16,84,503),(11,219,83),(3,413,359),(4,317,271),(7,364,467),(8,404,33),(17,177,28),(18,396,237),(9,209,5),(10,255,65),(14,119,183),(19,328,499),(20,513,156),(21,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,3,11),(5,78,118),(15,371,374),(6,381,211),(13,39,160),(16,242,85),(11,423,292),(3,481,484),(4,526,528),(7,62,174),(8,455,83),(17,519,389),(18,159,30),(9,551,369),(10,251,74),(14,48,116),(19,486,121),(20,174,398),(21,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,153,98),(15,193,256),(6,397,284),(13,265,396),(16,291,152),(11,341,255),(3,84,265),(4,329,523),(7,68,195),(8,326,456),(17,419,281),(18,80,504),(9,14,433),(10,436,304),(14,276,342),(19,207,420),(20,231,453),(21,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,24,5),(5,96,22),(15,81,156),(6,105,6),(13,161,305),(16,350,224),(11,175,71),(3,177,374),(4,545,181),(7,206,325),(8,88,219),(17,491,371),(18,326,174),(9,67,502),(10,485,367),(14,115,197),(19,559,231),(20,350,554),(21,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,33,54),(15,131,213),(6,319,216),(13,294,426),(16,449,310),(12,42,13),(3,347,15),(4,511,179),(7,361,8),(8,53,184),(17,127,553),(18,93,519),(9,541,421),(10,299,194),(14,352,426),(19,429,99),(20,356,558),(21,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,113,143),(15,221,300),(6,98,14),(13,153,301),(16,439,303),(11,126,27),(3,148,385),(4,537,209),(7,249,372),(8,366,27),(17,190,46),(18,424,283),(9,357,251),(10,428,315),(14,203,287),(19,372,31),(20,466,122),(21,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,21,20),(5,61,35),(15,231,3),(6,246,224),(13,122,293),(16,435,307),(11,178,112),(3,531,441),(4,90,17),(7,226,371),(8,367,46),(17,209,73),(18,405,271),(9,334,302),(10,212,187),(14,26,103),(19,319,13),(20,523,176),(21,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,157,43),(15,390,252),(6,395,450),(13,328,515),(16,461,339),(12,115,110),(3,422,29),(4,556,143),(7,230,399),(8,98,274),(17,357,227),(18,482,363),(9,169,223),(10,314,375),(14,225,325),(19,334,72),(20,482,142),(21,0,110),(0,0,0)]
] = true := by decide +kernel

private def list22_5 : List ℕ := [1663200, 1664070, 1665960, 1672650, 1673100, 1673520, 1674540, 1675410, 1682100, 1682394, 1682550, 1684200, 1684860, 1691550, 1691844, 1693440, 1693650, 1694310, 1701000, 1701294, 1701870, 1703760, 1710450, 1710744, 1711320, 1713210, 1719900, 1720350, 1854960, 1862994, 1863750, 1864410, 1871100, 1871550, 1871970, 1873200, 1873860, 1881420, 1881894, 1882440]
private lemma col22_ok_5 : checkRows22 orbitTable list22_5 [
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,17,127),(15,176,234),(6,58,270),(13,25,98),(16,417,446),(11,201,293),(3,210,363),(4,109,272),(7,273,343),(8,269,335),(17,92,120),(18,151,178),(9,519,204),(10,23,256),(14,271,25),(19,382,226),(20,322,56),(21,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,27,23),(5,107,6),(15,72,142),(6,374,95),(13,425,506),(16,385,414),(11,263,360),(3,312,503),(4,560,180),(7,12,90),(8,91,167),(17,446,472),(18,481,507),(9,224,459),(10,388,77),(14,355,99),(19,223,56),(20,41,343),(21,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,71,47),(15,98,190),(6,83,318),(13,327,404),(16,532,562),(11,37,153),(3,383,65),(4,190,435),(7,196,272),(8,137,216),(17,221,252),(18,246,286),(9,12,271),(10,380,96),(14,288,42),(19,387,245),(20,264,560),(21,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,147,29),(15,308,65),(6,94,391),(13,13,117),(16,24,58),(11,386,103),(3,552,404),(4,2,424),(7,202,295),(8,14,105),(17,109,148),(18,160,195),(9,25,349),(10,1,318),(14,494,277),(19,92,534),(20,327,69),(21,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,90,102),(15,210,354),(6,313,101),(13,441,18),(16,87,124),(11,220,352),(3,86,517),(4,206,83),(7,333,424),(8,257,341),(17,191,234),(18,415,448),(9,81,410),(10,57,384),(14,349,117),(19,451,341),(20,438,164),(21,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,15,17),(5,81,60),(15,216,366),(6,421,210),(13,415,523),(16,561,29),(11,19,167),(3,100,547),(4,444,327),(7,423,43),(8,310,405),(17,458,494),(18,485,522),(9,282,60),(10,360,141),(14,23,360),(19,483,381),(20,47,351),(21,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,106,68),(15,337,110),(6,304,107),(13,432,14),(16,179,222),(11,177,311),(3,54,529),(4,198,116),(7,375,472),(8,61,157),(17,454,489),(18,505,544),(9,374,161),(10,549,335),(14,437,206),(19,269,161),(20,549,293),(21,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,46,102),(15,242,25),(6,113,445),(13,315,416),(16,142,190),(11,241,375),(3,166,106),(4,81,27),(7,119,227),(8,354,463),(17,239,282),(18,251,300),(9,72,415),(10,355,148),(14,511,292),(19,98,549),(20,268,4),(21,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,117,82),(15,56,293),(6,127,10),(13,1,130),(16,205,252),(11,155,332),(3,317,443),(4,447,20),(7,123,247),(8,238,347),(17,123,170),(18,165,212),(9,83,499),(10,534,392),(14,165,512),(19,370,298),(20,335,76),(21,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,21,68),(15,375,228),(6,56,437),(13,87,221),(16,20,65),(12,68,125),(3,561,131),(4,333,460),(7,428,71),(8,42,161),(17,26,68),(18,10,50),(9,119,532),(10,468,324),(14,218,3),(19,501,431),(20,563,310),(21,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,27,23),(5,63,6),(15,341,199),(6,349,220),(13,424,29),(16,265,311),(11,408,161),(3,416,559),(4,92,241),(7,265,379),(8,473,114),(17,207,259),(18,418,468),(9,143,6),(10,31,446),(14,16,370),(19,173,96),(20,442,175),(21,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,77,29),(15,85,345),(6,137,31),(13,406,17),(16,305,347),(11,52,249),(3,394,17),(4,493,105),(7,107,236),(8,74,200),(17,329,383),(18,549,39),(9,537,408),(10,403,270),(14,217,6),(19,547,482),(20,86,397),(21,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,27,23),(5,23,6),(15,377,253),(6,157,53),(13,300,431),(16,318,365),(11,425,188),(3,500,141),(4,538,176),(7,48,177),(8,101,229),(17,251,306),(18,256,316),(9,135,19),(10,329,210),(14,185,536),(19,375,317),(20,275,14),(21,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,91,143),(15,198,134),(6,172,114),(13,513,143),(16,372,430),(11,344,132),(3,103,483),(4,339,163),(7,51,198),(8,459,121),(17,137,195),(18,168,225),(9,151,86),(10,513,449),(14,401,199),(19,76,47),(20,340,88),(21,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,151,127),(15,116,60),(6,92,44),(13,73,233),(16,201,256),(12,128,60),(3,330,170),(4,221,51),(7,354,17),(8,262,398),(17,38,97),(18,16,65),(9,182,125),(10,447,394),(14,452,254),(19,225,198),(20,1,319),(21,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,53,29),(15,225,184),(6,382,343),(13,405,41),(16,519,12),(11,129,347),(3,169,48),(4,551,415),(7,233,377),(8,24,174),(17,482,539),(18,517,20),(9,494,447),(10,502,462),(14,331,131),(19,257,238),(20,559,311),(21,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,51,82),(15,227,189),(6,184,142),(13,392,28),(16,476,530),(11,256,34),(3,174,60),(4,380,257),(7,37,186),(8,289,440),(17,341,403),(18,552,53),(9,35,3),(10,381,340),(14,451,258),(19,273,255),(20,92,404),(21,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,15,17),(5,152,60),(15,118,87),(6,196,169),(13,284,447),(16,491,547),(11,193,415),(3,275,183),(4,420,320),(7,450,124),(8,319,474),(17,268,331),(18,263,332),(9,197,168),(10,300,265),(14,419,228),(19,83,64),(20,278,28),(21,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,64,43),(15,327,359),(6,208,239),(13,499,159),(16,542,46),(11,110,356),(3,431,527),(4,231,309),(7,457,146),(8,203,360),(17,156,224),(18,172,240),(9,220,242),(10,482,518),(14,56,449),(19,358,373),(20,347,99),(21,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,122,29),(15,259,288),(6,125,159),(13,61,250),(16,367,436),(12,51,3),(3,116,207),(4,104,201),(7,285,449),(8,2,177),(17,51,121),(18,18,77),(9,243,272),(10,421,452),(14,110,496),(19,487,502),(20,8,330),(21,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,4,75),(15,237,272),(6,30,65),(13,372,34),(16,514,16),(11,179,428),(3,553,102),(4,99,218),(7,209,376),(8,25,197),(17,500,5),(18,497,13),(9,463,504),(10,284,316),(14,152,530),(19,199,217),(20,66,382),(21,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,3,11),(5,123,118),(15,260,314),(6,237,289),(13,272,464),(16,101,171),(11,377,221),(3,56,218),(4,303,476),(7,386,80),(8,70,246),(17,289,359),(18,272,345),(9,260,317),(10,276,333),(14,79,470),(19,364,389),(20,288,38),(21,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,40,98),(15,73,204),(6,247,354),(13,487,171),(16,156,239),(11,297,165),(3,214,3),(4,114,463),(7,389,100),(8,418,135),(17,168,248),(18,176,254),(9,275,389),(10,459,15),(14,296,125),(19,65,135),(20,349,108),(21,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,95,82),(15,5,127),(6,170,281),(13,48,267),(16,539,53),(12,116,73),(3,445,241),(4,562,348),(7,216,405),(8,228,417),(17,65,149),(18,24,87),(9,306,416),(10,397,522),(14,353,181),(19,212,274),(20,12,344),(21,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,0,26),(5,135,134),(15,370,105),(6,71,182),(13,358,51),(16,123,210),(11,362,236),(3,319,139),(4,561,368),(7,131,330),(8,249,436),(17,515,24),(18,503,27),(9,533,92),(10,257,391),(14,388,215),(19,460,522),(20,72,394),(21,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,24,5),(5,96,22),(15,6,156),(6,278,410),(13,254,479),(16,274,348),(11,149,15),(3,388,255),(4,192,62),(7,310,31),(8,284,9),(17,302,388),(18,278,360),(9,326,454),(10,252,398),(14,312,153),(19,70,153),(20,295,53),(21,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,11),(2,22,26),(5,14,158),(15,218,40),(6,292,476),(13,477,186),(16,326,415),(11,67,392),(3,557,42),(4,4,52),(7,314,52),(8,168,376),(17,184,275),(18,181,275),(9,340,540),(10,439,88),(14,525,379),(19,345,443),(20,357,117),(21,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,114,75),(15,106,325),(6,12,190),(13,369,83),(16,389,479),(11,318,226),(3,90,150),(4,210,277),(7,443,191),(8,397,145),(17,272,365),(18,440,518),(9,393,41),(10,490,144),(14,384,230),(19,152,253),(20,458,210),(21,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,9,14),(5,16,89),(15,102,61),(6,359,153),(13,47,151),(16,51,278),(11,40,35),(3,402,277),(4,200,78),(7,180,277),(8,263,352),(17,510,171),(18,353,23),(9,148,472),(10,453,224),(14,416,468),(19,271,425),(20,370,191),(21,0,196),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,122,29),(15,259,288),(6,302,159),(13,303,419),(16,268,497),(12,58,69),(3,274,367),(4,188,288),(7,476,113),(8,338,460),(17,114,370),(18,282,515),(9,138,542),(10,504,346),(14,132,204),(19,208,406),(20,530,374),(21,0,197),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,45,15),(15,344,388),(6,385,248),(13,146,283),(16,219,448),(11,288,322),(3,83,198),(4,48,166),(7,171,286),(8,457,92),(17,30,271),(18,79,314),(9,54,458),(10,501,356),(14,102,180),(19,164,367),(20,167,3),(21,0,198),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,30,8),(5,146,149),(15,247,289),(6,404,275),(13,31,167),(16,232,463),(11,244,269),(3,185,311),(4,86,232),(7,104,231),(8,6,127),(17,526,197),(18,357,36),(9,218,70),(10,430,286),(14,74,150),(19,532,191),(20,375,200),(21,0,199),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,58,127),(15,59,177),(6,422,340),(13,256,403),(16,284,523),(11,158,222),(3,342,104),(4,457,219),(7,110,252),(8,356,20),(17,425,93),(18,264,510),(9,231,146),(10,52,527),(14,290,377),(19,252,480),(20,433,265),(21,0,200),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,7,47),(15,346,71),(6,121,62),(13,154,312),(16,345,22),(11,410,43),(3,435,211),(4,103,443),(7,248,383),(8,122,261),(17,498,178),(18,511,179),(9,285,214),(10,113,28),(14,140,229),(19,42,295),(20,533,381),(21,0,201),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,27,23),(5,156,6),(15,352,80),(6,228,166),(13,126,288),(16,257,494),(11,223,279),(3,453,232),(4,340,124),(7,341,474),(8,187,318),(17,201,447),(18,31,261),(9,484,412),(10,409,337),(14,383,462),(19,79,331),(20,149,547),(21,0,202),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,21,68),(15,89,228),(6,434,370),(13,134,297),(16,381,59),(11,56,125),(3,415,231),(4,502,310),(7,94,240),(8,202,337),(17,40,300),(18,85,330),(9,122,59),(10,475,419),(14,343,433),(19,428,126),(20,173,13),(21,0,203),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,116,47),(15,381,128),(6,447,393),(13,19,179),(16,397,75),(11,429,70),(3,523,352),(4,552,383),(7,36,179),(8,232,365),(17,542,225),(18,364,46),(9,273,225),(10,404,348),(14,306,399),(19,261,496),(20,380,206),(21,0,204),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,15,17),(5,128,60),(15,97,310),(6,268,285),(13,115,302),(16,426,115),(11,411,87),(3,227,272),(4,234,274),(7,267,426),(8,400,89),(17,217,468),(18,34,281),(9,546,9),(10,390,400),(14,41,141),(19,362,82),(20,151,556),(21,0,205),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,67,143),(15,144,353),(6,379,400),(13,276,452),(16,44,302),(12,44,79),(3,387,449),(4,534,36),(7,338,14),(8,302,471),(17,151,413),(18,292,543),(9,263,286),(10,455,471),(14,35,130),(19,197,475),(20,541,399),(21,0,206),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,155,68),(15,230,57),(6,158,185),(13,133,323),(16,33,295),(11,130,245),(3,190,257),(4,557,66),(7,222,382),(8,151,311),(17,213,466),(18,54,304),(9,79,103),(10,18,45),(14,461,545),(19,134,416),(20,103,501),(21,0,207),(0,0,0)]
] = true := by decide +kernel

private def list22_6 : List ℕ := [1883310, 1890000, 1890294, 1891890, 1892100, 1892760, 1899744, 1899900, 1900320, 1901340, 1901550, 1908900, 1909350, 1909770, 1911660, 1918644, 1918800, 2053410, 2060970, 2061444, 2061990, 2062860, 2069844, 2070420, 2070894, 2079000, 2079294, 2079450, 2080344, 2080890, 2081100, 2081760, 2088744, 2091210, 2097900, 2098350, 2098770, 2107350, 2107800, 2108694]
private lemma col22_ok_6 : checkRows22 orbitTable list22_6 [
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,90,102),(15,125,354),(6,481,15),(13,6,194),(16,4,267),(11,195,294),(3,295,393),(4,431,532),(7,437,129),(8,451,142),(17,554,249),(18,370,63),(9,339,371),(10,385,414),(14,537,73),(19,517,268),(20,386,216),(21,0,208),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,8,82),(15,334,243),(6,492,77),(13,225,429),(16,61,325),(11,114,259),(3,457,181),(4,243,525),(7,440,151),(8,322,34),(17,450,143),(18,279,539),(9,353,438),(10,7,102),(14,192,299),(19,242,558),(20,441,289),(21,0,209),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,62,68),(15,263,173),(6,420,3),(13,321,522),(16,454,148),(12,52,99),(3,133,417),(4,119,405),(7,271,453),(8,130,315),(17,362,42),(18,101,372),(9,383,474),(10,497,38),(14,248,357),(19,376,151),(20,115,520),(21,0,210),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,126,127),(15,361,285),(6,197,301),(13,120,334),(16,223,478),(11,321,32),(3,526,297),(4,442,214),(7,139,337),(8,363,84),(17,229,487),(18,59,322),(9,141,252),(10,552,119),(14,120,241),(19,402,184),(20,107,511),(21,0,211),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,122,29),(15,364,288),(6,4,99),(13,105,325),(16,170,431),(11,9,159),(3,536,310),(4,275,53),(7,427,137),(8,166,348),(17,69,353),(18,90,355),(9,244,356),(10,431,546),(14,247,359),(19,417,203),(20,184,37),(21,0,212),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,27,23),(5,63,6),(15,264,199),(6,20,118),(13,521,208),(16,189,450),(11,380,106),(3,76,429),(4,312,118),(7,366,85),(8,198,380),(17,8,278),(18,375,74),(9,398,518),(10,358,472),(14,210,326),(19,248,11),(20,393,226),(21,0,213),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,38,127),(15,11,8),(6,455,111),(13,308,7),(16,57,331),(12,118,30),(3,467,462),(4,8,1),(7,201,409),(8,346,87),(17,381,66),(18,105,389),(9,434,71),(10,470,103),(14,480,34),(19,84,455),(20,123,528),(21,0,214),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,15,17),(5,81,60),(15,367,366),(6,243,419),(13,112,350),(16,304,3),(11,131,299),(3,324,322),(4,334,332),(7,25,243),(8,303,43),(17,544,257),(18,524,226),(9,466,93),(10,34,215),(14,281,405),(19,314,124),(20,545,411),(21,0,215),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,24,5),(5,73,22),(15,376,379),(6,344,22),(13,85,330),(16,215,481),(11,364,118),(3,343,348),(4,5,21),(7,117,335),(8,364,103),(17,246,516),(18,43,310),(9,116,305),(10,336,525),(14,507,67),(19,349,166),(20,158,11),(21,0,216),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,99,29),(15,107,120),(6,238,427),(13,101,346),(16,384,94),(11,90,267),(3,300,335),(4,326,360),(7,73,289),(8,112,325),(17,244,513),(18,64,336),(9,210,403),(10,528,168),(14,361,487),(19,116,488),(20,112,521),(21,0,217),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,95,82),(15,109,127),(6,39,215),(13,90,338),(16,340,47),(11,212,382),(3,305,346),(4,159,202),(7,353,93),(8,379,123),(17,83,378),(18,96,374),(9,307,503),(10,405,51),(14,479,37),(19,138,506),(20,190,51),(21,0,218),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,108,43),(15,222,305),(6,72,311),(13,198,462),(16,412,127),(11,69,277),(3,9,253),(4,19,260),(7,303,56),(8,286,48),(17,479,192),(18,291,17),(9,473,191),(10,515,219),(14,87,235),(19,229,74),(20,450,309),(21,0,219),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,3,11),(5,55,118),(15,112,209),(6,287,28),(13,96,356),(16,475,198),(11,323,107),(3,111,360),(4,223,489),(7,432,194),(8,51,283),(17,558,286),(18,529,241),(9,536,247),(10,9,268),(14,503,76),(19,17,434),(20,552,422),(21,0,220),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,12,32),(5,48,75),(15,117,220),(6,389,129),(13,72,343),(16,379,100),(11,134,342),(3,123,390),(4,449,165),(7,46,288),(8,113,345),(17,264,540),(18,45,328),(9,181,443),(10,309,36),(14,178,314),(19,54,472),(20,163,26),(21,0,221),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,3,11),(5,13,118),(15,150,262),(6,93,357),(13,493,234),(16,528,253),(11,339,137),(3,193,514),(4,89,417),(7,228,465),(8,160,394),(17,32,330),(18,387,98),(9,526,261),(10,303,43),(14,101,259),(19,235,91),(20,403,253),(21,0,222),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,142,82),(15,282,70),(6,29,348),(13,280,33),(16,406,135),(12,104,43),(3,19,544),(4,342,298),(7,49,315),(8,314,100),(17,408,115),(18,114,416),(9,17,372),(10,423,223),(14,380,526),(19,71,528),(20,128,548),(21,0,223),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,24,5),(5,32,22),(15,254,46),(6,324,139),(13,82,371),(16,79,375),(11,92,336),(3,440,401),(4,106,75),(7,357,142),(8,271,58),(17,11,311),(18,535,255),(9,34,396),(10,541,339),(14,175,329),(19,299,201),(20,555,431),(21,0,224),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,21,20),(5,83,35),(15,251,174),(6,180,108),(13,291,440),(16,312,182),(11,247,160),(3,204,537),(4,95,437),(7,92,234),(8,132,270),(17,261,116),(18,458,327),(9,350,274),(10,505,427),(14,205,4),(19,412,380),(20,469,408),(21,0,248),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,94,47),(15,356,350),(6,17,11),(13,380,27),(16,335,216),(11,224,174),(3,471,451),(4,345,330),(7,321,478),(8,307,469),(17,493,384),(18,112,3),(9,69,62),(10,484,476),(14,502,310),(19,515,512),(20,244,179),(21,0,249),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,38,127),(15,11,8),(6,112,111),(13,8,184),(16,520,395),(12,123,108),(3,75,69),(4,85,82),(7,394,74),(8,214,362),(17,434,316),(18,390,250),(9,344,341),(10,553,551),(14,493,304),(19,359,357),(20,77,6),(21,0,250),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,120,54),(15,92,95),(6,405,409),(13,399,49),(16,512,388),(11,363,316),(3,424,433),(4,107,120),(7,276,433),(8,54,218),(17,488,379),(18,134,28),(9,158,163),(10,127,131),(14,356,166),(19,296,297),(20,185,129),(21,0,251),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,9,14),(5,57,89),(15,387,9),(6,213,226),(13,279,458),(16,484,357),(11,431,383),(3,545,12),(4,558,31),(7,13,184),(8,349,41),(17,277,146),(18,462,339),(9,413,417),(10,480,493),(14,443,255),(19,137,141),(20,474,417),(21,0,252),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,11),(2,10,20),(5,33,54),(15,131,213),(6,146,216),(13,54,258),(16,360,251),(12,129,126),(3,368,39),(4,245,464),(7,328,30),(8,37,220),(17,58,511),(18,189,84),(9,450,535),(10,41,123),(14,135,523),(19,533,7),(20,199,145),(21,0,253),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,66,102),(15,101,194),(6,49,115),(13,366,43),(16,510,390),(11,414,399),(3,244,489),(4,244,487),(7,254,431),(8,56,240),(17,506,405),(18,117,19),(9,132,217),(10,460,544),(14,174,553),(19,244,284),(20,251,188),(21,0,254),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,16,23),(5,12,29),(15,149,239),(6,154,232),(13,524,196),(16,130,11),(12,45,38),(3,409,110),(4,548,240),(7,318,22),(8,431,138),(17,448,337),(18,394,269),(9,404,486),(10,529,63),(14,164,544),(19,66,114),(20,81,16),(21,0,255),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,28,29),(5,101,127),(15,339,113),(6,269,423),(13,481,177),(16,147,36),(11,117,139),(3,475,391),(4,249,168),(7,429,158),(8,452,182),(17,174,62),(18,383,265),(9,488,88),(10,82,234),(14,315,156),(19,115,200),(20,532,481),(21,0,256),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,11),(2,31,14),(5,5,111),(15,269,49),(6,191,335),(13,40,275),(16,535,429),(12,54,61),(3,149,79),(4,128,54),(7,261,461),(8,259,467),(17,74,537),(18,198,95),(9,521,127),(10,13,173),(14,376,208),(19,263,336),(20,202,152),(21,0,257),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,50,47),(15,240,20),(6,490,124),(13,377,77),(16,218,107),(11,366,389),(3,10,504),(4,450,394),(7,86,294),(8,215,416),(17,263,153),(18,60,513),(9,548,155),(10,136,287),(14,172,8),(19,468,551),(20,83,25),(21,0,258),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,142,82),(15,282,70),(6,193,348),(13,507,211),(16,306,203),(12,111,117),(3,192,144),(4,429,392),(7,250,451),(8,179,378),(17,459,364),(18,398,287),(9,460,82),(10,510,128),(14,400,240),(19,347,426),(20,89,29),(21,0,259),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,65,15),(15,368,166),(6,482,132),(13,368,74),(16,297,196),(11,325,350),(3,548,515),(4,445,421),(7,127,342),(8,17,231),(17,517,422),(18,144,52),(9,283,449),(10,75,241),(14,256,90),(19,287,371),(20,194,146),(21,0,260),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,7,2),(5,62,68),(15,372,173),(6,282,449),(13,357,67),(16,255,144),(11,11,42),(3,556,532),(4,286,262),(7,413,144),(8,285,22),(17,386,269),(18,180,86),(9,384,8),(10,506,133),(14,375,211),(19,301,391),(20,287,225),(21,0,261),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,11),(2,18,2),(5,7,47),(15,270,71),(6,298,463),(13,247,483),(16,270,162),(11,384,416),(3,96,93),(4,328,323),(7,351,89),(8,317,55),(17,309,193),(18,472,368),(9,539,171),(10,434,66),(14,340,182),(19,119,214),(20,480,435),(21,0,262),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,11),(2,19,8),(5,136,15),(15,16,276),(6,227,457),(13,24,287),(16,143,42),(12,119,4),(3,485,121),(4,24,203),(7,183,412),(8,480,234),(17,87,562),(18,202,106),(9,26,276),(10,547,235),(14,36,460),(19,518,88),(20,204,159),(21,0,263),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,11),(2,6,29),(5,137,102),(15,17,301),(6,332,81),(13,230,495),(16,440,344),(11,152,225),(3,426,132),(4,217,478),(7,281,42),(8,65,294),(17,328,222),(18,476,385),(9,43,319),(10,408,129),(14,5,434),(19,395,519),(20,484,443),(21,0,264),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,51,82),(15,227,189),(6,345,142),(13,455,207),(16,495,405),(11,72,168),(3,28,473),(4,30,466),(7,287,60),(8,415,199),(17,206,113),(18,392,299),(9,63,391),(10,32,361),(14,220,80),(19,102,275),(20,542,498),(21,0,265),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,11),(2,27,23),(5,156,6),(15,115,80),(6,67,366),(13,352,104),(16,557,469),(11,326,420),(3,128,20),(4,237,126),(7,419,197),(8,181,432),(17,299,202),(18,69,541),(9,121,444),(10,87,418),(14,62,500),(19,458,67),(20,95,48),(21,0,266),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,3,11),(5,148,118),(15,124,91),(6,164,477),(13,331,80),(16,466,376),(11,136,240),(3,140,51),(4,459,372),(7,32,292),(8,245,18),(17,551,467),(18,131,58),(9,321,97),(10,393,169),(14,302,176),(19,490,110),(20,260,213),(21,0,267),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,11),(2,25,11),(5,26,143),(15,358,24),(6,390,260),(13,437,220),(16,109,25),(11,266,396),(3,361,513),(4,474,57),(7,218,10),(8,162,438),(17,223,140),(18,397,315),(9,124,544),(10,8,422),(14,455,335),(19,378,19),(20,544,510),(21,0,268),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,11),(2,15,17),(5,128,60),(15,258,310),(6,100,486),(13,344,121),(16,169,88),(11,94,229),(3,465,62),(4,121,280),(7,347,145),(8,391,205),(17,314,228),(18,73,553),(9,183,44),(10,62,479),(14,297,184),(19,180,390),(20,101,58),(21,0,269),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,11),(2,1,32),(5,59,98),(15,303,365),(6,314,199),(13,471,253),(16,264,191),(12,17,62),(3,81,258),(4,87,276),(7,28,311),(8,358,171),(17,501,432),(18,413,333),(9,90,531),(10,437,302),(14,524,417),(19,41,272),(20,104,63),(21,0,270),(0,0,0)]
] = true := by decide +kernel

private def list22_7 : List ℕ := [2109450, 2116800]
private lemma col22_ok_7 : checkRows22 orbitTable list22_7 [
  [(0,0,0),(0,0,1),(1,3,11),(2,4,17),(5,142,82),(15,1,70),(6,401,293),(13,326,103),(16,213,128),(11,166,298),(3,438,89),(4,509,146),(7,200,479),(8,475,278),(17,420,350),(18,199,122),(9,18,442),(10,435,310),(14,501,393),(19,556,227),(20,304,257),(21,0,271),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,11),(2,13,5),(5,157,43),(15,103,252),(6,436,383),(13,420,232),(16,277,217),(11,23,204),(3,143,558),(4,353,204),(7,135,441),(8,375,209),(17,241,165),(18,402,331),(9,189,136),(10,539,486),(14,112,19),(19,85,346),(20,551,519),(21,0,272),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3 ++ (list22_4 ++ (list22_5 ++ (list22_6 ++ (list22_7)))))))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (forall_append (checkRows22_sound orbitTable_ok col22_ok_3) (forall_append (checkRows22_sound orbitTable_ok col22_ok_4) (forall_append (checkRows22_sound orbitTable_ok col22_ok_5) (forall_append (checkRows22_sound orbitTable_ok col22_ok_6) (checkRows22_sound orbitTable_ok col22_ok_7)))))))

set_option maxRecDepth 4096 in
private def list23 : List ℕ := [77700, 85344, 86940, 87810, 97260, 105840, 113850, 123144, 123300, 124950, 274050, 275940, 276150, 276810, 284844, 285390, 293244, 302400, 303744, 313194, 313740, 321594, 323400, 330750, 472500, 473370, 483840, 484050, 492270, 501300, 502740, 503610, 510750, 512400, 519750, 529200, 671820, 672294, 681270, 682500, 691740, 708750, 709044, 711510, 718494, 718650, 719070, 869400, 872160, 879144, 880194, 880950, 888300, 889170, 898620, 900510, 908070, 916650, 917100, 919410, 1068300, 1069194, 1069740, 1077300, 1079400, 1080060, 1087044, 1098300, 1106100, 1108410, 1124844, 1266300, 1267644, 1268190, 1276044, 1277640, 1285200, 1285650, 1286544, 1287090, 1287960, 1294944, 1296540, 1305444, 1306200, 1313844, 1315440, 1323000, 1323450, 1466640, 1466850, 1475070, 1476960, 1484994, 1486410, 1493100, 1493550, 1495200, 1505310, 1512294, 1512450, 1514100, 1514760, 1521900, 1663494, 1665300, 1674750, 1683444, 1692000, 1701450, 1702344, 1702890, 1711794, 1712550, 1720194, 1861650, 1871394, 1872444, 1880550, 1880844, 1900794, 1909194, 1910244, 1910790, 1911000, 2060100, 2069550, 2070000, 2071650, 2079870, 2089320, 2099244, 2100660, 2110110, 2117250]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [76050, 76470, 76944, 94500, 95844, 96390, 96600, 113400, 114270, 114744, 116160, 123720, 132300, 132594, 274344, 274500, 274920, 275394, 283794, 284370, 285600, 294840, 311850, 312720, 314610, 322644, 331044, 331200, 481950, 483294, 492744, 501144, 501720, 502194, 511644, 512190, 513060, 520200, 664260, 671400, 673050, 673710, 680694, 690300, 700644, 701400, 709620, 710640, 718200, 719544, 720960, 727944, 869850, 870270, 880740, 881610, 888594, 890190, 897750, 898200, 899094, 899640, 907650, 909300, 916944, 918540, 918750, 926100, 1061160, 1070610, 1077750, 1078644, 1087200, 1087620, 1088094, 1089510, 1096200, 1096650, 1097070, 1097544, 1106520, 1106994, 1107540, 1115100, 1115550, 1116444, 1116990, 1125000, 1267170, 1268400, 1269060, 1275750, 1278510, 1304970, 1305990, 1313550, 1315650, 1323294, 1466094, 1475544, 1483650, 1484520, 1485750, 1494444, 1494990, 1502844, 1503420, 1504650, 1512000, 1513344, 1513890, 1521450, 1656510, 1663650, 1664544, 1665090, 1672944, 1673994, 1682970, 1683990, 1692420, 1692894, 1703100, 1710900, 1712340, 1861944, 1862100, 1862520, 1863540, 1872990, 1881000, 1882650, 1890450, 1890870, 1891344, 1899450, 1902210, 1918350, 2060394, 2060550, 2062200, 2071440, 2072310, 2088450, 2088900, 2089794, 2090340, 2090550, 2098194, 2099790, 2100000, 2107644, 2108220, 2109240, 2117094]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([68910, 75600, 75894, 76050, 76470, 76944, 77490, 77700, 78360, 85050, 85344, 85500, 85920, 86394, 86940, 87150, 87810, 94500, 94794, 94950, 95370, 95844, 96390, 96600, 97260, 103950, 104244, 104400, 104820, 105294, 105840, 106050, 106710, 113400, 113694, 113850, 114270, 114744, 115290, 115500, 116160, 122850, 123144, 123300, 123720, 124194, 124740, 124950, 125610, 132300, 132594, 132750] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([68910, 75600, 75894, 76050, 76470, 76944, 77490, 77700, 78360, 85050, 85344, 85500, 85920, 86394, 86940, 87150, 87810, 94500, 94794, 94950, 95370, 95844, 96390, 96600, 97260, 103950, 104244, 104400, 104820, 105294, 105840, 106050, 106710, 113400, 113694, 113850, 114270, 114744, 115290, 115500, 116160, 122850, 123144, 123300, 123720, 124194, 124740, 124950, 125610, 132300, 132594, 132750] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([77700, 85344, 86940, 87810, 97260, 105840, 113850, 123144, 123300, 124950, 274050, 275940, 276150, 276810, 284844, 285390, 293244, 302400, 303744, 313194, 313740, 321594, 323400, 330750, 472500, 473370, 483840, 484050, 492270, 501300, 502740, 503610, 510750, 512400, 519750, 529200, 671820, 672294, 681270, 682500, 691740, 708750, 709044, 711510, 718494, 718650, 719070, 869400, 872160, 879144, 880194, 880950, 888300, 889170, 898620, 900510, 908070, 916650, 917100, 919410, 1068300, 1069194, 1069740, 1077300, 1079400, 1080060, 1087044, 1098300, 1106100, 1108410, 1124844, 1266300, 1267644, 1268190, 1276044, 1277640, 1285200, 1285650, 1286544, 1287090, 1287960, 1294944, 1296540, 1305444, 1306200, 1313844, 1315440, 1323000, 1323450, 1466640, 1466850, 1475070, 1476960, 1484994, 1486410, 1493100, 1493550, 1495200, 1505310, 1512294, 1512450, 1514100, 1514760, 1521900, 1663494, 1665300, 1674750, 1683444, 1692000, 1701450, 1702344, 1702890, 1711794, 1712550, 1720194, 1861650, 1871394, 1872444, 1880550, 1880844, 1900794, 1909194, 1910244, 1910790, 1911000, 2060100, 2069550, 2070000, 2071650, 2079870, 2089320, 2099244, 2100660, 2110110, 2117250] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([76050, 76470, 76944, 94500, 95844, 96390, 96600, 113400, 114270, 114744, 116160, 123720, 132300, 132594, 274344, 274500, 274920, 275394, 283794, 284370, 285600, 294840, 311850, 312720, 314610, 322644, 331044, 331200, 481950, 483294, 492744, 501144, 501720, 502194, 511644, 512190, 513060, 520200, 664260, 671400, 673050, 673710, 680694, 690300, 700644, 701400, 709620, 710640, 718200, 719544, 720960, 727944, 869850, 870270, 880740, 881610, 888594, 890190, 897750, 898200, 899094, 899640, 907650, 909300, 916944, 918540, 918750, 926100, 1061160, 1070610, 1077750, 1078644, 1087200, 1087620, 1088094, 1089510, 1096200, 1096650, 1097070, 1097544, 1106520, 1106994, 1107540, 1115100, 1115550, 1116444, 1116990, 1125000, 1267170, 1268400, 1269060, 1275750, 1278510, 1304970, 1305990, 1313550, 1315650, 1323294, 1466094, 1475544, 1483650, 1484520, 1485750, 1494444, 1494990, 1502844, 1503420, 1504650, 1512000, 1513344, 1513890, 1521450, 1656510, 1663650, 1664544, 1665090, 1672944, 1673994, 1682970, 1683990, 1692420, 1692894, 1703100, 1710900, 1712340, 1861944, 1862100, 1862520, 1863540, 1872990, 1881000, 1882650, 1890450, 1890870, 1891344, 1899450, 1902210, 1918350, 2060394, 2060550, 2062200, 2071440, 2072310, 2088450, 2088900, 2089794, 2090340, 2090550, 2098194, 2099790, 2100000, 2107644, 2108220, 2109240, 2117094] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h23 hrem q hq
  have hq' : q % 198450 ∈ ([68910, 75600, 75894, 76050, 76470, 76944, 77490, 77700, 78360, 85050, 85344, 85500, 85920, 86394, 86940, 87150, 87810, 94500, 94794, 94950, 95370, 95844, 96390, 96600, 97260, 103950, 104244, 104400, 104820, 105294, 105840, 106050, 106710, 113400, 113694, 113850, 114270, 114744, 115290, 115500, 116160, 122850, 123144, 123300, 123720, 124194, 124740, 124950, 125610, 132300, 132594, 132750] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
