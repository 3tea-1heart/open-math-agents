import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 3240*q + 209 on 52 classes mod 198450.
   Unconditionally proves 299/572 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (139 finite column-23 checks) and H2 (134 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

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
private def orb1 : Orbit := (3556553, 1160428, [
  (360,513782,0), (720,3423689,1), (839,2945577,1), (1080,2777043,1), (1440,2130397,1), (1800,1483751,1), 
  (2160,837105,0), (2520,190459,1), (2880,3100366,1), (3240,2453720,0), (3600,1807074,1), (3960,1160428,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 9533888246, [
  (6480,6914971946,1), (6599,5693519773,1), (7560,3117543311,1), (14040,498627011,0), (14159,7526761183,0), (15120,6784026131,1), 
  (21600,4165109831,0), (21719,9360002593,0), (22680,367681196,1), (29160,7831592651,0), (29279,1110416248,1), (30240,4034164016,0), 
  (36720,1415247716,1), (36839,2943657658,0), (37800,7700646836,1), (44280,5081730536,1), (44399,4776899068,0), (45360,1284301901,1), 
  (51840,8748213356,1), (51959,6610140478,1), (52920,4950784721,0), (59400,2331868421,0), (59519,8443381888,0), (60480,8617267541,0), 
  (66960,5998351241,0), (67079,193795543,0), (68040,2200922606,1), (74520,9664834061,0), (74639,2027036953,1), (75600,5867405426,1), 
  (82080,3248489126,1), (82199,3860278363,1), (83160,9533888246,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 172130263306, [
  (244739,34712722853,1), (567000,327665450806,0), (925139,271748348603,1), (1417500,201681948931,1), (2324700,234966479056,0), (2835000,231233634556,1), 
  (3079739,64264408478,1), (3476639,262416237353,1), (3760139,301300034228,0), (4252500,260785320181,0), (4497239,258683392853,0), (4592700,138534662806,0), 
  (5443200,12551160931,1), (6198239,132699890978,0), (6520500,164353503931,1), (6595139,330851719853,1), (6860700,42102846556,1), (6878639,10449233603,1), 
  (7371000,38370002056,0), (7615739,327118875353,1), (8296139,204868217978,1), (9033239,162251576603,0), (10206000,97473373306,0), (11396700,208525497181,0), 
  (11907000,204792652681,1), (12151739,230687059103,0), (12548639,69552604853,1), (12814200,238077182806,0), (13324500,234344338306,1), (13569239,65819760353,0), 
  (13664700,112093680931,0), (13966139,263971589228,0), (14249639,302855386103,1), (14742000,263896023931,0), (14986739,260238744728,0), (15082200,141645366556,1), 
  (16159500,293447709556,1), (16499700,171197052181,1), (17084639,332407071728,1), (17821739,289790430353,1), (18502139,167539772978,0), (18785639,206423569853,0), 
  (19278000,71032391431,0), (20203139,41556271103,0), (21035700,337619702806,0), (21546000,333886858306,1), (21620639,235975255478,1), (22113000,130135762681,0), 
  (22357739,193358614103,1), (22453200,7885105306,1), (22963500,4152260806,0), (23038139,71107956728,0), (23303700,241187886556,1), (24058739,67375112228,1), 
  (24455639,265526941103,0), (24721200,270739572181,1), (24739139,304410737978,0), (25231500,267006727681,1), (25476239,261794096603,0), (26649000,296558413306,1), 
  (26989200,174307755931,1), (28066500,326110098931,1), (28311239,291345782228,0), (29767500,74143095181,1), (30012239,165362280353,0), (30334500,229678282681,0), 
  (30409139,4227826103,0), (30674700,107427625306,0), (31429739,494981603,0), (31826639,198646810478,1), (32092200,136979310931,1), (32110139,237530607353,0), 
  (32602500,133246466431,1), (33244139,33779511728,1), (33453000,7262964556,0), (33527639,72663308603,1), (34360200,40547494681,0), (36362639,102214994228,0), 
  (37138500,299669117056,0), (37383239,98482149728,1), (37478700,177418459681,1), (38045700,332953647181,1), (38063639,335517775478,0), (38556000,329220802681,1), 
  (38800739,292901134103,1), (38896200,206970145306,1), (40218239,128033835353,0), (40313700,236521830931,0), (40501739,166917632228,1), (41919239,2050333478,0), 
  (42241500,262340672056,0), (42316139,200202162353,1), (42581700,140090014681,1), (42599639,239085959228,1), (43092000,136357170181,1), (43432200,14106512806,0), 
  (44754239,31602019103,1), (44849700,43658198431,1), (45360000,39925353931,1), (45434639,268637644853,1), (46171739,226021003478,0), (46267200,73209884056,1), 
  (46777500,69477039556,1), (47589239,61153704728,1), (47628000,302779820806,1), (48195000,99028725181,0), (48553139,337073127353,0), (49687139,133322031728,0), 
  (49952700,6329753431,0), (49970639,172205828603,1), (50707739,129589187228,1), (51104639,327741016103,1), (51388139,7338529853,0), (52125239,324008171603,0), 
  (52408739,3605685353,0), (52805639,201757514228,0), (53071200,143200718431,1), (53581500,139467873931,0), (54999000,169019559556,1), (56661239,227576355353,0), 
  (56756700,76320587806,1), (57058139,66441901103,0), (57267000,72587743306,0), (57834000,228122930806,1), (58362239,101592853478,1), (59024700,339175054681,1), 
  (59496239,257128040978,1), (60102000,131691114556,0), (60176639,134877383603,0), (60460139,173761180478,1), (61594139,329296367978,0), (62710200,272294924056,1), 
  (63011639,164429069228,1), (63787500,64810983931,0), (64315739,199580021603,0), (64638000,298113765181,1), (64978200,175863107806,0), (65488500,172130263306,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 92584671643, [
  (283500,128357764768,0), (510300,300690752518,0), (1417500,271450137268,0), (1644300,84496841893,0), (1775639,168392014484,0), (1832339,279755208734,0), 
  (2059139,6635419484,1), (2115839,117998613734,0), (2342639,204165107609,1), (2682839,153771706859,0), (2778300,227589214393,0), (3685500,198348599143,1), 
  (5103000,17927781643,1), (5329800,190260769393,1), (5953500,125247061018,0), (7371000,304112526643,1), (7729139,5080067609,0), (8012639,202609755734,0), 
  (8069339,313972949984,0), (8579639,238382848859,0), (8636339,349746043109,0), (8731800,260251603768,0), (8863139,76626253859,0), (8919839,187989448109,1), 
  (9146639,274155941984,1), (9639000,231010988518,0), (9865800,44057693143,1), (10773000,14817077893,0), (11056500,50590171018,0), (13324500,336774916018,0), 
  (13682639,201054403859,0), (13739339,312417598109,1), (13966139,39297808859,0), (14306339,348190691234,0), (14816639,272600590109,1), (15383639,308373683234,1), 
  (15819300,76720082518,0), (16726500,47479467268,1), (19278000,10151022268,1), (19504800,182484010018,0), (19976339,346635339359,1), (20259839,184878744359,1), 
  (20543339,23122149359,1), (20638800,325576382518,0), (20770139,109288643234,1), (21053639,306818331359,0), (21110339,58895242484,1), (21546000,296335767268,1), 
  (22680000,80141856643,0), (23814000,223234229143,1), (24097500,259007322268,0), (24324300,72054026893,1), (25458300,215146399393,1), (25929839,183323392484,1), 
  (26496839,219096485609,1), (26592300,358238771893,1), (26723639,305262979484,0), (27499500,328998156643,0), (28633500,112804246018,1), (28917000,148577339143,0), 
  (29143800,320910326893,1), (30051000,291669711643,1), (30277800,104716416268,1), (31599839,181768040609,1), (31883339,20011445609,1), (32110139,106177939484,1), 
  (32166839,217541133734,0), (32319000,218568173518,1), (32393639,303707627609,1), (32545800,31614878143,1), (32677139,141951032609,0), (33244139,177724125734,0), 
  (33453000,2374262893,0), (34813800,317799623143,1), (34870500,181239728518,0), (36004500,324332101018,1), (36231300,137378805643,0), (37780139,104622587609,1), 
  (38120339,54229186859,1), (38687339,90002279984,0), (39197639,14412178859,1), (39406500,35036652268,1), (39633300,207369640018,0), (40824000,213902117893,1), 
  (43450139,103067235734,0), (44017139,138840328859,1), (44226000,283892952268,0), (44357339,88446928109,0), (44452800,96939656893,0), (44584139,174613421984,0), 
  (44640839,285976616234,1), (44924339,124220021234,1), (45360000,67699041643,1), (45586800,240032029393,1), (46777500,246564507268,0), (47004300,59611211893,0), 
  (47628000,353883786643,0), (47911500,30370596643,0), (48138300,202703584393,0), (49045500,173462969143,0), (49272300,345795956893,1), (49403639,299041571984,0), 
  (49687139,137284976984,1), (50027339,86891576234,1), (50254139,173058070109,1), (50310839,284421264359,1), (50537639,11301475109,1), (50594339,122664669359,1), 
  (50821139,208831163234,0), (50877839,320194357484,0), (51104639,47074568234,0), (51313500,100361431018,1), (51540300,272694418768,1), (52674300,56500508143,1), 
  (53865000,63032986018,1), (54091800,235365973768,0), (55357139,135729625109,0), (55640639,333259313234,1), (55697339,85336224359,1), (55924139,171502718234,1), 
  (56133000,349217731018,1), (56264339,121109317484,1), (56359800,162264435643,1), (56547839,318639005609,1), (57493800,305356808143,1), (59535000,59922282268,1), 
  (61179300,51834452518,0), (61310639,331703961359,1), (61367339,83780872484,1), (61877639,8190771359,0), (62444639,43963864484,0), (62501339,155327058734,1), 
  (62728139,241493552609,0), (63011639,79736957609,1), (64581300,121825286893,1), (64638000,344551675393,1), (64864800,157598380018,1), (65488500,92584671643,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 34167424831, [
  (170219,127397540078,1), (280980,192681975256,0), (566100,295530728956,0), (585000,228857978581,1), (609959,297891756278,0), (847980,348217162756,1), 
  (1079219,337616924453,0), (1188180,225966505381,0), (1266300,237814830331,0), (1323119,69953210828,0), (1347059,255275114903,0), (1362719,17214438203,1), 
  (1698480,222233660881,0), (1743959,94140660653,1), (1871219,1414038203,0), (2002500,258409664206,0), (2038680,99983003506,0), (2605680,255518191006,1), 
  (2764559,90407816153,1), (2780219,211633422578,1), (2834100,199098912706,1), (2853000,132426162331,1), (3005219,156949225703,0), (3385019,222728265953,1), 
  (3444959,327443441903,0), (3456180,129534689131,1), (3534300,141383014081,0), (3668519,261612062828,1), (3685500,326573577331,0), (3703500,6442660456,0), 
  (3966480,125801844631,1), (4158119,99504896453,0), (4270500,161977847956,1), (4465559,323710597403,1), (4481219,85649920703,0), (4862459,162576143153,0), 
  (4873680,159086374756,1), (4951800,170934699706,0), (5103000,356125262956,1), (5121000,35994346081,0), (5383980,155353530256,0), (5575619,293923880828,0), 
  (5615219,241185108203,0), (5669100,258202283956,0), (5724180,33102872881,1), (5802300,44951197831,1), (5953500,230141761081,0), (6123719,225384708203,0), 
  (6234480,29370028381,0), (6503519,291163748453,1), (7141680,62654558506,1), (7219800,74502883456,0), (7316219,115201606328,0), (7389000,298848812956,1), 
  (7651980,58921714006,1), (7697459,192127828778,0), (7824719,99401206328,1), (7937100,161770467706,1), (8559180,92206244131,0), (9001559,227278781153,0), 
  (9069480,88473399631,1), (9338519,320715434078,0), (9354600,191322153331,1), (9398459,66144326903,1), (9409680,325509025381,0), (9487800,337357350331,1), 
  (9622019,312947828,0), (9657000,202416996706,1), (10205100,65338651456,1), (10206000,318796817956,1), (10224000,357952184206,1), (10338300,211373848456,1), 
  (10376219,90069095078,1), (10434719,183637088828,1), (10486980,118025085256,0), (10905300,7622752831,0), (11039519,194731932203,1), (11074500,231968682331,1), 
  (11529119,32624765828,1), (11622600,94890337081,1), (11852219,18769790078,1), (12077219,323371876328,0), (12473100,328193118331,1), (12516959,134579809403,0), 
  (12754980,21593269006,1), (13095180,258628894756,1), (13173300,270477219706,1), (13230119,265927547078,0), (13494719,158504577578,0), (13605480,254896050256,1), 
  (13874519,224283617828,1), (13909500,291072053581,0), (14671559,286382152403,1), (14687219,48321475703,1), (14741100,231761302081,1), (14742000,125933185456,1), 
  (14760000,165088551706,0), (14912219,352923561953,1), (15308100,28010206456,0), (15351959,164131495028,0), (15363180,162197078506,0), (15575519,98300115953,1), 
  (16065119,295479232703,1), (16158600,261312987706,0), (16159500,155484871081,0), (16348619,334363029578,0), (16613219,226940060078,0), (16769459,358550479403,0), 
  (17010000,29501369206,1), (17028000,68656735456,0), (17052959,38147993153,1), (17290980,188015919631,1), (17482619,130611933953,0), (17522219,77873161328,1), 
  (17576100,290864673331,0), (17709300,77613587206,1), (17766119,169495730828,0), (17790059,354817634903,0), (17805719,116756958203,0), (17860500,262804150456,0), 
  (18030719,62072761328,0), (18141480,62032417756,1), (18410519,127851801578,0), (18426600,164881171456,0), (18445500,98208421081,0), (18470459,232566977528,1), 
  (18708480,217567605256,0), (19126800,107165272831,0), (19207559,189950336153,0), (19223219,311175942578,1), (19278000,292355836081,0), (19296000,331511202331,0), 
  (19558980,91584103381,1), (19604459,28815881903,0), (19977300,340468054081,0), (20601119,199047416453,0), (20640719,146308643828,0), (20694600,68449355206,1), 
  (20695500,321907521706,1), (20713500,1776604831,0), (20976480,121135789006,1), (21149219,130508243828,1), (21245519,157403487203,1), (21261600,223984542706,1), 
  (21394800,10733456581,1), (21529019,196287284078,1), (21546000,195924019831,0), (21564000,235079386081,0), (22018619,34180117703,1), (22042559,219502021778,0), 
  (22058219,340727628203,0), (22112100,98001040831,1), (22245300,244036237831,0), (22341719,20325141953,1), (22663019,351822471578,0), (22812300,40285142206,1), 
  (22946519,31419985328,0), (23006459,136135161278,1), (23244480,24703972756,1), (23436119,228599102078,1), (23475719,175860329453,1), (23662800,273587923456,0), 
  (23743559,93518519903,1), (23759219,214744126328,1), (24094980,258006754006,1), (24140459,291670348778,1), (24364019,225838969703,0), (24380100,1569224581,0), 
  (24399000,294182757331,0), (24423959,330554145653,0), (24661980,54255658381,1), (25137119,102615600203,0), (25161059,287937504278,1), (25231500,129043889206,0), 
  (25401719,354478913828,0), (25816500,323734442956,0), (25841459,165686846903,1), (25852680,165307782256,1), (25930800,177156107206,1), (26419680,320842969756,0), 
  (26554619,297034584578,1), (26667000,197750941081,0), (26929980,317110125256,0), (27199019,255390655328,0), (27215100,60672595831,0), (27482519,294274452203,1), 
  (28011719,79428513203,1), (28065600,293975377081,1), (28066500,188147260456,1), (28084500,227302626706,0), (28198800,80724290956,1), (28236719,24744316328,0), 
  (28347480,346661810881,1), (28520219,63628113203,0), (28616519,90523356578,0), (28687680,224411153506,0), (28900019,129407153453,0), (28917000,62163758581,1), 
  (29197980,220678309006,0), (29389619,326586270203,0), (29483100,323527062706,1), (29673119,6183783953,1), (29697059,191505688028,1), (29937719,258047097578,0), 
  (30048480,94694807131,0), (30093959,30371233778,0), (30334500,91715444206,0), (30352500,130870810456,1), (30377459,69255030653,1), (30846719,108980198828,0), 
  (30955680,127979337256,0), (31130219,147863995703,1), (31185000,325018225456,1), (31355219,93179798828,0), (31638719,132063595703,0), (31751100,227095246456,1), 
  (31770000,160422496081,0), (31794959,263674015028,0), (31884300,13844160331,1), (32508119,35735469578,0), (32532059,221057373653,1), (32547719,342282980078,1), 
  (32601600,101111744581,0), (32620500,34438994206,0), (32772719,287598783203,0), (33168600,256646932081,1), (33212459,98806716278,1), (33301800,43395845956,0), 
  (33453000,228586409206,0), (33471000,267741775456,1), (33733980,27814676506,0), (33949559,56190074903,0), (33965219,177415681328,0), (34020000,24835313581,1), 
  (34038000,63990679831,1), (34152300,276698627206,1), (34190219,122731484453,0), (34209119,269038250828,0), (34233059,95073871778,0), (34300980,183349864006,1), 
  (34570019,188510524703,1), (34641180,61099206631,0), (34853519,227394321578,1), (34870500,258138094831,1), (34888500,297293461081,1), (34913459,332109497528,1), 
  (35382719,12548382578,1), (35436600,160215115831,1), (35491680,294401987881,1), (35569800,306250312831,0), (35626619,104170952078,1), (35650559,289492856153,0), 
  (35666219,51432179453,0), (36047459,128358401903,0), (36271019,62527022828,0), (36306000,326845146706,1), (36568980,86918047756,1), (36800219,206967366953,1), 
  (36987300,335801998456,1), (37138500,161706278581,1), (37156500,200861644831,1), (37308719,191166966953,0), (37464959,322777386278,1), (37592219,230050763828,0), 
  (37688519,256946007203,0), (37704600,63783299581,1), (37723500,356396832331,0), (37759680,197970171631,0), (37837800,209818496581,1), (38326680,353505359131,0), 
  (38461619,133722637703,0), (38501219,80983865078,0), (38836980,349772514631,0), (39106019,92078708453,0), (39122100,93334985206,1), (39165959,196793884403,1), 
  (39255300,239370182206,1), (39389519,130962505328,0), (39424500,104429828581,1), (39879119,328141622078,1), (39903059,154177243028,0), (39991500,259965016081,1), 
  (40105800,113386680331,1), (40186559,193061039903,1), (40202219,314286646328,0), (40254480,20037917131,0), (40427219,259602449453,0), (40523519,286497692828,0), 
  (40583459,31926585653,1), (40824000,94826147956,0), (40842000,133981514206,0), (41104980,253340698381,0), (41390100,356189452081,0), (41580119,202158120203,0), 
  (41604059,28193741153,0), (41955480,127357196506,0), (42224519,160514190953,0), (42522480,282892384006,0), (42753719,304954535078,0), (42997619,37290821453,1), 
  (43021559,222612725528,1), (43037219,343838331953,0), (43110000,37549697956,0), (43418459,61478271278,0), (43545719,328037931953,1), (43642019,354933175328,0), 
  (43658100,259757635831,1), (43701959,100362068153,1), (43791300,46506549706,0), (44415119,231709805828,1), (44454719,178971033203,0), (44508600,133774133956,1), 
  (44722559,96629223653,1), (45075600,289309321456,0), (45343019,228949673453,0), (45360000,261248798581,1), (45640980,60477065881,1), (45832619,66842507078,1), 
  (45872219,14103734453,1), (46097219,318705820703,0), (46140059,291048208028,1), (46477019,25198577828,1), (46536959,129913753778,1), (46548180,93761596006,0), 
  (46760519,64082374703,0), (47250119,261261491453,0), (47398680,327064377256,0), (47476800,338912702206,1), (47573219,247406515703,0), (47798219,192722318828,1), 
  (47954459,324332738153,0), (48178019,258501359078,1), (48194100,66894003331,0), (48213000,221252956,1), (48237959,3930251903,1), (48707219,43655420078,0), 
  (48816180,356616062881,0), (48951119,135277989578,1), (48990719,82539216953,0), (49045500,194368667956,0), (49063500,233524034206,1), (49215719,27855020078,1), 
  (49326480,352883218381,0), (49371959,159465439403,0), (49630500,29772938581,0), (49655459,198349236278,1), (49666680,230632561006,0), (49744800,242480885956,0), 
  (50392559,155732594903,1), (50462100,329748470206,0), (50463000,223920353581,1), (50676059,194616391778,0), (50743980,23148620881,0), (51013019,288053044703,0), 
  (51029100,125997374581,1), (51072959,33481937528,0), (51331500,137092217956,1), (51594480,256451402131,0), (51810059,350151579278,0), (51880500,253472039206,1), 
  (51898500,292627405456,1), (52050719,57406705703,0), (52069619,203713472078,1), (52109219,150974699453,0), (52161480,52700306506,1), (52334219,96290502578,0), 
  (52501680,289735932256,1), (52579800,301584257206,0), (52714019,162069542828,0), (52731000,127488537331,1), (52773959,266784718778,1), (53243219,306509886953,0), 
  (53430300,175600755331,1), (53526719,345393683828,1), (53581500,1505035456,0), (53862480,160019585881,1), (53907959,63033623153,1), (54147600,262868339581,0), 
  (54166500,196195589206,1), (54191459,101917420028,1), (54429480,315554773381,0), (54660719,141642588203,0), (54904619,233265157703,0), (54944219,180526385078,1), 
  (54999000,31056721081,1), (55169219,125842188203,0), (55279980,189571271506,0), (55325459,257452607528,0), (55549019,191621228453,1), (55565100,292420025206,0), 
  (55620180,67320614131,1), (56322119,68397858953,1), (56361719,15659086328,0), (56416500,60608406706,1), (56434500,99763772956,1), (57037680,96872299756,0), 
  (57115800,108720624706,1), (57250019,65637726578,0), (57285000,333066554206,0), (57763559,88852464278,0), (57779219,210078070703,1), (57834000,90160092331,0), 
  (57852000,129315458581,1), (57966300,342023405956,1), (58023119,301700640203,0), (58062719,248961867578,0), (58287719,194277670703,0), (58384019,221172914078,0), 
  (58443959,325888090028,1), (58667519,260056710953,1), (58702500,3331956706,0), (58727459,5485603778,0), (59196719,45210771953,0), (59250600,225539894581,1), 
  (59305680,440483506,1), (59440619,136833341453,1), (59464559,322155245528,0), (59480219,84094568828,0), (59535000,197479371706,0), (59705219,29410371953,1), 
  (60101100,99556392706,0), (60120000,32883642331,0), (60144959,199904588153,1), (60382980,152242826506,0), (60614219,239629756328,0), (60723180,29992169131,1), 
  (60858119,331252325828,0), (60882059,157287946778,1), (60897719,278513553203,1), (60970500,266186423581,1), (61406219,262713153203,1), (61502519,289608396578,1), 
  (61518600,129108078331,1), (61537500,62435327956,0), (61562459,35037289403,1), (62370000,256582742956,0), (62388000,295738109206,0), (62540219,58962057578,1), 
  (62583059,31304444903,1), (62920019,124741097828,0), (62936100,158659763956,1), (62991180,292846636006,1), (63069300,304694960956,1), (63203519,163624894703,0), 
  (63501480,289113791506,1), (63693119,1517728328,0), (63732719,308065238828,0), (63786600,32676262081,1), (63805500,325289794831,1), (63976619,40401525203,1), 
  (64000559,225723429278,0), (64016219,346949035703,0), (64397459,64588975028,0), (64486800,334246646581,1), (64621019,358043879078,0), (64638000,160150926706,1), 
  (64918980,318665477131,0), (65204100,62227947706,0), (65433719,182081736953,1), (65488500,34167424831,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 275102663068, [
  (9000,31011171193,1), (21420,319323045043,1), (66899,37328025659,0), (123599,148691219909,0), (304920,355096138168,0), (594900,57037392568,0), 
  (690599,184464313034,0), (974099,22707718034,1), (1001700,18262223443,1), (1058519,28832348084,1), (1143000,174103543693,0), (1200899,108874211909,0), 
  (1257599,220237406159,1), (1353719,289262441084,0), (1637219,127505846084,0), (1728900,200129765068,1), (1920719,325035534209,0), (2204219,163278939209,1), 
  (2277000,317195916193,1), (2487719,1522344209,1), (2551500,237774218068,1), (2721719,181671592334,1), (2862900,343222137568,1), (3054719,37295437334,0), 
  (3146400,19708947568,0), (3411000,101002005568,1), (3413819,143785195709,1), (3553200,340220061568,0), (3572219,55688090459,1), (3697319,341314883834,0), 
  (3706920,65800689418,1), (4264319,17801693834,0), (4422719,288990871709,1), (4545000,244094378068,0), (4687200,124026150943,1), (4828500,279867471193,0), 
  (4831319,53574786959,1), (4840920,208893061918,1), (5067720,21939766543,0), (5103000,200445773068,1), (5124420,244666155043,0), (5351220,57712859668,0), 
  (5679000,27900467443,0), (5736899,35772673784,1), (5793599,147135868034,1), (5821200,267118523443,0), (5962500,63673560568,1), (5974920,351985434418,1), 
  (6077099,344665556159,0), (6258420,28472244418,1), (6303899,71545766909,0), (6360599,182908961159,1), (6485220,200805232168,0), (6548400,89699781943,1), 
  (6644099,21152366159,1), (6955200,50924612818,0), (7012019,224806684334,1), (7295519,63050089334,0), (7307219,125950494209,0), (7371000,127344234943,1), 
  (7437899,143091953159,0), (7579019,260579777459,1), (7619220,343897604668,0), (7874219,161723587334,0), (8146019,296352870584,1), (8441219,197496680459,1), 
  (8505000,270436607443,0), (8724719,35740085459,0), (8816400,16598243818,0), (9008219,233269773584,0), (9099900,52371336943,1), (9639000,54242696818,1), 
  (9887220,270796066543,1), (10092719,287435519834,1), (10233900,195463709443,1), (10498500,276756767443,0), (10501319,52019435084,0), (10640700,156688540318,0), 
  (10773000,197335069318,0), (10782000,312529860568,1), (10794420,241555451293,1), (11021220,54602155918,0), (11304720,90375249043,1), (11367900,338556081943,1), 
  (11632500,60562856818,0), (11774700,299780912818,1), (11916000,96335949943,0), (11928420,25361540668,1), (11973899,69990415034,1), (12211920,61134633793,1), 
  (12597599,217126702409,1), (12881099,55370107409,0), (12965519,61494737459,1), (13050000,239428322443,0), (13164599,252899795534,0), (13192200,119360095318,0), 
  (13249019,259024425584,1), (13816019,294797518709,1), (13827719,357697923584,0), (14184000,23234411818,0), (14458500,303098996818,1), (14479920,347319378793,0), 
  (14628719,214333981709,0), (14769900,49260633193,1), (15053400,85033726318,1), (15195719,250107074834,1), (15318000,166326784318,0), (15320819,176447585084,1), 
  (15460200,46258557193,0), (15479219,88350479834,1), (15592500,86905086193,1), (15613920,131125468168,1), (15840720,303458455918,1), (15887819,212220678209,1), 
  (16171319,50464083209,1), (16452000,309419156818,0), (16454819,247993771334,0), (16726500,229997458693,0), (16735500,345192249943,1), (16738319,86237176334,1), 
  (16974720,87264545293,0), (17010000,265770551818,0), (17031420,309990933793,1), (17869500,128998339318,1), (17927399,265964751284,0), (18165420,93797023168,1), 
  (18210899,104208156284,1), (18392220,266130010918,1), (18494399,301737844409,1), (19003500,272090711818,0), (19145700,152022484693,1), (19202519,95712478709,1), 
  (19214219,158612883584,0), (19344899,175754342534,0), (19486019,293242166834,1), (19497719,356142571709,0), (19589400,298116933193,0), (19769519,131485571834,0), 
  (20137500,55896801193,1), (20279700,295114857193,1), (20412000,335761386193,1), (20433420,20695485043,1), (20582219,51022034834,0), (20631719,68402474834,1), 
  (20660220,193028472793,1), (20915219,265932162959,1), (21149219,86795127959,1), (21271500,198989173693,1), (21274319,13135638209,0), (21413700,78920946568,0), 
  (21432719,284324816084,0), (21557819,210665326334,1), (21567420,163787857543,1), (21794220,336120845293,1), (21841319,48908731334,1), (22124819,246438419459,0), 
  (22140900,260788488193,0), (22405500,342081546193,1), (22408319,84681824459,0), (22547700,222013319068,1), (22680000,262659848068,0), (23274900,44594577568,0), 
  (23539500,125887635568,1), (23654099,16486310534,0), (23823000,161660728693,1), (23835420,90686319418,1), (23937599,214015998659,1), (24118920,126459412543,1), 
  (24164399,300182492534,1), (24221099,52259403659,0), (24408900,187686950068,0), (24447899,138425897534,1), (24589019,255913721834,0), (24731399,335955585659,0), 
  (24788099,88032496784,0), (24815700,148911780943,1), (25071599,285562184909,1), (25099200,184684874068,1), (25156019,291686814959,0), (25231500,225331403068,1), 
  (25252920,269551785043,0), (25298399,12442395659,0), (25439519,129930219959,0), (25451219,192830624834,0), (25479720,82598489668,0), (25542900,330779322568,1), 
  (25723019,327459908084,0), (26006519,165703313084,0), (26018219,228603717959,1), (26091000,88559190568,1), (26233200,327777246568,1), (26301719,66847122959,1), 
  (26365500,9137492443,1), (26386920,53357874418,1), (26613720,225690862168,0), (26676900,114585411943,1), (26868719,102620216084,1), (27102719,282769464209,0), 
  (27225000,231651563068,0), (27227819,209109974459,0), (27386219,121012869209,1), (27499500,152229864943,0), (27511319,47353379459,1), (27669719,318542557334,1), 
  (27747720,9496951543,0), (27794819,244883067584,0), (28078319,83126472584,0), (28094400,293450877568,0), (28359000,15457652443,0), (28361819,280656160709,0), 
  (28501200,254675708443,1), (28645319,118899565709,0), (28654920,339542619418,0), (28917000,331095330568,1), (28938420,16029429418,1), (29165220,188362417168,0), 
  (29228400,77256966943,1), (29493000,158550024943,1), (29550899,101097452534,0), (29635200,38481797818,0), (29767500,79128326818,0), (29834399,298627140659,1), 
  (30072420,159121801918,0), (30362400,220349339443,1), (30684899,172643638784,1), (30769200,181574170318,0), (30826019,290131463084,0), (30910500,337415490568,1), 
  (30968399,10887043784,0), (31025099,122250238034,1), (31052700,217347263443,0), (31121219,191275272959,1), (31185000,257993792443,0), (31206420,302214174418,1), 
  (31404719,29518677959,1), (31433220,115260879043,0), (31496400,4155428818,0), (31676519,164147961209,1), (31688219,227048366084,1), (31971719,65291771084,1), 
  (32044500,121221579943,0), (32255219,262821459209,0), (32319000,41799881818,1), (32340420,86020263793,0), (32538719,101064864209,0), (32567220,258353251543,1), 
  (32630400,147247801318,1), (32913900,183020894443,1), (33181319,45798027584,0), (33464819,243327715709,1), (33623219,155230610459,0), (33906719,352760298584,1), 
  (34031819,279100808834,0), (34047900,326113266943,0), (34587000,327984626818,1), (34596000,83893134943,1), (34598819,314873901959,0), (34608420,12918725668,1), 
  (35446500,191212414318,1), (35561099,49148699909,1), (35588700,71144187193,1), (35721000,111790716193,0), (35730000,226985507443,0), (35787899,135315193784,1), 
  (36071399,332844881909,1), (36128099,84921793034,0), (36315900,253011728818,1), (36354899,171088286909,0), (36496019,288576111209,1), (36722700,214236559693,1), 
  (36864000,10791596818,0), (37063019,324349204334,1), (37074719,27963326084,1), (37159920,334876563793,1), (37205399,45104785034,0), (37449900,36817818193,1), 
  (37630019,836014334,0), (37641719,63736419209,1), (37913519,198365702459,1), (37925219,261266107334,1), (38140200,33815742193,0), (38442719,279658760459,1), 
  (38726219,117902165459,1), (38775719,135282605459,0), (38867400,215683283818,0), (39132000,296976341818,0), (39134819,241772363834,1), (39274200,176908114693,0), 
  (39293219,153675258584,1), (39418319,80015768834,1), (39427920,261775025668,0), (39576719,351204946709,1), (39701819,277545456959,1), (40001400,358775656318,0), 
  (40143719,27691756709,1), (40266000,80782431193,0), (40268819,313318550084,1), (40824000,37133826193,1), (41135400,142581745693,1), (41542200,103806576568,1), 
  (41674500,144453105568,0), (41741399,331289530034,1), (41979420,224446580668,1), (42081599,280896129284,0), (42206220,37493285293,1), (42308399,7776340034,1), 
  (42449519,125264164334,1), (42591899,205306028159,0), (42817500,43453986193,0), (42875399,43549433159,1), (42932099,154912627409,1), (43092000,323318571193,0), 
  (43158899,241079121284,1), (43300019,358566945584,0), (43311719,62181067334,0), (43583519,196810350584,0), (43595219,259710755459,0), (43867019,35053755584,1), 
  (44247420,151345042543,1), (44396219,116346813584,0), (44729219,331256941709,1), (44820900,248345673193,1), (44963219,152119906709,1), (45088319,78460416959,0), 
  (45360000,250217033068,0), (45371819,275990105084,1), (45381420,294437415043,0), (45530219,187892999834,0), (45655319,114233510084,0), (45954900,32151762568,1), 
  (46097219,223666092959,0), (46222319,150006603209,1), (46361700,352662876568,1), (46515420,78243504418,0), (46777500,69796215568,0), (47088900,175244135068,0), 
  (47353500,256537193068,0), (47411399,329734178159,1), (47637000,292310286193,0), (47649420,221335876918,0), (47751599,279340777409,1), (47911500,212888588068,1), 
  (47978399,6220988159,0), (48035099,117584182409,1), (48159720,70155674668,0), (48261899,203750676284,1), (48403019,321238500584,1), (48545399,41994081284,1), 
  (48629700,279561338443,1), (48771000,76116375568,0), (48828899,239523769409,1), (48970019,357011593709,0), (48981719,60625715459,0), (49066920,40915059418,0), 
  (49112399,77767174409,1), (49265219,258155403584,0), (49293720,213248047168,1), (49356900,102142596943,0), (49548719,96398808584,1), (49820519,231028091834,1), 
  (49832219,293928496709,1), (49905000,219208748068,1), (50115719,132171901709,1), (50179500,139787049943,0), (50399219,329701589834,0), (50490900,245234969443,0), 
  (50774400,281008062568,0), (50916719,348094242959,0), (51041819,274434753209,0), (51181200,242232893443,0), (51200219,186337647959,1), (51313500,282879422443,1), 
  (51334920,327099804418,0), (51767219,222110741084,0), (52050719,60354146084,1), (52175819,345980939459,1), (52456500,181880303068,1), (52459319,184224344459,1), 
  (52695720,283238881543,0), (53042400,207906524443,0), (53307000,289199582443,1), (53364899,166422231284,1), (53590500,324972675568,0), (53602920,253998266293,1), 
  (53648399,4665636284,0), (53705099,116028830534,0), (53886420,289771359418,0), (53988599,313558518659,1), (54272099,151801923659,0), (54498899,237968417534,1), 
  (54555599,349331611784,0), (54866700,347996820943,0), (54923519,193699646834,0), (55020420,73577448793,1), (55207019,31943051834,1), (55218719,94843456709,1), 
  (55247220,245910436543,0), (55310400,134804986318,1), (55774019,67716144959,0), (55785719,130616549834,0), (56000700,131802910318,0), (56154420,216669821293,1), 
  (56352719,166389642959,0), (56381220,29716525918,1), (56636219,4633047959,1), (56727900,313670451943,0), (56992500,35677226818,1), (56995319,111122806334,1), 
  (57134700,274895282818,1), (57153719,23025701084,0), (57267000,315541811818,1), (57278819,308652494459,0), (57437219,220555389209,1), (57562319,146895899459,1), 
  (57861900,97476541318,0), (58004219,256328482334,0), (58410000,214542692443,0), (58649220,315901270918,0), (58684500,135120994318,1), (58705920,179341376293,0), 
  (58932720,351674364043,0), (59318399,3110284409,1), (59535000,242440273693,1), (59556420,286660655668,0), (59601899,200639972534,1), (60066720,135480453418,1), 
  (60168899,236413065659,0), (60225599,347776259909,0), (60310019,353900889959,0), (60452399,74656470659,1), (60593519,192144294959,1), (60678000,141441154318,0), 
  (60735899,272186158784,0), (60888719,93288104834,0), (60952500,62019456193,0), (61019399,110429563784,0), (61160519,227917388084,1), (61172219,290817792959,0), 
  (61200720,278572825918,1), (61455719,129061197959,1), (61739219,326590886084,1), (61812000,284533526818,1), (61954200,164465299693,1), (62022719,164834291084,1), 
  (62256719,344983539209,0), (62306219,3077696084,0), (62334720,62378915293,0), (62681400,346332841318,1), (63088200,307557672193,0), (63232319,145340547584,0), 
  (63390719,57243442334,1), (63674219,254773130459,1), (63815400,130138930693,0), (64222200,91363761568,0), (64363500,247205081818,0), (64366319,216886733834,1), 
  (64659420,212003765668,1), (65328599,310447814909,0), (65356200,234456134068,1), (65488500,275102663068,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 849578234849, [
  (6480,40333098149,0), (22680,134614084949,0), (45360,478346849324,0), (68040,822079613699,0), (74520,12834476999,1), (74639,926279043862,0), 
  (90720,107115463799,0), (97200,356567241374,1), (113400,450848228174,0), (119880,700300005749,0), (136080,794580992549,0), (142560,1044032770124,0), 
  (142679,912529733287,1), (158760,79616842649,0), (165240,329068620224,0), (181440,423349607024,0), (187920,672801384599,0), (204120,767082371399,0), 
  (210600,1016534148974,0), (226800,52118221499,1), (233280,301569999074,1), (233399,541298347762,0), (249480,395850985874,1), (255960,645302763449,1), 
  (272160,739583750249,1), (278640,989035527824,0), (294840,24619600349,0), (301320,274071377924,1), (301439,527549037187,0), (317520,368352364724,1), 
  (324000,617804142299,0), (340200,712085129099,1), (346680,961536906674,0), (362880,1055817893474,0), (369360,246572756774,0), (385560,340853743574,0), 
  (392040,590305521149,1), (392159,156317651662,1), (408240,684586507949,0), (414720,934038285524,1), (430920,1028319272324,1), (437400,219074135624,1), 
  (453600,313355122424,0), (460080,562806899999,1), (460199,142568341087,1), (476280,657087886799,0), (482760,906539664374,1), (498960,1000820651174,1), 
  (505440,191575514474,1), (521640,285856501274,1), (528120,535308278849,0), (544320,629589265649,0), (550800,879041043224,1), (550919,830033869837,0), 
  (567000,973322030024,1), (589680,258357880124,0), (596160,507809657699,1), (612360,602090644499,0), (618840,851542422074,1), (618959,816284559262,0), 
  (635040,945823408874,1), (641520,136578272174,0), (657720,230859258974,0), (664200,480311036549,0), (680400,574592023349,1), (703080,918324787724,0), 
  (709560,109079651024,0), (709679,445053173737,0), (725760,203360637824,1), (732240,452812415399,1), (748440,547093402199,0), (754920,796545179774,0), 
  (771120,890826166574,1), (777719,431303863162,0), (793800,175862016674,0), (800280,425313794249,0), (816480,519594781049,0), (822960,769046558624,1), 
  (839160,863327545424,1), (845640,54082408724,0), (861840,148363395524,0), (868320,397815173099,1), (868439,60072477637,0), (884520,492096159899,0), 
  (891000,741547937474,0), (907200,835828924274,0), (913680,26583787574,0), (929880,120864774374,0), (936360,370316551949,1), (936479,46323167062,0), 
  (952560,464597538749,1), (959040,714049316324,0), (975240,808330303124,1), (981720,1057782080699,1), (997920,93366153224,0), (1004400,342817930799,0), 
  (1020600,437098917599,1), (1027080,686550695174,1), (1027199,733788695812,1), (1043280,780831681974,1), (1049760,1030283459549,0), (1065960,65867532074,1), 
  (1072440,315319309649,0), (1088640,409600296449,0), (1095120,659052074024,0), (1095239,720039385237,0), (1111320,753333060824,1), (1117800,1002784838399,1), 
  (1134000,38368910924,0), (1140480,287820688499,1), (1156680,382101675299,0), (1179360,725834439674,1), (1185840,975286217249,1), (1185959,348807999712,1), 
  (1208520,260322067349,0), (1224720,354603054149,0), (1231200,604054831724,0), (1247400,698335818524,1), (1253880,947787596099,1), (1253999,335058689137,1), 
  (1270080,1042068582899,1), (1276560,232823446199,1), (1292760,327104432999,0), (1299240,576556210574,0), (1315440,670837197374,0), (1321920,920288974949,1), 
  (1338120,1014569961749,1), (1344600,205324825049,0), (1344719,1022524217887,0), (1360800,299605811849,0), (1367280,549057589424,0), (1383480,643338576224,0), 
  (1389960,892790353799,0), (1406160,987071340599,0), (1412640,177826203899,1), (1412759,1008774907312,0), (1428840,272107190699,0), (1451520,615839955074,1), 
  (1458000,865291732649,1), (1474200,959572719449,1), (1496880,244608569549,1), (1503360,494060347124,1), (1503479,637543521787,1), (1519560,588341333924,1), 
  (1526040,837793111499,1), (1548720,122828961599,1), (1564920,217109948399,1), (1571400,466561725974,1), (1571519,623794211212,1), (1587600,560842712774,0), 
  (1594080,810294490349,1), (1610280,904575477149,0), (1616760,95330340449,1), (1632960,189611327249,0), (1655640,533344091624,0), (1662120,782795869199,1), 
  (1662239,252562825687,1), (1678320,877076855999,1), (1684800,67831719299,0), (1701000,162112706099,1), (1707480,411564483674,1), (1723680,505845470474,0), 
  (1730160,755297248049,1), (1730279,238813515112,0), (1746360,849578234849,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 887455117774, [
  (74639,677946122312,1), (1085400,267847369399,0), (1231319,56614155287,1), (1605539,711541722812,0), (1741619,67812688787,1), (2551500,999440452774,0), 
  (3126719,714128050787,0), (3515400,682459740649,1), (3782819,112606822787,1), (4157039,767534390312,0), (4293119,123805356287,0), (4657619,747723651287,1), 
  (5103000,33566938399,1), (5177639,789931457312,1), (5678219,770120718287,1), (5848200,476886661399,1), (6066900,794445075649,0), (6188400,491818039399,1), 
  (6334319,168599490287,1), (6708539,823527057812,0), (7311179,590384255612,1), (8229719,826113385787,0), (8399700,588871996399,0), (8618400,906430410649,1), 
  (9396119,235790691287,1), (10206000,257537608399,1), (10951200,700857331399,0), (11393579,679972523612,0), (11437319,280584825287,1), (11811539,935512392812,0), 
  (11947619,291783358787,1), (12312119,915701653787,0), (12414179,702369590612,1), (12757500,369522943399,1), (13502700,812842666399,0), (13721400,52542231274,0), 
  (13842900,827774044399,1), (14363039,991505060312,0), (14499119,347776026287,1), (14965679,758362258112,1), (15309000,481508278399,1), (15884219,994091388287,1), 
  (16054200,924828001399,0), (16272900,164527566274,1), (17050619,403768693787,0), (17415119,1027686988787,0), (17860500,593493613399,1), (17935139,1069894794812,0), 
  (18435719,1050084055787,1), (18605700,1036813336399,0), (18945900,1051744714399,1), (19091819,448562827787,0), (19466039,25631545937,0), (19602119,459761361287,1), 
  (20412000,705478948399,1), (20486639,48028612937,0), (21157200,70939822024,0), (21375900,388498236274,1), (21497400,85871200024,1), (21599579,903943193612,0), 
  (22153619,515754028787,1), (22518119,61813474412,0), (22620179,926340260612,1), (22963500,817464283399,0), (23038139,104021280437,0), (23538719,84210541412,0), 
  (23927400,500483571274,1), (24048900,197856535024,1), (24151079,959935861112,0), (24705119,571746696287,0), (25515000,929449618399,1), (26260200,294910492024,0), 
  (26600400,309841870024,0), (26702579,1015928528612,0), (26746319,616540830287,1), (27256619,627739363787,0), (28066500,1041434953399,1), (28811700,406895827024,1), 
  (29030400,724454241274,0), (29254079,1071921196112,1), (29672039,249602215937,1), (29808119,683732031287,1), (30274679,16459413737,1), (30618000,75561439024,0), 
  (30692639,271999282937,0), (31193219,252188543912,1), (31363200,518881162024,0), (31581900,836439576274,0), (31703400,533812540024,1), (32223539,305594883437,0), 
  (32359619,739724698787,0), (32826179,72452081237,1), (33169500,187546774024,1), (33744719,308181211412,0), (33914700,630866497024,1), (34133400,948424911274,0), 
  (34911119,795717366287,1), (35275619,341776811912,0), (35377679,128444748737,0), (35721000,299532109024,0), (35795639,383984617937,1), (36296219,364173878912,0), 
  (36466200,742851832024,1), (36684900,1060410246274,1), (36806400,757783210024,0), (36908579,162040349237,0), (36952319,840511500287,0), (37929179,184437416237,0), 
  (38272500,411517444024,1), (38347139,439977285437,1), (39017700,854837167024,0), (39236400,94536731899,1), (39357900,869768545024,0), (39460079,218033016737,0), 
  (39503819,896504167787,0), (39878039,473572885937,0), (40378619,453762146912,1), (40480679,240430083737,1), (41787900,206522066899,0), (41909400,981753880024,1), 
  (42429539,529565553437,1), (42565619,963695368787,0), (43032179,296422751237,0), (43450139,551962620437,1), (44339400,318507401899,1), (44460900,15880365649,0), 
  (44606819,1008489502787,0), (44981039,585558220937,0), (45117119,1019688036287,1), (45481619,565747481912,0), (46672200,112934322649,0), (46890900,430492736899,1), 
  (47532539,641550888437,1), (47668619,1075680703787,0), (48033119,621740149412,1), (48135179,408408086237,1), (48478500,859458784024,0), (49223700,224919657649,0), 
  (49442400,542478071899,0), (49563900,239851035649,0), (50220119,53814521912,0), (50584619,677732816912,0), (50686679,464400753737,0), (51030000,971444119024,1), 
  (51104639,719940622937,0), (51605219,700129883912,0), (51775200,336904992649,0), (51993900,654463406899,1), (52261319,98608655912,1), (52771619,109807189412,1), 
  (53136119,733725484412,0), (53656139,775933290437,0), (54326700,448890327649,0), (54545400,766448741899,1), (54769079,553989021737,0), (55187039,809528890937,1), 
  (55789679,576386088737,0), (56133000,117555939649,0), (56708219,812115218912,1), (57096900,878434076899,0), (57320579,609981689237,1), (57364319,210593990912,1), 
  (57738539,865521558437,0), (58341179,632378756237,1), (58684500,229541274649,0), (58759139,887918625437,1), (59259719,868107886412,0), (59429700,672860997649,0), 
  (59648400,990419411899,1), (59915819,266586658412,1), (61236000,341526609649,0), (61310639,943911292937,1), (61811219,924100553912,1), (62199900,24545897524,1), 
  (62321400,799777710649,0), (62423579,721967024237,0), (62841539,977506893437,1), (62977619,333777859412,0), (63444179,744364091237,1), (63787500,453511944649,1), 
  (64532700,896831667649,1), (64751400,136531232524,0), (64975079,777959691737,0), (65018819,378571993412,0), (65393039,1033499560937,0), (65529119,389770526912,0), 
  (65893619,1013688821912,0), (65995679,800356758737,1), (66339000,565497279649,1), (66413639,1055896627937,0), (66914219,1036085888912,1), (67084200,1008817002649,0), 
  (67302900,248516567524,1), (67424400,1023748380649,0), (67944539,11633379062,1), (68080619,445763194412,1), (68445119,1069681489412,0), (68547179,856349426237,0), 
  (68890500,677482614649,0), (69635700,42943488274,0), (69854400,360501902524,1), (70121819,490557328412,0), (71098679,912342093737,0), (71442000,789467949649,0), 
  (72017219,70212374537,0), (72405900,472487237524,0), (72527400,169860201274,0), (72673319,546549995912,0), (73183619,557748529412,0), (73548119,103807975037,0), 
  (73650179,968334761237,0), (74738700,266914158274,1), (74957400,584472572524,1), (75078900,281845536274,1), (75224819,602542663412,1), (75735119,613741196912,0), 
  (76201679,1024327428737,1), (76545000,1013438619649,1), (77290200,378899493274,0), (77508900,696457907524,1), (77630400,393830871274,0), (77776319,658535330912,0), 
  (79096500,47565105274,1), (79671719,238190377037,1), (79841700,490884828274,1), (80060400,808443242524,1), (80181900,505816206274,1), (80838119,725726531912,0), 
  (81202619,271785977537,1), (81304679,58453914362,0), (81648000,159550440274,0), (82393200,602870163274,0), (82611900,920428577524,0), (82733400,617801541274,1), 
  (82879319,770520665912,0), (83253539,347589384062,1), (83856179,114446581862,0), (84199500,271535775274,0), (84274139,369986451062,0), (84774719,350175712037,0), 
  (85163400,1032413912524,0), (85284900,729786876274,1), (85387079,148042182362,1), (85805039,403582051562,0), (85941119,837711866912,0), (86825639,425979118562,0), 
  (87326219,406168379537,1), (87496200,826840833274,1), (88492619,893704534412,1), (88959179,226431916862,0), (89302500,495506445274,0), (89377139,481971786062,1), 
  (90047700,938826168274,0), (90387900,953757546274,1), (90533819,938498668412,1), (90908039,515567386562,1), (91044119,949697201912,1), (91408619,495756647537,1), 
  (91854000,607491780274,1), (91928639,537964453562,0), (92429219,518153714537,0), (92817900,290511068149,1), (93041579,316020184862,1), (93085319,994491335912,1), 
  (93459539,571560054062,1), (93595619,1005689869412,1), (93960119,551749315037,0), (94405500,719477115274,1), (94480139,593957121062,0), (94980719,574146382037,1), 
  (95150700,84937988899,0), (95369400,402496403149,1), (95490900,99869366899,0), (95593079,372012852362,0), (95636819,1050484003412,1), (96011039,627552721562,0), 
  (96147119,1061682536912,0), (96511619,607741982537,1), (96957000,831462450274,1), (97702200,196923323899,1), (97920900,514481738149,0), (98042400,211854701899,1), 
  (98188319,28617821537,1), (98698619,39816355037,1), (99165179,450402586862,1), (99583139,705942456062,0), (100253700,308908658899,0), (100472400,626467073149,1), 
  (100593900,323840036899,0), (101114039,739538056562,1), (101250119,95809022537,0), (101614619,719727317537,0), (101716679,506395254362,0), (102060000,1055433120274,1), 
  (102805200,420893993899,0), (103023900,738452408149,1), (103145400,435825371899,1), (103247579,539990854862,0), (103665539,795530724062,0), (104166119,775719985037,1), 
  (104268179,562387921862,0), (105356700,532879328899,1), (105575400,850437743149,1), (105696900,547810706899,1), (105842819,196595824037,1), (106353119,207794357537,0), 
  (107163000,201544940899,0), (107738219,854109719537,1), (107908200,644864663899,0), (108126900,962423078149,0), (108248400,659796041899,0), (108768539,907516059062,0), 
  (108904619,263787025037,0), (109269119,887705320037,0), (109714500,313530275899,0), (110289719,910102387037,0), (110459700,756849998899,1), (110799900,771781376899,0), 
  (110945819,308581159037,1), (111820619,943697987537,0), (112340639,985905793562,1), (113011200,868835333899,0), (113351400,883766711899,0), (114007619,375772360037,0), 
  (114474179,786358591862,1), (115392719,1022087722037,1), (115562700,980820668899,0), (115781400,220520233774,0), (116423039,1075494061562,0), (117025679,842351259362,0), 
  (117369000,649486280899,0), (117443639,20032279187,1), (118114200,14947154524,1), (118332900,332505568774,1), (118454400,29878532524,0), (118556579,875946859862,0), 
  (118600319,476559161537,1), (119920500,761471615899,0), (119995139,76024946687,0), (120495719,56214207662,1), (120884400,444490903774,1), (121108079,931939527362,1), 
  (122026619,89809808162,1), (122128679,954336594362,1), (122546639,132017614187,1), (123217200,238917824524,1), (123435900,556476238774,1), (123703319,588544496537,0), 
  (124213619,599743030037,0), (124680179,1010329261862,1), (125098139,188010281687,0), (125598719,168199542662,0), (125768700,350903159524,1), (125987400,668461573774,0), 
  (126211079,1043924862362,1), (126254819,644537164037,1), (127575000,19568771524,1), (127649639,244002949187,1), (128150219,224192210162,1), (128538900,780446908774,1), 
  (128660400,477819872524,0), (128762579,22058680487,1), (129681119,257787810662,1), (129783179,44455747487,0), (130701719,280184877662,0), (130871700,574873829524,1), 
  (131090400,892432243774,0), (131211900,589805207524,1), (131357819,756522499037,1), (131868119,767721032537,1), (132752639,355988284187,1), (133423200,686859164524,0), 
  (133641900,1004417578774,0), (133763400,701790542524,1), (133865579,134044015487,0), (133909319,812515166537,0), (134419619,823713700037,1), (134784119,369773145662,0), 
  (135304139,411980951687,0), (135974700,798844499524,1), (136193400,38544064399,0), (136314900,813775877524,1), (136460819,868507834037,1), (136835039,445576552187,0), 
  (136971119,879706367537,0), (137335619,425765813162,1), (137781000,467510111524,1), (137855639,467973619187,1), (138356219,448162880162,1), (138526200,910829834524,1), 
  (138744900,150529399399,1), (138866400,925761212524,0), (138968579,246029350487,1), (139989179,268426417487,0), (140332500,579495446524,0), (140407139,523966286687,0), 
  (140907719,504155547662,0), (141296400,262514734399,0), (142540679,324419084987,1), (142884000,691480781524,1), (142958639,579958954187,0), (143847900,374500069399,1), 
  (144071579,358014685487,0), (144489539,613554554687,1), (144625619,1047684370037,1), (145092179,380411752487,0), (145435500,803466116524,0), (145510139,635951621687,0), 
  (146399400,486485404399,1), (146520900,183858368149,1), (146666819,14619654662,1), (147987000,915451451524,0), (148061639,691944289187,1), (148732200,280912325149,0), 
  (148950900,598470739399,0), (150195179,492397087487,0), (150613139,747936956687,0), (151113719,728126217662,0), (151283700,392897660149,0), (151502400,710456074399,0), 
  (151726079,525992687987,0), (152280119,137803523162,0), (152644619,761721818162,1), (152746679,548389754987,0), (153090000,61563272149,0), (154053900,822441409399,0), 
  (154175400,519814373149,0), (154321319,182597657162,1), (155641500,173548607149,1), (155716139,859922291687,0), (156605400,934426744399,1), (156726900,631799708149,1), 
  (157383119,249788858162,1), (158193000,285533942149,1), (158267639,915914959187,1), (158768219,896104220162,1), (159156900,1046412079399,0), (159424319,294582992162,0), 
  (159934619,305781525662,1), (160299119,929699820662,1), (160744500,397519277149,1), (160819139,971907626687,0), (161489700,840839000149,1), (161708400,80538565024,1), 
  (161829900,855770378149,1), (163296000,509504612149,0), (163871219,1008089555162,0), (164259900,192523900024,0), (164381400,967755713149,0), (164527319,406568327162,0), 
  (164901539,1061495894687,1), (165037619,417766860662,0), (165402119,1041685155662,0), (165847500,621489947149,1), (165922139,6034112312,0), (166592700,1064809670149,0), 
  (166811400,304509235024,0), (167035079,861948692987,0), (167078819,462560994662,0), (167453039,39629712812,0), (167589119,473759528162,1), (168055679,884345759987,0), 
  (169144200,98936155774,1), (169362900,416494570024,1), (169484400,113867533774,1), (169586579,917941360487,1), (170607179,940338427487,0), (171695700,210921490774,1), 
  (172035900,225852868774,0), (172138079,973934027987,1), (172181819,574546329662,0), (172692119,585744863162,0), (173158679,996331094987,1), (174077219,154201375787,0), 
  (174247200,322906825774,1), (174465900,640465240024,0), (174689579,1029926695487,0), (175107539,207607715312,0), (176628719,210194043287,0), (176798700,434892160774,1), 
  (177284819,686531664662,1), (177795119,697730198162,1), (178159619,243789643787,0), (179350200,546877495774,1), (179690400,561808873774,1), (180346619,753722865662,1), 
  (180711119,299782311287,0), (180813179,86450248112,1), (181156500,215543107774,0), (181901700,658862830774,0), (182120400,976421245024,1), (182241900,673794208774,0), 
  (182344079,120045848612,1), (182387819,798516999662,1), (182898119,809715533162,1), (184283219,378172045787,1), (184453200,770848165774,1), (184671900,10547730649,0), 
  (184793400,785779543774,1), (184895579,176038516112,0), (185449619,865708200662,1), (186259500,439513777774,0), (187004700,882833500774,0), (187223400,122533065649,1), 
  (187344900,897764878774,1), (187490819,910502334662,1), (188365619,467760313787,0), (189556200,994818835774,1), (189774900,234518400649,0), (189896400,1009750213774,1), 
  (190042319,966495002162,1), (190917119,523752981287,1), (191019179,310420918112,1), (191362500,663484447774,1), (192107700,28945321399,1), (192326400,346503735649,0), 
  (192447900,43876699399,0), (193468619,579745648787,0), (193914000,775469782774,1), (194877900,458489070649,0), (195145319,621487787,0), (196020119,635738316287,1), 
  (196122179,422406253112,1), (196465500,887455117774,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1881431587351, [
  (74639,1828292929313,1), (3783780,413946724276,0), (4391399,3133274628488,1), (4561499,3176202340238,0), (5177639,3116124281813,0), (6221999,361682025863,1), 
  (7219919,3200385839963,1), (7287840,1535853138751,0), (7922880,1425236513401,0), (9494399,1187529432863,0), (9664499,1230457144613,0), (10304280,2627212442401,0), 
  (10859940,105240484126,0), (11324999,1649513378363,1), (14288400,2626134065101,1), (16427999,2937344730863,1), (16881480,557661237526,0), (21644280,2961613095526,0), 
  (24973499,1860374653988,0), (25148340,849942961876,1), (25273199,1936009193738,0), (25590719,1369425612713,1), (25783380,739326336526,0), (26633999,2279430887738,1), 
  (28651439,2572995407063,1), (30376199,3223840546238,1), (30693719,2657256965213,0), (32148900,1940223888226,0), (33754439,627250211438,1), (34741980,3105327608776,1), 
  (35721000,509611233601,0), (35796719,711511769588,1), (38347139,1786298428688,1), (38857439,1915081563938,0), (39504780,2275702918651,0), (40582199,2565926703113,1), 
  (40899719,1999343122088,1), (43008840,164032785001,1), (43643880,53416159651,0), (43960439,3202912916438,1), (45492419,3158391339338,0), (45685199,620181507488,0), 
  (46025280,1255392088651,0), (46580940,1966996678501,0), (47936999,1188462643988,1), (50788199,1908012859988,0), (52602480,2419417431901,1), (52869899,2433366284738,1), 
  (53581500,3057277604851,0), (53656139,2416215938063,1), (55698419,2500477496213,1), (57365280,1589792741776,0), (58142999,530548800863,1), (58759139,470470742438,0), 
  (60869340,2711699156251,1), (63075899,1775452441613,1), (63245999,1818380153363,0), (63885780,569481911776,1), (64441440,1281086501626,1), (67869900,568403534476,1), 
  (68965139,3046133447438,1), (70462980,1733507255026,0), (73281899,1117538598488,0), (75225780,903882564901,0), (79172219,1957348621463,1), (80215499,2867353896488,0), 
  (81746280,3117148283026,0), (82301940,595176324751,0), (83957699,578187006863,0), (84275219,11603425838,0), (88323480,1047597078151,0), (89060699,1866018359363,1), 
  (89302500,1685457251101,0), (89378219,1299434778338,1), (93086280,217972388026,0), (96590340,1339878802501,1), (97031639,428476241813,0), (99073919,512737799963,0), 
  (99266699,1208104516238,1), (99584219,641520935213,0), (100162440,3142842696001,0), (101518499,1776385652738,1), (102644939,1845090729563,1), (103178999,2195441886488,0), 
  (103590900,2430159728851,0), (104687219,1929352287713,0), (106183980,361686901276,1), (106451399,3021289293488,1), (106621499,3064217005238,0), (107237639,3004138946813,0), 
  (108281999,249696690863,0), (109279919,3088400504963,1), (110946780,2765638759276,0), (111554399,1075544097863,0), (114450840,653968625626,0), (115085880,543352000276,0), 
  (117467280,1745327929276,0), (118022940,2456932519126,0), (118487999,2825359395863,0), (119485919,2430486661838,0), (121451400,1744249551976,1), (121760399,417630254738,0), 
  (122546639,400479908063,1), (123590999,879614200238,0), (124044480,2909353272526,0), (125023500,313636897351,0), (126863399,1705461607238,1), (127033499,1748389318988,0), 
  (128807280,2079728582401,0), (131966399,2993292959738,1), (132136499,3036220671488,1), (132311340,3201634996876,0), (135327780,1059417752401,0), (135883440,1771022342251,0), 
  (137856719,599526434588,0), (139311900,1058339375101,1), (140917439,1803096228938,1), (141904980,2223443095651,0), (142449419,1758574651838,1), (142642199,2453941368113,1), 
  (142884000,2861303268601,1), (145510139,2962144446188,1), (146020439,3090927581438,0), (146667780,1393818405526,1), (148062719,3175189139588,0), (150171840,2515724820001,1), 
  (150613139,1016399250563,0), (151123439,1145182385813,0), (153165719,1229443943963,0), (153743940,1085112165376,1), (155099999,2364308661488,0), (155716139,2304230603063,1), 
  (156760499,2783364895238,0), (157172400,372429198226,0), (160032899,375635754113,1), (160202999,418563465863,0), (160744500,2175393091726,0), (164528280,707908228651,1), 
  (165135899,1663467106613,0), (165305999,1706394818363,0), (165922139,1646316759938,1), (166966499,2125451052113,0), (168032340,1829814643126,1), (168667380,1719198017776,0), 
  (170238899,2951298459113,0), (170408999,2994226170863,0), (171048780,2921173946776,1), (171604440,399201988501,1), (173067419,3018409670588,0), (175511999,1048480975238,0), 
  (176128139,988402916813,1), (177625980,851622741901,1), (178605000,1489482914851,1), (180614999,2336312327738,0), (182388780,21998051776,0), (185547899,347639420363,1), 
  (185717999,390567132113,0), (185892840,1143904466251,0), (186335219,3133194638963,1), (186527880,1033287840901,0), (187378499,809623365863,1), (189464940,2946868359751,0), 
  (191120699,1754033024363,0), (192893400,2234185392601,1), (194498939,2391019237688,0), (195486480,165712565026,1), (196030919,2346497660588,0), (196223699,3041864376863,0), 
  (196541219,2475280795838,0), (199091639,316490906813,1), (200249280,2569664423026,1), (201133919,400752464963,0), (201326699,1096119181238,1), (201644219,529535600213,0), 
  (204388380,347377664026,1), (206429699,2383950533738,0), (206769780,1549353593026,0), (207325440,2260958182876,1), (209297639,2892153611813,1), (209807939,3020936747063,0), 
  (210341999,137711355863,1), (210753900,1548275215726,0), (211532699,438205338113,0), (213346980,2713378936276,0), (214326000,117662561101,1), (218109780,1883754246151,1), 
  (218717399,2251390115363,1), (218887499,2294317827113,1), (220547999,2713374060863,0), (221545919,2318501326838,1), (221613840,3005660660626,1), (222248880,2895044035276,1), 
  (223820399,305644919738,1), (223990499,348572631488,0), (224606639,288494573063,1), (225650999,767628865238,0), (226648919,372756131213,1), (228923399,1593476272238,1), 
  (230753999,2055460217738,1), (231207480,2027468759401,0), (232186500,2665328932351,1), (234026399,2881307624738,1), (235856999,109715022113,0), (235970280,1197844069276,0), 
  (239129399,935562429113,1), (239299499,978490140863,1), (239474340,2319750483751,1), (240109380,2209133858401,0), (242490780,177533239276,1), (242977439,1691110893938,0), 
  (243046440,889137829126,1), (245019719,1775372452088,0), (248080439,2978942246438,1), (249067980,1341558582526,1), (249612419,2934420669338,0), (250047000,1979418755476,1), 
  (253183439,1033197050813,1), (253830780,511933892401,0), (254715419,988675473713,1), (254908199,1684042189988,1), (257334840,1633840306876,0), (257776139,2192245268063,0), 
  (257969880,1523223681526,1), (260011199,2971873542488,1), (260351280,2725199610526,0), (260906940,203227652251,1), (263389439,375283207688,1), (263923499,725634364613,0), 
  (264335400,2724121233226,1), (264921419,330761630588,1), (266928480,655648405651,1), (267195899,1551481771613,0), (267907500,1293508578601,0), (268492439,1663114560188,1), 
  (270024419,1618592983088,1), (271691280,3059600263651,0), (272298899,2839313124113,0), (272468999,2882240835863,1), (273085139,2822162777438,0), (275830380,837313504651,1), 
  (278188139,876417581813,1), (278211780,2039289433651,1), (279232499,1355551873988,1), (280230419,960679139963,0), (282195900,2038211056351,0), (282504899,2181399280988,1), 
  (284788980,3203314776901,1), (285768000,607598401726,1), (287607899,235654085363,1), (289438499,697638030863,1), (292880999,1566413149613,0), (293055840,262019953126,1), 
  (293180699,1642047689363,0), (293690880,151403327776,0), (296627940,2064983846626,0), (298283699,2929879041863,0), (302649480,2517404600026,1), (303193919,288767129963,0), 
  (303386699,984133846238,0), (303628500,3155264772976,0), (303704219,417550265213,0), (306254639,1492336924313,0), (306764939,1621120059563,0), (307412280,1687779909901,0), 
  (308296919,1576598482463,1), (308489699,2271965198738,1), (308807219,1705381617713,0), (310916340,2809686324376,0), (311357639,2780168276813,1), (311551380,2699069699026,1), 
  (313399919,2864429834963,1), (313932780,667469079901,1), (314488440,1379073669751,0), (315844499,894501139613,1), (317504999,1313557373363,0), (317916900,666390702601,0), 
  (318502919,918684639338,0), (318695699,1614051355613,0), (319013219,1047467774588,0), (320777399,2139404780363,0), (320947499,2182332492113,1), (322073939,2251037568938,1), 
  (325272780,1001869733026,0), (325880399,193659584738,0), (326666639,176509238063,0), (327710999,655643530238,0), (328708919,260770796213,1), (330983399,1481490937238,1), 
  (331793280,3215135451151,1), (332348940,693163492876,1), (332813999,1943474882738,1), (335777400,3214057073851,1), (336256499,2812250001488,1), (338370480,1145584246276,0), 
  (341189399,823577094113,0), (343019999,1285561039613,0), (343133280,315959556151,1), (346292399,2111408446613,0), (346637340,1437865970626,0), (346762199,2229970698113,0), 
  (348122999,2573392392113,1), (350140439,2866956911438,1), (350209440,7253316001,1), (353637900,2528146896976,1), (356230980,459674069401,1), (357210000,1097534242351,0), 
  (359836139,2080259933063,1), (360993780,2863625927401,1), (361878419,2164521491213,0), (364497840,751955793751,0), (364939139,134514737438,1), (365449439,263297872688,0), 
  (367174199,914143011863,1), (368069940,2554919687251,1), (369425999,1482424148363,1), (370042139,1422346089938,0), (370552439,1551129225188,0), (371086499,1901480382113,0), 
  (371498400,1842236720101,1), (372084419,1506607648088,0), (372277199,2201974364363,1), (372594719,1635390783338,0), (374091480,3007340440651,0), (374358899,2727327789113,0), 
  (374528999,2770255500863,0), (375070500,411624065476,0), (377187419,2794439000588,1), (378854280,2177715750526,1), (379461899,781582593488,0), (379631999,824510305238,1), 
  (380248139,764432246813,0), (381292499,1243566538988,0), (382290419,848693804963,1), (382358340,66045616876,0), (382993380,3189005539651,0), (384734999,2112341657738,1), 
  (385930440,1869009510376,1), (387393419,2136525157463,0), (389837999,166596462113,0), (391498499,585652695863,1), (391951980,2321430263776,1), (394940999,1454427814613,1), 
  (396714780,1491805573651,0), (400043999,2742259167113,1), (400661219,2251310125838,1), (403235280,471494743651,0), (403790940,1183099333501,0), (407219400,470416366351,0), 
  (409812480,1635520086901,0), (410791500,2273380259851,1), (413927939,2796966077063,0), (414575280,805895396776,1), (415459919,2752444499963,1), (415652699,214234668113,1), 
  (418079340,1927801811251,0), (418714380,1817185185901,1), (419030939,851220881438,0), (420562919,806699304338,0), (421073219,935482439588,1), (421651440,497189156626,0), 
  (423007499,2070347157113,0), (425079900,3018082737601,0), (425665919,2094530656838,0), (425858699,2789897373113,1), (426176219,2223313792088,1), (427672980,949609910026,0), 
  (427940399,81674249738,1), (428110499,124601961488,0), (428652000,1587470082976,0), (432435780,119985219901,1), (433213499,1412433313988,1), (435939840,1241891634376,1), 
  (436574880,1131275009026,0), (438316499,2700264666488,0), (438956280,2333250938026,0), (439511940,3044855527876,1), (440974919,2724448166213,1), (443249399,711591759113,1), 
  (443419499,754519470863,1), (444035639,694441412438,1), (445079999,1173575704613,1), (445533480,263699733151,0), (448522499,2042350823363,0), (450296280,2667651591151,0), 
  (453455399,53677915988,0), (453925199,172240167488,1), (454435380,445364832151,0), (455285999,515661861488,1), (456816780,1647340761151,0), (457303439,809226380813,0), 
  (457372440,2358945351001,1), (459028199,1460071519988,1), (460800900,1646262383851,1), (462406439,2097057733313,0), (463393980,2811366104401,1), (463938419,2052536156213,1), 
  (464131199,2747902872488,0), (464373000,215649729226,0), (464448719,2181319291463,0), (466999139,22529402438,0), (469041419,106790960588,0), (469551719,235574095838,0), 
  (471660840,3103647828751,0), (472295880,2993031203401,0), (472612439,1439143890188,1), (474654719,1523405448338,0), (474677280,961430584276,1), (475232940,1673035174126,1), 
  (477205139,2598192107438,1), (478661400,960352206976,0), (481254480,2125455927526,0), (481521899,669597258488,1), (481691999,712524970238,0), (482233500,2763316100476,0), 
  (482818439,781230047063,1), (484350419,736708469963,0), (486017280,1295831237401,1), (487411139,1940278264313,1), (489453419,2024539822463,1), (490156380,2307121026526,0), 
  (491897999,54611127113,1), (492514139,3228109616813,1), (492537780,275520407401,0), (493093440,987124997251,1), (493558499,473667360863,1), (494556419,78794626838,1), 
  (496521900,274442030101,1), (497000999,1342442479613,0), (499114980,1439545750651,1), (501933899,2587346120363,0), (502103999,2630273832113,0), (503877780,609921060526,1), 
  (507206999,684528636488,0), (508016880,1621210849651,1), (510398280,2823186778651,0), (510953940,301214820376,1), (514382400,2822108401351,0), (516975480,753635573776,1), 
  (517712699,102249333113,0), (517954500,1391495746726,1), (521738280,3157587431776,0), (522622919,694713969338,1), (522815699,1390080685613,1), (525877380,935300672776,0), 
  (526193939,2027066898938,1), (527918699,2677912038113,0), (528258780,2137276601776,0), (528814440,2848881191626,1), (530170499,12616626488,1), (530786639,3186115116188,0), 
  (531296939,81321703313,0), (532828919,36800126213,0), (533021699,732166842488,0), (534835980,67725396901,0), (535273499,1300447978988,1), (535815000,705585569851,0), 
  (537931919,1324631478713,1), (540206399,2545351619738,0), (540376499,2588279331488,0), (540992639,2528201273063,0), (543102840,360007121251,1), (545309399,599606424113,1), 
  (546095639,582456077438,1), (546119280,1451366424901,1), (547139999,1061590369613,0), (550103400,1450288047601,1), (550412399,1887437776613,1), (550582499,1930365488363,1), 
  (551198639,1870287429938,1), (552242999,2349421722113,1), (552696480,2615391768151,0), (553675500,19675392976,0), (555515399,3175269129113,0), (555685499,3218196840863,1), 
  (557345999,403676526488,1), (560618399,1229523933488,0), (560963340,2907673492501,1), (561088199,1348086184988,1), (561598380,2797056867151,0), (563979780,765456248026,1), 
  (564535440,1477060837876,0), (566508719,2069333956463,0), (567963900,764377870726,1), (569569439,39327202688,0), (571294199,690172341863,0), (571536000,2567341764226,0), 
  (571611719,123588760838,1), (574162139,1198375419938,1), (575319780,1099856901151,1), (576204419,1282636978088,1), (579265139,2486206772438,1), (579458880,2111146690276,0), 
  (579775439,2614989907688,0), (581307419,2570468330588,0), (582395940,791150661001,1), (584878439,669244712063,1), (585824400,78467693851,1), (586410419,624723134963,0), 
  (586920719,753506270213,0), (588417480,1243571414401,0), (588684899,1845443275988,0), (588854999,1888370987738,0), (589396500,1881431587351,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 920594769649, [
  (3503099,624939848387,0), (4082400,2023650319399,0), (4807080,2597563310974,1), (5103000,682625932774,1), (6848399,1570904858762,0), (8239439,345640127687,0), 
  (9185400,1785681482524,1), (10206000,444657095899,0), (12250980,2081053172599,0), (13028699,2989696839137,0), (13141980,1885523222599,1), (14288400,1547712645649,0), 
  (15013080,2121625637224,1), (15309000,206688259024,1), (15383639,502419596687,1), (18544680,817485309349,0), (19391400,1309743808774,0), (21363599,1016888520887,0), 
  (23166540,1073131831249,0), (24629519,811395431162,0), (24708899,1962853531262,0), (25219080,1645687963474,0), (25515000,2964327133399,1), (26099939,737588800187,0), 
  (27248940,2176187380999,1), (28269540,835162994374,1), (28450980,1171616711974,1), (28750680,341547635599,0), (29471699,3145232026637,0), (30618000,2726358296524,1), 
  (30889199,148068963512,0), (33244139,894368269187,0), (33372540,597194157499,1), (33853680,103578798724,1), (35345819,1046564634662,0), (38475540,359225320624,0), 
  (38956680,3099186509974,1), (42490019,1203344103662,0), (42557940,1462280870374,1), (42569399,2354802203762,1), (43759980,457710201349,0), (45420480,2151044006974,1), 
  (48681540,3116864194999,1), (48749699,540017636012,1), (53581500,38710256524,0), (57084599,1800785865887,0), (60350519,1595292776162,1), (63787500,2796349130899,1), 
  (65192699,695552823512,0), (65832480,1199168659474,1), (66610199,931966308512,0), (68965139,1678265614187,0), (70935480,961199822599,0), (71826480,765669872599,0), 
  (72126180,3169177344349,1), (72972900,427859295649,0), (73697580,1001772287224,0), (74945099,2192734538387,0), (76748040,191247318124,1), (76929480,527701035724,0), 
  (78211019,1987241448662,1), (78290399,3138699548762,1), (79096500,2082442620274,0), (79681439,1913434817687,1), (83178900,3185498170024,0), (84199500,1844473783399,0), 
  (84470699,1323914981012,0), (86825639,2070214286687,1), (88927319,2222410652162,1), (91036440,818365194124,1), (92805599,2584683210887,1), (96071519,2379190121162,1), 
  (96139440,580396357249,1), (97160040,2472948518749,1), (97541939,2305383490187,0), (99001980,1269159493849,0), (100913699,1479450168512,0), (101242440,342427520374,1), 
  (102331199,1715863653512,0), (104104980,1031190656974,0), (106345440,104458683499,1), (106787819,2614359324662,0), (107366040,1997010844999,0), (109207980,793221820099,0), 
  (110666099,2976631883387,0), (111245400,259881293149,1), (111970080,833794284724,1), (113932019,2771138793662,0), (115402439,2697332162687,1), (116348400,21912456274,1), 
  (117369000,1914464617774,0), (118774199,1871398841012,1), (119413980,317284146349,1), (120191699,2107812326012,0), (121451400,3017520167524,1), (122546639,2854111631687,1), 
  (124648319,3006307997162,0), (125407980,3117361907599,1), (125707680,2287292831224,1), (127279080,119887774099,1), (127575000,1438526944024,0), (128526599,135004007762,0), 
  (129619980,3074923020724,0), (130329540,2542939353124,1), (130510980,2879393070724,0), (131871899,1080969018137,0), (133262939,3089280835187,1), (135913680,1811355157474,0), 
  (136634699,2263347513512,1), (137781000,962589270274,1), (138052199,2499760998512,0), (140407139,12483756062,0), (141016680,1573386320599,0), (145638540,1829032842499,0), 
  (146119680,1335417483724,1), (146387099,526952680262,0), (149653019,321459590537,1), (149720940,2932088392249,0), (149732399,1472917690637,1), (150741540,1591064005624,1), 
  (150922980,1927517723224,0), (151123439,247652959562,1), (152583480,387274980724,0), (155844540,1353095168749,0), (155912699,2891709671012,0), (159926940,2456150718499,0), 
  (160369319,556628794037,0), (164247599,918901352762,1), (165847500,1270548941524,0), (167513519,713408263037,0), (167592899,1864866363137,1), (167892480,2906945018224,1), 
  (168983939,639601632062,1), (169929900,2373604491274,0), (170654580,2947517482849,0), (170950500,1032580104649,0), (172355699,3047244858512,0), (172995480,2668976181349,1), 
  (173773199,50081795387,1), (174186180,1643377154974,0), (175032900,2135635654399,1), (176053500,794611267774,1), (178229819,948577466537,1), (180860580,2471579809099,0), 
  (182108099,1310850025262,1), (183201480,2193038507599,1), (184092480,1997508557599,0), (184392180,1167439481224,0), (185238900,1659697980649,0), (185374019,1105356935537,0), 
  (185453399,2256815035637,0), (185963580,2233610972224,1), (186259500,318673594024,0), (186844439,1031550304562,1), (187993440,2764110389749,1), (189014040,1423086003124,1), 
  (189195480,1759539720724,0), (190216199,205616982887,1), (191362500,80704757149,0), (191633699,442030467887,1), (193096440,2526141552874,0), (193988639,1188329773562,0), 
  (194298480,1521570883849,1), (194598180,691501807474,0), (196090319,1340526139037,1), (198199440,2288172715999,1), (199701180,453532970599,1), (199968599,1702798697762,1), 
  (203234519,1497305608037,0), (203313899,2648763708137,1), (206164980,2738967015724,1), (208405440,1812235042249,1), (209426040,471210655624,1), (209494199,833979140387,1), 
  (211849139,1580278446062,0), (213508440,1574266205374,1), (214030080,2541570643474,1), (214326000,626633265274,1), (216370980,2263029341974,0), (217829099,2094747370262,1), 
  (219133080,2303601806599,1), (221095019,1889254280537,1), (221174399,3040712380637,1), (221473980,2025060505099,1), (222565439,1815447649562,0), (223511400,1491719978149,1), 
  (224236080,2065632969724,1), (225937199,989514327887,1), (226576980,1787091668224,0), (227354699,1225927812887,1), (227467980,1591561718224,0), (227767680,761492641849,0), 
  (229339080,1827664132849,1), (229709639,1972227118562,1), (231679980,1549122831349,1), (233717400,1015782304399,0), (235689599,2486696042762,0), (236782980,1311153994474,1), 
  (237673980,1115624044474,1), (237973680,285554968099,1), (238955519,2281202953037,1), (239545080,1351726459099,1), (239841000,2670365629024,1), (240425939,2207396322062,1), 
  (241574940,1882225876624,1), (242595540,541201489999,0), (242776980,877655207599,1), (245215199,1617876485387,1), (247698540,303232653124,0), (248179680,3043193842474,1), 
  (249671819,2516372156537,0), (253282680,2805225005599,1), (253550099,2878644715262,1), (256816019,2673151625537,1), (256895399,591033177512,0), (261658199,1773411672887,0), 
  (263007540,2822902690624,1), (264849480,1619113665724,1), (267532319,2908320829037,1), (267611580,1659686130349,0), (268110540,2584933853749,0), (269952480,1381144828849,1), 
  (271410599,37016839637,1), (274676519,3065100298037,0), (274755899,982981850012,0), (275055480,1143175991974,1), (276146939,2991293667062,0), (277817580,1183748456599,1), 
  (280158480,905207155099,1), (280936199,2401773830387,1), (281349180,3113184676849,0), (282195900,371866628149,1), (282920580,945779619724,0), (283291139,3148073136062,0), 
  (285261480,667238318224,1), (285392819,66692953412,1), (288319500,2026449952774,0), (289271099,428965512137,0), (290364480,429269481349,1), (291074040,3130862361874,0), 
  (292401900,3129505502524,0), (292537019,223472422412,0), (293422500,1788481115899,1), (296177040,2892893524999,0), (296358480,3229347242599,0), (297379199,2557309017887,1), 
  (297504900,2891536665649,0), (298525500,1550512279024,0), (298796699,2793722502887,0), (301151639,306445260437,0), (301280040,2654924688124,0), (301461480,2991378405724,1), 
  (301761180,2161309329349,0), (303253319,458641625912,1), (305362440,524403689749,0), (306383040,2416955851249,0), (307131599,820914184637,0), (310397519,615421094912,1), 
  (311667480,2515440731974,0), (311867939,541614463937,1), (315239699,2949257690387,1), (316589040,1941018177499,0), (316657199,3185671175387,1), (318430980,737229152599,1), 
  (321113819,850590298412,1), (321489000,2096440787149,0), (321692040,1703049340624,1), (323533980,499260315724,0), (324992099,1212862857137,1), (326296080,539832780349,1), 
  (328258019,1007369767412,0), (328636980,261291478849,1), (329728439,933563136437,1), (331399080,301863943474,0), (331695000,1620503113399,1), (333100199,107629814762,1), 
  (333739980,23322641974,0), (334517699,344043299762,0), (334630980,3061369240099,0), (334930680,2231300163724,1), (336502080,63895106599,0), (336798000,1382534276524,1), 
  (336872639,1090342605437,0), (338842980,3018930353224,0), (338974319,1242538970912,0), (339733980,2823400403224,0), (340033680,1993331326849,0), (340880400,2485589826274,0), 
  (341901000,1144565439649,1), (342852599,1604811529637,0), (343945980,2780961516349,1), (344655540,2248977848749,0), (345136680,1755362489974,1), (345983400,2247620989399,0), 
  (346118519,1399318439912,0), (346197899,2550776540012,0), (347588939,1325511808937,0), (348737940,118456850374,0), (349939980,2347462729474,0), (350239680,1517393653099,0), 
  (350960699,499578487262,1), (351086400,2009652152524,1), (352378199,735991972262,1), (353840940,3114064561624,0), (354733139,1482291277937,1), (354861540,1773040174999,1), 
  (355042980,2109493892599,0), (355342680,1279424816224,1), (356834819,1634487643412,0), (359964540,1535071338124,1), (360445680,1041455979349,1), (360713099,1996760202137,1), 
  (363979019,1791267112412,1), (364046940,2638126887874,1), (364058399,2942725212512,0), (365067540,1297102501249,1), (365449439,1717460481437,1), (366909480,93313476349,0), 
  (368821199,891527159762,0), (369149940,2400158050999,0), (370238699,1127940644762,1), (372593639,1874239950437,0), (374252940,2162189214124,1), (374695319,2026436315912,1), 
  (374774580,3129493652224,1), (375070500,1214556274024,1), (377115480,2850952350724,1), (378573599,2388708874637,0), (380173500,976587437149,0), (381839519,2183215784912,0), 
  (381918899,101097336887,0), (382218480,2612983513849,1), (383309939,2109409153937,1), (384255900,2079642986899,0), (385276500,738618600274,1), (386681699,1283475832262,1), 
  (388099199,1519889317262,0), (390083580,2415587141599,0), (390454139,2266188622937,1), (392424480,2137045840099,1), (392555819,2418384988412,1), (395482500,262680926524,1), 
  (396434099,2780657547137,0), (399779399,493046009387,0), (400289580,1939649467849,1), (401170439,2501357826437,0), (403521480,1465578216349,1), (403821180,635509139974,1), 
  (404542199,1675424504762,0), (404667900,1127767639399,0), (405688500,3020319800899,1), (405959699,1911837989762,1), (407422440,2232180048499,0), (408314639,2658137295437,1), 
  (408443040,891155661874,1), (408624480,1227609379474,1), (408924180,397540303099,0), (410416319,2810333660912,0), (412525440,1994211211624,0), (414027180,159571466224,1), 
  (414294599,3172606219637,0), (417560519,2967113129912,1), (417628440,1756242374749,1), (418830480,751671705724,0), (419030939,2893306498937,1), (420490980,2445005511349,0), 
  (422731440,1518273537874,0), (423752040,177249151249,1), (423820199,2303786662262,0), (425593980,2207036674474,1), (426175139,3050085967937,0), (428276819,3202282333412,0), 
  (428855040,3172856862499,1), (432155099,330978344012,0), (433459080,2009640302224,0), (435421019,125485254287,1), (435500399,1276943354387,0), (435799980,1731099000724,1), 
  (436891439,51678623312,1), (438858000,3090310635274,1), (441793980,1297600213849,0), (442940400,959789636899,0), (443665080,1533702628474,0), (444035639,208458092312,0), 
  (446005980,1255161326974,0), (446137319,360654457787,1), (447196680,229562300599,1), (448768080,1295733791599,0), (450015599,722927016512,1), (451818540,485208822499,0), 
  (451999980,821662540099,0), (452299680,3225170011849,0), (453146400,483851963149,1), (453360899,1668892026887,0), (457402680,2987201174974,1), (458123699,2851270522262,0), 
  (459541199,3087684007262,0), (461896139,600406764812,1), (462205980,345724866349,0), (462505680,2749232338099,0), (467127540,3004878859999,0), (467608680,2511263501224,1), 
  (471142019,909382599287,1), (471221399,2060840699387,1), (472230540,2766910023124,0), (472411980,3103363740724,1), (472612439,835575968312,0), (474072480,1563120998224,1), 
  (477333540,2528941186249,1), (477401699,246056131637,0), (479175480,1325152161349,1), (479756639,992355437312,1), (481858319,1144551802787,1), (481937580,1365724625974,0), 
  (487040580,1127755789099,0), (489002519,1301331271787,0), (489081899,2452789371887,0), (490472939,1227524640812,1), (491418900,315873960649,0), (492143580,889786952224,0), 
  (493844699,401591319137,1), (495262199,638004804137,0), (495675180,2819223172474,0), (496521900,77905123774,0), (497617139,1384304109812,0), (499587480,373276813849,0), 
  (499718819,1536500475287,0), (500478480,177746863849,0), (500778180,2581254335599,1), (502645500,1732488448399,1), (503597099,1898773034012,0), (504690480,135307976974,0), 
  (505400040,2836900857499,0), (506727900,2835543998149,0), (506863019,1693279944287,1), (507452580,175880441599,0), (507748500,1494519611524,0), (510503040,2598932020624,0), 
  (511705199,793539991637,1), (512851500,1256550774649,0), (513122699,1029953476637,1), (515477639,1776252782312,0), (515606040,2360963183749,1), (520709040,2122994346874,0), 
  (521190180,1629378988099,1), (521457599,2290721706512,0), (524723519,2085228616787,0), (524791440,3226049896624,0), (524802899,3110168762,0), (525812040,1885025509999,0), 
  (526193939,2011421985812,1), (529565699,1185488664137,0), (529894440,2988081059749,1), (530983199,1421902149137,0), (532756980,443267648224,1), (533338139,2168201454812,0), 
  (535519080,483840112849,1), (536018040,1409087836249,0), (537859980,205298811349,0), (539318099,2682670379012,1), (539897400,2905534832524,0), (540918000,1564510445899,0), 
  (542584019,2477177289287,0), (542663399,395058841262,0), (542962980,3200906522599,0), (545725080,7902439099,1), (546021000,1326541609024,0), (548065980,2962937685724,0), 
  (548843699,1813850821637,0), (548956980,2767407735724,1), (549256680,1937338659349,0), (550103400,2429597158774,1), (550828080,3003510150349,0), (553168980,2724968848849,1), 
  (553300319,2712346492787,0), (554359680,1699369822474,0), (555206400,2191628321899,0), (555931080,2765541313474,1), (557178599,3074619051512,0), (558271980,2487000011974,1), 
  (559162980,2291470061974,1), (559462680,1461400985599,1), (560309400,1953659485024,1), (560444519,2869125961787,0), (561914939,2795319330812,1), (563063940,3058071894124,0), 
  (564265980,2053501225099,1), (564565680,1223432148724,1), (565286699,1969386009137,0), (568166940,2820103057249,0), (569059139,2952098799812,1), (571160819,3104295165287,0), 
  (573269940,2582134220374,0), (574471980,1577563551349,0), (574771680,747494474974,1), (575039099,232991175887,0), (578305019,27498086162,0), (578384399,1178956186262,1), 
  (579574980,1339594714474,1), (583147199,2361334681637,0), (584496540,765172159999,1), (589100580,2835532147849,0), (589396500,920594769649,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 7022430467449, [
  (373320,8829662443999,1), (1871100,4486895840824,1), (2603639,62610686837,1), (3202920,7664244690499,1), (3454139,6492435338087,0), (3692160,3398145578224,0), 
  (4252500,1259851770574,0), (4304639,12922259989337,0), (5155139,5339919598712,1), (6005639,11769744249962,0), (7063920,13775370336124,1), (7455420,1901665993624,0), 
  (7654500,10661953854949,0), (7706639,10617228510587,0), (7944660,11647731923224,1), (8305920,749150254249,0), (8505000,9509438115574,1), (8557139,3034888119962,1), 
  (8579639,7579157224337,0), (8795160,10495216183849,0), (8878320,11316670092124,0), (9218639,4922048394962,1), (9407639,9464712771212,0), (9430139,14008981875587,1), 
  (9728820,10164154352749,1), (10069139,11351873046212,0), (10258139,1882372380587,1), (10280639,6426641484962,1), (10376100,6973903488949,0), (10636139,10967701133087,0), 
  (10919639,3769532655587,1), (11084220,10996430547499,1), (11131139,12856466136212,0), (11351639,4144076199962,1), (12197160,5885153226349,0), (12202139,10573900851212,0), 
  (12337139,9815185393712,0), (12620639,2617016916212,0), (13047660,4732637486974,1), (13052639,2991560460587,1), (13187639,2232845003087,1), (14918760,2197102860349,0), 
  (15383639,2969094266837,1), (15479100,58809052699,0), (15887639,1070700894962,1), (16187220,4081336111249,1), (16449660,122574529474,0), (16738139,7500525546212,1), 
  (16810920,3236157902374,0), (18233820,12651162000874,1), (20021760,9294173465974,1), (20140139,5195494067462,0), (20439720,12330922456249,0), (20990639,11625318718712,1), 
  (21063420,11485744247374,1), (21262500,6233867066824,0), (21552660,7219645135099,1), (21913920,10333228507999,0), (22165139,7826927246837,1), (22486320,6888583303999,0), 
  (23015639,244586856212,0), (23984100,2545816700824,0), (24692220,6568343759374,0), (24716639,13104236158712,1), (24924420,3584704851124,1), (25515000,471288369949,0), 
  (25542720,5415828019999,1), (25567139,5521895768087,0), (25589639,10066164872462,1), (25774920,2432189111749,0), (26365500,13330937672449,0), (26417639,11951720419337,1), 
  (27079139,13838880694337,0), (27268139,4369380028712,1), (27290639,8913649133087,0), (27589320,13985653909624,0), (27929639,6256540303712,1), (28118639,10799204679962,0), 
  (28141139,1331308742462,1), (28944720,805765062499,0), (29630639,5104024564337,0), (29842139,178793003087,0), (30027420,10681775456749,0), (30062639,5478568108712,0), 
  (30197639,4719852651212,1), (30418920,12820236156124,0), (30618000,7568358975574,1), (31048139,11149677302462,1), (31543139,13038442305587,0), (31841820,8223075212749,0), 
  (31898639,3567336911837,0), (33339600,3880308609574,1), (33464639,3173536629962,0), (34047720,7902835668124,1), (34279920,4919196759874,1), (34310160,3944074086349,0), 
  (34598639,2405192803712,1), (35130420,3766681020499,1), (35521920,5905141719874,0), (35721000,653264539324,0), (36299639,1252677064337,1), (37150139,7682501715587,1), 
  (37474139,11466450634337,1), (38300220,2140256971249,1), (38324639,3884110243712,1), (38851139,6529985976212,1), (38923920,1295078762374,1), (39413160,11041144691974,1), 
  (39973500,8902850884324,0), (40025639,2731594504337,0), (40876139,9161419155587,1), (41197320,9557567121499,1), (41726639,1579078764962,1), (41844600,6367316257699,0), 
  (42552720,10389843316249,1), (42599639,12553172520587,1), (43176420,9544665107374,0), (43375500,4292787926824,0), (43403220,9237327576874,1), (43635420,6253688668624,1), 
  (44226000,3140272187449,1), (44278139,6856387676837,1), (44516160,4126050255724,0), (44599320,4947504163999,0), (45449820,3794988424624,0), (45790139,1161207561212,1), 
  (46001639,10248141041837,1), (46387260,1590515629099,1), (46640639,7591032212462,1), (46805220,4627264619374,0), (46852139,2665800651212,1), (47072639,7965575756837,1), 
  (47491139,8691821837,1), (47655720,3474748879999,1), (47918160,13528152340099,1), (47923139,383235366212,1), (48279420,2629570671124,0), (48553139,1513284911837,1), 
  (48768660,12375636600724,1), (49403639,7943109563087,0), (49624139,13242884668712,1), (49759139,12484169211212,0), (50254139,360769172462,1), (50609639,4901828820587,1), 
  (51104639,6790593823712,1), (51325139,12090368929337,1), (51490260,8687586234724,0), (51608639,4892200451837,1), (52140420,8740696316749,0), (52459139,11322025103087,1), 
  (52731000,5627279835574,0), (52990920,7588180577374,1), (53309639,3739684712462,1), (53581500,4474764096199,1), (54160139,10169509363712,1), (54892260,4077523277224,0), 
  (55010639,2587168973087,1), (55334639,6371117891837,1), (55742760,2925007537849,0), (55861139,9016993624337,0), (56185139,12800942543087,1), (56784420,5116578319249,0), 
  (57035639,5218602152462,0), (57243420,1825601880499,1), (57634920,3964062579874,1), (57886139,11648426803712,0), (58736639,4066086413087,1), (59057820,13379066678374,1), 
  (59587139,10495911064337,0), (59705100,10188815814574,0), (60413220,199177831249,1), (60460139,7457839778087,1), (60555600,9036300075199,0), (60645420,11227703964874,0), 
  (61036920,13366164664249,0), (61236000,8114287483699,1), (61288139,9343395324962,1), (61310639,13887664429337,1), (61495920,10075188225499,0), (61887420,12213648924874,1), 
  (61949639,11230555599962,0), (62086500,6961771744324,0), (62138639,1761054934337,0), (62376660,7947549812599,0), (62459820,8769003720874,0), (62989139,8190879585587,0), 
  (63011639,12735148689962,1), (63650639,10078039860587,1), (63839639,608539194962,0), (63862139,5152808299337,1), (64217639,9693867947462,0), (64247760,5412015185974,0), 
  (64501139,2495699469962,1), (64665720,8448764176249,1), (64712639,11582632950587,0), (64808100,3273721378324,1), (65068139,2111527556837,1), (65351639,8925524121212,0), 
  (65516220,7296248436874,0), (65563139,4000292559962,0), (65748420,4312609528624,1), (65778660,3337486855099,1), (66139920,6451070227999,0), (66202139,1343183730587,1), 
  (66629160,2184971115724,0), (66769139,959011817462,0), (67619639,7388836468712,1), (68335139,565211535587,0), (68500260,13661601530974,0), (69320639,6236320729337,0), 
  (69469139,13809032751212,0), (69768720,1533669739999,1), (70000920,12562195873624,0), (70392420,688491531124,0), (70591500,9448779392449,1), (70851420,11409680134249,1), 
  (71170139,12656517011837,1), (71242920,13548140833624,0), (71815320,10103495629624,0), (72020639,5074176621212,0), (74021220,9783256084999,0), (74253420,6799617176749,1), 
  (74572139,10351485533087,0), (75134160,4671978763849,1), (75694500,2533684956199,0), (75746639,6553094061212,0), (76067820,4340916932749,1), (76597139,12982918712462,0), 
  (76918320,3188401193374,0), (77447639,5400578321837,1), (78416100,12857799632074,1), (78505920,1037038479874,1), (78897420,3175499179249,1), (79096500,11935787040574,1), 
  (79124220,2868161648749,1), (79171139,8792331686837,0), (79356420,13896687782374,0), (79386660,12921565108849,1), (79747920,2022983439874,0), (79947000,10783271301199,0), 
  (80320320,12590503277749,1), (80660639,12565047508712,1), (80849639,3095546843087,0), (80872139,7639815947462,0), (81722639,57475556837,1), (82078139,4598535204962,1), 
  (82108260,9233514742849,0), (82793639,11787075313712,0), (83212139,3830191378712,0), (83376720,11117747993749,1), (83423639,12917124859337,0), (83608920,8134109085499,0), 
  (83779139,3446019465587,1), (84000420,10272569784874,1), (84199500,5020692604324,1), (84494639,10634559574337,1), (85124639,11764609119962,0), (85345139,3052219183712,1), 
  (85423320,5675408841499,0), (85480139,2293503726212,1), (85975139,4182268729337,1), (86195639,9482043834962,1), (86360760,3470936045974,1), (86825639,10612093380587,0), 
  (86921100,1332642238324,0), (87046139,1899703444337,1), (87181139,1140987986837,0), (87211260,2318420306599,1), (87891660,1396407715099,0), (88180139,1131359618087,0), 
  (88252920,4509991087999,0), (88452000,13270278949324,1), (88711920,1219014649249,1), (88742160,243891975724,1), (89030639,7561184269337,1), (89103420,3357475348624,1), 
  (89675820,13924995186499,0), (90613260,11720522390974,0), (91173600,9582228583324,1), (91463760,10568006651599,0), (91881720,13604755641874,1), (92432639,5256152790587,1), 
  (92505420,12759577432999,1), (92704500,7507700252449,0), (92964420,9468600994249,1), (92994660,8493478320724,0), (93355920,11607061693624,1), (93928320,8162416489624,1), 
  (94457639,7887585969962,1), (94778820,7009900750249,0), (95426100,3819649886449,1), (95716260,4805427954724,0), (96134220,7842176944999,1), (96158639,6735070230587,0), 
  (96181139,11279339334962,1), (97670639,1039890114962,0), (97882139,10126823595587,1), (98097660,1578383884474,0), (99371639,13899539417462,1), (99560639,4430038751837,1), 
  (99583139,8974307856212,0), (99678600,12069236231449,0), (99968760,13055014299724,0), (100386720,2079598248124,0), (100433639,1391967465587,0), (100529100,10916720492074,1), 
  (100654139,6691742571212,0), (101072639,12747023678087,0), (101284139,7821792116837,1), (101499660,10980485968849,1), (101504639,13121567222462,0), (101639639,12362851764962,1), 
  (101923139,5164683287462,1), (102350160,9827970229474,0), (102355139,5539226831837,0), (102490139,4780511374337,1), (103205639,11969051483087,0), (103283820,9496908398374,1), 
  (104056139,4386711092462,1), (104191139,3627995634962,0), (104781600,5154141795199,1), (105041639,10057820286212,0), (105071760,6139919863474,1), (105190139,3618367266212,1), 
  (106040639,10048191917462,1), (106113420,8331490644874,1), (106602660,4065391532599,1), (106891139,2465851526837,0), (107163000,1927097724949,1), (107741639,8895676178087,0), 
  (108592139,1313335787462,1), (108916139,5097284706212,0), (109442639,7743160438712,1), (109742220,3414090156874,0), (109766639,11527109357462,0), (110365920,2568911947999,1), 
  (110565000,11329199809324,0), (110617139,3944768966837,0), (111216420,1416396208624,0), (111788820,11983916046499,1), (112318139,2792253227462,1), (113168639,9222077878712,0), 
  (113286600,7641149443324,0), (113576760,8626927511599,0), (113994720,11663676501874,0), (114618420,10818498292999,0), (114845220,10511160762499,1), (114892139,12613831243712,1), 
  (115107660,6552399180724,0), (115531139,9956722414337,1), (115668000,4414105373074,0), (115742639,5031490853087,1), (116041320,6221337349624,1), (116593139,11461315504337,0), 
  (117443639,3878975113712,1), (118082639,1221866284337,1), (118294139,10308799764962,0), (118389600,726055007074,1), (118514639,1596409828712,1), (118933139,7651690935587,0), 
  (119097720,4748582065624,1), (119329920,1764943157374,0), (119360160,789820483849,0), (119365139,8026234479962,0), (119721420,3903403856749,0), (119783639,69350544962,0), 
  (119995139,9156284025587,0), (120215639,443894089337,0), (120350639,13697343673712,1), (120845639,1573943634962,1), (121066139,6873718740587,0), (121201139,6115003283087,1), 
  (121696139,8003768286212,0), (121916639,13303543391837,1), (122081760,11113935159724,0), (122767139,5721203001212,0), (122902139,4962487543712,1), (123901139,4952859174962,1), 
  (123973920,12152990201749,0), (124173000,6901113021199,1), (124463160,7886891089474,0), (124824420,11000474462374,1), (125396820,7555829258374,0), (125602139,3800343435587,0), 
  (126894600,3213062655199,1), (127303139,2647827696212,0), (128153639,9077652347462,1), (128226420,6390411504874,1), (128425500,1138534324324,0), (128685420,3099435066124,1), 
  (129076920,5237895765499,0), (129649320,1793250561499,1), (130499820,640734822124,1), (131029139,4126745136212,1), (131437260,12448427068474,0), (131855220,1473011016874,0), 
  (131879639,10556569787462,0), (132087420,12501537150499,0), (132705720,320495277499,1), (132730139,2974229396837,1), (132752639,7518498501212,1), (133329420,13487482110499,1), 
  (133391639,4861389671837,1), (133818660,9221382998224,1), (134453639,6365982761837,0), (135092639,3708873932462,1), (135281639,8251538308712,0), (135304139,12795807413087,1), 
  (135659639,3324702019337,1), (135689760,6685848371599,1), (136107720,9722597361874,0), (136154639,5213467022462,1), (136250100,4547554563949,1), (136375139,10513242128087,0), 
  (136958220,8570081622499,0), (137220660,4611320040724,1), (137225639,2930901737462,0), (137581920,7724903413624,0), (137644139,8986182844337,0), (138706139,10490775934337,0), 
  (138926639,1778385998087,0), (139004820,3127742470249,0), (139061639,1019670540587,0), (139912139,7449495191837,1), (139942260,923269674724,0), (140407139,9338260194962,0), 
  (140502600,12797140908949,0), (140627639,625870258712,1), (140792760,13782918977224,0), (140911139,7439866823087,0), (141761639,13869691474337,0), (142323660,11708390646349,1), 
  (142612139,6287351083712,0), (142684920,809808977374,0), (143462639,12717175734962,1), (144194760,9172856019724,0), (144313139,5134835344337,1), (144637139,8918784263087,0), 
  (144755100,7034562212074,0), (145163639,11564659995587,1), (146338139,7766268523712,1), (149007600,1271983515199,0), (149297760,2257761583474,1), (149715720,5294510573749,0), 
  (149740139,5461237044962,1), (149762639,10005506149337,0), (149858100,119467775824,1), (149947920,2310871665499,0), (150339420,4449332364874,0), (150590639,11891061696212,0), 
  (150613139,2423165758712,1), (150828660,183233252599,1), (151189920,3296816625499,0), (151389000,12057104486824,1), (151441139,4308721305587,0), (151463639,8852990409962,1), 
  (152612820,12711820723999,1), (152953139,12625706231837,1), (153142139,3156205566212,1), (153260100,9521569860199,0), (153520139,12241534318712,1), (153803639,5043365841212,0), 
  (153968220,13544096918749,0), (154110600,8369054120824,0), (154235639,5417909385587,1), (154818720,12391581179374,1), (155050920,9407942271124,1), (155086139,11847734036837,1), 
  (155442420,11546402970499,0), (155504639,3890850101837,1), (155641500,6294525789949,0), (155936639,4265393646212,1), (156071639,3506678188712,0), (156566639,5395443191837,1), 
  (157417139,11825267843087,0), (157637639,3112877906837,1), (158363100,2606475423949,1), (158623139,8783987100587,1), (158771639,2344534080587,1), (159303420,3645363574249,1), 
  (159333660,2670240900724,0), (159622139,8774358731837,0), (159694920,5783824273624,0), (159894000,531947093074,1), (160472639,1192018341212,1), (160744500,13391596395574,1), 
  (161117820,1186663330249,0), (161323139,7621842992462,0), (162055260,12994355576599,0), (162173639,39502601837,1), (163874639,12899151904337,1), (164146500,8781533438074,0), 
  (164198639,2670935781212,1), (164436660,9767311506349,0), (164997000,7629017698699,1), (165899639,1518420041837,0), (166750139,7948244693087,1), (167158260,6079261140349,0), 
  (167576220,9116010130624,0), (168199920,8270831921749,1), (168399000,3018954741199,0), (168426720,7963494391249,1), (168658920,4979855482999,1), (168689160,4004732809474,0), 
  (169050420,7118316182374,1), (169112639,8682889228712,0), (169249500,1866439001824,1), (169301639,13225553604962,1), (169324139,3757657667462,1), (169539660,2852217070099,0), 
  (169963139,1100548838087,1), (170152139,5643213214337,1), (170473320,2521155238999,0), (171025139,2605141928087,1), (171664139,13960198140587,0), (171828720,3353431433749,0), 
  (171971100,12190553677699,0), (172096139,322576643087,0), (172679220,2200915694374,1), (172911420,13229441827999,0), (172941660,12254319154474,1), (172946639,6752401294337,0), 
  (173797139,13182225945587,0), (174427139,300110449337,0), (174725820,10770741583999,1), (175498139,12029710206212,0), (175633139,11270994748712,0), (176513760,7413753049099,0), 
  (176632139,11261366379962,0), (176931720,10450502039374,0), (177163920,7466863131124,0), (177555420,9605323830499,1), (178044660,5339224718224,1), (178333139,10108850640587,0), 
  (178405920,8452808091124,0), (178978320,5008162887124,1), (180034139,8956334901212,0), (180476100,665396283949,0), (180766260,1651174352224,0), (180884639,1373994510587,0), 
  (181184220,4687923342499,0), (181208639,5157943429337,0), (181735139,7803819161837,0), (181807920,3842745133624,0), (182007000,12603032994949,0), (182059139,11587768080587,0), 
  (182266920,551768694874,1), (182658420,2690229394249,1), (184081320,12105233492749,1), (184610639,2852911950587,0), (185461139,9282736601837,0), (186259500,6840454298074,0), 
  (186311639,1700396211212,1), (186519420,8801355039874,0), (187400160,6673716626974,0), (187823639,10017381137462,1), (188035139,5092149576212,1), (188333820,6342654795874,0), 
  (188863139,6977705123087,1), (188885639,11521974227462,1), (188981100,3152403932074,1), (189241139,2050868833712,0), (189271260,4138182000349,0), (189689220,7174930990624,1), 
  (189736139,3939633836837,0), (189956639,9239408942462,0), (190586639,10369458488087,1), (190771920,3038776342999,0), (190802160,2063653669474,0), (190942139,898353094337,1), 
  (191437139,2787118097462,1), (191652660,911137930099,1), (191792639,7328177745587,1), (192287639,9216942748712,1), (192586320,580076098999,1), (193358639,6934377463712,0), 
  (193988639,8064427009337,0), (194084100,10249474537699,0), (194209139,13364202114962,0), (194792220,259836554374,1), (195054660,10313240014474,1), (195415920,13426823387374,1), 
  (195874920,10135846948624,1), (195905160,9160724275099,1), (196193639,5013517898087,0), (196266420,12274307647999,1), (196465500,7022430467449,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 10935004748153, [
  (209700,1025230874153,0), (560700,73948041653,0), (850500,8629973269403,1), (1060200,12732364437278,1), (1400519,7603173774439,1), (1411200,11781081604778,1), 
  (1910700,10427332958528,0), (2188919,11205531658564,1), (2251019,6450658035064,1), (2261700,9476050126028,0), (2542079,5122097201464,1), (3039419,10053015919189,0), 
  (3392579,3969581462089,1), (3630600,5766047079278,0), (4481100,3461015600528,1), (5029200,1975550869778,1), (5331600,1155984121778,1), (5858039,10592833622614,0), 
  (6028139,10362330474739,0), (6182100,12863117684903,1), (6441419,5442952961689,0), (6498119,5366118579064,1), (6900419,150238659814,0), (7291919,4290437222314,0), 
  (7348619,4213602839689,0), (7474979,12449670954964,0), (7645079,12219167807089,1), (8782200,5816307164153,1), (9065700,5047963337903,1), (10280639,4599751777864,0), 
  (10302419,9552340744189,0), (10483200,1206244206653,1), (10750619,13615704924064,0), (10766700,437900380403,0), (11056500,8993925608153,1), (11285100,13045093854278,1), 
  (11544419,12540023567314,1), (11601119,12463189184689,0), (11727479,6687092258089,0), (11897579,6456589110214,1), (11907000,6688894129403,0), (12577979,5534576518714,0), 
  (12748079,5304073370839,0), (12986100,8435030896778,1), (13534200,6949566166028,0), (13836600,6129999418028,0), (14363039,13079841270739,1), (14384700,4644534687278,1), 
  (14533139,12849338122864,1), (14687100,3824967939278,1), (15383639,11696822383489,1), (15537600,1519936460528,0), (15796919,6777444870439,1), (15853619,6700610487814,0), 
  (15859019,2022571246939,1), (15979979,924513561214,1), (16150079,694010413339,1), (16830479,13784162863714,1), (17000579,13553659715839,1), (17287200,10790322460403,0), 
  (17570700,10021978634153,1), (18070200,8668229987903,1), (18137700,8485290981653,0), (18421200,7716947155403,1), (18785639,7086759425989,1), (18920700,6363198509153,0), 
  (18988200,6180259502903,0), (19261019,11424673331314,1), (19271700,5411915676653,0), (19636139,5934243686614,0), (19771200,4058167030403,0), (20106119,938031790939,0), 
  (20402579,8943596758339,0), (20412000,11662909425653,1), (20899919,13874515476064,1), (21082979,8021584166839,0), (21262500,9357877946903,1), (22039200,11923581462278,0), 
  (22113000,7052846468153,0), (22341600,11104014714278,1), (23038139,1324180729114,1), (23740200,7313518504778,0), (23888639,171664989739,1), (24042600,6493951756778,1), 
  (25335479,2259005469964,0), (25505579,2028502322089,1), (26926200,12690962451653,0), (27216000,7234822637528,1), (27425700,11337213805403,1), (27776700,10385930972903,1), 
  (28066500,4929791158778,1), (28162919,13373840301064,0), (28343700,8849243320403,0), (28554419,3501873821689,1), (28611119,3425039439064,1), (28616519,12759165240064,1), 
  (29145600,6675927926153,1), (29404919,2349358082314,1), (29767500,319728201278,0), (29996100,4370896447403,1), (30438479,9356076075589,1), (31394700,580400237903,0), 
  (31697100,13772998531778,0), (32223539,2889175785739,1), (32869019,6996586543189,0), (33074039,1736660046364,1), (33265919,6458745864814,1), (33657419,10598944427314,0), 
  (33714119,10522110044689,0), (33719519,5844070803814,1), (36571500,9903806455028,0), (36646139,10908258982864,1), (36848700,13823258616653,0), (37121519,1234007846314,1), 
  (37326539,9986246391364,0), (37518419,696167167939,0), (37909919,4836365730439,1), (37982700,10749883311653,1), (38263079,12765096315214,0), (38272500,5293743497528,1), 
  (38501100,9344911743653,0), (38943479,11843083723714,0), (39351600,7039880264903,0), (40202100,4734848786153,1), (40750200,3249384055403,0), (40898639,5145680285989,0), 
  (41052600,2429817307403,0), (41903100,124785828653,1), (42224519,8331078451939,1), (42451200,12651486139778,1), (43366079,5850001878964,0), (44435700,7273079356028,0), 
  (44503200,7090140349778,1), (45076500,865656709403,1), (45637200,4016765044778,0), (45927000,12572790272528,0), (46136700,2663016398528,0), (46414919,7323373378564,0), 
  (46471619,7246538995939,1), (46477019,2568499755064,0), (46487700,1711733566028,0), (46873919,2030659076689,1), (47265419,6170857639189,1), (47448479,317926329964,0), 
  (47628000,7962727315028,0), (47856600,12013895561153,1), (48469079,12947072484589,1), (48478500,5657695836278,1), (48707100,9708864082403,0), (49557600,7403832603653,1), 
  (50105700,5918367872903,0), (50408100,5098801124903,1), (50729519,10818086100064,0), (50934539,5558159603239,0), (51104639,5327656455364,1), (51126419,10280245421689,0), 
  (51574619,331444559689,1), (51580019,9665570360689,1), (51871079,8337009527089,1), (52721579,7184493787714,0), (53291700,11295811819778,0), (53791200,9942063173528,1), 
  (53858700,9759124167278,1), (54709200,7454092688528,1), (54992700,6685748862278,1), (55282500,1229609048153,1), (55357139,13577242800364,0), (55378919,4517666724814,0), 
  (55770419,8657865287314,0), (55827119,8581030904689,0), (56133000,12936742611278,0), (56620919,7505349547939,0), (56803979,1652418238714,0), (56983500,10631711132528,0), 
  (57212100,670714336778,0), (58062600,12377847899903,1), (58759139,8967179842864,0), (58913100,10072816421153,0), (59439539,8045167251364,1), (59609639,7814664103489,1), 
  (59763600,7767784942403,1), (60022919,2895286590439,1), (60079619,2818452207814,0), (60085019,12152578008814,1), (60311700,6282320211653,0), (60481919,11614737330439,1), 
  (60873419,1742770851064,1), (60930119,1665936468439,1), (61056479,9902004583714,1), (62363700,720974421653,0), (63146700,12611046991028,1), (63214200,12428107984778,1), 
  (63692039,2282588554489,0), (63787500,6203624344403,0), (64064700,10123076506028,0), (64332119,11068038552814,0), (64348200,9354732679778,0), (64734419,5852158633564,1), 
  (65308979,4139425886839,1), (65488500,1593561386903,0), (66159479,2986910147464,1), (66329579,2756406999589,1), (66339000,13300694950028,0), (67944539,10532174899489,0), 
  (67966200,13561366986653,1), (68268600,12741800238653,1), (68590019,627420615064,0), (68986919,89579936689,0), (69435119,4152944116564,0), (69561479,12389012231839,1), 
  (69731579,12158509083964,1), (70582079,11005993344589,1), (70868700,5694989717903,0), (72002700,2621614412903,1), (72197039,4769596202614,1), (72292500,11177639640653,0), 
  (72367139,4539093054739,0), (72502200,1267865766653,1), (72569700,1084926760403,0), (72842519,8877006960064,0), (72853200,316582934153,1), (73047539,3617080463239,0), 
  (73143000,8872608161903,0), (73630919,12479364844189,0), (73687619,12402530461564,1), (73703700,12023716497278,0), (73993500,6567576683153,0), (74089919,7186650542314,0), 
  (74222100,10618744929278,1), (74481419,11326849104814,1), (74664479,5473917795589,0), (74844000,4262545204403,0), (75072600,8313713450528,0), (75620700,6828248719778,0), 
  (76471200,4523217241028,1), (76619639,12788679399739,0), (77300039,11866666808239,1), (77470139,11636163660364,0), (77883419,6716786147314,1), (77940119,6639951764689,0), 
  (78172200,13925319325403,0), (78790619,5487436025314,1), (79087079,13493000992714,1), (80156700,8546912541653,0), (81358200,5290598230403,1), (81722639,5873584963489,1), 
  (81744419,10826173929814,0), (81857700,3936849584153,1), (81925200,3753910577903,1), (82135919,954207450439,1), (82192619,877373067814,0), (82198019,10211498868814,0), 
  (82208700,2985566751653,0), (82498500,11541591979403,0), (82986419,13813856752939,0), (83043119,13737022370314,1), (83339579,7730422295839,1), (83577600,13287728746778,1), 
  (84199500,6931529021903,1), (85278600,8677665789278,0), (85805039,341509414489,0), (85826700,7192201058528,0), (86129100,6372634310528,1), (86450519,4448920171939,1), 
  (86825639,12970655569114,0), (86979600,4067602831778,1), (87301019,3296404432564,1), (87421979,2198346746839,1), (89012700,12569645005403,1), (89302500,7113505191278,0), 
  (90153000,4808473712528,1), (90430200,8727925874153,1), (90713700,7959582047903,1), (90908039,7438580020114,1), (91078139,7208076872239,1), (91491419,2288699359189,1), 
  (91564200,5654550569153,0), (91844579,10217429943964,0), (91854000,198410755028,0), (92524979,9295417352464,1), (92695079,9064914204589,0), (92933100,1944547522403,0), 
  (93555000,9600512839403,1), (94331700,12166216354778,1), (94480139,2598013914739,0), (94634100,11346649606778,0), (95182200,9861184876028,1), (95330639,1445498175364,1), 
  (95743919,10538285704189,1), (95800619,10461451321564,0), (95806019,5783412080689,1), (96032700,7556153397278,1), (96594419,9385769964814,1), (96947579,3302335507714,1), 
  (98368200,1226463781028,1), (98867700,13884880176653,0), (98935200,13701941170403,1), (99218700,12933597344153,0), (99413039,9925587668239,1), (99604919,635508444814,1), 
  (99785700,11396909691653,1), (100053119,4698872624689,0), (100069200,10628565865403,0), (100359000,5172426051278,1), (100455419,13495157747314,0), (100587600,9223594297403,0), 
  (100903619,3546356885314,1), (101880479,10629909261214,1), (102050579,10399406113339,1), (103139100,2308499861153,0), (103835639,3932505823489,0), (104686139,2779990084114,0), 
  (104707919,7732579050439,0), (105099419,11872777612939,1), (105156119,11795943230314,0), (105452579,5789343155839,0), (106132979,4867330564339,0), (106303079,4636827416464,0), 
  (106589700,6968822903528,0), (106873200,6200479077278,1), (107163000,744339263153,1), (107372700,4846730431028,1), (107440200,4663791424778,0), (108013500,12451472826278,1), 
  (108223200,2541698952278,1), (108290700,2358759946028,1), (108768539,11260079576989,1), (108864000,10146441347528,0), (108960419,1970000353564,1), (109073700,236667473528,1), 
  (109408619,6033364533439,0), (109414019,1355325292564,1), (109424700,13297549682903,0), (109714500,7841409868778,0), (109810919,817484614189,0), (109943100,11892578114903,1), 
  (110202419,4957683176689,0), (110555579,12886413761464,0), (110565000,5536378390028,0), (111341700,8102081905403,1), (112340639,6419513471614,1), (113021039,5497500880114,0), 
  (113042700,3492018947903,1), (113191139,5266997732239,0), (113604419,347620219189,0), (113893200,1186987469153,1), (114511619,13130435139064,1), (114637979,7354338212464,0), 
  (115877700,9820745727278,1), (115945200,9637806721028,1), (116228700,8869462894778,1), (116728200,7515714248528,1), (116795700,7332775242278,1), (117273539,13747087225114,0), 
  (117578700,5210682769778,1), (117646200,5027743763528,0), (117856919,8597206564189,1), (117919019,3842332940689,0), (117929700,4259399937278,0), (118219500,12815425165028,0), 
  (118315919,3304492262314,1), (118448100,2854428369278,0), (118764119,7367856442189,0), (119060579,1361256367714,1), (119298600,549396890528,0), (119920500,8205362207528,0), 
  (120149100,12256530453653,1), (120697200,10771065722903,1), (121526039,7984508528239,1), (121696139,7754005380364,1), (121850100,7646467496153,1), (122376539,6831992788864,0), 
  (122959919,1682112127939,1), (123313079,9610842712714,0), (124733700,13843478191028,0), (125023500,8387338376903,1), (125300700,12306790538528,1), (125778539,2221929831364,1), 
  (125874000,6082306898153,0), (126083700,10184698066028,0), (126434700,9233415233528,0), (126629039,1069414091989,0), (126799139,838910944114,0), (126820919,5791499910439,0), 
  (126934200,7879666587278,1), (127269119,9854864090314,0), (127274519,5176824849439,1), (127575000,1472243940653,1), (127671419,4638984171064,0), (127803600,5523412186778,0), 
  (128416079,2695748276464,1), (129202200,1732915977278,1), (129504600,913349229278,0), (130052700,13440049540403,1), (130201139,10241013028489,0), (130881539,9319000436989,0), 
  (131051639,9088497289114,0), (131464919,4169119776064,1), (131521619,4092285393439,0), (131527019,13426411194439,0), (131753700,8829986582903,1), (131923919,12888570516064,1), 
  (132315419,3016604036689,0), (133738200,3451579799153,1), (133805700,3268640792903,1), (134379000,11056322194403,0), (134588700,1146548320403,1), (134939700,195265487903,1), 
  (135304139,3325918592239,0), (135325919,8278507558564,0), (135439200,12853681883528,0), (135717419,12418706121064,0), (135774119,12341871738439,0), (135779519,7663832497564,1), 
  (135790200,11902399051028,1), (136080000,6446259236903,1), (136176419,7125991819189,1), (136308600,10497427483028,0), (136567919,11266190381689,1), (136750979,5413259072464,0), 
  (136930500,4141227758153,0), (137771579,4030240185214,0), (137781000,1836196279403,1), (138009600,5887364525528,1), (138860100,3582333046778,0), (139408200,2096868316028,1), 
  (139556639,11575504937239,1), (140428919,1363413122314,1), (140820419,5503611684814,1), (140882519,748738061314,0), (141173579,13432342269589,0), (141853979,12510329678089,1), 
  (142310700,8242656089153,0), (142594200,7474312262903,0), (143093700,6120563616653,0), (143444700,5169280784153,1), (143809139,5812926240364,0), (143944200,3815532137903,0), 
  (144011700,3632593131653,0), (144295200,2864249305403,0), (144489539,4890913648864,0), (144681419,9612999467314,1), (145072919,13753198029814,0), (145129619,13676363647189,0), 
  (145135019,8998324406314,0), (145435500,9115243054403,1), (145531919,8460483727939,0), (145923419,12600682290439,0), (146276579,6517247833339,1), (146286000,6810211575653,0), 
  (147136500,4505180096903,0), (147365100,8556348343028,0), (147913200,7070883612278,1), (148215600,6251316864278,0), (148763700,4765852133528,0), (148933919,3850420770439,1), 
  (149382119,7913784950314,0), (149387519,3235745709439,0), (150232619,6761269210939,0), (151598700,11094578912903,0), (151666200,10911639906653,1), (152239500,4687156266278,1), 
  (152516700,8606608427903,1), (152800200,7838264601653,0), (152994539,7377921296989,0), (153186419,12100007115439,0), (153367200,6301576949153,0), (153577919,2228040636064,0), 
  (153640019,11485332054439,0), (153940500,77093308778,1), (154036919,10947491376064,0), (154428419,1075524896689,0), (154485119,998690514064,1), (154781579,9004255481464,0), 
  (155870100,13530363639278,1), (157268700,9739867429778,1), (158119200,7434835951028,0), (158267639,232323712864,1), (158289419,5184912679189,0), (158421600,6615269203028,1), 
  (158680919,9325111241689,0), (160744500,9661171562528,0), (160954200,13763562730403,0), (161021700,13580623724153,1), (161305200,12812279897903,1), (161499539,9864928945114,1), 
  (161595000,7356140083778,0), (161669639,9634425797239,0), (161872200,11275592245403,1), (162145019,13972339702564,0), (162445500,5051108605028,1), (162655200,9153499772903,1), 
  (162933419,3562532544814,1), (162995519,12819823963189,1), (163006200,8202216940403,0), (163286579,11491263129589,1), (163296000,2746077126278,1), (163392419,12281983284814,0), 
  (163524600,6797245372403,1), (163783919,2410016805439,1), (165225600,2187182414903,1), (166602539,2949834508864,0), (166624200,12408851247278,0), (166772639,2719331360989,1), 
  (166926600,11589284499278,0), (167185919,11812118889814,1), (167242619,11735284507189,1), (167644919,6519404587939,0), (168036419,10659603150439,1), (168093119,10582768767814,0), 
  (168219479,4806671841214,0), (168389579,4576168693339,1), (169810200,3774130152278,1), (170377200,2237442499778,1), (170660700,1469098673528,0), (170855039,11199420853864,1), 
  (171227700,13944576062903,1), (171495119,5972705810314,0), (171500519,1294666569439,0), (171801000,7720092422528,0), (172029600,11771260668653,1), (172345619,4820190070939,0), 
  (172642079,12825755038339,1), (172651500,5415060943778,1), (172880100,9466229189903,0), (173322479,11903742446839,1), (173492579,11673239298964,1), (173502000,3110029465028,0), 
  (174581100,4856166232403,1), (175129200,3370701501653,1), (175277639,5206339009114,1), (175431600,2551134753653,1), (175753019,9544252914439,0), (176724479,7293679489339,0), 
  (176894579,7063176341464,1), (177574979,6141163749964,0), (178031700,9516489274778,0), (178315200,8748145448528,0), (179165700,6443113969778,1), (179360039,13686428501989,1), 
  (179455500,986974155653,0), (179530139,13455925354114,0), (179665200,5089365323528,1), (180016200,4138082491028,1), (180306000,12694107718778,0), (180793919,7384032101689,1), 
  (180856019,2629158478189,0), (180866700,1833051012278,1), (181156500,10389076240028,1), (181997579,148081905214,1), (182235600,12135213007403,1), (182783700,10649748276653,1), 
  (182857500,5779013282528,0), (183086100,9830181528653,1), (184463039,6771334065739,1), (185046419,1621453404814,1), (185103119,1544619022189,1), (185108519,10878744823189,1), 
  (185896919,468937665439,1), (186079979,8628171398089,1), (187319700,12368412098528,0), (187387200,12185473092278,1), (187670700,11417129266028,0), (188170200,10063380619778,1), 
  (188237700,9880441613528,1), (189020700,7758349141028,1), (189088200,7575410134778,1), (189298919,9871039749814,0), (189355619,9794205367189,0), (189371700,6807066308528,1), 
  (189890100,5402094740528,0), (190206119,8641689627814,0), (190332479,2865592701214,0), (190512000,13058060057528,0), (190740600,3097063261778,1), (191353079,1482573813964,0), 
  (192139200,13318732094153,1), (192441600,12499165346153,1), (192968039,9258341713864,1), (194010419,12827911792939,0), (194142600,7889102388653,0), (194401919,2955945313564,1), 
  (194464019,12213236731939,0), (194755079,10884675898339,0), (195605579,9732160158964,0), (195892200,3147323346653,1), (196465500,10935004748153,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 2342124985432, [
  (1299359,13750599687941,0), (7729139,1827521070491,1), (10410120,24987239502457,0), (11941020,15706454864332,0), (13471920,6425670226207,0), (13852739,8487848869616,0), 
  (16533720,13085998025332,0), (18064620,3805213387207,1), (19976339,15148176668741,1), (21201059,16480242228566,1), (24262859,7199457590441,0), (26025300,21122065664932,0), 
  (27324659,23140570027691,0), (29087100,2560496388682,0), (30618000,18501608825932,1), (32148900,9220824187807,0), (39878039,17877819209366,0), (42559020,6644041629457,1), 
  (42939839,8597034571241,0), (47151720,4023584790457,1), (48682620,19964697227707,0), (52125239,5976577732241,1), (53349959,7308643292066,0), (55112400,21340437068182,0), 
  (56411759,23249755729316,0), (58248839,12636905531366,0), (59705100,18719980229182,1), (61236000,9439195591057,0), (62535359,4688186453066,1), (64297800,16099523390182,0), 
  (72026939,8706220272866,1), (74707920,13522740831832,0), (75088739,24647332710116,1), (76238820,4241956193707,0), (79300620,10902283992832,0), (81212339,6085763433866,0), 
  (82362420,17562611791957,0), (84274139,22026875871116,0), (87261300,2997239195182,1), (87335939,12746091232991,0), (88792200,18938351632432,1), (90323100,9657566994307,0), 
  (90397739,3465306594866,0), (91622459,4797372154691,1), (93384900,16317894793432,0), (96446700,22978222592557,1), (97746059,11457699953816,0), (108387720,11120655396082,1), 
  (111449520,17780983195207,1), (112980420,8500198557082,0), (116423039,12855276934616,0), (119484839,3574492296491,1), (120709559,4906557856316,0), (120941100,595153759432,1), 
  (125533800,23196593995807,0), (126833159,11566885655441,1), (127064700,13915809357682,0), (129894959,2286101017316,1), (136324739,15584919475241,0), (139386539,6304134837116,1), 
  (142448339,22245247274366,0), (145129320,15378897759457,0), (151559100,16754637599932,1), (153090000,7473852961807,0), (154620900,23414965399057,1), (157682700,4853396122807,0), 
  (158982059,2395286718941,0), (162043859,18336399156191,1), (165105659,9055614518066,0), (172685520,24878053800832,0), (177278220,22257596961832,0), (180720839,19733976136991,0), 
  (181945559,21066041696816,1), (183708000,23633336802307,1), (186769800,5071767526057,1), (188069159,2504472420566,1), (189831600,11732095325182,1), (191362500,2451310687057,1), 
  (200622539,22463618677616,0), (206365320,22475968365082,0), (206746139,3902049401366,1), (210958020,19855511526082,0), (212869739,10562377200491,1), (215856900,5290138929307,0), 
  (215931539,1281592562366,0), (217387800,21231251366557,1), (218993339,17222704999616,1), (220218059,18554770559441,0), (220449600,2669682090307,1), (221980500,18610794527557,1), 
  (223279859,9273985921316,1), (226341659,25215098358566,0), (229403459,15934313720441,0), (238514220,4132770492082,0), (238895039,19952347540241,0), (240045120,20073882929332,1), 
  (241956839,10671562902116,0), (245018639,1390778263991,1), (249305159,18663956261066,0), (249536700,2888053493557,1), (251142239,8051106063116,0), (252366959,9383171622941,1), 
  (252598500,9548381292682,0), (255428759,102386984816,0), (257191200,6927924453682,0), (261552359,6762714783941,1), (264920339,4120420804616,0), (267982139,20061533241866,1), 
  (271043939,10780748603741,0), (272194020,1730685056332,1), (273724920,17671797493582,1), (280154700,19047537334057,1), (281454059,9492357324566,1), (283216500,485968057807,0), 
  (287577659,16152685123691,1), (287809200,23087408294182,0), (290639459,6871900485566,0), (299750220,11229841097707,1), (300131039,10889934305366,1), (301281120,1949056459582,1), 
  (302812020,17890168896832,1), (304342920,8609384258707,1), (312303600,704339461057,1), (313602959,320758388066,0), (313834500,16645451898307,0), (315440039,14929805265491,0), 
  (318427200,14024995059307,0), (319726559,6981086187191,1), (329218139,10999120006991,1), (332279939,1718335368866,1), (333430020,8827755661957,0), (334960920,24768868099207,0), 
  (336491820,15488083461082,0), (338403539,8378663167991,1), (341465339,24319775605241,1), (342690059,429944089691,1), (344527139,15038990967116,0), (353637900,2342124985432,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 12141639915637, [
  (879660,11452903442212,0), (2347499,15019557067631,0), (3941460,18113231241337,1), (8189219,18771039126956,1), (8471099,21679884866756,0), (8675219,17698246280831,0), 
  (11251019,9490254488831,0), (12373679,202190803931,1), (14555700,7573171511137,0), (14798819,24358574079956,0), (16086600,23514283948387,0), (16125480,13590170223862,0), 
  (17617500,14233499310262,1), (17656380,4309385585737,1), (18497279,6862518603056,0), (19148400,4952714672137,0), (20679300,20893827109387,0), (20718180,10969713384862,1), 
  (20922419,5797004803706,0), (21559079,22803631040306,1), (22210200,11613042471262,0), (22963500,24261252796012,1), (23498219,22810910087081,1), (24620879,13522846402181,0), 
  (27046019,12457332602831,0), (27556200,21640795957012,0), (27682679,4242061764056,0), (28372799,24409527407381,0), (29966760,11671274845462,1), (30618000,3079226680762,1), 
  (31497660,2390490207337,0), (33028560,18331602644587,1), (34496399,5847958131131,1), (37621260,15711145805587,0), (40824119,8526647344331,0), (43399919,318655552331,0), 
  (43681799,3227501292131,0), (44522579,16252488942806,0), (46704600,14451870713512,0), (46947719,15186975143456,0), (48235500,5171086075387,0), (48274380,20468869426237,0), 
  (49766400,21112198512637,1), (49805280,11188084788112,0), (50009519,5906190505331,0), (51336180,1907300149987,0), (52828200,2550629236387,1), (52867080,17848412587237,1), 
  (54359100,18491741673637,0), (54397980,8567627949112,0), (55112400,5918054923012,1), (56769779,4351247465681,0), (58174200,12578382722137,1), (59831579,20292359902931,0), 
  (61236000,19238710521262,1), (62115660,18549974047837,1), (63646560,9269189409712,1), (66645299,21898256270006,0), (66708360,15929517208837,1), (68239260,6648732570712,1), 
  (69425219,9708625892081,0), (69707099,12617471631881,1), (72487019,427841253956,0), (72768899,3336686993756,0), (75548819,16368953691206,1), (76671479,7080890006306,1), 
  (78610619,7088169053081,0), (78853500,21330569915887,1), (78892380,11406456191362,1), (79096619,6015376206956,0), (79733279,23022002443556,0), (80423280,2125671553237,0), 
  (81672419,23029281490331,0), (81915300,2769000639637,1), (81954180,18066783990487,0), (82158419,21956488644206,0), (82795079,13741217805431,1), (83446200,18710113076887,1), 
  (83485080,8785999352362,0), (84734219,13748496852206,1), (85856879,4460433167306,0), (86546880,15446327151487,1), (88282019,3394919367956,1), (88918679,20401545604556,0), 
  (91343819,19336031805206,0), (91854000,10176297286387,0), (94264560,206776174837,1), (95795460,16147888612087,0), (98794199,12726657333506,1), (101574119,537026955581,0), 
  (101855999,3445872695381,0), (104635919,16478139392831,1), (105121919,15405346546706,1), (107979599,10106200494506,0), (108820379,23131188145181,1), (111002400,2987372042887,0), 
  (111245519,22065674345831,1), (111882179,13850403507056,0), (112533300,18928484480137,0), (114064200,9647699842012,0), (114307319,12784889707706,1), (114943979,4569618868931,0), 
  (115595100,366915203887,1), (115633980,15664698554737,0), (116883119,4576897915706,1), (117126000,16308027641137,0), (118656900,7027243003012,0), (118695780,22325026353862,1), 
  (119944919,20518010352956,1), (120187800,22968355440262,1), (122472000,1113884051512,0), (124002900,17054996488762,0), (124819499,22116627673256,1), (125533800,7774211850637,0), 
  (126413460,7085475377212,0), (128595600,14434539649762,1), (130943099,3555058397006,0), (132537060,20406130975462,0), (134004899,19496170834256,0), (136784819,7306540456331,0), 
  (137066699,10215386196131,0), (140128499,934601558006,1), (140969279,13959589208681,0), (142908419,13966868255456,1), (144031079,4678804570556,0), (146213100,16526399044387,1), 
  (146251980,6602285319862,0), (146456219,3613290771206,1), (147092879,20619917007806,1), (147782880,22543397757112,0), (149032019,20627196054581,1), (149313780,13262613118987,1), 
  (149518019,19554403208456,0), (150154679,11339132369681,0), (150844680,3981828480862,1), (151559100,1332255454762,1), (152093819,11346411416456,0), (152336700,4625157567262,0), 
  (153090000,17273367892012,1), (153216479,2058347731556,1), (155641619,992833932206,1), (156151800,23933695691137,0), (156278279,17999460168806,1), (156968399,12945028736756,0), 
  (157682700,14652911053012,1), (158562360,13964174579587,1), (160030199,3664244098631,0), (160093260,4683389941462,0), (161624160,20624502378712,0), (166153799,10324571897756,0), 
  (168933719,23356838595206,0), (175057319,4795269318956,1), (175300200,16744770447637,0), (175339080,6820656723112,0), (175543319,3722476472831,1), (176179979,20729102709431,0), 
  (176831100,7463985809512,1), (176869980,22761769160362,0), (178119119,20736381756206,1), (178362000,23405098246762,0), (178605119,19663588910081,0), (179892900,14124313608637,1), 
  (179931780,4200199884112,0), (181423800,4843528970512,1), (181462680,20141312321362,0), (181666919,10382804271956,1), (182954700,20784641407762,0), (182993580,10860527683237,0), 
  (183708000,8210954657137,1), (184242719,2174812479956,1), (184485600,11503856769637,1), (186769800,14871282456262,0), (188300700,5590497818137,0), (188427179,8827861232306,1), 
  (189831600,21531610255387,0), (190711260,20842873781962,1), (191362500,12250825617262,1), (192179099,19714542237506,0), (192242160,11562089143837,1), (195303960,18222416942962,1), 
  (196834860,8941632304837,1), (198020819,23466024296831,1), (198365760,24882744742087,0), (201082619,14185239658706,0), (201364499,17094085398506,0), (201568619,13112446812581,1), 
  (204144419,4904455020581,1), (205267079,20838288411056,0), (207206219,20845567457831,1), (208328879,11557503772931,0), (208980000,14342685011887,0), (210268019,11564782819706,1), 
  (210549780,20359683724612,0), (212041800,21003012811012,1), (213329819,2283998181581,1), (213572700,11722228172887,1), (213815819,1211205335456,0), (214452479,18217831572056,1), 
  (215103600,2441443534762,0), (215856900,15089653859512,1), (216634500,18382555972012,1), (216877619,17152317772706,1), (218918700,21749981658637,1), (220449600,12469197020512,0), 
  (220576079,24878159371181,0), (223511400,19129524819637,1), (224327999,10542943301006,1), (224391060,18440788346212,0), (225042300,9848740181512,0), (225921960,9160003708087,0), 
  (227452860,25101116145337,1), (228983760,15820331507212,0), (230169719,14294425360331,1), (230514660,6539546869087,1), (233231519,5013640722206,0), (236293319,20954753159456,0), 
  (237415979,11666689474556,0), (239355119,11673968521331,1), (240477779,2385904836431,0), (241128900,21221384214262,1), (242416919,2393183883206,1), (242659800,11940599576137,0), 
  (244190700,2659814938012,1), (244229580,17957598288862,0), (245478719,18334296320456,0), (245760480,8676813650737,0), (245964719,17261503474331,0), (246601379,9046232635556,0), 
  (248783400,39358099012,0), (249026519,7980718836206,0), (252724979,15706560434681,1), (253415099,10652129002631,0), (254129400,10067111584762,1), (255009060,9378375111337,0), 
  (256539960,97590473212,0), (257191200,16727439383887,0), (258070860,16038702910462,1), (259538699,17312456801756,1), (261132660,22699030709587,1), (262318619,5122826423831,1), 
  (262663560,13418246071462,1), (265380419,21063938861081,0), (265662299,23972784600881,1), (265866419,19991146014956,1), (268442219,11783154222956,1), (268724099,14691999962756,1), 
  (269564879,2495090538056,0), (271504019,2502369584831,1), (271746900,12158970979387,0), (271785780,2234857254862,0), (272626679,18436202975306,1), (273277800,2878186341262,0), 
  (274565819,18443482022081,0), (275051819,17370689175956,0), (275688479,9155418337181,0), (277909380,15555512853112,1), (279401400,16198841939512,1), (279440280,6274728214987,0), 
  (280689419,25103809821206,1), (280932300,6918057301387,1), (281812079,15815746136306,1), (284237219,14750232336956,0), (284747400,1004698349887,0), (286278300,16945810787137,0), 
  (287157960,16257074313712,1), (287809200,7665026149012,0), (288625799,17421642503381,0), (291687599,8140857865256,0), (291750660,13636617474712,1), (294467519,21173124562706,0), 
  (294749399,24081970302506,1), (294812460,20296945273837,0), (298015319,10819547078456,0), (300591119,2611555286456,0), (300872999,5520401026256,0), (301077119,1538762440331,0), 
  (303652919,18552667723706,0), (303934680,9113556457237,1), (305465580,25054668894487,1), (306957600,476100905512,0), (306996480,15773884256362,0), (307200719,8199090239456,0), 
  (308488500,16417213342762,1), (310262519,24140202676706,0), (312838319,15932210884706,1), (313081200,13796756503762,1), (313960979,6644147199806,0), (316386119,5578633400456,0), 
  (317712899,17530828205006,1), (320837760,13854988877962,0), (321489000,5262940713262,1), (322368660,4574204239837,0), (323899560,20515316677087,1), (325430460,11234532038962,1), 
  (326616419,12001525626206,1), (326898299,14910371366006,1), (326961360,1953747400837,1), (329960099,5629586727881,1), (332740019,18661853425331,1), (333021899,21570699165131,0), 
  (333862679,9373789740431,1), (336044700,694472308762,0), (336083580,15992255659612,1), (336924479,93005102306,1), (337575600,16635584746012,1), (338863619,100284149081,1), 
  (339145380,22652583458737,0), (339986279,16034117539556,0), (341925419,16041396586331,0), (342168300,14015127907012,1), (344452500,17382553593637,1), (344987219,6760611948206,0), 
  (345473219,5687819102081,1), (346109879,22694445338681,1), (347514300,24042881392762,1), (351455760,4792575643087,1), (352923599,24300341705756,0), (353637900,12141639915637,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 3072432903772, [
  (2177399,13802985716636,1), (11941020,16436762782672,1), (14730779,8540234898311,1), (20854379,15200562697436,0), (23916179,5919778059311,1), (24494400,5911261146022,0), 
  (26977979,21860890496561,0), (27556200,12571588945147,1), (29087100,3290804307022,0), (30039779,12580105858436,1), (40449899,11291714579261,0), (46879679,24590533037186,0), 
  (50213520,11414220507922,0), (57289799,23302141758011,0), (58174200,3509175710272,1), (60351599,14021357119886,1), (61236000,10169503509397,1), (66475199,20681684919011,1), 
  (69536999,11400900280886,1), (72598799,2120115642761,0), (75966779,24699718738811,1), (77769720,20913376549297,0), (79300620,11632591911172,0), (80831520,2351807273047,0), 
  (82090379,6138149462561,1), (85152179,22079261899811,0), (87261300,3727547113522,0), (88213979,12798477261686,0), (89438699,14130542821511,1), (91275779,3517692623561,1), 
  (94337579,19458805060811,0), (95562299,20790870620636,0), (96446700,23708530510897,0), (108387720,11850963314422,0), (109918620,2570178676297,1), (111177479,6247335164186,1), 
  (114239279,22188447601436,0), (114511320,25171618912672,0), (117301079,12907662963311,1), (119410200,10606246315897,1), (120941100,1325461677772,0), (121587599,4958943885011,0), 
  (124002900,7985789476897,0), (124649399,20900056322261,1), (125533800,23926901914147,1), (126486479,10287206124311,0), (127711199,11619271684136,1), (128595600,5365332637897,0), 
  (130772999,2338487046011,1), (139005720,2788550079547,1), (140264579,6356520865811,1), (140536620,18729662516797,1), (142067520,9448877878672,1), (143326379,22297633303061,1), 
  (145129320,16109205677797,1), (146660220,6828421039672,1), (152511779,19677176464061,1), (153090000,8204160880147,0), (156151800,14864488679272,1), (157682700,5583704041147,0), 
  (159213600,21524816478397,1), (159860099,2447672747636,1), (160744500,12244031840272,1), (169045499,25049112984011,0), (171154620,9667249281922,0), (174216420,16327577081047,1), 
  (175747320,7046792442922,1), (178537079,3845249728436,0), (181598879,19786362165686,0), (183708000,24363644720647,0), (184660679,10505577527561,1), (185238900,15082860082522,0), 
  (189831600,12462403243522,0), (190784279,17165905326686,0), (191362500,3181618605397,1), (192893400,19122731042647,1), (195070799,9217186248386,0), (198132599,25158298685636,1), 
  (201194399,15877514047511,1), (204562379,13235220068186,0), (206365320,23206276283422,1), (207624179,3954435430061,1), (207896220,13925491645297,1), (210958020,20585819444422,0), 
  (213747779,10614763229186,1), (216809579,1333978591061,1), (217387800,21961559284897,0), (218918700,12680774646772,1), (219871379,17275091028311,1), (220449600,3399990008647,0), 
  (221096099,18607156588136,1), (222933179,7994306390186,0), (223511400,10060317807772,1), (224157899,9326371950011,0), (235452420,23424647686672,0), (236711279,4063621131686,0), 
  (239773079,20004733568936,0), (241576020,11523406209547,1), (243106920,2242621571422,1), (248958479,17384276729936,0), (251067600,19559473849147,1), (252020279,8103492091811,0), 
  (254129400,997904572897,1), (257191200,7658232372022,0), (271921979,10833134632436,0), (280154700,19777845252397,1), (281685600,10497060614272,1), (284169179,24153790230686,1), 
  (285393899,263958715136,1), (287809200,23817716212522,0), (288455699,16205071152386,1), (289340100,14536931574397,0), (291517499,6924286514261,0), (294579299,22865398951511,1), 
  (299750220,11960149016047,0), (301281120,2679364377922,1), (302812020,18620476815172,0), (304070879,1661535695936,1), (304342920,9339692177047,1), (307132679,17602648133186,1), 
  (310194479,8321863495061,0), (312303600,1434647379397,0), (313834500,17375759816647,1), (314480999,373144416761,0), (315365400,8094975178522,1), (316896300,24036087615772,0), 
  (317542799,16314256854011,0), (319379879,5701406656061,0), (319958100,5474518339522,1), (320604599,7033472215886,1), (326728199,13693800015011,0), (329789999,4413015376886,0), 
  (333157979,1770721397561,1), (333430020,9558063580297,1), (336491820,16218391379422,0), (338022720,6937606741297,1), (339281579,8431049196686,0), (345983400,24254459019022,0), 
  (347514300,14973674380897,0), (349045200,5692889742772,1), (351528779,21751704794936,0), (353637900,3072432903772,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 12172731400208, [
  (74639,10923800277079,0), (706320,11405774059058,0), (2237339,24500955618829,0), (2456039,14065922134954,0), (4229820,30140653972808,0), (4740120,37492491215558,0), 
  (4788720,28183976875433,0), (7729139,24026084472079,1), (8360820,37610342449058,0), (9381539,33927321192454,1), (9891839,37603239813829,0), (10110539,27168206329954,0), 
  (12000960,8782890871133,1), (12443220,12352050139808,0), (13531860,30838402599383,1), (15309000,22545373054583,1), (15383639,37128368667079,0), (16015320,21778415713433,1), 
  (17036039,4993110261829,0), (17765039,40270490524954,0), (19538820,40513295627183,1), (20049120,5828637744308,0), (20097720,38556618529808,0), (21186360,15006475863758,1), 
  (21432600,26694429716333,0), (23669820,5946488977808,0), (24690539,18095394456829,0), (25200839,21771313078204,1), (25419539,11336279594329,1), (27703620,32033206134308,0), 
  (29087100,10862502980708,0), (30618000,32918014708958,0), (32345039,31197678651829,0), (33074039,24438563789329,0), (34847820,8849442155933,0), (36495360,25379117518133,0), 
  (36741600,37067071370708,0), (38272500,17086087973333,1), (39999539,2263467721204,0), (40728539,37540847984329,1), (43061220,33097333448558,1), (44149860,9547190782508,1), 
  (46001639,5464515195829,1), (47654039,15365751916204,0), (48164339,19041670537579,0), (50667120,26573921053058,1), (50715720,17265406712933,0), (53581500,27458729627708,1), 
  (53656139,18566799390829,1), (54287820,26691772286558,1), (55308539,28468036111204,1), (55818839,32143954732579,1), (57927960,39900815834258,1), (58321620,10741994317433,1), 
  (61310639,31669083585829,0), (61942320,10859845550933,1), (63473339,3209743801954,0), (63692039,34811205443704,0), (65465820,29594725464683,1), (65582460,24068889098633,0), 
  (65976120,36946562707433,1), (68965139,2734872655204,1), (70617539,12636109375579,0), (71346539,5876994513079,1), (73236960,8236962363008,0), (73679220,11806121631683,0), 
  (74767860,30292474091258,1), (75014100,41980427943833,0), (76545000,21999444546458,0), (76619639,15837156850204,0), (77251320,21232487205308,0), (78272039,25738393570579,1), 
  (78782339,29414312191954,1), (79001039,18979278708079,0), (80774820,39967367119058,1), (81285120,5282709236183,1), (81333720,38010690021683,1), (82422360,14460547355633,1), 
  (84274139,28939441045204,0), (84905820,5400560469683,0), (86436839,480101261329,1), (86655539,32081562903079,1), (90323100,10316574472583,1), (94091339,13582385456329,0), 
  (94310039,3147351972454,1), (96200460,2777677281758,1), (96642720,6346836550433,1), (97731360,24833189010008,1), (97977600,36521142862583,1), (99508500,16540159465208,0), 
  (99583139,13107514309579,1), (101745839,26684669651329,0), (101964539,16249636167454,1), (103738320,34508082037808,1), (103854960,28982245671758,1), (104248620,41859919280558,0), 
  (104297220,32551404940433,0), (107163000,708232729583,0), (107237639,26209798504579,1), (109400339,39786953846329,1), (109619039,29351920362454,0), (111392820,18676155302183,0), 
  (111509460,13150318936133,1), (111903120,26027992544933,1), (113040360,35205830664383,1), (114817500,26912801119583,1), (114892139,39312082699579,1), (117273539,417709431829,1), 
  (119047320,2844228566558,1), (120694860,19373903928758,0), (122546639,10377871768954,0), (123178320,10313917042808,1), (124199039,20279108489329,0), (124709339,23955027110704,0), 
  (124928039,13519993626829,1), (126701820,29048796956558,0), (127212120,36400634199308,1), (127260720,27092119859183,1), (128595600,15229931045708,0), (130126500,37285442773958,1), 
  (130201139,23480155963954,0), (131853539,33381392684329,0), (132363839,37057311305704,0), (132582539,26622277821829,1), (134356320,13216870220933,0), (134915220,11260193123558,1), 
  (137781000,21453516038333,1), (138487320,20686558697183,0), (139508039,4447181753704,0), (140018339,8123100375079,0), (140237039,39724562016829,1), (142010820,39421438610933,0), 
  (142127460,33895602244883,1), (142521120,4736780728058,1), (143658360,13914618847508,0), (143904600,25602572700083,0), (145510139,7648229228329,1), (147672839,21225384570079,1), 
  (147891539,10790351086204,1), (150224220,21632834777933,0), (151559100,9770645964458,0), (153164639,20750513423329,0), (155327339,34327668765079,1), (155546039,23892635281204,1), 
  (157319820,7757585139683,1), (157878720,5800908042308,1), (159213600,35975214354458,1), (160744500,15994230957083,1), (160819139,33852797618329,0), (162471539,1717539213079,1), 
  (162981839,5393457834454,1), (164974320,33962153529683,0), (165484620,41313990772433,0), (165533220,32005476432308,1), (166621860,8455333766258,1), (168399000,162304221458,0), 
  (168473639,4918586687704,1), (169105320,41431842005933,1), (170126039,14819823408079,1), (170636339,18495742029454,1), (170855039,8060708545579,0), (172628820,18130226794058,1), 
  (172745460,12604390428008,1), (173139120,25482064036808,0), (173187720,16173549696683,0), (174276360,34659902156258,0), (176053500,26366872611458,0), (176759820,25599915270308,1), 
  (177780539,27922107603079,0), (178290839,31598026224454,0), (178509539,21162992740579,0), (180283320,2298300058433,0), (183708000,10534945875833,0), (185945339,2663815293829,0), 
  (188448120,35854705691183,1), (188496720,26546191351058,1), (191362500,36739514265833,0), (191437139,2188944147079,0), (193818539,5331066004954,1), (195592320,12670941712808,1), 
  (195708960,7145105346758,0), (199017000,20907587530208,1), (199091639,15291228342079,1), (200744039,25192465062454,0), (201473039,18433350199954,0), (205140600,25056644191958,0), 
  (206671500,5075660794583,1), (206746139,28393512537079,0), (208908839,41970667878829,0), (209127539,31535634394954,0), (210901320,23043583367183,0), (214400639,41495796732079,0), 
  (216053039,9360538326829,1), (216782039,2601423464329,0), (218555820,7211656631558,1), (219066120,14563493874308,0), (219114720,5254979534183,0), (220449600,35429285846333,1), 
  (222686820,14681345107808,1), (223707539,22462822521829,1), (224217839,26138741143204,1), (224436539,15703707659329,1), (226326960,27890388655508,0), (226720620,40768062264308,1), 
  (229635000,41652870838958,0), (230341320,40885913497808,0), (232091039,28805991854329,0), (233864820,17584298285933,0), (234375120,24936135528683,1), (235512360,34113973648133,1), 
  (235758600,3765432375083,1), (237289500,25820944103333,0), (237364139,38766154191454,1), (239016539,6630895786204,1), (239526839,10306814407579,1), (239745539,41908276049329,1), 
  (241519320,1752371550308,0), (242078220,41832189578558,1), (243166860,18282046912508,1), (245018639,9831943260829,0), (246671039,19733179981204,0), (247181339,23409098602579,0), 
  (247400039,12974065118704,1), (249173820,27956939940308,0), (249684120,35308777183058,1), (252673139,22934227455829,0), (253304820,35426628416558,0), (254835839,36511382797579,1), 
  (255054539,26076349313704,0), (256828320,12125013204683,0), (257387220,10168336107308,0), (258475860,28654688566883,1), (260327639,36036511650829,0), (260959320,19594701680933,0), 
  (262490339,7577171866954,0), (262709039,39178633508704,1), (264599460,32803745228633,0), (264993120,3644923711808,0), (266130360,12822761831258,1), (266376600,24510715683833,1), 
  (267982139,7102300720204,1), (268613820,3762774945308,0), (269634539,17003537440579,1), (272137320,22497654859058,1), (273784860,39027330221258,0), (274031100,8678788948208,0), 
  (275636639,20204584915204,0), (277289039,30105821635579,0), (277799339,33781740256954,0), (278018039,23346706773079,1), (279791820,6665728123433,1), (280302120,14017565366183,1), 
  (281439360,23195403485633,1), (283291139,33306869110204,1), (283922820,14135416599683,0), (284943539,1171610704954,1), (285453839,4847529326329,1), (285672539,36448990968079,1), 
  (287446320,32870296513433,0), (287562960,27344460147383,1), (287956620,40222133756183,1), (288005220,30913619416058,0), (289093860,7363476750008,1), (289340100,19051430602583,0), 
  (290871000,41106942330833,1), (291577320,40339984989683,0), (292598039,14273894899954,1), (293327039,7514780037454,0), (295659720,15081692680433,1), (296748360,33568045140008,1), 
  (298525500,25275015595208,0), (298600139,17474942374579,0), (300252539,27376179094954,1), (300762839,31052097716329,0), (300981539,20617064232454,1), (302755320,1206443042183,0), 
  (303265620,8558280284933,1), (304649100,29424072256958,1), (306254639,30577226569579,0), (307907039,40478463289954,0), (308417339,2117886785704,0), (308636039,33719348427454,0), 
  (310409820,27411011432183,1), (312057360,1904191668758,0), (312303600,13592145521333,0), (313834500,35647657249583,0), (313909139,1643015638954,1), (314540820,34880699908433,1), 
  (316071839,15220170980704,1), (316290539,4785137496829,0), (318064320,11579084696558,1), (318623220,9622407599183,0), (319711860,28108760058758,1), (323216039,24646536554329,1), 
  (323726339,28322455175704,0), (323945039,17887421691829,1), (325718820,37783653086558,1), (326229120,3098995203683,1), (327366360,12276833323133,0), (329218139,27847584028954,1), 
  (330870539,37748820749329,1), (331599539,30989705886829,0), (336798000,30188372168333,0), (336872639,40949868223954,0), (337504320,29421414827183,1), (339035339,12490528440079,0), 
  (339254039,2055494956204,1), (341144460,593963249258,1), (341538120,13471636858058,0), (342921600,34337428830083,1), (344452500,14356445432708,1), (344527139,12015657293329,0), 
  (345158820,13589488091558,0), (346689839,25592812635079,1), (346908539,15157779151204,1), (352813320,39794056481558,0), (353834039,35019178208704,0), (354563039,28260063346204,1), 
  (356336820,16492441269683,0), (356453460,10966604903633,0), (357984360,33022116631883,1), (359761500,24729087087083,0), (361488539,6084967278079,0), (362217539,41362347541204,0), 
  (363991320,660514534058,0), (365638860,17190189896258,1), (365885100,28878143748833,1), (367416000,8897160351458,0), (367490639,9286014752704,0), (369653339,22863170094454,1), 
  (369872039,12428136610579,1), (371762460,21339246558008,1), (373293360,1358263160633,0), (375145139,22388298947704,0), (375776820,34334771400308,0), (376797539,32289535668079,0), 
  (377307839,35965454289454,1), (377526539,25530420805579,0), (379416960,5507319822383,0), (379810620,18384993431183,1), (379859220,9076479091058,0), (381194100,39250785403208,1), 
  (384452039,3355324737454,1), (384962339,7031243358829,0), (385181039,38632705000579,0), (386954820,37237724578433,0), (387465120,2553066695558,1), (387513720,35281047481058,1), 
  (390379500,3437875270208,0), (390454139,6556372212079,0), (392616839,20133527553829,1), (392835539,9698494069954,0), (394609320,21405797842808,0), (394725960,15879961476758,1), 
  (396256860,37935473205008,1), (398034000,29642443660208,0), (398740320,28875486319058,0), (400271339,33235811748829,0), (400490039,22800778264954,1), (402263820,5573871107183,0), 
  (402822720,3617194009808,0), (404157600,33791500321958,0), (405763139,32760940602079,1), (407415539,625682196829,0), (407925839,4301600818204,1), (408144539,35903062459954,1), 
  (409918320,31778439497183,0), (410034960,26252603131133,0), (410428620,39130276739933,1), (411565860,6271619733758,1), (413417639,3826729671454,1), (415070039,13727966391829,0), 
  (415799039,6968851529329,0), (417572820,15946512761558,1), (417689460,10420676395508,0), (419220360,32476188123758,0), (421703820,23416201237808,0), (423453539,20071135724329,0), 
  (425227320,114586025933,1), (428652000,8351231843333,1), (428726639,30031298061454,0), (430379039,39932534781829,0), (430889339,1571958277579,0), (431108039,33173419919329,1), 
  (432881820,26319154415933,0), (432998460,20793318049883,0), (433440720,24362477318558,0), (434529360,812334652508,0), (434775600,12500288505083,1), (436306500,34555800233333,1), 
  (437012820,33788842892183,0), (438033539,10998323851204,1), (438543839,14674242472579,1), (438762539,4239208988704,1), (440536320,10487227680308,0), (441046620,17839064923058,0), 
  (442183860,27016903042508,0), (443961000,18723873497708,0), (444035639,14199371325829,0), (444667320,17956916156558,1), (445688039,24100608046204,1), (446198339,27776526667579,0), 
  (448190820,36691796070308,0), (448307460,31165959704258,1), (448701120,2007138187433,1), (453342539,37202892241204,0), (453852839,40878810862579,1), (454071539,30443777378704,0), 
  (455845320,20859869334683,0), (456355620,28211706577433,1), (459344639,40403939715829,0), (459976320,28329557810933,0), (461507339,11944599931954,1), (461726039,1509566448079,1), 
  (464010120,12379779841808,0), (465393600,33245571813833,1), (466999139,11469728785204,0), (468651539,21370965505579,0), (469380539,14611850643079,0), (471154320,31232510989058,1), 
  (471270960,25706674623008,1), (473048100,17413645078208,0), (474653639,24572012980204,0), (476816339,38149168321954,0), (479319120,22752421496183,0), (479367720,13443907156058,0), 
  (480456360,31930259615633,0), (480702600,1581718342583,1), (482308139,37674297175204,1), (482939820,22870272729683,0), (484470839,9214957391329,1), (486579960,36079316277383,1), 
  (486973620,6920494760558,1), (488357100,27786286732583,1), (491615039,18641322964954,0), (492125339,22317241586329,1), (494234460,20247389541758,1), (494676720,23816548810433,1), 
  (495765360,266406144383,0), (499269539,31743607159954,0), (499779839,35419525781329,1), (499998539,24984492297454,0), (501772320,9941299172183,1), (501888960,4415462806133,0), 
  (502282620,17293136414933,0), (502331220,7984622074808,0), (505271639,34944654634579,1), (506924039,2809396229329,0), (507653039,38086776492454,1), (509937120,1461209679308,0), 
  (509985720,34189190464808,0), (511074360,10639047798758,0), (511320600,22327001651333,1), (512851500,2346018253958,1), (512926139,6010443703954,1), (513557820,1579060912808,0), 
  (514578539,15911680424329,1), (515088839,19587599045704,0), (515307539,9152565561829,0), (517081320,20313940826558,1), (517591620,27665778069308,1), (518728860,36843616188758,0), 
  (518975100,6495074915708,0), (520506000,28550586643958,0), (520580639,19112727898954,0), (522233039,29013964619329,0), (522962039,22254849756829,1), (524735820,4482014090933,1), 
  (525294720,2525336993558,0), (526383360,21011689453133,1), (528160500,12718659908333,0), (528235139,32215012093954,1), (530397839,3755672310079,1), (530616539,35357133951829,0), 
  (532390320,30686582480933,1), (532506960,25160746114883,0), (532900620,38038419723683,1), (534037860,5179762717508,0), (535889639,3280801163329,0), (537542039,13182037883704,1), 
  (538271039,6422923021204,0), (540555120,22206492988058,0), (540603720,12897978647933,1), (545196539,26284322078704,0), (545706839,29960240700079,0), (545925539,19525207216204,0), 
  (548209620,6374566252433,1), (548258220,39102547037933,1), (549346860,15552404371883,1), (551124000,7259374827083,0), (551198639,29485369553329,1), (552851039,39386606273704,1), 
  (553361339,1026029769454,1), (555864120,32579134642433,1), (555912720,23270620302308,1), (557001360,41756972761883,1), (557247600,11408431488833,0), (558778500,33463943217083,1), 
  (559484820,32696985875933,0), (561015839,14128313964454,1), (561234539,3693280480579,1), (563008320,9395370664058,0), (563518620,16747207906808,0), (564655860,25925046026258,1), 
  (564902100,37612999878833,0), (566433000,17632016481458,0), (567139320,16865059140308,0), (568160039,23554679538079,0), (568670339,27230598159454,1), (568889039,16795564675579,1), 
  (570779460,30074102688008,0), (572310360,10093119290633,1), (575814539,36656963733079,0), (576324839,40332882354454,0), (578317320,19768012318433,1), (578433960,14242175952383,0), 
  (578876220,17811335221058,0), (579964860,36297687680633,1), (581816639,39858011207704,0), (582448320,27237700794683,0), (583979339,11398671423829,0), (584198039,963637939954,0), 
  (585971820,3936085582808,1), (589396500,12172731400208,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 48132895154941, [
  (74639,7028825902358,1), (2418239,17265011352233,1), (4818960,15746419277416,1), (5103000,12913507297441,1), (5658239,45349111386608,0), (7521239,54626118741608,1), 
  (9060239,33609315434108,1), (13142520,31594086174016,0), (14325239,31146526836608,1), (15024960,278444880541,0), (15309000,52416334218691,0), (15383639,9170545434233,1), 
  (20011320,44393787771391,1), (20127960,20029858341166,1), (20486639,46531652823608,0), (23753520,18566236675891,1), (24142439,36533688029483,1), (25114320,9174399913891,0), 
  (27933239,39158144344733,1), (28451520,35877525237766,1), (28856520,38317650136516,0), (34348439,1314300171983,0), (34737239,15678552439733,0), (36741600,14436507853441,1), 
  (40898639,31063678426733,1), (48345239,23690169947858,1), (54760439,40817127093233,0), (55149239,210578042858,0), (65938320,2273303644516,1), (66054960,32880175532416,1), 
  (66339000,30047263552441,1), (66413639,52956811419233,1), (68757239,8222195550983,1), (69275520,28976428968391,0), (70069439,42958846625108,0), (71157960,52631588993041,1), 
  (74783520,51167967327766,1), (75172439,25349152696358,1), (75399239,24566499632858,0), (76144320,41776130565766,1), (79886520,15948579470266,0), (80664239,22103711035358,1), 
  (81722639,127729632983,1), (84989520,35699992930891,0), (90092520,480605073391,0), (92590560,14651762627791,1), (92874600,11818850647816,0), (95470920,13095975254266,0), 
  (95973239,24245430567233,1), (102796560,54154589549041,0), (107237639,22020862625483,0), (111981960,45730492723666,1), (112821239,5370346791608,0), (114684239,14647354146608,1), 
  (115996439,49384005220733,0), (116223239,48601352157233,1), (121326239,30991658228483,0), (121488239,46138563559733,1), (122472000,27429606346816,1), (125408520,26358771762766,0), 
  (127174320,19407059899516,0), (127649639,6552888228608,1), (132277320,39158473360141,1), (132752639,43913995617983,0), (133233239,44873173712858,1), (135096239,54150181067858,1), 
  (135614520,10890797365891,0), (136019520,13330922264641,0), (136408439,33916030823858,1), (136635239,33133377760358,1), (141122520,33082335725266,1), (141900239,30670589162858,1), 
  (148061639,46055715149858,1), (149007600,9201193442191,1), (151603920,10478318048641,0), (154110600,28952606902816,0), (155508239,38682206670983,1), (156820439,18448056426983,1), 
  (158929560,51536932343416,0), (162150239,55709434733,0), (163296000,20528510077441,1), (168399000,40279923538066,1), (173502000,5060535680566,0), (173576639,12978046824233,1), 
  (175920239,23214232274108,1), (177232439,2980082030108,1), (181541520,23741114557141,1), (181946520,26181239455891,0), (183307320,16789402693891,1), (187049520,45932652916516,0), 
  (187827239,37095747758483,1), (188885639,15119766356108,0), (193988639,52480873745483,1), (197255520,30464678519641,1), (197644439,42482908951358,1), (199572239,35830357911608,1), 
  (202974239,24090561959108,0), (207736920,7860660843016,0), (208239239,21627773361608,1), (209297639,54622593277358,0), (214326000,53130240729316,1), (214400639,37012899348608,1), 
  (219429000,17910852871816,1), (221847239,29639390869733,1), (223159439,9405240625733,1), (223386239,8622587562233,1), (228651239,6159798964733,0), (229635000,2442878474941,0), 
  (232571520,1372043890891,1), (234812639,21544924951733,1), (237674520,21123457351516,0), (238079520,23563582250266,1), (239440320,14171745488266,0), (243182520,43314995710891,0), 
  (243798239,48125414483483,0), (245499239,42255516507233,1), (248285520,8095607853391,0), (249063239,45662625885983,1), (251067600,19433853427816,0), (255224639,6076950554858,0), 
  (260989560,6798791010916,1), (263869920,5243003637391,1), (263983439,33440093150108,0), (265911239,26787542110358,1), (266092560,26550204471541,0), (269475239,30194651489108,0), 
  (275636639,45579777476108,1), (280264320,7270649218891,1), (283601520,33973774542766,1), (284395439,17972118753233,0), (285483960,2658133249291,1), (286323239,11319567713483,0), 
  (288704520,53725188003391,0), (290470320,46773476140141,0), (293807520,18505800145891,0), (294990239,52087784481608,1), (296048639,30111803079233,0), (299315520,40697338505266,1), 
  (302097600,52035584079691,1), (303495239,22738294600358,0), (304693920,53312708686141,0), (306735239,50822394634733,0), (307200600,16816196222191,1), (309796920,18093320828641,0), 
  (309910439,39865251745733,0), (310299239,54229504013483,0), (315402239,36619810084733,1), (316460639,14643828682358,1), (321563639,52004936071733,1), (323907239,7270320203483,1), 
  (325219439,42006971277608,1), (326307960,50727838298041,1), (326592000,47894926318066,0), (329010239,44631427592858,1), (330322439,24397277348858,0), (331695000,12675538460566,1), 
  (335652239,6004930356608,1), (335814239,21151835687858,0), (336397320,4652992013266,0), (336798000,32426951921191,0), (336872639,54146655603608,1), (341500320,24404405473891,0), 
  (341616960,40476043666,1), (344837520,51107530797766,1), (346603320,44155818934516,1), (347559239,19886445840983,0), (349422239,29163453195983,0), (350734439,8929302951983,0), 
  (355448520,38079681299641,0), (356226239,5683861290983,1), (362387639,21068987277983,1), (365929920,15475663623016,1), (367490639,3459293349233,0), (369834239,13695478799108,0), 
  (371146439,48432129873233,0), (377622000,25525855651816,0), (382440960,48110181092416,0), (387902639,42962120270483,1), (392530320,2035334807641,1), (392646960,32642206695541,0), 
  (393486239,26311604436608,1), (396272520,31178585030266,1), (396661439,15354461547608,0), (396888239,14571808484108,1), (402153239,12109019886608,0), (403211639,45103839802358,0), 
  (406478520,15710610633391,1), (408314639,27494145873608,1), (411581520,35462024094016,0), (413898239,10843630039733,0), (414363600,46800269668441,1), (416959920,48077394274891,0), 
  (417073439,54857288468858,1), (417300239,54074635405358,0), (417462239,14250739418483,1), (419466600,11580881810941,1), (423623639,29635865405483,0), (424285560,34165207251541,1), 
  (428726639,12026171476733,1), (433470960,25741110426166,0), (436173239,4652662997858,1), (438573960,45492523886791,0), (443560320,34637065459516,1), (443676960,10273136029291,1), 
  (444035639,14167891008608,0), (448779960,30024549489916,0), (449138639,51528998397983,0), (452405520,28560927824641,0), (452794439,41531033603858,0), (453766320,19169091062641,0), 
  (454722239,34878482564108,0), (456585239,44155489919108,1), (457103520,45872216386516,0), (462611520,13092953427766,0), (470212560,47015524442791,0), (473092920,45459737069266,1), 
  (475315560,11796136585291,0), (476997239,28687515522233,1), (478195920,10240349211766,0), (480237239,1800814238483,0), (483412439,45814472667608,1), (483639239,45031819604108,1), 
  (483801239,5207923617233,1), (489888000,20290541240566,0), (489962639,20593049604233,0), (494590320,12267994793266,1), (494706960,42874866681166,0), (497409239,13219541125358,1), 
  (499809960,7655478823666,1), (503030520,3751732259641,1), (503435520,6191857158391,0), (504051239,29563845207233,0), (504213239,44710750538483,1), (504796320,51770821714516,1), 
  (508538520,25943270619016,0), (509316239,27101056609733,0), (510374639,5125075207358,0), (513641520,45694684079641,1), (515477639,42486182596733,1), (517821239,52722368046608,0), 
  (519133439,32488217802608,0), (521242560,24646453776541,1), (524463239,14095870810358,0), (524625239,29242776141608,0), (529728239,11633082212858,1), (530786639,44627902128608,1), 
  (535815000,33140858431816,1), (535889639,27018208199858,1), (539545439,17020243405733,0), (540633960,754382554291,0), (540918000,52892271892441,1), (541473239,10367692365983,0), 
  (543336239,19644699720983,0), (545736960,20505796014916,0), (546021000,17672884034941,0), (549978239,35989003802858,0), (550140239,51135909134108,1), (550723320,9650337587641,0), 
  (551198639,29159927731733,1), (555942960,5037821618041,0), (560929320,49153164508891,0), (561404639,48911341192358,1), (561885239,49870519287233,0), (563748239,4176725324108,0), 
  (564266520,20885488514641,1), (565060439,38913376398233,1), (565287239,38130723334733,0), (569774520,43077026874016,1), (570163439,21303682469483,0), (570552239,35667934737233,0), 
  (575152920,721595736766,0), (581816639,33443366795483,0), (582478560,41780210031541,0), (585358920,40224422658016,1), (587400239,16792850961608,0), (587581560,6560822174041,0), 
  (591948000,30523201226191,0), (596766960,53107526666791,0), (601753320,42252068239516,1), (601869960,17888138809291,1), (602154000,15055226829316,1), (604572239,28211577848483,0), 
  (606856320,7032680382016,0), (607812239,1324876564733,1), (610987439,45338534993858,0), (611214239,44555881930358,1), (611959320,26784093842641,1), (615701520,956542747141,1), 
  (617537639,20117111930483,0), (620804520,20707956207766,0), (622640639,2507418001733,1), (624984239,12743603451608,1), (625907520,40459369668391,1), (626182920,33323326388641,0), 
  (626296439,47480254525733,1), (628689600,51797615242816,1), (631285920,53074739849266,1), (633508560,19411139365291,0), (633792600,16578227385316,0), (645396239,52246430372858,0), 
  (646708439,32012280128858,1), (648636239,25359729089108,1), (650499239,34636736444108,1), (651811439,14402586200108,0), (656120520,46586122897141,0), (657303239,11157144539108,0), 
  (657886320,39634411033891,0), (658002960,15270481603666,0), (663464639,26542270526108,0), (667120439,16544305731983,0), (668092320,24166436637016,0), (668567639,8932576597358,1), 
  (670911239,19168762047233,0), (671834520,53309686859641,0), (672223439,53905413121358,1), (672450239,53122760057858,1), (674151239,47252862081608,1), (677553239,35513066129108,0), 
  (677715239,50659971460358,0), (682315920,30705669183016,0), (683876639,11074296129233,1), (684538560,52012870017166,1), (684822600,49179958037191,0), (688979639,48435403518608,0), 
  (689641560,16793482159666,0), (689925600,13960570179691,0), (691323239,3700787650358,0), (692521920,15237694786141,0), (697738439,20827744795733,0), (697965239,20045091732233,0), 
  (703929960,28120798794916,1), (704288639,50577123050483,1), (712253520,43968465691516,0), (713047439,22969464327608,0), (714019320,37016753828266,0), (714135960,12652824398041,1), 
  (714975239,16316913287858,0), (717356520,8749077834016,1), (717761520,11189202732766,1), (718150439,5359770398858,1), (718377239,4577117335358,0), (718539239,19724022666608,0), 
  (719122320,1797365970766,1), (730749600,7059473910316,1), (733070520,15472641796516,0), (733459439,7501489930733,1), (735387239,848938890983,0), (735568560,29643799350916,0), 
  (735852600,26810887370941,1), (738951239,4256048269733,1), (740671560,49395212811541,0), (740955600,46562300831566,0), (743551920,47839425438016,1), (744054239,41617155659108,0), 
  (750215639,2031480327983,1), (752559239,12267665777858,1), (754959960,5751728128666,1), (755244000,2918816148691,0), (755799239,40351765812233,1), (757662239,49628773167233,1), 
  (758974439,29394622923233,1), (760062960,25503141589291,1), (760347000,22670229609316,1), (763283520,21599395025266,1), (764304239,11002275930983,0), (765165960,45254555049916,1), 
  (765524639,4173199859858,1), (768386520,41350808485891,0), (770152320,34399096622641,1), (770268960,10035167192416,1), (773894520,8571545527141,1), (774283439,31536342455108,0), 
  (778074239,34160798770358,1), (778997520,28322958987766,0), (779386439,13926648526358,1), (779613239,13143995462858,0), (781314239,7274097486608,1), (786882600,4441816704691,1), 
  (789478920,5718941311141,1), (791985600,24193230165316,1), (794581920,25470354771766,1), (796804560,46777555605916,0), (797088600,43944643625941,1), (801907560,11558167748416,0), 
  (805128239,35037128455358,0), (805290239,50184033786608,0), (806274000,35520546800566,1), (816195960,22885484383666,0), (816480000,20052572403691,1), (816554639,47959465844858,1), 
  (821182320,12030025956391,1), (821298960,42636897844291,0), (822138239,31308950010983,1), (824519520,38733151280266,1), (825313439,20351807121983,0), (825540239,19569154058483,1), 
  (825702239,34716059389733,0), (830805239,17106365460983,1), (831863639,50101185376733,1), (836966639,32491491447983,1), (837912600,37043547356566,0), (839310239,42727676897858,1), 
  (840233520,45456715242766,0), (840508920,38320671963016,1), (845611920,3101284105516,0), (845725439,4883832725108,0), (845952239,4101179661608,0), (846114239,19248084992858,0), 
  (847834560,24408484939666,1), (850714920,22852697566141,0), (851217239,1638391064108,0), (852937560,44159898400291,0), (857304000,13151476134316,1), (857378639,17023517051108,0), 
  (862407000,32902889594941,1), (864825239,9650008572233,1), (866137439,44386659646358,1), (867225960,516413717416,0), (867510000,52654303055566,0), (870446520,51583468471516,0), 
  (871629239,41141217985358,0), (872212320,44631756608266,0), (872613000,17434915198066,0), (875549520,16364080614016,0), (877315320,9412368750766,1), (877790639,1555542654233,0), 
  (880652520,36115494074641,0), (881057520,38555618973391,1), (881446439,46528379178233,0), (882418320,29163782211391,0), (883374239,39875828138483,0), (885755520,896106217141,0), 
  (886160520,3336231115891,0), (886549439,28918685249483,0), (888477239,22266134209733,0), (891263520,23087644576516,1), (891652439,11308991320733,1), (892041239,25673243588483,1), 
  (894045600,34425890150941,0), (896641920,35703014757391,1), (898864560,2039414273416,1), (901744920,483626899891,1), (903305639,23448675646733,0), (906847920,20235040360516,1), 
  (912064439,50811818241983,0), (918255960,33118144369291,1), (918540000,30285232389316,0), (923242320,22262685942016,0), (923358960,52869557829916,0), (923643000,50036645849941,1), 
  (923717639,7980701249858,0), (927373439,52953537773858,1), (928345320,42014099402641,1), (929301239,46300986734108,1), (931682520,13746423408391,1), (932087520,16186548307141,0), 
  (932703239,34561190781608,0), (932865239,49708096112858,1), (937190520,35937961767766,1), (939026639,10122420781733,0), (942293520,718573910266,1), (944129639,47483528171108,0), 
  (946473239,2748912302858,1), (947671920,13333944091141,1), (949894560,34641144925291,1), (952774920,33085357551766,1), (952888439,19875869448233,1), (953115239,19093216384733,0), 
  (954997560,54392558385916,0), (955281600,51559646405941,0), (957877920,52836771012391,1), (958380239,16630427787233,1), (960100560,19173170528416,1), (964467000,43135549580566,0), 
  (964541639,32015553774233,0), (966885239,42251739224108,1), (968197439,22017588980108,0), (969285960,10749073703041,1), (969570000,7916161723066,0), (973300439,4407895051358,0), 
  (973527239,3625241987858,1), (974388960,30500487163666,0), (974673000,27667575183691,0), (977609520,26596740599641,1), (978630239,40986349377233,1), (978792239,1162453390358,1), 
  (979375320,19645028736391,0), (979491960,50251900624291,1), (979776000,47418988644316,0), (982712520,46348154060266,1), (984478320,39396442197016,0), (984953639,16547579377358,1), 
  (987815520,11128766202766,1), (988220520,13568891101516,0), (988609439,6549614583233,0), (990056639,53908686766733,0), (990537239,54867864861608,0), (992400239,9174070898483,1), 
  (992918520,30880179663391,1), (993712439,43910721972608,0), (995640239,37258170932858,1), (998426520,53071718022766,0), (998815439,26301028043858,0), (1001208600,9439162279066,0), 
  (1003804920,10716286885516,1), (1006311600,29190575739691,1), (1008907920,30467700346141,1), (1010468639,38440712369858,1), (1011414600,48941989200316,1), (1014124439,28442747575733,1), 
  (1016052239,21790196535983,0), (1019616239,25197305914733,0), (1025418960,8131416497416,1), (1030521960,27882829958041,0), (1033742520,23979083394016,1), (1035624960,47634243418666,1), 
  (1039250520,46170621753391,0), (1040028239,9729331517858,1), (1040611320,36778784991391,1), (1049456520,30702647356516,1), (1053636239,17740949025983,1), (1054559520,50454060817141,0), 
  (1054834920,43318017537391,0), (1054948439,52477600100108,0), (1056876239,45825049060358,0), (1057057560,9654417053416,1), (1057341600,6821505073441,0), (1060051439,34867906171358,0), 
  (1060278239,34085253107858,1), (1062160560,29405830514041,1), (1062444600,26572918534066,0), (1065040920,27850043140516,1), (1065543239,31622464510358,1), (1071704639,47007590497358,1), 
  (1074048239,2272974629108,0), (1075360439,37009625703233,1), (1076733000,37900235169316,1), (1077288239,30357074663483,1), (1080463439,19399931774483,0), (1081551960,5513759291791,0), 
  (1085793239,1007584782233,0), (1086538320,49629102182641,1), (1086939000,22432260772441,1), (1089875520,21361426188391,0), (1094978520,41112839649016,1), (1095772439,21541651306358,1), 
  (1096744320,34161127785766,1), (1100486520,8333576690266,0), (1100875439,3931957377608,0), (1105589520,28084990150891,0), (1108371600,39423235725316,1), (1110967920,40700360331766,1), 
  (1113190560,7036759847791,1), (1113474600,4203847867816,0), (1116070920,5480972474266,1), (1117631639,53432749092983,1), (1118293560,26788173308416,0), (1119975239,8698133224733,0), 
  (1121287439,43434784298858,0), (1123215239,36782233259108,0), (1126390439,25825090370108,0), (1126617239,25042437306608,0), (1126779239,40189342637858,0), (1137568320,27260031516391,1), 
  (1137969000,63190106191,1), (1140387239,48200960145983,1), (1141699439,27966809901983,1), (1142787960,22647515546791,1), (1143627239,21314258862233,1), (1146008520,18743768982766,0), 
  (1146802439,10357115973233,0), (1147191239,24721368240983,1), (1147774320,11792057119516,1), (1151516520,40935307342141,1), (1152294239,7111674312233,1), (1156619520,5715919484641,1), 
  (1158455639,22496800299233,1), (1160799239,32732985749108,1), (1161997920,18331289665516,1), (1162111439,12498835505108,1), (1164039239,5846284465358,1), (1164504600,36805578519691,1), 
  (1167603239,9253393844108,1), (1169607600,1586190662191,0), (1172706239,46614501233483,0), (1174426560,24170516102791,0), (1178793000,48132895154941,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 21249700025179, [
  (74639,27047911404827,0), (657720,9961516043104,0), (997920,36978911322979,1), (1532639,62255967412952,0), (1775639,54890265319202,1), (1940760,52871150160454,1), 
  (2358720,65646223871854,0), (2621160,27503672149579,1), (2698920,13261350581104,0), (3233639,10696052756702,1), (3402000,53216847112054,0), (3476639,3330350662952,0), 
  (3641760,29153589418579,1), (3913920,19006598214229,0), (4399920,68946058409854,1), (4422600,54866764381054,1), (4594320,73041388773979,1), (4934639,38538406671077,0), 
  (5177639,31172704577327,1), (6023160,59470819236454,1), (6100920,45228497667979,0), (6123600,31149203639179,1), (6295320,49323828032104,1), (6635639,66380760585452,1), 
  (6878639,59015058491702,1), (7043760,61120736505454,0), (7461720,73895810216854,0), (7801920,21510936926104,0), (8336639,14820845929202,1), (8505000,61466433457054,0), 
  (8579639,7455143835452,0), (9016920,27256184559229,1), (9425160,12035697752704,0), (9525600,63116350726054,0), (10037639,42663199843577,1), (10206000,37748872715179,0), 
  (10280639,35297497749827,1), (10717920,3538623817354,1), (10863720,26460688733104,1), (11738639,70505553757952,0), (11981639,63139851664202,1), (12146760,69370322850454,0), 
  (12418920,59223331646104,1), (12564720,2743127991229,0), (12827160,44002844839579,0), (12927600,15681229242304,1), (13099320,33855853635229,1), (13439639,18945639101702,1), 
  (13682639,11579937007952,1), (14265720,58427835819979,0), (14528160,20285284097704,0), (14605920,6042962529229,0), (14800320,10138292893354,1), (15140639,46787993016077,0), 
  (15309000,45998459060179,1), (15383639,39422290922327,0), (15548760,21935201366704,1), (15820920,11788210162354,1), (16841639,74630346930452,0), (17084639,67264644836702,1), 
  (17249760,77619909195454,0), (18202320,42105439980229,1), (18542639,23070432274202,0), (18711000,77965606147054,0), (18785639,15704730180452,1), (19731600,213254845429,1), 
  (20486639,43547084094827,0), (21332160,4817309700829,1), (21409920,69977256702979,0), (21944639,78755140102952,1), (22187639,71389438009202,0), (22770720,19242300681229,1), 
  (23110920,46259695961104,0), (23645639,27195225446702,1), (23814000,6812923921429,0), (23888639,19829523352952,1), (24053760,62151934798579,1), (24325920,52004943594229,1), 
  (24734160,36784456787704,0), (24811920,22542135219229,0), (24834600,8462841190429,0), (25346639,55037579361077,1), (25589639,47671877267327,0), (25754760,38434374056704,1), 
  (26435160,13066896045829,1), (26707320,2919904841479,0), (27047639,3477664704827,1), (27290639,75514231181702,1), (27727920,4569822110479,0), (27873720,27491887026229,1), 
  (28136160,68751603874579,0), (28408320,58604612670229,1), (28748639,31320018619202,0), (28917000,15062510266429,1), (28991639,23954316525452,1), (29428920,60254529939229,0), 
  (29837160,45034043132704,0), (29937600,16712427535429,1), (30109320,34887051928354,1), (30449639,59162372533577,1), (30692639,51796670439827,1), (30857760,46683960401704,1), 
  (31275720,59459034113104,1), (31538160,21316482390829,0), (31615920,7074160822354,1), (31638600,72397135364179,0), (31810320,11169491186479,1), (32150639,7602457877327,1), 
  (32319000,47029657353304,0), (32393639,236755783577,0), (33239160,77001190219579,0), (33316920,62758868651104,1), (33339600,48679574622304,1), (33851639,35444811791702,0), 
  (34020000,23312096611429,1), (34094639,28079109697952,0), (34259760,78651107488579,0), (34531920,68504116284229,1), (34677720,12023912629354,0), (35017920,39041307909229,0), 
  (35212320,43136638273354,1), (35552639,63287165706077,0), (35721000,78996804440179,0), (35795639,55921463612327,0), (36378720,67708620458104,1), (36718920,15323747167354,0), 
  (37253639,11727251049827,1), (37422000,55279243698304,0), (37496639,4361548956077,1), (37933920,21068994800479,1), (38419920,71008454996104,0), (38954639,39569604964202,1), 
  (39123000,31561682956429,1), (39197639,32203902870452,1), (39780720,20273498974354,1), (40043160,61533215822704,0), (40824000,7844122214554,1), (40898639,60046256784827,0), 
  (41063760,63183133091704,1), (41335920,53036141887354,1), (41481720,75958206803104,0), (41744160,37815655080829,0), (41821920,23573333512354,1), (41844600,9494039483554,1), 
  (42016320,27668663876479,1), (42356639,15852044222327,0), (42599639,8486342128577,1), (42764760,39465572349829,0), (43036920,29318581145479,0), (43522920,79258041341104,1), 
  (43717320,3951103134604,0), (44057639,43694398136702,0), (44226000,39811269301429,1), (44300639,36328696042952,0), (45246600,41461186570429,0), (46001639,64171049957327,1), 
  (46438920,61285728232354,0), (46584720,4805524577479,1), (46847160,46065241425829,0), (46924920,31822919857354,0), (46947600,17743625828554,1), (47459639,19976837394827,0), 
  (47702639,12611135301077,1), (47867760,47715158694829,1), (48139920,37568167490479,1), (48285720,60490232406229,1), (48625920,8105359115479,1), (48820320,12200689479604,0), 
  (49160639,47819191309202,0), (49329000,48060855646429,0), (49403639,40453489215452,1), (50249160,78032388512704,0), (50326920,63790066944229,1), (50521320,67885397308354,1), 
  (50861639,75661545223577,0), (51104639,68295843129827,0), (51687720,13055110922479,1), (52027920,40072506202354,1), (52222320,44167836566479,1), (52562639,24101630567327,0), 
  (52731000,625734162679,0), (52805639,16735928473577,1), (53388720,68739818751229,0), (53728920,16354945460479,0), (53923320,20450275824604,1), (54263639,51943984481702,1), 
  (54506639,44578282387952,1), (55089720,45022258009354,1), (55352160,6879706287079,0), (55429920,72039653289229,0), (55452600,57960359260429,1), (55624320,76134983653354,1), 
  (55964639,384069825452,1), (56207639,72420636302327,1), (57053160,62564414115829,0), (57130920,48322092547354,1), (57153600,34242798518554,1), (57665639,28226423739827,1), 
  (57834000,8875320507679,1), (57908639,20860721646077,1), (58073760,64214331384829,1), (58345920,54067340180479,1), (59026320,28699862169604,1), (59366639,56068777654202,0), 
  (59609639,48703075560452,0), (59774760,40496770642954,1), (60046920,30349779438604,0), (60192720,53271844354354,1), (60727320,4982301427729,1), (61067639,4508862997952,0), 
  (61236000,40842467594554,1), (61310639,76545429474827,1), (61475760,16779209901079,0), (61747920,6632218696729,1), (61893720,29554283612479,1), (62156160,70814000460829,0), 
  (62233920,56571678892354,0), (62768639,32351216912327,1), (63011639,24985514818577,1), (63594720,5836722870604,1), (63857160,47096439718954,1), (63934920,32854118150479,1), 
  (63957600,18774824121679,1), (64129320,36949448514604,0), (64469639,60193570826702,1), (64712639,52827868732952,0), (64877760,48746356987954,1), (65149920,38599365783604,0), 
  (65295720,61521430699354,0), (65558160,23378878977079,1), (65658600,74459531950429,0), (65830320,13231887772729,1), (66170639,8633656170452,0), (66339000,49092053939554,0), 
  (66413639,1267954076702,0), (66578760,25028796246079,0), (66996720,37803869957479,0), (67259160,79063586805829,0), (67359600,50741971208554,1), (67531320,68916595601479,0), 
  (67871639,36476010084827,0), (68040000,25374493197679,1), (68114639,29110307991077,0), (68551920,70566512870479,0), (68960160,55346026063954,0), (69037920,41103704495479,0), 
  (69572639,64318363999202,0), (69815639,56952661905452,1), (70398720,69771017044354,1), (70661160,31628465322079,1), (70738920,17386143753604,0), (70761600,3306849724804,1), 
  (70933320,21481474117729,0), (71273639,12758449342952,0), (71442000,57341640284554,0), (71953920,23131391386729,0), (72099720,46053456302479,0), (72362160,7910904580204,1), 
  (72462600,58991557553554,0), (72634320,77166181946479,0), (72974639,40600803257327,0), (73143000,33624079542679,1), (73217639,33235101163577,1), (74140920,49353290840479,0), 
  (74335320,53448621204604,0), (74675639,68443157171702,0), (74918639,61077455077952,1), (75764160,39878051667079,0), (75841920,25635730098604,1), (76376639,16883242515452,0), 
  (76545000,65591226629554,1), (76619639,9517540421702,0), (77056920,31380977731729,1), (78320639,37359894336077,1), (79166160,71845198753954,1), (79778639,72567950344202,0), 
  (79947000,18156105145804,0), (80021639,65202248250452,1), (80458920,63348124818604,0), (81648000,73840812974554,0), (81722639,13642333594202,1), (82159920,39630564076729,1), 
  (82668600,75490730243554,1), (82840320,14263086065854,0), (83180639,48850389602327,1), (83423639,41484687508577,1), (83860920,15913003334854,0), (84006720,38835068250604,1), 
  (84346920,65852463530479,1), (84541320,69947793894604,0), (84881639,76692743516702,0), (85050000,26405691490804,1), (85124639,69327041422952,1), (85561920,71597711163604,0), 
  (85707720,15117507508729,1), (86242320,46230233152729,0), (86582639,25132828860452,0), (86751000,2688130748929,0), (86825639,17767126766702,1), (87408720,70802215337479,1), 
  (87748920,18417342046729,0), (87943320,22512672410854,0), (88283639,52975182774827,0), (88526639,45609480681077,0), (89109720,47084654595604,1), (89372160,8942102873329,0), 
  (89449920,74102049875479,0), (89984639,1415268118577,0), (90227639,73451834595452,0), (90392760,10592020142329,0), (90810720,23367093853729,0), (91150920,50384489133604,1), 
  (91345320,54479819497729,1), (91685639,29257622032952,0), (91854000,10937717093929,0), (91928639,21891919939202,0), (92774160,40909249960204,1), (92851920,26666928391729,1), 
  (92874600,12587634362929,0), (93386639,57099975947327,0), (93629639,49734273853577,1), (93794760,42559167229204,1), (94212720,55334240940604,0), (94475160,17191689218329,1), 
  (94552920,2949367649854,0), (94575600,68272342191679,1), (95087639,5540061291077,0), (95330639,77576627767952,0), (96176160,72876397047079,0), (96253920,58634075478604,0), 
  (96788639,33382415205452,1), (96957000,19187303438929,1), (97031639,26016713111702,1), (97196760,74526314316079,0), (97614720,7899119456854,0), (98149320,39011845100854,1), 
  (98489639,61224769119827,0), (98658000,74872011267679,0), (98732639,53859067026077,0), (98897760,50808753574204,0), (99169920,40661762369854,1), (99578160,25441275563329,0), 
  (99678600,76521928536679,1), (100190639,9664854463577,0), (100359000,51154450525804,0), (100433639,2299152369827,0), (101016720,39866266543729,0), (101356920,66883661823604,0), 
  (101891639,37507208377952,1), (102134639,30141506284202,1), (103592639,65349562292327,0), (103761000,3719329042054,1), (103835639,57983860198577,0), (104681160,33690861908329,1), 
  (104781600,5369246311054,1), (105536639,6423945542327,1), (105701760,35340779177329,1), (105973920,25193787972979,0), (106119720,48115852888729,1), (106382160,9973301166454,0), 
  (106459920,75133248168604,1), (106482600,61053954139804,1), (106654320,79228578532729,1), (106994639,41632001550452,1), (107163000,35686476128929,0), (107237639,34266299456702,0), 
  (107402760,11623218435454,0), (108083160,65658008995204,1), (108160920,51415687426729,0), (108695639,69474355464827,0), (108864000,11968915387054,0), (108938639,62108653371077,1), 
  (109103760,67307926264204,0), (109861920,27698126684854,0), (110056320,31793457048979,1), (110396639,17914440808577,0), (110565000,67653623215804,0), (110639639,10548738714827,1), 
  (110804760,43590365522329,1), (111562920,3980565942979,1), (112097639,45756794722952,1), (112340639,38391092629202,0), (112777920,9725813576104,0), (112923720,32647878491854,0), 
  (113186160,73907595340204,1), (113263920,59665273771729,0), (113286600,45585979742929,1), (113798639,73599148637327,0), (113967000,20218501732054,1), (114041639,66233446543577,0), 
  (114887160,50190034598329,0), (114964920,35947713029854,0), (115499639,22039233981077,1), (115668000,75903209560804,0), (115742639,14673531887327,1), (116179920,41692960662979,1), 
  (116588160,26472473856454,0), (116665920,12230152287979,1), (117443639,42515885801702,0), (117880920,17975399921104,0), (118026720,40897464836854,0), (118389600,53835566087929,1), 
  (119144639,70358239716077,1), (119727720,17179904094979,0), (119990160,58439620943329,1), (120067920,44197299374854,0), (120602639,26164027153577,0), (120845639,18798325059827,0), 
  (121010760,60089538212329,1), (121282920,49942547007979,1), (121428720,72864611923729,1), (121691160,34722060201454,0), (121768920,20479738632979,1), (122303639,54006381067952,0), 
  (122546639,46640678974202,0), (122711760,36371977470454,0), (122983920,26224986266104,1), (123469920,76164446461729,1), (123492600,62085152432929,1), (123664320,857508255229,0), 
  (124004639,2446466411702,1), (124412760,12654416728579,0), (124684920,2507425524229,1), (124830720,25429490439979,1), (125093160,66689207288329,0), (125193600,38367591691054,1), 
  (125705639,30288820326077,0), (125948639,22923118232327,0), (126531720,1711929698104,0), (126894600,14650030949179,0), (127066320,32824655342104,1), (127406639,58131174240452,1), 
  (127649639,50765472146702,1), (128086920,34474572611104,0), (128572920,5011764236104,0), (128595600,70334738777929,0), (129350639,78607826061077,1), (129933720,33679076784979,1), 
  (130196160,74938793633329,0), (130273920,60696472064854,0), (130808639,34413613498577,1), (130977000,21249700025179,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 14043814869202, [
  (327240,80906596655002,1), (2878859,65766749815826,1), (4592700,108380261073202,1), (7369499,117491656198976,0), (9002459,44584723700576,0), (10824959,17262301698701,0), 
  (21541259,43248498685451,0), (23290740,48150886167502,0), (28904040,51353666748502,1), (30332999,101113800955226,1), (30692639,97067344190876,0), (31965959,28206868456826,1), 
  (33788459,884446454951,0), (35562240,33315495597502,1), (42865200,95823905386327,0), (45927000,74641879271077,0), (48805859,33011039328326,0), (53296499,84735945711476,0), 
  (53656139,80689488947126,1), (54929459,11829013213076,0), (56751959,110616076588076,1), (56936520,70405358507602,0), (67468259,10492788197951,1), (69752340,6965346272002,1), 
  (71769359,16633184084576,0), (73834740,20759139910627,1), (76259999,68358090467726,1), (77892959,121560643346201,0), (84526740,2838819993127,1), (90140040,6041600574127,0), 
  (90397739,79706817632501,0), (90431759,120224418331076,1), (96798240,114112914800002,1), (112107240,8202784223752,1), (113103540,99395375463502,0), (115110720,46275318448477,1), 
  (117696359,109986958973951,0), (118172520,25093292333227,1), (122186999,35602379980226,0), (122472000,49529167897327,1), (122799240,116391949683127,1), (125642459,61482510856826,1), 
  (135965099,50997563909351,0), (136358759,87468707843576,0), (142373700,37955483525077,0), (145510139,15178067972126,1), (146783459,72427077614951,1), (148605959,45104655613076,1), 
  (156445020,12536936646352,1), (158034240,68800848625627,1), (158928599,34619708665601,1), (159288239,30573251901251,1), (159322259,71090852599826,1), (160744500,36972812210452,1), 
  (168473639,124909698105251,1), (169260840,75206409787627,0), (173343240,89000203426252,0), (176346720,963252274102,0), (179408520,105890711535727,1), (181892099,18241853421851,0), 
  (182285759,54712997356076,0), (184035240,71079883508752,0), (191437139,108531842861501,1), (192710459,39671367127451,0), (194532959,12348945125576,0), (194717520,126090066336352,1), 
  (203609700,118752902727577,0), (206998740,38324173021252,1), (207533340,62650054100752,1), (209550359,44475537998951,0), (214400639,92153987617751,0), (214619220,114516381964102,1), 
  (215673959,23293511883701,0), (228212759,21957286868576,0), (232513859,28097682755201,0), (238637459,6915656639951,1), (240459959,105702720014951,1), (241882200,106196547040702,1), 
  (250782599,95217773067476,1), (250884540,28970597915377,1), (257542740,10932426764377,1), (259967999,63444733894601,0), (263423459,89324864771201,0), (268769340,17337987926377,1), 
  (272851740,31131781565002,0), (273848040,122324372804752,1), (274139759,115311061757951,0), (278917020,48022289674477,0), (282931499,47066878650851,1), (283216500,72458165238577,1), 
  (283291139,43020421886501,1), (283543740,13211461647502,1), (284564459,100269431529326,0), (286386959,72947009527451,1), (289157040,16414242228502,0), (291732840,110691762815752,0), 
  (294226020,68221644475102,0), (295815240,124485556454377,0), (296709599,62462062579976,1), (297103259,98933206514201,1), (306180000,39702454751077,0), (307527959,83891576285576,1), 
  (309350459,56569154283701,0), (312120540,109768017117877,0), (318778740,91729845966877,1), (320032739,42037750571876,0), (320066759,82555351270451,0), (321489000,59901809551702,0), 
  (324367859,88695747157076,1), (328858499,14311168163351,1), (330005340,98135407128877,0), (332313959,40191299039951,1), (334087740,111929200767502,1), (337091220,23892249615352,0), 
  (342636599,29706352092476,0), (342996239,25659895328126,1), (344452500,27146099064202,1), (344779740,94008880850002,1), (355462020,22909578300727,0), (357051240,79173490280002,0), 
  (360054720,117246024504727,0), (365600099,13328496848726,1), (365959739,9282040084376,1), (367743240,61253170362502,0), (370294859,55940036669576,1), (374785499,107664943052726,1), 
  (375145139,103618486288376,1), (375363720,11335893928477,0), (378240959,7435588552451,1), (382725000,14589743377327,1), (387317700,108926189581327,0), (391241340,52823340954502,0), 
  (397748999,91287087808976,1), (399381959,18380155310576,0), (401204459,117167218685576,0), (405688500,107943518266702,1), (411527099,106682271738101,1), (411629040,51899595256627,1), 
  (411886739,102635814973751,1), (411920759,17043930295451,1), (416698020,103706997503227,0), (421072139,70862775800876,0), (425590200,96369833894452,0), (429513840,40266985267627,0), 
  (433596240,54060778906252,1), (434592540,19143884769127,0), (434884259,666075051701,1), (439185359,6806470938326,1), (439661520,70951287015727,1), (443961000,95387162579827,0), 
  (444035639,54484920557126,1), (444288240,36140458988752,0), (445308959,111733930199951,1), (449901540,39343239569752,0), (452477340,7511274780127,0), (454970520,91150641816352,1), 
  (457454099,73926561250601,0), (457847759,110397705184826,1), (459563220,59377602643477,1), (462148859,116538101071451,1), (463862700,83813478207577,1), (466639499,42153522077726,1), 
  (470094959,68033652954326,0), (480777239,53502249242501,1), (482233500,82830806892952,1), (491235959,78978219712451,1), (503774759,77641994697326,0), (505197000,50075096405452,0), 
  (511137540,120140658772252,1), (514199459,62600364468701,0), (517795740,102102487621252,1), (520799220,14065536469102,0), (526344599,24792995519351,1), (528160500,17319385917952,1), 
  (528487740,84182167703752,0), (529022340,108508048783252,1), (534101040,87384948284752,0), (537162959,46222509224951,1), (549308099,8415140275601,1), (549701759,44886284209826,0), 
  (554002859,51026680096451,0), (558853139,98705129715251,0), (559071720,1509180782227,0), (560126459,29844653981201,1), (563371200,25945056346327,0), (572631239,114100313644376,0), 
  (572665259,28508428966076,1), (576966359,34648824852701,1), (577442520,526509467602,1), (579031740,56790421446877,1), (581816639,82327274471501,1), (584912459,112253862112451,0), 
  (586334700,119298831235702,0), (594340740,76989776247502,0), (595594739,97722458400626,0), (595628759,12130573722326,1), (597344220,115062310472227,1), (600406020,93880284356977,0), 
  (604705500,118316159921077,0), (604780139,65949419227751,0), (607875959,95876006868701,1), (610646040,62272236911002,1), (613221840,30440272121377,0), (617304240,44234065760002,0), 
  (618198599,85391059921226,0), (620307720,82306599984727,0), (624607200,106742475548827,0), (627383999,53618020748351,1), (627743639,49571563984001,1), (630839459,79498151624951,0), 
  (638678520,81323928670102,1), (640267740,11478355272502,1), (641162099,69013204677476,1), (643305240,46513100643127,1), (647570700,73986765061327,0), (650347499,37240165504601,1), 
  (650707139,33193708740251,1), (651494340,17883916434502,0), (655576740,31677710073127,1), (661642020,48568218182602,1), (664485239,48588892669376,1), (666268740,13757390155627,0), 
  (671882040,16960170736627,1), (673310999,20862310260851,1), (673670639,16815853496501,0), (676766459,46742441137451,0), (678540240,125031484962502,1), (688905000,40248383259202,0), 
  (689766840,5327560747627,0), (699729959,30364585893701,0), (704214000,60447738059827,1), (704541240,1201034468752,0), (708806700,28674698886952,1), (710052599,19879638946226,1), 
  (710412239,15833182181876,0), (710446259,56350782880451,0), (712730340,98681335637002,0), (714747359,62491178767076,1), (716812740,112475129275627,1), (719237999,114216085150226,1), 
  (719816220,24438178123477,1), (722693459,13986730649951,1), (727504740,94554809358127,1), (733016099,3501783702476,0), (733118040,97757589939127,0), (733375739,125564812315001,1), 
  (733409759,39972927636701,1), (737710859,46113323523326,1), (742561139,93791773142126,0), (745656959,123718360783076,0), (751002840,86124979950127,1), (755085240,99918773588752,1), 
  (756339239,109186957071251,0), (756373259,23595072392951,0), (765164999,81460374662726,0), (765777240,81998453671252,1), (768620459,107340505539326,1), (771390540,85201234252252,1), 
  (773966340,53369269462627,1), (776459520,10899151121977,0), (779336759,7217217149201,1), (785351700,3561987513202,0), (788128499,65082519418976,1), (788488139,61036062654626,0), 
  (789275340,73568624263252,1), (789761459,118285072297451,1), (791583959,90962650295576,0), (794354040,52445523764752,0), (799423020,104252926011352,0), (801906599,80477703348101,0), 
  (802300259,116948847282326,0), (806601359,123089243168951,0), (808315200,96915762402577,0), (811451639,44658207410876,0), (812238840,40812913775752,1), (812724959,101907217053701,0), 
  (819324720,92679241639102,0), (822386520,71497215523852,0), (824870099,64099848104351,1), (825229739,60053391340001,0), (825263759,100570992038576,0), (834055499,32326808931476,1), 
  (834415139,28280352167126,0), (835688459,85529361809951,1), (839284740,21850996926877,0), (842288220,59923531151602,0), (846587700,84359406715702,0), (847833599,47721992860601,0), 
  (848193239,43675536096251,0), (850511340,28256558088877,1), (852528359,90333532681451,1), (855590040,7133457590377,1), (860474459,41829084564326,0), (860659020,58940859836977,0), 
  (865285740,24130031810002,1), (869551200,51603696228202,0), (873474840,121610332978252,1), (877557240,9294641240002,1), (879982499,125680583820851,0), (880342139,121634127056501,1), 
  (880560720,47367175464727,0), (883437959,25451229320576,1), (887922000,50621024913577,0), (898455359,57577822193951,0), (898931520,46384504150102,1), (900520740,102648416129377,0), 
  (902945999,109302728577101,1), (906401459,9073374076826,0), (907823700,39047340541327,0), (911747340,109053977291377,0), (915829740,122847770930002,0), (916826040,87930876792877,1), 
  (917083739,120651455741876,1), (917117759,35059571063576,0), (921418859,41199966950201,0), (921895020,13628793662602,1), (925909499,92924873333351,1), (926521740,104927451012502,1), 
  (932135040,108130231593502,0), (934710840,76298266803877,1), (938793240,90092060442502,1), (940081259,18681715819826,1), (944382359,24822111706451,0), (949158000,5308958739202,1), 
  (950019840,96497621604502,1), (950505959,3640085591201,1), (955098540,75374521106002,0), (963010739,87895745254376,1), (963044759,2303860576076,1), (967345859,8444256462701,1), 
  (969059700,119844759743827,1), (972196139,56122706081501,0), (972983340,63741911117002,0), (986008259,112035490709201,1), (993371040,62818165419127,1), (995159639,39744850837751,0), 
  (998255459,69671438478701,1), (1000029240,44779994268127,0), (1007332200,107288404056952,0), (1008578099,59186491531226,0), (1008937739,55140034766876,0), (1010394000,86106377941702,0), 
  (1010721240,26859674350627,1), (1013272859,101798031352076,1), (1016334540,30062454931627,0), (1017763499,27413452358351,1), (1021403520,81869857178227,1), (1030295700,74532693569452,0), 
  (1031935259,79279780221701,0), (1034219340,18429844942627,1), (1038301740,32223638581252,1), (1040726999,11035597114601,1), (1041305220,70296172805977,1), (1042359959,64238149993076,0), 
  (1044182459,36915727991201,1), (1048993740,14303318663752,0), (1054505099,26430781043726,1), (1054864739,22384324279376,0), (1059199859,69042320864576,0), (1059676020,69313501491352,1), 
  (1061265240,125577413470627,0), (1063690499,120767227247726,1), (1064050139,116720770483376,0), (1065323459,47860294749326,1), (1068568200,61976337882577,0), (1076574240,19667282894377,1), 
  (1077862259,46524069734201,1), (1079577720,57739817119102,1), (1082163359,52664465620826,1), (1082639520,36557791003852,0), (1086653999,104389372003976,0), (1086939000,60993666567952,0), 
  (1087013639,100342915239626,1), (1090109459,4160017503701,0), (1095455340,99227264145127,0), (1099537740,113021057783752,0), (1105126859,36286610377076,1), (1109617499,88011516760226,0), 
  (1109902500,28237956080452,1), (1109977139,83965059995876,1), (1110764340,119426618945752,0), (1115843040,98303518447252,0), (1120912020,24001435316977,0), (1122501240,80265347296252,0), 
  (1123755239,99360243925001,1), (1123789259,13768359246701,1), (1125538740,115300092666877,1), (1132940639,67587204752126,0), (1136036459,97513792393076,0), (1137810240,100464702096877,1), 
  (1146752759,123499989379826,1), (1148502240,82544382179377,1), (1154115540,85747162760377,1), (1157177459,108458359151201,1), (1158999959,81135937149326,1), (1160773740,67708991609377,0), 
  (1163777220,105781525834102,0), (1168076700,4107916021327,0), (1169322599,70650990201851,0), (1171138500,109035375282952,1), (1171465740,49788671691877,1), (1172000340,74114552771377,0), 
  (1174017359,113262530022701,0), (1177079040,52991452272877,0), (1178507999,38877951028976,1), (1179086220,125980880634727,0), (1181963459,64758081905576,0), (1186447500,3125244706702,1), 
  (1186774740,69988026492502,0), (1192645739,50226678193751,1), (1196980859,96884674778951,0), (1201471499,22500095785226,1), (1201831139,18453639020876,1), (1202049720,93225170147227,1), 
  (1206349200,117661045711327,1), (1209411000,96479019596077,1), (1220420520,92242498832602,0), (1222009740,22396925435002,1), (1224434999,6122240541476,0), (1224794639,2075783777126,1), 
  (1227890459,32002371418076,1), (1229312700,84905335223827,0), (1238572739,17470967706251,0), (1238606759,57988568404826,0), (1243384020,59486788345102,1), (1249031459,42946938176201,1), 
  (1250853959,15624516174326,0), (1256199840,122156261486377,0), (1258693020,79686143145727,0), (1265871359,47751109047701,0), (1267585200,72348979536952,0), (1270361999,99476015430851,0), 
  (1270647000,51166953421702,0), (1270721639,95429558666501,0), (1270974240,118029735207502,0), (1271508840,16246130910127,1), (1271994959,26569082932451,0), (1273817459,125356146307451,1), 
  (1276587540,121232515788502,0), (1284140099,114871199359976,1), (1285956000,71366308222327,0), (1286283240,12119604631252,0), (1290548700,39593269049452,0), (1294958459,10191227688701,1), 
  (1296780959,108978291063701,0), (1298554740,123393699438127,1), (1301558220,35356748285977,1), (1307463239,94446887351876,1), (1307497259,8855002673576,0), (1308919500,38610597734827,0), 
  (1316288999,66720304943351,1), (1319929020,34374076971352,1), (1328821200,27036913362577,0), (1331883000,5854887247327,1), (1332210240,72717669033127,0), (1332744840,97043550112627,0), 
  (1339252499,50342449699601,1), (1342707959,76222580576201,0), (1342892520,1618366483852,1), (1353030599,65737633628726,1), (1355708340,64287839625127,1), (1359790740,78081633263752,1), 
  (1362215999,33964594455851,1), (1365671459,59844725332451,0), (1370482740,60161313346252,1), (1375994099,49359778384976,1), (1376353739,45313321620626,0), (1376387759,85830922319201,0), 
  (1382754240,45325922776252,0), (1385179499,17586739212101,1), (1393980840,51731483938252,1), (1399059540,30608383439752,1), (1399317239,28935466376876,0), (1399351259,69453067075451,0), 
  (1401066720,103597811801602,1), (1404128520,82415785686352,0), (1408428000,106851661250452,1), (1409775959,54411436846826,0), (1411598459,27089014844951,0), (1414368540,50807738240377,1), 
  (1419437520,102615140486977,1), (1421026740,32769567089377,0), (1422314759,53075211831701,0), (1424030220,70842101314102,0), (1431466139,106894057337126,1), (1432253340,39175128251377,1), 
  (1437332040,18052027752877,1), (1443990240,13856601877,0), (1444884599,226212653726,0), (1451293200,62522266390702,1), (1454069999,94562658857726,1), (1455702959,21655726359326,1), 
  (1457525459,120442789734326,0), (1462302720,58285745627227,1), (1465364520,37103719511977,0), (1468207739,105911386022501,0), (1468241759,20319501344201,1), (1469991240,2292891485002,1), 
  (1477033499,78184803613976,1), (1477393139,74138346849626,0), (1478666459,5277871115576,0), (1480488959,104064934490576,1), (1480673520,57303074312602,0), (1482262740,113566986291877,0), 
  (1499996999,61806948370226,1), (1500575220,45729389940352,1), (1503452459,87687079246826,1), (1503637020,24547363825102,0), (1513775099,77202132299351,1), (1514134739,73155675535001,0), 
  (1514168759,113673276233576,0), (1516452840,87216836966377,0), (1518469859,119813672120201,0), (1522960499,45429093126476,1), (1524593459,98631646004951,1), (1526415959,71309224003076,1), 
  (1530900000,16227528901702,1), (1536840540,86293091268502,1), (1541909520,11991008138227,1), (1545923999,29051237882726,1), (1546283639,25004781118376,0), (1560095759,80917565746076,1), 
  (1564396859,87057961632701,0), (1568887499,12673382638976,1), (1569172500,3671173214827,0), (1569499740,70533955000627,0), (1570520459,65875935517451,0), (1572342959,38553513515576,1), 
  (1577688840,41904770792002,1), (1580182020,125544137828227,1), (1581771240,55698564430627,0), (1584774720,93771098655352,0), (1587360359,70680106388951,0), (1592136000,97024948104202,1), 
  (1592210639,118358556007751,0), (1603145520,92788427340727,0), (1604734740,22942853943127,1), (1605629099,11690711324351,0), (1607772240,57977599313752,0), (1610323859,54302251145201,1), 
  (1614814499,106027157528351,0), (1615961340,29348415105127,1), (1618269959,5797803028076,1), (1620043740,43142208743752,0), (1626109020,60032716853227,0), (1628592599,121422341457476,1), 
  (1630735740,25221888826252,0), (1636349040,28424669407252,1), (1638137639,85602845520251,0), (1641233459,115529433161201,1), (1641418020,80232071653852,1), (1650310200,72894908045077,0), 
  (1651915739,100998029449376,1), (1653372000,51712881929827,1), (1654233840,16792059418252,0), (1659312540,121778444296627,1), (1661101139,69224990276501,1), (1661319720,68658387281602,0), 
  (1662374459,364514542451,1), (1664196959,99151577917451,0), (1668681000,71912236730452,1), (1669008240,12665533139377,1), (1674519599,88666630969976,0), (1674913259,125137774904201,0), 
  (1677197340,110145834307627,1), (1679214359,5168685413951,0), (1681279740,123939627946252,1), (1684283220,35902676794102,1), (1685337959,110096144675576,1), (1691644500,39156526242952,1), 
  (1691971740,106019308028752,0), (1697585040,109222088609752,1), (1697842739,68242318961876,1), (1697876759,108759919660451,0), (1702177859,114900315547076,1), (1704243240,91183917458752,1), 
  (1706668499,40515736553351,1), (1710123959,66395867429951,1), (1720806239,51864463718126,1), (1725141359,98522460303326,0), (1729917000,26600170556077,1), (1729991639,20091424545251,0), 
  (1738433340,64833768133252,0), (1740926520,22363649792602,1), (1742515740,78627561771877,0), (1745519220,116700095996602,0), (1748104859,82144605059576,1), (1749818700,15026486183827,1), 
  (1752880500,119953945445452,0), (1752955139,3713569301501,0), (1753742340,85033122933877,0), (1754228459,60962578944326,1), (1756050959,33640156942451,1), (1758821040,63910022435377,0), 
  (1763890020,115717424681977,1), (1765479240,45871851284377,1), (1766733239,19108753230626,1), (1768189500,14043814869202,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 69571012447414, [
  (3086219,97810449730232,1), (3136439,5910520008632,1), (15955380,121577375305864,1), (18395219,112004590941482,0), (21836099,92375081516957,0), (22443480,31519968741739,1), 
  (24995099,31248419670707,0), (29689740,103808182264264,0), (30692639,31459974188882,1), (32148900,3076920157789,1), (32649599,38345490276332,1), (33572999,61220761319957,1), 
  (34690799,82274537563457,1), (35857080,32372657078239,0), (37145099,106569222728207,0), (38347139,38557044794507,0), (42345299,89371608169082,0), (44420519,10025145623732,1), 
  (45406980,74102392375489,1), (46937880,76941220617739,0), (52075019,17122216229357,0), (59729519,24219286834982,0), (61882380,80632737196489,1), (68370480,116684816009239,1), 
  (68890500,71208797971789,1), (72026939,69784155459257,0), (79631219,42671670409607,0), (81784080,117537504345739,1), (84802140,79896513608389,1), (87285719,49768741015232,0), 
  (91854000,113791221605539,1), (98381099,37236302196332,1), (98580240,105445967788639,1), (104747580,34010442602614,1), (107809380,39688099087114,1), (109194599,109316196332582,0), 
  (110117999,6081981999332,1), (111235799,27135758242832,1), (114297480,75740177899864,1), (114817500,30264159862414,1), (114892139,109527750850757,1), (115828380,78579006142114,0), 
  (116849099,116413266938207,1), (118890299,34232828848457,1), (121344599,58527514013207,1), (121543740,21918906045514,1), (124002900,47297129315914,0), (126544799,41329899454082,1), 
  (130772880,82270522720864,0), (137260980,118322601533614,1), (138791880,121161429775864,1), (144507240,64501329679264,0), (146966400,89879552949664,1), (150674580,119175289870114,0), 
  (153736380,124852946354614,1), (156176219,113642376465857,1), (156226439,21742446744257,0), (171485219,1727032300232,1), (176656140,124116722766514,0), (179139719,8824102905857,1), 
  (182580599,115304078858207,0), (183708000,31901945386789,1), (184718880,80216791666489,0), (187780799,98106464299082,0), (190235099,122401149463832,1), (191437139,54388971530132,0), 
  (192893400,48934914840289,1), (193394099,61274487617582,0), (194317499,84149758661207,1), (195435299,105203534904707,1), (196601580,78230651760739,0), (197889599,3388734692582,0), 
  (199091639,61486042135757,0), (199619640,40589661023389,1), (199663380,83908308245239,1), (206151480,119960387057989,1), (206671500,74484369020539,1), (207682380,122799215300239,1), 
  (209626499,98343899872457,0), (212819519,40051213570607,0), (222583140,83172084657139,1), (229114980,36433325314864,1), (229635000,117066792654289,0), (230645880,39272153557114,0), 
  (236361240,108721538837389,0), (238820400,7990276730914,1), (240375719,65600667750857,0), (242528580,37286013651364,1), (248030219,72697738356482,0), (259125599,60165299537582,0), 
  (259324740,25194477094264,1), (260327639,118262606980757,1), (261783900,50572700364664,0), (262284599,125148123068207,1), (265492080,79868437285114,1), (266780099,67262370143207,0), 
  (270862499,29010979340582,0), (271980299,50064755584082,0), (275041980,121598172582364,1), (277593599,13232778902582,0), (278516999,36108049946207,0), (279634799,57161826189707,1), 
  (282089099,81456511354457,0), (282288240,67776900728014,0), (285248099,20329849508207,0), (286171499,43205120551832,0), (287289299,64258896795332,1), (288455580,122450860918864,1), 
  (289364519,111021919626857,1), (291473640,84809870181514,0), (291517380,2019032026489,1), (297019019,118118990232482,1), (298005480,38071110839239,0), (299536380,40909939081489,1), 
  (304673519,125216060838107,0), (309316439,37574373479882,0), (314437140,1282808438389,0), (314480880,44601455660239,0), (322499880,83492362715239,0), (324625439,51768514691132,0), 
  (328215240,26832262618639,1), (332229719,24656029641482,0), (337400640,43865232072139,1), (337444380,87183879293989,1), (339884219,31753100247107,1), (343325099,12123590822582,1), 
  (344527139,70220898265757,0), (348525299,121035461640332,1), (350979599,19220661428207,0), (351178740,69414686252389,0), (353637900,94792909522789,0), (355061999,107078756002457,1), 
  (356179799,2023046869082,0), (361793099,91300555564457,1), (362716499,114175826608082,1), (363834299,9120117474707,1), (366895980,39708896363614,0), (373564019,62980210911857,1), 
  (374142240,111997109886139,1), (380309580,40561584700114,1), (383371380,46239241184614,0), (389859480,82291319997364,1), (393515939,115642150141757,0), (397105740,28470048143014,1), 
  (399564900,53848271413414,1), (401120219,88529665092107,0), (408824939,3726805976132,0), (416429219,102723806303357,0), (419870099,83094296878832,1), (420069240,71052471776764,1), 
  (423029099,21967635032582,1), (426236580,125726431967614,1), (427524599,90191367484457,1), (430683599,29064705638207,0), (435179099,97288438090082,1), (436306500,121980149227414,1), 
  (436381139,29276260156382,1), (440379299,80090823530957,1), (443032740,113634895410514,1), (444035639,36373330762007,0), (445491900,12903633304039,1), (445992599,43258846849457,1), 
  (446915999,66134117893082,0), (449200080,42199370224489,0), (450109019,7841431591232,1), (457763519,14938502196857,0), (458749980,83929105521739,1), (459270000,38453087484289,0), 
  (460280880,86767933763989,1), (465418019,22035572802482,0), (475181640,47140803120889,0), (475225380,90459450342739,0), (477715439,67600441426757,1), (481713480,402043778614,0), 
  (482233500,81035511118039,0), (483244380,3240872020864,0), (485319719,40487956377107,1), (488959740,72690257301139,1), (504069599,35052588163832,1), (504676980,42984467412364,1), 
  (511923240,115272680934889,1), (515806499,3898267966832,0), (518090580,43837155748864,1), (521152380,49514812233364,0), (544072140,48778588645264,1), (544115880,92097235867114,0), 
  (550603980,2039829302989,0), (554260439,12461662106132,0), (561864719,111458662433357,0), (561914939,19558732711757,1), (564017580,2892517639489,0), (567035640,91361012279014,1), 
  (567079380,8570174123989,1), (574087500,125255720276164,1), (575098380,47461081178989,1), (581816639,38011116286382,0), (583272900,16179204352789,0), (583773599,44896632373832,0), 
  (588269099,113120364825707,0), (589471139,45108186892007,0), (590042880,51152597757739,1), (591428099,51993702979457,0), (592351499,74868974023082,1), (593469299,95922750266582,1), 
  (597051000,41728658533039,1), (597125639,52205257497632,1), (599082599,59090773585082,1), (603578099,1205020660082,1), (606236400,58761627986539,1), (608778299,110116891477832,0), 
  (609944580,88057364906989,1), (610853519,30770428932482,0), (613006380,93735021391489,0), (619494480,3677614827364,1), (621025380,6516443069614,0), (626162519,44964570143732,1), 
  (629199900,101344051620289,1), (632908080,4530303163864,0), (635969880,10207959648364,0), (638409719,56319883112732,0), (638459939,90529438768007,1), (642457980,46260038461114,1), 
  (646064219,63416953718357,1), (658933380,52790383282114,1), (661373219,77611094929607,0), (664814099,57981585505082,1), (665421480,88842462094864,1), (665941500,43366444057414,1), 
  (666016139,116078892948257,0), (672468599,65078656110707,0), (675126900,60399413510914,0), (675627599,3951994264457,1), (676550999,26827265308082,0), (677668799,47881041551582,1), 
  (681853140,52054159694014,0), (681896880,95372806915864,0), (684205499,33924335913707,0), (687398519,101741134988732,1), (688905000,85948867691164,0), (691859999,41021406519332,1), 
  (695053019,108838205594357,1), (695631240,77603613874264,0), (701798580,6168088688239,0), (704860380,11845745172739,0), (711348480,47897823985489,0), (715004939,35390659447382,0), 
  (718594740,120186037508014,1), (722609219,8278174397732,0), (722659439,42487730053007,0), (727823880,54428168806489,0), (734832000,45004229581789,0), (735842880,93319075861489,1), 
  (737918219,22472315608982,0), (741359099,2842806184457,1), (742561139,60940113627632,0), (744518099,67825629715082,0), (747725580,91332935955739,1), (750215639,68037184233257,1), 
  (753095999,97797971364332,1), (757275480,6953185876114,0), (757795500,87586653215539,1), (757870139,75134254838882,1), (758806380,9792014118364,1), (759827099,82019770926332,0), 
  (761868299,125948818213457,1), (765524639,82231325444507,1), (766980900,104619622669039,1), (767481599,89116841531957,0), (768404999,111992112575582,1), (770689080,7805874212614,0), 
  (771598019,53699426273732,0), (773707140,96274368852139,1), (779252519,60796496879357,1), (780238980,49535609509864,0), (787485240,121823823032389,0), (789944400,21092560925914,0), 
  (793652580,50388297846364,1), (796670640,12747307109014,0), (796714380,56065954330864,0), (803202480,92118033143614,0), (804733380,94956861385864,0), (806808719,86345951059607,1), 
  (806858939,120555506714882,1), (814463219,93443021665232,0), (819634140,55329730742764,0), (819677880,98648377964614,1), (822117719,100540092270857,0), (826686000,89224438739914,1), 
  (826760639,12898404912632,1), (827696880,11429799642739,0), (833213099,88007653451957,1), (835871400,106257408193414,0), (836372099,26880991605707,1), (840867599,95104724057582,1), 
  (842069639,27092546123882,1), (846067799,77907109498457,1), (848143019,124670132329982,1), (849129480,51173395034239,0), (852604499,63950403860582,0), (856375740,123461608556764,0), 
  (862543080,52026083370739,0), (863452019,12754788164357,1), (865561140,14385092633389,1), (872613000,48279800630539,1), (879339240,39934546813639,0), (883403939,65416727394257,1), 
  (885506580,94608507004489,1), (895576500,90862224264289,0), (898662719,45401312950232,0), (905262599,90754627056332,1), (909758099,32868874131332,1), (911531880,16759101745864,0), 
  (913840499,120726968705582,1), (914958299,15671259572207,1), (917412599,39965944736957,0), (919550880,55650008800864,1), (921494999,1714553934332,0), (925067099,47063015342582,0), 
  (925266240,125099394081139,0), (929149499,8811624539957,0), (930267299,29865400783457,1), (931433580,53663868895114,1), (934451640,16022878157764,1), (934495380,59341525379614,0), 
  (942514380,98232432434614,1), (950688900,66950555608414,0), (952294439,3180877468007,1), (957458880,101923949013364,0), (959948939,10277948073632,0), (965477880,14705370691489,0), 
  (967603439,17375018679257,0), (971193240,84154755971764,0), (973652400,109532979242164,0), (980378640,101187725425264,1), (980422380,18396887270239,1), (982862219,123469089612107,0), 
  (986303099,103839580187582,0), (986910480,54448966082989,0), (988441380,57287794325239,0), (994156740,627694228639,1), (996615900,26005917499039,1), (997116599,49809988946957,1), 
  (1001612099,118033721398832,1), (1002814139,50021543465132,1), (1011404880,99870217958989,0), (1013348999,86879401201832,1), (1016542019,28586714899982,1), (1023287580,97884078053239,0), 
  (1024196519,35683785505607,1), (1026305640,60243087315889,0), (1026349380,103561734537739,0), (1044148439,88345724735507,0), (1046251080,14357016310114,1), (1049269140,102825510949639,1), 
  (1049312880,20034672794614,0), (1051752719,61233239685857,0), (1056321000,10610733569914,1), (1057331880,58925579849614,1), (1062848099,48700800866957,1), (1064050139,106798108310132,0), 
  (1066007099,113683624397582,1), (1069214580,56939439943864,1), (1070502599,55797871472582,0), (1072276380,62617096428364,1), (1074584999,17546480669957,1), (1078157099,62894942078207,0), 
  (1078764480,98669175241114,0), (1079284500,53193157203664,0), (1079359139,120992249521382,0), (1080295380,101508003483364,0), (1081316099,1768280231957,1), (1082239499,24643551275582,1), 
  (1083357299,45697327519082,1), (1086010740,44847903386764,1), (1087013639,1979834750132,1), (1092178080,99521863577614,1), (1093087019,99557420956232,1), (1095196140,61880872840264,0), 
  (1108396019,113751562167482,1), (1108974240,87430327020514,1), (1115141580,15994801834489,1), (1118203380,21672458318989,1), (1124691480,57724537131739,0), (1134396900,29281488547789,0), 
  (1135952219,13191530970857,1), (1141123140,20936234730889,0), (1141166880,64254881952739,0), (1147047599,659092151957,0), (1147654980,100306960765489,0), (1148175000,54830942728039,1), 
  (1148249639,58756399595132,1), (1152247799,109570962969707,0), (1154901240,46485688911139,1), (1157360400,71863912181539,0), (1158784499,95614257331832,1), (1159902299,116668033575332,0), 
  (1161068580,101159649101989,1), (1162356599,14853233363207,1), (1164086640,63518658364639,0), (1164130380,106837305586489,0), (1165515599,79836056893832,1), (1166438999,102711327937457,1), 
  (1167556799,123765104180957,1), (1169632019,44418641635607,1), (1171138500,97413366361789,0), (1177864740,89068112544889,0), (1184032080,17632587358864,0), (1187093880,23310243843364,1), 
  (1194102000,13886304618664,0), (1204892939,111274722076757,1), (1206995580,60215010992614,0), (1210013640,22574020255264,0), (1212497219,84162237027107,1), (1217065500,56468728252414,0), 
  (1218076380,104783574532114,1), (1220151719,91259307632732,1), (1223592599,71629798208207,1), (1224794639,3617620274507,1), (1231247099,78726868813832,1), (1232449139,10714690880132,1), 
  (1233020880,108475091110864,0), (1234406099,17600206967582,0), (1235329499,40475478011207,1), (1238901599,85823939419457,1), (1240029000,99051151886164,0), (1240103639,17811761485757,1), 
  (1242983999,47572548616832,0), (1246556099,92921010025082,0), (1246755240,90705898069264,1), (1247758139,24908832091382,0), (1249715099,31794348178832,1), (1250638499,54669619222457,0), 
  (1252922580,19270372883239,0), (1255940640,107738867522764,1), (1255984380,24948029367739,1), (1261486019,3474003526232,0), (1262992500,15524090143039,1), (1269718740,7178836326139,1), 
  (1272177900,32557059596539,1), (1273783439,49038872150507,0), (1275886080,61852796516989,0), (1285956000,58106513776789,0), (1289092439,63233013361757,1), (1292682240,49761259959889,0), 
  (1295141400,75139483230289,1), (1301911380,110112876635239,0), (1308994139,81685396936382,0), (1309930380,22894298313364,0), (1312992299,6390474934082,1), (1315446599,30685160098832,0), 
  (1315645740,92343683593639,1), (1318605599,95667983629457,0), (1319528999,118543254673082,1), (1320646799,13487545539707,0), (1321813080,20908158407614,0), (1323101099,37782230704457,0), 
  (1326260099,102765054235082,0), (1328301299,20584616145332,1), (1331362980,62637893704864,1), (1334837999,6627910507457,0), (1338609240,8816621850514,0), (1344776580,63490582041364,1), 
  (1347838380,69168238525864,1), (1354846500,59744299301164,0), (1357982939,997163435507,1), (1364031900,76777268754664,1), (1365587219,99994163762732,1), (1365637439,8094234041132,1), 
  (1367740080,106073005675114,0), (1370801880,111750662159614,0), (1373241719,107091234368357,1), (1377810000,102326722934914,1), (1378820880,24532083837739,0), (1384337099,94558795549457,0), 
  (1384536240,93981469118014,0), (1386995400,119359692388414,0), (1390703580,22545943931989,0), (1393765380,28223600416489,0), (1397191799,84458251595957,1), (1399646099,108752936760707,0), 
  (1400253480,64275679229239,0), (1400848139,40740758827007,0), (1402805099,47626274914457,1), (1404846299,91555322201582,0), (1407499740,10454407374889,1), (1408502639,47837829432632,1), 
  (1409958900,35832630645289,0), (1411382999,77598616563707,0), (1412500799,98652392807207,1), (1416685140,27487376828389,1), (1416728880,70806024050239,1), (1423216980,106858102862989,0), 
  (1423737000,61382084825539,0), (1424747880,109696931105239,0), (1429885019,33500071473107,0), (1430463240,53036831008639,1), (1432922400,78415054279039,0), (1442132219,44855384442107,1), 
  (1446700500,103964508459289,1), (1447711380,26169869362114,1), (1449786719,51952455047732,1), (1453426740,95619254642389,0), (1457441219,59049525653357,0), (1462655880,29861385940864,1), 
  (1469664000,20437446716164,0), (1469738639,104614394277632,1), (1476191099,53614157440082,1), (1481391299,36416542880957,0), (1482557580,66766153090114,0), (1485575640,29125162352764,1), 
  (1485619380,72443809574614,1), (1487004599,125694051576332,0), (1487927999,22459837243082,0), (1493638380,111334716629614,0), (1498775519,97373706923732,0), (1499353740,54674616533014,1), 
  (1508582880,115026233208364,1), (1515070980,24968826644239,1), (1524776400,122635263437164,0), (1526331719,122923161103982,1), (1531546380,31499171465239,0), (1533986219,3910746332732,1), 
  (1534036439,38120301988007,1), (1538554500,22075232240539,0), (1541640719,11007816938357,0), (1545280740,13729978423639,1), (1546283639,49475614957007,0), (1551448080,68403938614489,0), 
  (1552736099,124584863496332,0), (1553938139,56572685562632,1), (1554509880,74081595098989,0), (1556818499,86333472693707,0), (1560390599,5572448725082,0), (1560997980,110133673911739,0), 
  (1561592639,63669756168257,0), (1562528880,112972502153989,1), (1564472999,93430543299332,0), (1568045099,12669519330707,0), (1571204099,77652342861332,1), (1572127499,100527613904957,0), 
  (1574411580,110986362248239,0), (1577473380,116664018732739,1), (1595272439,94896866833007,0), (1600393140,115927795144639,1), (1602876719,67784381783357,1), (1602926939,101993937438632,0), 
  (1607445000,23713017764914,0), (1610581439,109091008044257,1), (1616630400,40745987218414,0), (1618185719,81978522994607,1), (1625840219,89075593600232,0), (1629281099,69446084175707,0), 
  (1629888480,111771459436114,1), (1631419380,114610287678364,0), (1634481299,52248469616582,1), (1636935599,76543154781332,1), (1638137639,8530976847632,0), (1640094599,15416492935082,0), 
  (1641017999,38291763978707,0), (1646363880,118301804257114,1), (1648672499,45388834584332,1), (1649790299,66442610827832,1), (1653372000,108877865032414,1), (1656326999,52485905189957,0), 
  (1660098240,100532611215514,0), (1667174519,1290289493732,0), (1676335500,25350803289289,0), (1679471939,46855158118007,0), (1683061740,17005549472389,1), (1685520900,42383772742789,1), 
  (1687076219,19742673068357,1), (1687126439,53952228723632,0), (1689229080,71679509663239,0), (1692247140,34038518925889,0), (1692290880,77357166147739,1), (1694780939,61049299329257,1), 
  (1700309880,116248073202739,0), (1707028139,72404612298257,1), (1713480599,21404375460707,0), (1714682639,79501682903882,0), (1716639599,86387198991332,1), (1717562999,109262470034957,0), 
  (1721742480,29882183217364,1), (1722262500,110515650556789,1), (1723273380,32721011459614,0), (1725217499,116359540640582,1), (1728789599,35598516671957,0), (1728988740,102170396739889,1), 
  (1731447900,1439134633414,1), (1733989799,18400902112832,1), (1735156080,30734871553864,0), (1743719519,72260995549982,0), (1746236880,75303435093364,1), (1751952240,18643334996764,1), 
  (1761137640,35676304450264,1), (1763621219,90713379124607,1), (1767669480,115047030484864,0), (1768189500,69571012447414,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 15966362177567, [
  (6358500,60232787505692,0), (7354919,51341762617546,1), (9639000,336631185692,0), (10372979,18745151295271,0), (10416719,82241316177421,0), (19558379,111443811974896,1), 
  (21667500,117009352350692,0), (24948000,57113196030692,0), (27621000,111064797484442,0), (30318419,93924186251296,0), (30618000,3410006490692,0), (30692639,76682550790246,0), 
  (32724000,87953823973817,1), (33336479,61327574929021,0), (39878039,43271726092996,0), (52285500,104452996663817,0), (53656139,119264974423996,0), (56299979,103909998562771,1), 
  (56343719,41296678068046,0), (56708219,108029939037421,1), (61236000,116963136180692,1), (62841539,85854149726746,0), (63342000,75397468286942,1), (67594500,35120076131942,1), 
  (76245419,52979548141921,0), (76545000,47630215648817,1), (82903500,91896640976942,0), (85805039,2327087983621,0), (88448879,113081597499271,1), (91854000,104406780493817,1), 
  (93960000,62841112600067,0), (99208919,95561971775671,0), (99583139,78320336314621,0), (102226979,62965360453396,0), (102270719,352039958671,0), (107163000,35073859961942,1), 
  (108768539,44909511617371,1), (109147500,117165331924442,0), (111699000,42555102480692,1), (111820500,45007448001317,0), (113521500,79340285290067,1), (122172419,12034910032546,1), 
  (122546639,120902759948371,0), (125234219,42934463592421,1), (127129500,101784012846317,1), (128830500,10007364758192,1), (136485000,38395647180692,0), (137781000,22517504275067,0), 
  (139765500,104608976237567,0), (142438500,32451092314442,0), (145135919,54617333666296,1), (145510139,37375698205246,0), (148153979,22020722344021,1), (148197719,85516887226171,1), 
  (148562219,26140662818671,1), (155074500,35276055705692,0), (157747500,89227657159442,0), (160744500,107682351542567,1), (167103000,25839291493817,1), (169994819,116328052360921,1), 
  (170383500,92052620550692,1), (171161219,1989825483046,1), (173056500,19894736627567,1), (182412000,82615856338817,0), (188365500,76671301472567,0), (191362500,95125995855692,1), 
  (193468500,53560327961942,1), (200622539,89129720775496,1), (203266379,73774744914271,0), (213030000,70059500651942,1), (214400639,39013483729621,0), (217088219,87154672750546,1), 
  (217452719,27778448343046,0), (221980500,82569640168817,1), (224086500,41003972275067,0), (226516500,90050882687567,1), (236989919,98837542824421,0), (238885319,117965837885296,0), 
  (240051719,3627611007421,0), (241825500,20717962155692,0), (243648000,57503144965067,1), (252598500,70013284481942,1), (257134500,77494527000692,1), (261848819,34438776142171,0), 
  (262971479,108823355135896,0), (263015219,46210034641171,0), (263379719,112943295610546,0), (267907500,680363950067,1), (272443500,8161606468817,1), (283291139,40651269253996,0), 
  (285934979,25296293392771,1), (285978719,88792458274921,1), (286343219,29416233867421,0), (287752500,64938171313817,0), (287874000,67390516834442,0), (292476539,7240444556746,0), 
  (295120379,117994954072396,1), (297229500,4002151168817,1), (303061500,121714736158817,0), (305880419,100475328348796,1), (308942219,5265396531796,1), (312538500,60778716013817,1), 
  (313834500,44900573108192,1), (315819000,882559693817,1), (328843919,16948266605671,0), (329218139,125816116521496,0), (331128000,57659124538817,1), (331861979,110461140660271,0), 
  (331905719,47847820165546,1), (332270219,114581081134921,1), (343156500,48222360326942,1), (349110000,42277805460692,0), (352107000,60732499843817,0), (352181639,42289054778371,0), 
  (353702819,78658985300296,1), (354213000,19166831950067,0), (354825479,26934078917146,1), (361367039,8878230081121,0), (364010879,119632739596771,0), (369522000,75943396795067,1), 
  (382725000,48176144156942,0), (387261000,55657386675692,1), (398034000,104952709001942,0), (398108639,1344416668996,1), (399629819,37714347190921,0), (400752479,112098926184646,0), 
  (400796219,49485605689921,1), (401160719,116218866659296,1), (404392500,23109648953192,1), (407294039,94043077348621,0), (413343000,35619788470067,0), (415449000,120163605953192,0), 
  (417879000,43101030988817,0), (419701500,79886213798192,1), (430636500,48378339900692,0), (435010500,10553293266317,0), (443661419,103750899397546,0), (443961000,23063432783192,1), 
  (444035639,86509263936496,0), (445945500,105154904745692,0), (446723219,8540967580546,0), (448497000,30544675301942,1), (448618500,32997020822567,0), (455864879,37743463378021,1), 
  (457974000,95718140533817,1), (459270000,79839997628192,0), (463806000,87321240146942,1), (468520319,39352132715296,1), (469642979,113736711709021,0), (470051219,117856652183671,0), 
  (476184539,95680862872996,1), (476563500,92598549058817,0), (479115000,17988319615067,1), (479236500,20440665135692,0), (482233500,38895359518817,0), (484339500,123439177001942,1), 
  (489588419,62806261288171,1), (491872500,23265628526942,0), (492606479,30209649965896,1), (494545500,77217229980692,0), (503901000,13828864315067,0), (507181500,80042193371942,1), 
  (509854500,7884309448817,1), (512851500,26339003831942,1), (512926139,88147049460871,1), (515569979,72792073599646,0), (530266500,41549900783192,0), (534519000,1272508628192,0), 
  (535889639,4619987717746,0), (538577219,52761176738671,1), (538941719,119494437708046,0), (547718879,81963672536146,1), (549828000,58049073473192,0), (558478919,64444046812546,1), 
  (558778500,70559212990067,0), (558853139,47202411351496,0), (560374319,83572341873421,0), (561905219,35967375964921,1), (563314500,78040455508817,0), (568038539,13791586654246,1), 
  (570682379,124546096169896,1), (574087500,1226292458192,0), (578623500,8707534976942,1), (584504219,11816538629296,1), (584868719,78549799598671,1), (589396500,58002857303192,0), 
  (591002039,56374010287996,0), (591381000,13984843888817,1), (593645879,41019034426771,0), (593932500,65484099821942,0), (594054000,67936445342567,1), (604405919,23499408703171,0), 
  (604705500,114779422148192,1), (606301319,42627703764046,1), (607423979,117012282757771,1), (618718500,61324644521942,1), (620014500,45446501616317,1), (624672000,55380089655692,1), 
  (627369419,66081832336921,1), (627743639,48840196875871,0), (629264819,85210127397796,0), (630387479,33485221014646,0), (630431219,96981385896796,0), (634027500,118101209366942,0), 
  (636929039,15429372178621,1), (645084000,89045680990067,0), (649336500,48768288835067,1), (650707139,91422620509621,1), (652228319,1683065654671,0), (652617000,114981617891942,0), 
  (653350979,76067644648396,1), (653394719,13454324153671,1), (653759219,80187585123046,1), (655290000,42823733968817,1), (658287000,61278428351942,0), (662536379,42656819951146,1), 
  (667926000,45648697360067,1), (673296419,25137194227546,0), (673670639,7895558766496,0), (675191819,44265489288421,1), (676358219,56036747787421,0), (682856039,100594219446121,1), 
  (685499879,85239243584896,0), (691011000,7156404771317,1), (699277979,35123006539021,1), (705819539,17067157702996,0), (706320000,63932969616317,0), (708463379,1712181841771,0), 
  (708750000,112979880028817,0), (710572500,23655577461317,0), (719223419,110302041495046,0), (721118819,3320851179046,0), (722241479,77705430172771,0), (722285219,15092109678046,0), 
  (722649719,81825370647421,0), (724059000,43646959496942,1), (734832000,92942281823192,1), (736938000,51376613929442,0), (741190500,11099221774442,0), (744082319,45903274812796,0), 
  (745204979,120287853806521,1), (745613219,124407794281171,0), (750141000,23609361291317,0), (752125500,105700833253817,0), (754677000,31090603810067,1), (754798500,33542949330692,1), 
  (756499500,67875786619442,1), (765150419,69357403385671,1), (767434500,36367912721942,1), (768168479,36760792063396,1), (769986000,87867168655067,1), (785295000,18534248123192,1), 
  (788113919,111939827019421,1), (791131979,79343215697146,1), (791540219,83463156171796,1), (794772000,83707713355067,1), (796068000,67829570449442,0), (797673539,61287366861121,0), 
  (798052500,23811557035067,0), (810081000,14374792823192,1), (811077419,28412765276296,1), (812972819,47541060337171,1), (814095479,121925639330896,1), (814139219,59312318836171,1), 
  (814503719,126045579805546,0), (819031500,26884932340067,0), (828670500,11255201348192,1), (834340500,83661497185067,1), (835936319,90123483970921,1), (836446500,42095829291317,0), 
  (837102719,101894742469921,1), (837467219,42518518062421,1), (840699000,1818437136317,0), (843600539,20342728751746,0), (846244379,4987752890521,0), (851755500,98872394136317,1), 
  (856008000,58595001981317,0), (860022479,80981001221521,1), (860066219,18367680726796,1), (864958500,71105141498192,1), (869494500,78586384016942,1), (871317000,115371566826317,1), 
  (880267500,1772220966317,0), (880342139,12808915339621,1), (881863319,49178845861546,1), (882985979,123563424855271,1), (884803500,9253463485067,1), (889527539,105507576019246,1), 
  (895576500,58548785811317,1), (897682500,16983117917567,1), (900112500,66030028330067,0), (901935000,102815211139442,0), (902931419,72632974434421,1), (903305639,55391338973371,0), 
  (904826819,91761269495296,1), (905993219,103532527994296,1), (906357719,44156303586796,1), (915134879,6625538414896,1), (917244000,33482290607567,1), (926194500,45992430124442,1), 
  (926269139,97973762607121,1), (928179000,1974416710067,1), (929321219,86738727220546,1), (930730500,53473672643192,1), (932553000,90258855452567,0), (938098379,49207962048646,1), 
  (941503500,102768994969442,0), (943488000,58750981555067,0), (948858419,31688336325046,0), (958797000,115527546400067,1), (961348500,40917316956317,0), (961470000,43369662476942,0), 
  (971821919,74270759958796,0), (973717319,93399055019671,1), (974106000,46194625868192,0), (979776000,118600921705067,0), (981882000,77035253811317,1), (989415000,102971190713192,1), 
  (995085000,49268001173192,0), (996680819,9871993276546,1), (997847219,21643251775546,0), (1001443500,93534426501317,1), (1010394000,106044566018192,0), (1012500000,64478898124442,0), 
  (1018123139,16084486388371,1), (1027308539,108783147067996,1), (1027809000,121255462969442,1), (1030239000,44192888005067,1), (1032061500,80978070814442,1), (1040712419,75908545483171,0), 
  (1041012000,93488210331317,0), (1041086639,58666910022121,1), (1043118000,51922542437567,0), (1043774219,106808099043046,1), (1045548000,100969452850067,1), (1047370500,11645150282567,1), 
  (1050272039,25256085324871,1), (1052915879,9901109463646,0), (1062679500,68421715127567,1), (1065571319,11509778800921,0), (1066693979,85894357794646,0), (1066737719,23281037299921,0), 
  (1067102219,90014298269296,0), (1071630000,80931854644442,0), (1073235539,67838508958621,1), (1076166000,88413097163192,1), (1086639419,34963907373796,1), (1088534819,54092202434671,1), 
  (1089657479,2367296051521,1), (1089701219,65863460933671,1), (1090065719,6487236526171,1), (1091475000,19080176631317,1), (1091596500,21532522151942,0), (1102248000,68375498957567,1), 
  (1104232500,24357485543192,1), (1106784000,75856741476317,1), (1106905500,78309086996942,0), (1109977139,60304695546496,1), (1111498319,96674626068421,0), (1112664719,108445884567421,0), 
  (1119162539,26893870849246,0), (1122093000,6523820944442,1), (1122214500,8976166465067,0), (1125211500,27430860848192,1), (1127317500,111974678331317,1), (1131570000,71697286176317,1), 
  (1132566419,120128754641296,1), (1132940639,102887119180246,0), (1135628219,24918822824296,1), (1140520500,84207425693192,1), (1144769879,54121318621771,0), (1146879000,2364365644442,1), 
  (1150159500,68577694701317,1), (1152832500,122529296155067,1), (1155529919,36601692898171,0), (1157425319,55729987959046,0), (1157935500,99418322644442,0), (1158547979,4005081575896,0), 
  (1158591719,67501246458046,1), (1167733379,96703742255521,1), (1173244500,30085402112567,1), (1177497000,115917495334442,1), (1178867639,61942481070871,0), (1181555219,110083670091796,1), 
  (1181919719,50707445684296,0), (1190696879,13176680512396,0), (1192806000,46584574802567,0), (1201756500,59094714319442,0), (1201831139,104524904704621,0), (1204518719,26556608348671,0), 
  (1206292500,66575956838192,0), (1208115000,103361139647567,0), (1211016539,71114080007371,0), (1217065500,115871279164442,1), (1219171500,74305611270692,1), (1221601500,123352521683192,1), 
  (1224420419,38239478422546,0), (1226315819,57367773483421,0), (1227438479,5642867100271,0), (1227482219,69139031982421,1), (1227846719,9762807574921,1), (1233980039,113696503641121,0), 
  (1234359000,2520345218192,0), (1236623879,98341527779896,1), (1237032000,56471946671942,0), (1249279319,99950197117171,1), (1249668000,59296910063192,0), (1250401979,48225290734021,1), 
  (1250445719,111721455616171,1), (1252219500,110796165996317,1), (1252341000,113248511516942,0), (1261696500,49860145851317,0), (1262992500,33982002945692,0), (1264977000,116073474908192,0), 
  (1267528500,41463245464442,1), (1267650000,43915590985067,0), (1270347419,123404325690046,1), (1270721639,106162690228996,0), (1272242819,16423135374046,0), (1277005500,106636710696317,1), 
  (1279907039,72751865531746,0), (1280286000,46740554376317,0), (1282837500,98239810309442,1), (1288062000,77581182319442,0), (1293310919,39877263946921,1), (1295595000,103517119221317,1), 
  (1296328979,7280652624646,0), (1298268000,31359235298192,0), (1303371000,8248261787567,1), (1305514379,99979313304271,1), (1310904000,34184198689442,1), (1316274419,82459687580671,0), 
  (1316648639,65218052119621,0), (1318169819,101587982641546,1), (1318680000,65024826632567,1), (1319336219,113359241140546,1), (1322932500,24747434477567,0), (1331883000,37257573994442,1), 
  (1338241500,81523999322567,1), (1339612139,107800475753371,1), (1342255979,92445499892146,0), (1342299719,29832179397421,0), (1342664219,96565440366796,1), (1351441379,59034675194896,1), 
  (1351728000,101515381358192,0), (1364096819,60643344532171,0), (1365219479,8918438149021,1), (1365627719,13038378623671,1), (1377810000,81477783152567,1), (1385164919,84097473105046,0), 
  (1387060319,103225768165921,0), (1393119000,12144862620692,0), (1394724539,33445012946746,1), (1397368379,18090037085521,0), (1408128419,570411361921,1), (1410023819,19698706422796,1), 
  (1410412500,24903414051317,1), (1411554719,98203225891171,0), (1413085500,78855015505067,1), (1414786500,113187852793817,0), (1417688039,76027436580496,1), (1420331879,60672460719271,0), 
  (1428273000,7069749452567,1), (1434153719,74052388555546,0), (1434518219,14676164148046,0), (1437750000,72243214684442,1), (1439046000,56365071778817,0), (1440651539,118609860214246,1), 
  (1443582000,63846314297567,0), (1443703500,66298659818192,0), (1448806500,43187686307567,1), (1454055419,85735258629421,0), (1455950819,104863553690296,0), (1456339500,69123623209442,0), 
  (1457073479,53138647307146,1), (1457117219,116634812189296,1), (1459012500,123075224663192,1), (1464115500,99964251152567,1), (1466258879,19727822609896,1), (1468368000,59686858997567,1), 
  (1471648500,125900188054442,0), (1477318500,72196998514442,0), (1480036979,95721070940896,0), (1480080719,33107750446171,1), (1483677000,116463423842567,1), (1498986000,47130503310692,1), 
  (1500356639,27548985058996,1), (1503044219,75690174079921,1), (1510042500,18074974933817,0), (1512185879,104892669877396,0), (1512472500,67121885346317,1), (1514295000,103907068155692,1), 
  (1523245500,116417207672567,1), (1523320139,70131408692746,1), (1525963979,54776432831521,1), (1526372219,58896373306171,1), (1535149379,21365608134271,0), (1538554500,47084287140692,1), 
  (1540660500,5518619246942,1), (1544913000,91350712468817,0), (1545909419,3845982410671,0), (1548927479,97358856465271,0), (1548971219,34745535970546,1), (1549335719,101478796939921,1), 
  (1558399500,111342094504442,1), (1558521000,113794440025067,1), (1560222000,22017791936942,0), (1568872919,46428406044421,0), (1569172500,34527931453817,0), (1571157000,116619403416317,0), 
  (1571934719,77327959604296,0), (1572299219,17951735196796,0), (1573708500,42009173972567,0), (1575531000,78794356781942,0), (1578432539,121885431262996,0), (1581076379,106530455401771,1), 
  (1583185500,107182639204442,0), (1589017500,98785738817567,1), (1589139000,101238084338192,1), (1591836419,89010829678171,1), (1592210639,71769194217121,1), (1593731819,108139124739046,1), 
  (1594898219,119910383238046,0), (1595262719,60534158830546,1), (1599790500,21971575766942,1), (1601396039,38358369519871,1), (1604326500,29452818285692,1), (1604448000,31905163806317,1), 
  (1607445000,50359858189442,1), (1613803500,94626283517567,1), (1614799919,5483767935046,0), (1615174139,114351617850871,1), (1617817979,98996641989646,1), (1618226219,103116582464296,0), 
  (1624860000,65570755140692,1), (1627003379,65585817292396,1), (1632393000,91506692042567,0), (1637763419,48066191568796,0), (1638063000,37803502502567,0), (1638137639,30824556107746,0), 
  (1640781479,15469580246521,0), (1640825219,78965745128671,0), (1644421500,82069927830692,0), (1653372000,94580067347567,0), (1655478000,53014399453817,1), (1659730500,12737007298817,0), 
  (1661101139,73406979741496,0), (1663744979,58052003880271,1), (1663788719,121548168762421,0), (1664153219,62171944354921,0), (1668681000,25247146815692,0), (1675039500,69513572143817,0), 
  (1683690419,7121553459421,0), (1684064639,115989403375246,0), (1685585819,26249848520296,0), (1686708479,100634427514021,1), (1686752219,38021107019296,0), (1687116719,104754367988671,0), 
  (1699299000,12690791128817,0), (1703835000,20172033647567,1), (1705657500,56957216456942,0), (1706653919,49703977093171,1), (1707028139,32462341632121,0), (1709671979,17107365770896,0), 
  (1709715719,80603530653046,1), (1714608000,69467355973817,0), (1716213539,125161002311746,0), (1716592500,25449342559442,0), (1719144000,76948598492567,0), (1719265500,79400944013192,0), 
  (1729617419,92286400726921,0), (1729917000,134435441942,0), (1729991639,75044765265871,1), (1731512819,111414695787796,0), (1731901500,82225907404442,1), (1734453000,7615677960692,1), 
  (1739177039,41633940568621,0), (1743930000,72789143192567,1), (1747210500,12892986872567,0), (1749762000,64392242805692,1), (1749883500,66844588326317,0), (1754476319,27887634044671,1), 
  (1755598979,102272213038396,1), (1755642719,39658892543671,1), (1765071000,121168807650692,1), (1765192500,123621153171317,0), (1768189500,15966362177567,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 176957865860483, [
  (617040,192922997868308,0), (3117240,130170489674933,1), (4124999,39871090209304,1), (4688759,50082899592079,1), (5145599,136391250445804,1), (5825999,41933486795554,0), 
  (6198239,235773449712154,1), (6389759,52145296178329,1), (6846599,138453647032054,0), (7194240,192991744421183,1), (7761359,16753916029204,0), (8220240,142544869192433,0), 
  (8673840,175405721466683,1), (8845200,103124068072733,1), (8955720,185617530849458,0), (8997959,87068545038829,0), (9915959,35246738752579,0), (10206000,201706624895483,0), 
  (12629999,50183073140554,0), (13608000,209956211240483,1), (14330999,52245469726804,1), (14565359,25003502374204,0), (14703239,7878626931529,0), (16266359,27065898960454,0), 
  (16725240,163168835054933,0), (17178840,196029687329183,1), (17460720,206241496711958,0), (17502959,97380527970079,0), (18420959,45558721683829,1), (18821520,66617247822833,0), 
  (19203959,99442924556329,1), (19328040,88917053933,1), (21134999,60495056071804,0), (21828240,175543214572433,1), (22223520,74866834167833,1), (22281840,208404066846683,0), 
  (22453200,136122413452733,1), (22835999,62557452658054,1), (23856599,159077612894554,1), (24909239,20253006449029,0), (25224959,53808308028829,1), (25230240,183792800917433,1), 
  (25683840,216653653191683,0), (26007959,107692510901329,1), (27326520,87241213685333,0), (27708959,109754907487579,0), (27833040,20712882916433,0), (29307240,8407249951808,1), 
  (30333240,196167180434933,0), (31068720,1033036380083,0), (31904759,83081244972079,1), (32429520,99615593202833,0), (32936040,33087262433933,1), (33276359,47689864822954,0), 
  (33605759,85143641558329,1), (34062599,171451992412054,1), (34410240,20781629469308,1), (35430959,66182687546329,1), (35436240,208541559952433,0), (36213959,120066890418829,0), 
  (36338040,41336848778933,0), (39513240,33156008986808,1), (39573720,21657002242583,1), (41441040,53711228296433,0), (41546999,85243815106804,0), (41781359,58001847754204,0), 
  (41919239,40876972311529,1), (42110759,95455624489579,1), (43935959,76494670477579,1), (43941240,229165525814933,0), (44394840,23819572377308,0), (44718959,130378873350079,1), 
  (46419959,132441269936329,1), (48018240,53779974849308,1), (48350999,93493401451804,0), (49439520,140863524927833,0), (49946040,74335194158933,1), (50051999,95555798038054,1), 
  (50615759,105767607420829,1), (51072599,192075958274554,0), (51104639,194937997304404,0), (52125239,53251351829029,1), (52446240,11582685965558,1), (52899840,44443538239808,0), 
  (53071200,210368690557733,1), (54141959,88869049995079,0), (54432000,70744441668608,0), (56523240,74403940711808,1), (56855999,103805384383054,0), (57549240,23957065483058,1), 
  (57908639,203187583649404,1), (57944520,161487490790333,1), (59120759,116079590352079,0), (60492359,80688210202954,0), (60630239,63563334760279,1), (60945959,97118636340079,0), 
  (60951240,32206651828058,1), (61404840,65067504102308,1), (61728959,151002839212579,1), (62646959,99181032926329,1), (62937000,91368407531108,1), (66054240,44581031345558,0), 
  (66413639,213499566580654,1), (66507840,77441883619808,0), (66679200,5160230225858,0), (67625759,126391573283329,0), (68082599,212699924137054,0), (68114639,215561963166904,1), 
  (68997359,91000193134204,1), (69135239,73875317691529,1), (69326759,128453969869579,0), (69783599,214762320723304,0), (70131240,107402286091808,1), (71157240,56955410863058,0), 
  (71552520,194485836170333,0), (71782200,17534609743358,0), (71934959,163377218730079,1), (72059040,127957505401433,1), (74559240,65204997208058,1), (75294720,108277658865083,0), 
  (75566999,126491746831804,1), (76130759,136703556214579,0), (76587599,223011907068304,0), (76655520,206860215687833,1), (77162040,140331884918933,1), (77267999,128554143418054,1), 
  (77640239,84187300622779,0), (79656959,119804998788829,1), (79662240,77579376725558,0), (80439959,173689201661329,0), (81357959,121867395375079,0), (81648000,136741132428608,1), 
  (85667040,160955850781433,1), (86007359,111624158996704,0), (86145239,94499283554029,0), (86793599,235386286585804,0), (87708359,113686555582954,0), (87846239,96561680140279,1), 
  (88167240,98203342588058,0), (88792200,58782541468358,1), (88902720,141276004245083,1), (90153000,157365098291108,1), (90263520,1651755355958,0), (92244240,161024597334308,1), 
  (92576999,147115712694304,1), (93629639,8291106248779,0), (93665520,9901341700958,0), (93723840,143438574379808,1), (94005720,153650383762583,1), (94277999,149178109280554,1), 
  (94841759,159389918663329,0), (96351239,106873663071529,0), (96666959,140428964651329,0), (97125840,151688160724808,1), (97407720,161899970107583,1), (98367959,142491361237579,1), 
  (98658000,177989064153608,0), (98768520,22275721218458,1), (100749240,181648563196808,1), (101775240,131201687968058,1), (102400200,91780886848358,0), (102782999,159490092211804,0), 
  (103761000,190363443671108,0), (103803599,17803446736429,0), (103835639,20665485766279,0), (103871520,34650100735958,0), (104718359,134310521445454,0), (105047759,171764298180829,0), 
  (105504599,19865843322679,0), (106872959,152803344168829,0), (106878240,143576067485558,1), (107655959,206687547041329,1), (110280240,151825653830558,1), (110733840,184686506104808,0), 
  (110955240,206397322231808,0), (111851759,180013884525829,1), (112266000,210987409533608,1), (112376520,55274066598458,1), (112883040,226952541541433,0), (112988999,171864471729304,0), 
  (114924359,146684900962954,1), (115383240,164200033348058,1), (115836840,197060885622308,0), (116008200,124779232228358,1), (116118720,207272695005083,1), (117861959,219061926558829,1), 
  (120771000,231611375396108,1), (120845639,41289451628779,1), (120881520,75898032460958,0), (121493999,182176454660554,1), (121728359,154934487307954,1), (122546639,43351848215029,0), 
  (123888240,184823999210558,1), (124513200,145403198090858,1), (124665959,227311512903829,1), (125874000,5778949201733,0), (125984520,88272411978458,1), (126366959,229373909490079,0), 
  (127965240,9438448244933,1), (128297999,190426041005554,1), (129350639,51601434560029,0), (129444840,230059231002308,1), (129726720,2064234673208,0), (129998999,192488437591804,1), 
  (131019599,50801792116429,0), (131934359,167308866825454,1), (132072239,150183991382779,0), (132387959,183739292962579,1), (133170959,237623495835079,0), (134379000,26402915064233,1), 
  (134489520,108896377840958,0), (134871959,1479086709454,1), (134996040,42368047072058,1), (137496240,217822344590558,0), (137855639,61913417491279,0), (137949840,12476391152933,1), 
  (138503999,202800420523054,1), (139482000,38777294581733,1), (139524599,61113775047679,1), (139556639,63975814077529,1), (140099040,54742426589558,0), (140577239,160495974314029,0), 
  (142593959,196113672480079,1), (142884000,47026880926733,0), (142994520,129520343703458,0), (143501040,62992012934558,0), (146454840,33100357015433,1), (146626200,199025509333358,1), 
  (146676240,54811173142433,0), (147572759,223324212837079,0), (148061639,74287797008779,0), (148604040,75366392452058,0), (148944359,187932832687954,1), (149273759,225386609423329,1), 
  (149730599,73488154565179,0), (150078240,63060759487433,0), (151104240,12613884258683,1), (151729200,211399888850858,0), (151881959,22103052571954,0), (153090000,71775639961733,0), 
  (156566639,84599779940029,0), (157109040,95990358314558,1), (157778759,235698592354579,0), (158235599,83800137496429,1), (159288239,183182336762779,1), (159603959,216737638342579,1), 
  (160344720,76310511778208,0), (160386959,32415035503204,0), (162087959,34477432089454,0), (163686240,96059104867433,0), (164712240,45612229638683,1), (165107520,183142654945958,0), 
  (165165840,78473081912933,1), (165337200,6191428518983,0), (165447720,88684891295708,0), (166283759,7803769573954,1), (166772639,96974159457529,1), (167793239,193494319694029,0), 
  (168108959,227049621273829,1), (168114240,53861815983683,0), (168789240,108433484384933,0), (168849720,96934477640708,0), (169809959,229112017860079,1), (170592959,44789415020704,0), 
  (170717040,128988703694558,1), (173576639,105223745802529,1), (173670840,99097047775433,1), (173842200,26815394381483,1), (173952720,109308857158208,1), (174224999,7903943122429,0), 
  (174788759,18115752505204,1), (175203000,125397951204233,0), (175245599,104424103358929,1), (175313520,207891413980958,0), (175820040,141363083212058,1), (176160359,220931178067954,1), 
  (176489759,20178149091454,0), (177294240,129057450247433,1), (178314959,1217195079454,1), (178605000,133647537549233,1), (179097959,55101397951954,1), (182175840,119721013637933,1), 
  (182457720,129932823020708,1), (182729999,18215926053679,0), (183293759,28427735436454,0), (183782639,117598125320029,0), (183818520,228515379843458,1), (184325040,161987049074558,0), 
  (184430999,20278322639929,1), (184994759,30490132022704,0), (185451599,116798482876429,0), (185799240,149681416109933,0), (186366359,233305557585454,1), (186825240,99234540881183,0), 
  (187450200,59813739761483,1), (187560720,142307202538208,1), (187602959,65413380883204,1), (188520959,13591574596954,0), (188811000,158396296584233,1), (189303959,67475777469454,1), 
  (191234999,28527908984929,1), (192323520,10932539994083,0), (192935999,30590305571179,0), (193308239,224430268487779,0), (193988639,129972504837529,0), (194871359,5410734804829,1), 
  (195330240,119858506743683,1), (195783840,152719359017933,0), (195955200,80437705623983,0), (196107959,75725363814454,1), (197025959,23903557528204,0), (197426520,23306919511583,1), 
  (197933040,194985394454558,0), (200828520,31556505856583,0), (200886840,165093738535433,0), (201058200,92812085141483,0), (202461599,137422448738929,0), (202493639,140284487768779,0), 
  (203514239,236804648005279,1), (203829959,32153143873204,1), (203835240,140482472606183,1), (204570720,183555134263208,0), (204612959,86037346745704,0), (205931520,43930885374083,0), 
  (206313959,88099743331954,0), (206438040,215609360317058,0), (209563200,113436051003983,1), (209673720,195929513780708,1), (209945999,51214271433679,1), (210509759,61426080816454,0), 
  (210998639,150596470700029,1), (211034520,56305264891583,1), (212019239,8909825224654,1), (212667599,149796828256429,0), (213015240,215678106869933,0), (214041240,165231231641183,1), 
  (214818959,98411726263204,0), (214943040,236233326179558,1), (217443240,173480817986183,1), (217896840,206341670260433,1), (218068200,134060016866483,0), (218118240,228052486387433,1), 
  (218450999,61526254364929,1), (219429000,232642573689233,1), (219471599,158046414601429,0), (219503639,160908453631279,1), (220151999,63588650951179,0), (220524239,19221808155904,1), 
  (222087359,38409080184829,1), (222225239,21284204742154,1), (222540959,54839506321954,0), (222546240,185855197503683,0), (222999840,218716049777933,0), (223323959,108723709194454,0), 
  (224532000,6810147494858,0), (226955999,71838237296179,1), (228044520,97553196616583,1), (228551040,31024865847683,0), (229220759,84112443265204,1), (229709639,173282833148779,1), 
  (231786720,11345019311333,1), (231828959,119035692125704,0), (233037000,27434113357358,1), (233147520,109927576134083,1), (233654040,43399245365183,0), (235128240,31093612400558,1), 
  (235460999,82150220227429,1), (236154240,218853542883683,1), (236607840,13507589446058,0), (236779200,179432741763983,0), (237161999,84212616813679,1), (238182599,180732777050179,1), 
  (239097359,59033046047329,0), (239556240,227103129228683,0), (240009840,21757175791058,0), (240333959,129347675056954,1), (241251959,77525868770704,1), (241542000,48058079219858,1), 
  (241652520,130551541996583,0), (242034959,131410071643204,0), (242159040,64023211227683,0), (243633240,51717578263058,1), (245018639,191844402425029,0), (245112840,34131555308558,0), 
  (245284200,200056707626483,0), (245394720,44343364691333,1), (246645000,60432458737358,1), (246687599,191044759981429,1), (246719639,193906799011279,0), (247740239,52220153535904,0), 
  (247931759,106798805713954,0), (249762240,13645082551808,1), (250047000,68682045082358,0), (250387200,212431087143983,0), (250664040,84647177090183,1), (253617840,54755521171058,0), 
  (253789200,220680673488983,0), (253839240,76466337298058,0), (254171999,104836582676179,1), (254735759,115048392058954,1), (255872999,106898979262429,1), (256107359,79657011909829,0), 
  (256436759,117110788645204,1), (257808359,81719408496079,0), (257946239,64594533053404,1), (258267240,34269048414308,1), (258720840,67129900688558,0), (259962959,100212231219454,0), 
  (260253000,93430804117358,1), (260745959,154096434091954,1), (262344240,97090303160558,1), (262676999,115148565607429,0), (263655000,101680390462358,1), (263729639,214530764873779,0), 
  (263765520,184173853239083,1), (264941759,127422771576454,0), (265398599,213731122430179,1), (265430639,216593161460029,1), (266313359,92031391427329,0), (266451239,74906515984654,0), 
  (267225840,87753866551058,1), (267397200,15472213157108,0), (267549959,162346020436954,0), (268868520,196548232756583,1), (269375040,130019901987683,0), (271875240,67267393794308,1), 
  (272234639,224842747805029,1), (272270520,204797819101583,1), (272328840,100128246068558,1), (273903599,224043105361429,0), (274818359,102343374358579,0), (274956239,85218498915904,0), 
  (275277240,75516980139308,1), (275730840,108377832413558,0), (276054959,172658003368204,0), (277263000,134678735842358,1), (277755959,174720399954454,1), (279354240,138338234885558,1), 
  (280380240,87891359656808,1), (280739639,235154730736279,1), (280833840,120752211931058,1), (281005200,48470558537108,1), (281387999,137834928056179,1), (281951759,148046737438954,0), 
  (282366000,147053115359858,0), (282440639,237217127322529,0), (282983040,163018247367683,0), (283323359,112655357289829,0), (284109599,236417484878929,1), (285477959,131148180013204,1), 
  (285878520,237796164481583,1), (286108200,60844938054608,1), (286260959,185032382885704,1), (289338840,141376177793558,0), (290456759,158358720370204,1), (291828359,122967340221079,1), 
  (291966239,105842464778404,1), (292157759,160421116956454,0), (292962240,171336580265558,0), (294441840,153750557311058,0), (294723720,163962366693833,1), (294765959,195344365816954,0), 
  (296466959,197406762403204,1), (298065240,183710959783058,0), (298397999,158458893918679,0), (299486520,32587704149708,1), (299993040,204266179092683,1), (300333359,133279323152329,0), 
  (302034359,135341719738579,1), (302172239,118216844295904,0), (302493240,141513670899308,1), (303228720,184586332556333,0), (303270959,205656348748204,1), (304589520,44962083667208,0), 
  (304971959,207718745334454,1), (306570240,204334925645558,1), (307596240,153888050416808,1), (307991520,53211670012208,0), (308221200,114467249297108,0), (308603999,170833273436179,0), 
  (309167759,181045082818954,0), (310539359,145653702669829,0), (311733720,205210298418833,0), (312984000,221299392464858,1), (316554840,207372868553558,1), (316836720,217584677936333,1), 
  (317108999,181145256367429,0), (317672759,191357065750204,0), (318161639,42320649921904,0), (318197520,77960429047208,1), (319044359,155965685601079,1), (319182239,138840810158404,1), 
  (319373759,193419462336454,0), (320178240,237333271025558,1), (321198959,174458508324454,0), (321599520,86210015392208,1), (321829200,147465594677108,1), (321981959,228342711196954,1), 
  (324606240,195135982141808,1), (325281240,11500844831183,1), (325341720,1838086958,1), (326177759,201669048681454,0), (326592000,16090932132983,0), (326702520,98584394909708,0), 
  (327209040,32056064140808,0), (327687239,149152793089654,0), (329250359,168340065118579,1), (329703959,184770491255704,1), (330162840,2164408221683,1), (330334200,168089560539608,1), 
  (330486959,447888416329,0), (331695000,28465311650483,1), (332187959,2510285002579,1), (333786240,32124810693683,1), (334118999,201769222229929,1), (335171639,62944615784404,0), 
  (335819999,203831618816179,1), (336054359,176589651463579,0), (336192239,159464776020904,0), (338667840,22788374084183,0), (338839200,188713526402108,0), (340692959,12822267933829,1), 
  (340817040,65054409520808,1), (343317240,2301901327433,0), (343676639,73256598715654,1), (343770840,35162753601683,1), (343942200,201087905919608,1), (344888759,224355411130204,0), 
  (345345599,72456956272054,1), (345377639,75318995301904,0), (347454720,53624149329458,0), (348414959,207456853704454,1), (348705000,69713243375483,1), (348815520,152206706152208,1), 
  (350796240,73372742418683,1), (351822240,22925867189933,0), (352181639,83568581646904,1), (353393759,234667394061454,1), (353808000,82087622892983,0), (354425040,98052754900808,0), 
  (354765359,199276013912329,0), (355899240,85747121936183,0), (356919959,217768836635704,1), (356925240,35300246707433,0), (357210000,90337209237983,1), (357320520,172830672014708,0), 
  (360327240,43549833052433,0), (360780840,76410685326683,0), (361898759,6772571280829,1), (362355599,93080922134554,0), (362423520,185205051532208,1), (362930040,118676720763308,1), 
  (363270359,209587996843579,0), (363599759,8834967867079,0), (364056599,95143318720804,0), (365109239,194525517987154,0), (365424959,228080819566954,1), (365883840,88785064844183,0), 
  (366165720,98996874226958,1), (367125959,230143216153204,0), (367908959,45820613313829,0), (369507240,118745467316183,1), (369839999,6872744829304,0), (370818000,123335554617983,1), 
  (370892639,106254944095654,0), (371435040,139300686625808,0), (372104759,19146950798329,1), (372561599,105455301652054,1), (373476359,221962376361079,0), (373614239,204837500918404,0), 
  (374712959,54070199658829,1), (375630959,2248393372579,1), (375921000,135709934135483,0), (376031520,218203396912208,1), (376413959,56132596245079,0), (379038240,88922557949933,0), 
  (379397639,116566927026904,1), (379491840,121783410224183,0), (379773720,131995219606958,1), (380045999,19247124346804,0), (380609759,29458933729579,1), (381098639,118629323613154,0), 
  (381981359,232274359292329,0), (382440240,97172144294933,1), (382893840,130032996569183,0), (383217959,64382182590079,1), (384135959,12560376303829,1), (384426000,156333899997983,1), 
  (385043040,172299032005808,0), (387543240,109546523812433,1), (387902639,126878909958154,0), (388168200,70125722692733,0), (388278720,152619185469458,0), (389114759,39770916660829,1), 
  (389603639,128941306544404,0), (391620240,172367778558683,1), (392646240,121920903329933,1), (392931000,176957865860483,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1315949106055931, [
  (8566679,1061387115042928,1), (13426560,1459464409837781,1), (25916879,534857266573303,0), (41225879,1583585930681428,1), (42939839,1063966092869353,1), (44044560,1366656563456531,1), 
  (46001639,844939575409603,1), (48988800,738684301564556,0), (50955480,377908284638231,1), (57069479,2117658258095053,0), (61236000,1130333413293431,0), (70580160,1143299013165656,0), 
  (82526159,296609212929703,0), (93820680,676749549985856,0), (101198160,1050491166784406,0), (102461879,1490778084300178,1), (104175839,971158246488103,1), (118791360,1153699384522031,1), 
  (122387879,1018194637965178,1), (122472000,944717720530931,1), (124438680,583941703604606,0), (125391359,1517960471306953,1), (131038679,875771422280428,0), (131816160,957683320403156,1), 
  (153090000,851909874149681,1), (155056680,491133857223356,0), (162434160,864875474021906,1), (165411839,878350400106853,0), (177986160,1974739465508156,1), (180027360,968083691759531,1), 
  (183782639,1708052546755228,0), (192274679,782963575899178,0), (193052160,772067627640656,1), (201936359,330020037626953,0), (210645360,875275845378281,1), (217387800,228241146467681,0), 
  (220307159,1159722184275328,0), (223670160,679259781259406,0), (243061560,763405561978406,0), (244859879,832578945202678,1), (245018639,1615244700373978,0), (248005800,135433300086431,0), 
  (256086479,744102131652553,1), (268819679,1738884393626053,0), (269840160,1696315926364406,0), (273679560,670597715597156,0), (281543159,1066914337894078,1), (287883839,692734707344353,0), 
  (300458160,1603508079983156,0), (301478879,117221957857678,1), (309241800,2093678858730806,0), (317322479,651294285271303,1), (321489000,341466719052806,1), (334915560,484982022834656,0), 
  (361694160,1417892387220656,1), (365533560,392174176453406,1), (367490639,1429629007611478,0), (370477800,1908063165968306,0), (372444480,1547287149041981,1), (382640879,1695691916548303,1), 
  (382725000,155851026290306,1), (391291679,1553268700863553,1), (392069160,168816626162531,0), (393867479,1607215102998178,0), (396151560,299366330072156,1), (403062480,1454479302660731,1), 
  (428726639,1336821161230228,0), (433680480,1361671456279481,0), (440280360,179216997518906,0), (443961000,2114096584934681,1), (444035639,241688573931478,1), (445927680,1753320568008356,1), 
  (453305160,2127062184806906,0), (455103479,1514407256616928,0), (462189359,1007517316210078,0), (465251159,788490798750328,1), (476545680,1660512721627106,1), (485186879,1982659670120803,1), 
  (486900839,1463039832308728,1), (501516360,2137462556163281,1), (505197000,1928480892172181,1), (513763679,1367653008101053,0), (514541160,1941446492044406,0), (516339479,1421599410235678,0), 
  (520421879,414943636487053,1), (526487159,695682952369078,1), (532134360,2044654709782031,0), (537781680,1474897028864606,0), (541796159,1744411616477203,0), (545159160,1848638645663156,1), 
  (560711160,814641385742531,0), (564550560,1932784426382156,0), (566507639,56072881168978,0), (568399680,1382089182483356,0), (569494800,1304812164490181,0), (575777160,1755830799281906,1), 
  (577575479,1328791563854428,0), (581657879,322135790105803,0), (590308679,179712574421053,1), (591329160,721833539361281,0), (593370360,1859039017019531,1), (599017680,1289281336102106,0), 
  (600112800,1212004318108931,0), (609372839,1277424139546228,0), (622967879,701911390059553,0), (630730800,1119196471727681,0), (638811479,1235983717473178,0), (645897359,729093777066328,0), 
  (663315480,665612608420106,0), (683183160,443410000217531,1), (684203879,609103543678303,1), (687022560,1561553040857156,0), (688979639,2014318439813353,0), (700047479,1143175871091928,0), 
  (704129879,136520097343303,1), (704214000,1325229890694056,1), (707133359,636285930685078,1), (712780679,2137958133065428,1), (715356479,48043283793178,1), (717640560,1468745194475906,0), 
  (725504159,1465988077333453,1), (744176160,1245387644185031,1), (750215639,1921510593432103,0), (761769360,1348595861922656,1), (765365879,43712250962053,1), (765450000,1139614197931556,1), 
  (768369359,543478084303828,1), (774016679,2045150286684178,1), (774794160,1152579797803781,1), (776592479,2099096688818803,1), (792387360,1255788015541406,1), (796068000,1046806351550306,1), 
  (805412160,1059771951422531,0), (808389839,2047729264510603,0), (823005360,1162980169160156,0), (826601879,2094765655987678,1), (826686000,953998505169056,0), (826760639,733570159752103,1), 
  (841910879,999633068688928,1), (844914359,1499398902030703,0), (847976159,1280372384570953,0), (851582160,2076828096527531,1), (853623360,1070172322778906,0), (859270680,500414641861481,1), 
  (860365800,423137623868306,1), (867911879,330680004534553,1), (884241360,977364476397656,0), (886039560,958302039379031,0), (887837879,2001957809606428,0), (887996639,640762313370853,0), 
  (890983800,330329777487056,1), (899064479,1913480996056303,0), (903146879,906825222307678,0), (911797679,764402006622928,0), (912818160,1891212403765031,1), (914859360,884556630016406,0), 
  (916657560,865494192997781,0), (921601800,237521931105806,1), (924521159,92431950890953,0), (943436160,1798404557383781,0), (944456879,1286600822261428,0), (949232639,547954466989603,1), 
  (960300479,1820673149675053,0), (964382879,814017375926428,1), (964467000,536363196453431,1), (967386359,1313783209268203,0), (974054160,1705596711002531,1), (977893560,679878500235281,1), 
  (982837800,51906238343306,1), (984804480,1834991472823856,0), (990383879,145064311772053,1), (992097839,1769305725366853,0), (1021536479,1727865303293803,0), (1025618879,721209529545178,1), 
  (1025703000,350747503690931,1), (1028622359,1220975362886953,1), (1035047160,363713103563156,1), (1039129560,494262807472781,0), (1046040480,1649375780061356,0), (1046993159,2050677509535328,0), 
  (1065665160,270905257181906,0), (1071704639,362338774227103,1), (1076658480,1556567933680106,0), (1086854879,628401683163928,1), (1087013639,1411067438335228,0), (1098081479,539924869613803,0), 
  (1108229159,1957869663154078,0), (1113876360,281305628538281,0), (1117557000,72323964547181,1), (1119523680,1855409199027731,0), (1126901160,85289564419406,1), (1128164879,1008177283117678,1), 
  (1142453160,1195153555905656,1), (1148090879,535593836782678,0), (1148175000,2123377369572806,0), (1150141680,1762601352646481,0), (1157519160,2136342969445031,1), (1169465159,1865061816772828,1), 
  (1184774159,769929229474078,1), (1188137160,2043535123063781,0), (1189400879,915369436736428,0), (1203689160,1009537863143156,0), (1209485639,1225451745572728,0), (1211377680,1576985659883981,0), 
  (1224635879,1491514654509553,1), (1230701159,1772253970391578,1), (1233286679,1349091438824803,0), (1234307160,916730016761906,1), (1236348360,2053935494420156,0), (1238146560,2034873057401531,0), 
  (1241995680,1484177813502731,1), (1243090800,1406900795509556,0), (1246010159,677121383092828,0), (1252350839,302941752543103,0), (1268764560,1942065211020281,0), (1281789479,261501330470053,0), 
  (1285871879,1398706808128303,1), (1288875359,1898472641470078,1), (1299382560,1849257364639031,1), (1306293480,860509085820731,0), (1307246159,584313536711578,1), (1311872879,729753743973928,1), 
  (1316574000,1612934214475931,0), (1326161160,638306477618156,1), (1327181879,1778482408082053,0), (1330000560,1756449518257781,1), (1331957639,1039836052810228,1), (1334944800,1128477256365806,0), 
  (1343025479,168693484088803,1), (1355758679,1163475746062303,0), (1356536160,1533091967966906,0), (1358334479,1217422148196928,1), (1360618560,1663641671876531,1), (1367529480,674893393058231,0), 
  (1379776680,1066542504787106,1), (1387154160,1440284121585656,1), (1398147480,582085546676981,0), (1408343879,1213091115365803,1), (1408502639,1995756870537103,1), (1410394680,973734658405856,0), 
  (1416994679,1070667899681053,0), (1417772160,1347476275204406,0), (1428765480,489277700295731,1), (1435365360,1450684492942031,0), (1449653879,1592866715319553,1), (1454429639,854220360047728,0), 
  (1463942160,220671168902531,0), (1469579879,1120283268984553,0), (1469664000,1148894982569681,0), (1469738639,1902949024155853,1), (1479008160,1161860582441906,0), (1484888879,25150681685803,1), 
  (1487892359,524916515027578,0), (1494560160,127863322521281,1), (1496601360,1265068800179531,1), (1502248680,695311119262106,1), (1506263159,1354618661675953,1), (1512603839,980439031126228,1), 
  (1525178160,35055476140031,1), (1527219360,1172260953798281,0), (1530815879,1027475422603303,0), (1532866680,602503272880856,1), (1539466679,885052206918553,0), (1540244160,976244889679406,1), 
  (1557837360,1079453107417031,0), (1573839839,887631184744978,0), (1590253560,967582824017156,0), (1595197800,339610562125181,0), (1603278479,846190762671928,0), (1607360879,1983396240330178,1), 
  (1610364359,339300822265078,0), (1625815800,246802715743931,0), (1627782480,2029887950224481,1), (1628735159,1169002968913453,1), (1638063000,638451827472806,1), (1658400480,1937080103843231,0), 
  (1664514479,753382916290678,1), (1668681000,545643981091556,1), (1671600359,246492975883828,0), (1678025160,558609580963781,0), (1682107560,689159284873406,1), (1689018480,1844272257461981,1), 
  (1708643160,465801734582531,1), (1709906879,126502742495803,0), (1711620839,1750744156090603,0), (1714682639,1531717638630853,1), (1726236360,569009952320156,0), (1729832879,1797780547567678,1), 
  (1729917000,360028288329056,1), (1731883680,2143113522809606,1), (1732836359,153685129502578,0), (1738483679,1655357331882928,0), (1741059479,1709303734017553,1), (1748145359,1202413793610703,1), 
  (1751207159,983387276150953,0), (1760535000,267220441947806,0), (1769879160,280186041820031,0), (1771142879,33694896114553,0), (1772856839,1657936309709353,0), (1775918639,1438909792249603,0), 
  (1785431160,1390050033306281,0), (1787472360,383394259557656,1), (1791068879,1704972701186428,1), (1793119680,1957497830047106,0), (1800497160,187378195438781,0), (1806377879,609840113887678,0), 
  (1812443159,890579429769703,1), (1816049160,1297242186925031,0), (1823737680,1864689983665856,1), (1824832800,1787412965672681,0), (1831115160,94570349057531,0), (1848708360,197778566795156,0), 
  (1850506560,178716129776531,0), (1852304879,1612164854805178,1), (1852463639,250969358569603,0), (1854355680,1771882137284606,1), (1861733160,1762502676281,1), (1870617359,1016798100848203,1), 
  (1873679159,797771583388453,1), (1876264679,374609051821678,0), (1881124560,85908283395281,1), (1884973680,1679074290903356,0), (1886068800,1601797272910181,1), (1888988159,1846500247496578,0), 
  (1907903160,1018818647781281,1), (1911742560,2136961688420906,1), (1916686800,1508989426528931,1), (1918653480,1148213409602606,0), (1937500679,281801205440428,1), (1942360560,2044153842039656,1), 
  (1947304800,1416181580147681,0), (1950224159,1753692401115328,1), (1954850879,1899132608377678,1), (1956564839,1379512770565603,1), (1959552000,1807830691876556,0), (1969139160,833202955018781,0), 
  (1971873839,284380183266853,0), (1972978560,1951345995658406,1), (1974935639,65353665807103,0), (1979889480,962597716840106,0), (1986003479,1338072348492553,0), (1990170000,1715022845495306,1), 
  (1993089359,831182408085703,0), (1998736679,188993359059178,1), (2001312479,242939761193803,0), (2003596560,1858538149277156,1), (2020788000,1622214999114056,0), (2022754680,1261438982187731,0), 
  (2030132160,1635180598986281,0), (2031395879,711192174697678,0), (2036171639,2116407070832728,1), (2047725360,1738388816723906,1), (2054325359,738374561704453,1), (2059972679,96185512677928,0), 
  (2060750160,1542372752605031,0), (2062548479,150131914812553,0), (2072696159,1568076708352828,1), (2082024000,1436599306351556,0), (2083990680,1075823289425231,1), (2094345839,98764490504353,0), 
  (2097407639,2023599224451478,0), (2112557879,145800881981428,1), (2121208679,3377666296678,1), (2121986160,1356757059842531,0), (2130870359,1694295379431328,1), (2133932159,1475268861971578,1), 
  (2137538160,322759799921906,1), (2145226680,890207596662731,1), (2149241159,380136274672828,0), (2152604160,1263949213461281,0), (2153867879,525576481935178,1), (2155581839,5956644123103,0), 
  (2173793879,52993035600178,1), (2175844680,797399750281481,0), (2176939800,720122732288306,0), (2182444679,2054431071322303,0), (2183222160,1171141367080031,0), (2185020479,2108377473456928,1), 
  (2189102879,1101721699708303,0), (2192106359,1601487533050078,1), (2195168159,1382461015590328,1), (2198774160,137144107159406,1), (2202613560,1255287147799031,1), (2206462680,704591903900231,1), 
  (2207557800,627314885907056,1), (2216817839,2057010049148728,1), (2235188639,742850944390228,1), (2240142480,173731022599481,1), (2250338879,1008913853327053,0), (2250423000,926156151254681,1), 
  (2253342359,1508679686668828,0), (2258989679,866490637642303,0), (2271713159,194520581910328,0), (2276339879,339960789172678,0), (2281041000,833348304873431,0), (2291648879,1388689453280803,1), 
  (2293362839,869069615468728,0), (2294467560,976863608655281,0), (2299411800,348891346763306,1), (2307492479,1922761780694428,0), (2311574879,916106006945803,1), (2320225679,773682791261053,1), 
  (2321003160,753506058364406,1), (2322801479,827629193395678,1), (2325085560,884055762274031,0), (2332949159,101712735529078,1), (2344243680,286956595184606,1), (2354598839,776261769087478,0), 
  (2372969639,1605963915735853,0), (2381461679,680874944879803,0), (2384037479,734821347014428,1), (2391123359,227931406607578,1), (2393232480,1853553042100106,1), (2403513000,462116919348431,0), 
  (2405479680,101340902422106,1), (2414120879,1203073760518303,1), (2418896639,464427405246478,1), (2434131000,369309072967181,0), (2436097680,8533056040856,0), (2445273479,642013500633178,0), 
  (2449355879,1779218978291428,1), (2455421159,2059958294173453,0), (2461068360,485482890577031,0), (2474093160,289466826458156,1), (2475356879,1110265914137053,0), (2477070839,590646076324978,0), 
  (2489645160,1399330817944406,1), (2495441639,1420348222973353,1), (2497333680,1966778614685231,1), (2498428800,1889501596692056,1), (2503933679,495259252117303,1), (2504711160,196658980076906,0), 
  (2513595359,42315713845078,1), (2516657159,1967150447792203,1), (2524102560,280804760795906,1), (2527951680,1873970768303981,1), (2536592879,1017458067755803,1), (2550881160,1213715125181906,0), 
  (2559664800,1703885903929556,1), (2561631480,1343109887003231,0), (2567745479,456397807870678,0), (2580478679,1451180069844178,0), (2590282800,1611078057548306,0), (2599542839,405030383562478,1), 
  (2612117160,1028099432419406,0), (2628981479,363589961489428,0), (2633063879,1500795439147678,0), (2642492160,1922884922768156,1), (2646574560,2053434626677781,0), (2653485480,1064686347859481,1), 
  (2663766000,1817111476514681,1), (2665732680,1456335459588356,0), (2674373879,1880571039101428,0), (2676087839,1360951201289353,0), (2679149639,1141924683829603,0), (2684103480,971878501478231,1), 
  (2694299879,1407987592766428,0), (2705526479,1319510779216303,0), (2712612359,812620838809453,1), (2714721480,879070655096981,1), (2715674159,593594321349703,0), (2721321360,1840477447743281,1), 
  (2726968680,1270719766825856,0), (2734346160,1644461383624406,0), (2737323839,1268143354908103,0), (2740385639,1049116837448353,1), (2751939360,1747669601362031,1), (2755535879,1315179746385178,0), 
  (2755620000,1538687937370931,1), (2757586680,1177911920444606,0), (2764964160,1551653537243156,1), (2766762479,1226702932835053,0), (2770844879,220047159086428,1), (2782557360,1654861754980781,1), 
  (2792219159,1549515139076578,1), (2795582160,1458845690861906,1), (2796845879,1694955346338928,0), (2811134160,424848430941281,1), (2814973560,1542991471580906,0), (2816771879,1222371900003928,0), 
  (2816930639,2005037655175228,1), (2818822680,992296227682106,0), (2825422679,1079948684319178,0), (2826200160,1366037844480656,0), (2827998479,1133895086453803,0), (2832080879,127239312705178,0), 
  (2835084359,627005146046953,0), (2840731679,2128677348427303,1), (2843793360,1469246062218281,0), (2845591560,1450183625199656,1), (2850535800,822211363307681,0), (2872370160,239232738178781,0), 
  (2873390879,507014912658928,1), (2876209560,1357375778818406,0), (2889234479,1041087240072553,0), (2901967679,2035869502046053,1), (2911771800,636595670545181,0), (2914691159,1363899446314078,1), 
  (2921031839,989719815764353,0), (2937445560,1171760086055906,1), (2950470479,948279393691303,1), (2954552879,2085484871349553,1), (2954637000,935436935892806,1), (2963203679,1943061655664803,1), 
  (2965779479,1997008057799428,0), (2968063560,1078952239674656,1), (2974974480,90203960856356,1), (2975927159,1271091599932828,0), (2987221680,481853072585231,0), (2995862879,321399219896428,0), 
  (2997576839,1945640633491228,1), (3012192360,958802907121406,1), (3015788879,1992677024968303,0), (3017839680,389045226203981,1), (3025217160,762786843002531,1), (3042810360,865995060740156,1), 
  (3055835160,669978996621281,1), (3057098879,228591373515178,0), (3058812839,1852832787109978,1), (3061874639,1633806269650228,1), (3073428360,773187214358906,1), (3077024879,1899869178587053,0), 
  (3077109000,564205550367806,0), (3077183639,538673682351478,1), (3079075680,203429533441481,0), (3085675679,1757445962902303,0), (3086453160,577171150240031,0), (3088251479,1811392365036928,1), 
  (3098399159,1085475907170328,1), (3117071160,484363303858781,0), (3120048839,1760024940728728,0), (3132623160,1594227295345031,1), (3134664360,587571521596406,0), (3136462560,568509084577781,1), 
  (3147689160,391555457477531,0), (3149487479,1718584518655678,0), (3156573359,1211694578248828,1), (3163241160,1501419448963781,0), (3197698560,382893391815281,1), (3204609480,1538006364403856,0), 
  (3210723479,1625776672274428,1), (3214805879,619120898525803,0), (3214890000,146570241652181,1), (3217809359,1118886731867578,0), (3223456679,476697682841053,0), (3228316560,290085545434031,0), 
  (3233260800,1805974534948931,1), (3236180159,1948588878515953,1), (3240806879,2094029085778303,0), (3255095160,1222995909820031,0), (3258934560,197277699052781,0), (3265845480,1352390671641356,0), 
  (3276041879,526313052144553,1), (3276126000,2104815800296556,1), (3279045359,1026078885486328,0), (3297416159,1855781032134703,1), (3306744000,2012007953915306,1), (3308710680,1651231936988981,0), 
  (3317351879,906088652098303,0), (3319065839,386468814286228,0), (3327081480,1166774978878856,0), (3337277879,433505205763303,1), (3337362000,1919200107534056,1), (3337436639,1216170960934603,0), 
  (3345928679,291081990078553,1), (3355590359,1981999703213203,0), (3357699480,1073967132497606,1), (3364299360,2035373925143906,0), (3377324160,1839357861025031,0), (3378587879,813280805717053,1), 
  (3383363639,74634450445228,1), (3392876160,805360601104406,1), (3398513879,340697359382053,1), (3400564680,1372808397845231,1), (3407164679,198274143697303,0), (3409740479,252220545831928,1), 
  (3413822879,1389426023490178,0), (3419888159,1670165339372203,0), (3425535360,1849758232381406,1), (3435197159,575032752073453,1), (3441537839,200853121523728,1), (3456153360,1756950386000156,0), 
  (3459749879,247889513000803,0), (3459908639,1030555268172103,1), (3461800680,1187192705082731,0), (3462895800,1109915687089556,0), (3468400679,105466297316053,0), (3475058879,1296618177108928,0), 
  (3481124159,1577357492990953,0), (3484730160,526937061960656,0), (3493513800,1017107840708306,1), (3496433159,482224905692203,1), (3502773839,108045275142478,0), (3516368879,1676393777062678,0), 
  (3521144639,937747421790853,0), (3526098480,563523977400731,0), (3536294879,1203810330727678,1), (3536379000,1315949106055931,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (122546639,2056751303494388,0), (126486479,1328827446283838,0), (147041039,267416025263888,0), (180646319,278531360770163,0), (181598879,1590545573078963,1), (183782639,1871135610731888,1), 
  (184728719,694929231534038,0), (187722479,1143211753521338,0), (189588719,1701084137540288,0), (208277039,81800332501388,0), (214400639,1778327764350638,1), (215346719,602121385152788,1), 
  (218340479,1050403907140088,0), (220206719,1608276291159038,0), (238895039,2132853737527013,1), (241882319,92915668007663,1), (242659919,682672703250038,0), (242834879,1404929880316463,0), 
  (245018639,1685519917969388,1), (250824719,1515468444777788,1), (269513039,2040045891145763,0), (272500319,107821626413,1), (273277919,589864856868788,1), (273452879,1312122033935213,1), 
  (279576479,864788214377588,0), (281442719,1422660598396538,0), (304070879,1219314187553963,1), (307200719,323697846009038,1), (312060719,1329852752015288,0), (444035639,1082268916491263,0), 
  (444981719,2049923788700288,0), (447975479,354345059280713,0), (471517319,1540718071555163,0), (472294919,2130475106797538,1), (478593479,261537212899463,0), (499148039,1343987043286388,0), 
  (502912919,2037667260416288,0), (503087879,616063186075838,1), (505271639,896653223728763,0), (529766039,1251179196905138,0), (532753319,1355102378792663,0), (533705879,523255339694588,1), 
  (536835719,1771500249556538,0), (539829479,75921520136963,1), (541695719,633793904155913,0), (563371319,1262294532411413,0), (564148919,1852051567653788,0), (564323879,430447493313338,0), 
  (566507639,711037530966263,1), (594766919,1759243721272538,0), (597125639,618229684585013,1), (621620039,972755657761388,0), (625384919,1666435874891288,1), (765524639,107786529488138,0), 
  (766470719,1075441401697163,1), (769464479,1523723923684463,0), (771330719,2081596307703413,0), (793006319,566235684552038,0), (793783919,1155992719794413,1), (793958879,1878249896860838,1), 
  (801948719,1988788461322163,1), (820637039,369504656283263,1), (826760639,2066032088132513,0), (832566719,1895980614940913,0), (854242319,380619991789538,1), (855194879,1692634204098338,0), 
  (858324719,797017862553413,0), (861318479,1245300384540713,0), (863184719,1803172768559663,0), (881873039,183888963520763,1), (884860319,287812145408288,0), (887996639,1880416395370013,0), 
  (888942719,704210016172163,0), (893802719,1710364922178413,1), (912491039,91081117139513,0), (916255919,784761334269413,0), (922554479,1059684691778213,1), (924420719,1617557075797163,0), 
  (946096319,102196452645788,0), (946873919,691953487888163,1), (949232639,1694800702607513,1), (950178719,518594323409663,0), (1090953479,549241536681338,1), (1092819719,1107113920700288,0), 
  (1114495319,1735614548955788,1), (1115272919,181510332791288,0), (1115447879,903767509857713,1), (1121571479,456433690300088,1), (1145113319,1642806702574538,1), (1145890919,88702486410038,0), 
  (1148249639,1091549701129388,0), (1149195719,2059204573338413,1), (1152189479,363625843918838,0), (1154055719,921498227937788,1), (1172744039,1446075674305763,1), (1175731319,1549998856193288,1), 
  (1179813719,1966396726957163,0), (1206349319,1457191009812038,1), (1207126919,2046948045054413,1), (1209485639,905934008366888,0), (1215291719,735882535175288,0), (1233980039,1260459981543263,0), 
  (1236967319,1364383163430788,0), (1240103639,813126161985638,0), (1245909719,643074688794038,1), (1267585319,1271575317049538,1), (1268362919,1861332352291913,0), (1268537879,439728277951463,1), 
  (1270721639,720318315604388,0), (1271667719,1687973187813413,1), (1276527719,550266842412788,1), (1408502639,302683006888763,0), (1436936879,2073146374261463,0), (1440066719,1177530032716538,0), 
  (1443060479,1625812554703838,1), (1444926719,39823687315913,0), (1466602319,668324315571413,1), (1467379919,1258081350813788,1), (1469738639,117067314126263,0), (1473678479,1533004708322588,0), 
  (1475544719,2090877092341538,1), (1497997919,1165273504432538,1), (1501302719,991914339954038,1), (1506162719,1998069245960288,1), (1528615919,1072465658051288,1), (1528790879,1794722835117713,1), 
  (1531920719,899106493572788,1), (1534914479,1347389015560088,0), (1555469039,285977594540138,0), (1559233919,979657811670038,1), (1559408879,1701914988736463,0), (1561592639,1982505026389388,1), 
  (1562538719,806298647191538,1), (1565532479,1254581169178838,0), (1589074319,297092930046413,1), (1589851919,886849965288788,0), (1590026879,1609107142355213,1), (1592210639,1889697180008138,0), 
  (1596150479,1161773322797588,1), (1730937719,295855492094663,1), (1735797719,1302010398100913,0), (1760609639,1379254024911263,1), (1766415719,1209202551719663,0), (1785104039,1733779998087638,0), 
  (1788091319,1837703179975163,1), (1792173719,110239799332163,1), (1815722039,1640972151706388,0), (1819486919,190791117429413,0), (1822791719,17431952950913,0), (1827651719,1023586858957163,0), 
  (1849327319,1652087487212663,1), (1850279879,820240448114588,1), (1856403479,372906628556963,0), (1858269719,930779012575913,1), (1879945319,1559279640831413,0), (1888887719,837971166194663,0), 
  (1907576039,1362548612562638,1), (1910563319,1466471794450163,1), (1911340919,2056228829692538,1), (1913699639,915214793005013,1), (1914645719,1882869665214038,1), (2052426719,1465234356498413,0), 
  (2057286719,327528011097788,0), (2075975039,852105457465763,1), (2078962319,956028639353288,0), (2079739919,1545785674595663,1), (2079914879,124181600255213,1), (2082098639,404771637908138,0), 
  (2083044719,1372426510117163,0), (2087904719,234720164716538,1), (2106593039,759297611084513,0), (2110357919,1452977828214413,0), (2112716639,311963791526888,1), (2113662719,1279618663735913,0), 
  (2116656479,1727901185723213,1), (2118522719,141912318335288,0), (2140198319,770412946590788,1), (2140975919,1360169981833163,0), (2141150879,2082427158899588,0), (2147274479,1635093339341963,1), 
  (2167829039,573681918322013,1), (2171593919,1267362135451913,1), (2173952639,126348098764388,0), (2179758719,2100157876979663,1), (2201434319,584797253828288,1), (2202211919,1174554289070663,0), 
  (2202386879,1896811466137088,0), (2204570639,33540252383138,0), (2208510479,1449477646579463,1), (2229065039,388066225559513,1), (2232829919,1081746442689413,1), (2233004879,1804003619755838,0), 
  (2239128479,1356669800198213,1), (2240994719,1914542184217163,0), (2373915719,490751969495288,0), (2376909479,939034491482588,0), (2378775719,1496906875501538,1), (2400451319,2125407503757038,1), 
  (2401403879,1293560464658963,1), (2403587639,1574150502311888,1), (2404533719,397944123114038,1), (2407527479,846226645101338,1), (2409393719,1404099029120288,0), (2428082039,1928676475488263,0), 
  (2431846919,478495441211288,1), (2434205639,1481342655930638,0), (2458700039,1835868629107013,1), (2462639879,1107944771896463,1), (2464823639,1388534809549388,0), (2470629719,1218483336357788,1), 
  (2489318039,1743060782725763,0), (2496387719,119520583970288,1), (2499381479,567803105957588,1), (2501247719,1125675489976538,1), (2523700919,200071902067538,1), (2526059639,1202919116786888,1), 
  (2529999479,474995259576338,0), (2531865719,1032867643595288,0), (2554318919,107264055686288,0), (2557623719,2077766142614663,1), (2562483719,940059797214038,1), (2694458639,692475961690013,0), 
  (2718953039,1047001934866388,0), (2725076639,599668115308763,1), (2726022719,1567322987517788,0), (2729016479,2015605509505088,1), (2730882719,429616642117163,1), (2749571039,954194088485138,0), 
  (2753335919,1647874305615038,1), (2761500719,336808795735913,1), (2780189039,861386242103888,0), (2784128879,133462384893338,0), (2787258719,1381707294755288,0), (2790252479,1829989816742588,1), 
  (2813794319,872501577610163,0), (2814746879,40654538512088,0), (2820870479,1737181970361338,0), (2822736719,151193102973413,1), (2841425039,675770549341388,0), (2845364879,2091707943537713,0), 
  (2847548639,228436729783763,0), (2851488479,1644374123980088,1), (2853354719,58385256592163,0), (2875807919,1276642920090038,1), (2878166639,135628883402513,0), (2882106479,1551566277598838,0), 
  (2883972719,2109438661617788,1), (3019887479,1133930968883213,1), (3021753719,1691803352902163,0), (3044206919,766199764993163,0), (3074047319,83634883369538,0), (3074824919,673391918611913,0), 
  (3074999879,1395649095678338,0), (3078129719,500032754133413,1), (3081123479,948315276120713,0), (3101678039,2030765106507638,0), (3104665319,2134688288395163,0), (3105442919,580584072230663,1), 
  (3107801639,1583431286950013,0), (3135283319,2041880442013913,1), (3139365719,314417061370913,0), (3142359479,762699583358213,0), (3166678919,394968379468163,0), (3172977479,669891736976963,0), 
  (3174843719,1227764120995913,0), (3193532039,1752341567363888,0), (3196519319,1856264749251413,0), (3197296919,302160533086913,0), (3199655639,1305007747806263,0), (3200601719,128801368608413,1), 
  (3203595479,577083890595713,0), (3205461719,1134956274614663,1), (3341376479,159448581880088,0), (3343242719,717320965899038,0), (3364918319,1345821594154538,1), (3365695919,1935578629396913,0), 
  (3395536319,1253013747773288,0), (3396488879,421166708675213,1), (3398672639,701756746328138,0), (3399618719,1669411618537163,1), (3402612479,2117694140524463,1), (3426154319,1160205901392038,1), 
  (3426931919,1749962936634413,1), (3433230479,2024886294143213,0), (3435096719,438897426755288,1), (3453785039,963474873123263,1), (3457549919,1657155090253163,1), (3457724879,235551015912713,1), 
  (3460854719,1483795925774663,0), (3465714719,346089580374038,1), (3484403039,870667026742013,0), (3487390319,974590208629538,1), (3488167919,1564347243871913,1), (3488342879,142743169531463,1), 
  (3494466479,1839270601380713,0), (3496332719,253281733992788,0), (3521144639,330525360803138,1), (3525084479,1746462754999463,0), (3526950719,160473887611538,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [137048, 137340, 138264, 145530, 145770, 147714, 154058, 155220, 155274, 155948, 163508, 164430, 164724, 165690, 166614, 167190, 173880, 174120, 174174, 174848, 183570, 184298, 191858, 193020, 336714, 337290, 343980, 344220, 344274, 346164, 353430, 353670, 354398, 354690, 355614, 356190, 361958, 362880, 364140, 372330]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,0,45),(18,0,176),(8,0,145),(16,0,399),(19,0,151),(13,0,43),(3,0,112),(4,0,111),(9,0,380),(10,0,384),(20,0,160),(21,0,139),(11,0,145),(12,0,155),(17,0,205),(22,0,81),(23,0,71),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,131,99),(18,14,193),(8,382,507),(16,199,72),(19,1,153),(14,0,85),(5,0,362),(6,0,375),(9,289,161),(10,279,158),(20,119,268),(21,156,303),(11,152,322),(12,234,389),(17,420,70),(22,48,131),(23,572,50),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,10,99),(18,385,127),(8,192,344),(16,253,130),(19,260,419),(15,0,31),(5,205,134),(6,424,355),(9,495,377),(10,433,313),(20,139,287),(21,98,241),(11,510,78),(12,362,527),(17,250,495),(22,252,347),(23,509,580),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,128,129),(18,151,414),(8,89,316),(16,262,159),(19,480,37),(14,258,37),(5,236,326),(6,270,360),(9,420,321),(10,325,215),(20,492,48),(21,506,84),(11,168,419),(12,404,55),(17,523,166),(22,226,349),(23,18,99),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,75,149),(18,27,299),(8,520,222),(16,175,64),(19,591,158),(14,34,143),(5,312,408),(6,104,212),(9,257,156),(10,280,180),(20,140,299),(21,135,293),(11,119,376),(12,586,242),(17,226,476),(22,585,111),(23,39,119),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,148,157),(18,91,388),(8,232,462),(16,239,143),(19,452,10),(15,61,108),(5,31,166),(6,334,12),(9,424,333),(10,156,61),(20,150,309),(21,102,254),(11,572,243),(12,336,585),(17,513,151),(22,546,78),(23,514,592),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,147,120),(18,283,200),(8,407,156),(16,83,1),(19,207,385),(13,62,117),(3,13,101),(4,37,124),(9,164,83),(10,419,346),(20,276,443),(21,237,402),(11,358,79),(12,549,274),(17,551,199),(22,422,570),(23,375,454),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,48,45),(18,183,110),(8,36,348),(16,164,82),(19,176,349),(14,181,314),(5,124,440),(6,16,332),(9,184,107),(10,16,446),(20,152,320),(21,140,309),(11,199,526),(12,562,307),(17,487,140),(22,282,458),(23,46,130),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,159,6),(18,227,152),(8,43,355),(16,332,257),(19,475,43),(15,55,114),(5,249,93),(6,73,391),(9,158,80),(10,353,265),(20,399,566),(21,329,497),(11,280,9),(12,310,58),(17,215,480),(22,63,235),(23,273,365),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,111,164),(18,315,263),(8,84,401),(16,498,423),(19,372,535),(13,127,51),(3,29,129),(4,82,45),(9,350,285),(10,467,398),(20,31,206),(21,11,169),(11,121,474),(12,541,288),(17,479,137),(22,588,165),(23,11,93),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,121,13),(18,436,12),(8,441,290),(16,68,17),(19,398,573),(13,122,56),(3,98,111),(4,11,21),(9,85,40),(10,141,89),(20,292,468),(21,243,421),(11,427,244),(12,524,342),(17,191,462),(22,105,319),(23,385,465),(24,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,72,83),(18,17,48),(8,175,15),(16,231,184),(19,245,430),(14,224,62),(5,328,392),(6,78,135),(9,270,220),(10,274,225),(20,518,102),(21,519,115),(11,318,129),(12,352,184),(17,405,96),(22,213,431),(23,30,118),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,133,68),(18,379,407),(8,87,470),(16,320,274),(19,58,234),(15,119,49),(5,65,129),(6,447,55),(9,76,37),(10,70,35),(20,412,592),(21,336,516),(11,344,166),(12,286,122),(17,469,145),(22,361,568),(23,276,380),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,47,114),(18,38,74),(8,492,363),(16,168,113),(19,547,134),(14,112,282),(5,370,1),(6,193,289),(9,58,14),(10,487,439),(20,169,342),(21,167,343),(11,362,206),(12,151,580),(17,570,232),(22,335,543),(23,590,78),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,94,114),(18,405,18),(8,322,179),(16,210,174),(19,211,405),(15,43,121),(5,112,227),(6,142,268),(9,273,230),(10,114,72),(20,181,356),(21,111,286),(11,108,553),(12,282,131),(17,388,86),(22,534,162),(23,525,13),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,134,164),(18,380,437),(8,206,70),(16,523,481),(19,376,550),(14,103,277),(5,22,137),(6,139,280),(9,186,146),(10,132,94),(20,49,230),(21,39,212),(11,365,220),(12,135,582),(17,433,118),(22,214,453),(23,569,60),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,44,143),(18,174,308),(8,221,146),(16,218,193),(19,439,25),(14,44,238),(5,145,427),(6,449,272),(9,192,168),(10,13,498),(20,534,133),(21,528,125),(11,383,299),(12,325,252),(17,75,337),(22,505,167),(23,35,128),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,155,164),(18,50,187),(8,125,52),(16,134,108),(19,542,140),(14,149,15),(5,216,50),(6,299,114),(9,30,10),(10,488,460),(20,183,372),(21,152,330),(11,334,256),(12,514,444),(17,369,77),(22,267,528),(23,54,152),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,105,129),(18,84,233),(8,131,60),(16,308,289),(19,241,440),(15,35,130),(5,337,163),(6,357,170),(9,8,487),(10,314,285),(20,434,21),(21,339,536),(11,410,338),(12,263,189),(17,121,395),(22,50,317),(23,282,391),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,55,120),(18,181,328),(8,171,110),(16,471,447),(19,136,332),(13,114,61),(3,60,9),(4,30,120),(9,201,179),(10,430,412),(20,62,258),(21,21,200),(11,272,200),(12,491,427),(17,363,73),(22,573,241),(23,20,113),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,130,60),(18,208,1),(8,169,184),(16,117,124),(19,132,334),(14,290,190),(5,44,77),(6,208,250),(9,454,458),(10,210,213),(20,191,395),(21,158,347),(11,396,417),(12,489,507),(17,40,313),(22,558,271),(23,56,163),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,25,13),(18,338,138),(8,218,239),(16,454,465),(19,324,521),(13,41,130),(3,2,21),(4,1,18),(9,121,127),(10,153,162),(20,83,289),(21,26,219),(11,337,357),(12,470,488),(17,31,309),(22,272,577),(23,25,123),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,36,29),(18,16,350),(8,26,121),(16,31,55),(19,348,553),(13,32,136),(3,71,135),(4,61,129),(9,362,390),(10,350,379),(20,333,543),(21,257,461),(11,29,116),(12,451,540),(17,326,64),(22,394,135),(23,399,499),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,102,120),(18,359,272),(8,213,319),(16,104,139),(19,320,522),(14,115,38),(5,314,102),(6,105,369),(9,382,412),(10,445,479),(20,211,423),(21,162,367),(11,463,566),(12,467,569),(17,261,6),(22,253,4),(23,65,173),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,28,20),(7,87,38),(18,97,261),(8,515,301),(16,489,413),(19,530,307),(15,63,74),(5,49,344),(6,340,182),(9,408,338),(10,292,214),(20,461,225),(21,196,564),(11,123,459),(12,418,147),(17,52,17),(22,428,289),(23,14,199),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,127,90),(18,69,235),(8,420,186),(16,283,202),(19,85,464),(14,138,170),(5,399,258),(6,337,197),(9,328,251),(10,318,230),(20,328,103),(21,122,484),(11,382,106),(12,269,12),(17,88,49),(22,97,561),(23,63,252),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,37,68),(18,313,87),(8,432,261),(16,495,435),(19,154,523),(14,82,122),(5,72,79),(6,176,188),(9,335,278),(10,177,119),(20,214,590),(21,40,398),(11,393,204),(12,460,267),(17,294,263),(22,395,293),(23,124,320),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,150,90),(18,188,415),(8,347,170),(16,410,352),(19,265,44),(14,183,231),(5,138,155),(6,23,37),(9,166,110),(10,140,85),(20,462,240),(21,244,32),(11,347,146),(12,60,459),(17,29,2),(22,154,55),(23,148,345),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,98,54),(18,236,10),(8,353,176),(16,60,3),(19,558,340),(15,56,79),(5,268,281),(6,82,95),(9,143,86),(10,486,427),(20,117,495),(21,439,223),(11,429,230),(12,393,201),(17,348,315),(22,531,449),(23,388,566),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,59,99),(18,268,63),(8,27,416),(16,478,424),(19,119,499),(15,129,7),(5,317,377),(6,258,310),(9,337,287),(10,26,484),(20,475,253),(21,204,583),(11,205,23),(12,390,212),(17,278,249),(22,115,21),(23,21,213),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,8,129),(18,23,351),(8,469,389),(16,483,448),(19,335,125),(14,226,298),(5,348,103),(6,86,316),(9,254,224),(10,415,394),(20,227,17),(21,45,419),(11,457,360),(12,435,332),(17,552,538),(22,77,24),(23,131,329),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,123,149),(18,347,243),(8,391,305),(16,396,366),(19,456,236),(14,3,84),(5,421,184),(6,398,159),(9,87,63),(10,387,361),(20,477,269),(21,249,51),(11,415,319),(12,28,522),(17,258,240),(22,454,403),(23,157,356),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,18,106),(18,30,372),(8,429,351),(16,212,188),(19,40,434),(13,55,83),(3,119,55),(4,58,131),(9,260,239),(10,335,305),(20,357,157),(21,113,487),(11,351,257),(12,3,504),(17,251,237),(22,157,108),(23,116,315),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,148,157),(18,43,388),(8,273,187),(16,412,382),(19,41,437),(14,114,197),(5,385,175),(6,202,451),(9,43,16),(10,105,77),(20,473,264),(21,270,73),(11,503,423),(12,235,142),(17,109,97),(22,199,156),(23,91,284),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,31,157),(18,412,327),(8,72,523),(16,462,436),(19,305,89),(15,45,86),(5,133,409),(6,153,430),(9,255,235),(10,251,224),(20,496,284),(21,207,14),(11,274,183),(12,365,281),(17,540,524),(22,415,371),(23,26,221),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,71,45),(18,386,304),(8,491,433),(16,251,229),(19,462,250),(14,106,192),(5,40,319),(6,148,444),(9,171,150),(10,268,249),(20,355,155),(21,133,511),(11,505,437),(12,214,143),(17,574,563),(22,83,46),(23,73,270),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,30,120),(18,155,134),(8,251,236),(16,310,304),(19,67,467),(13,49,91),(3,45,35),(4,123,106),(9,497,493),(10,12,6),(20,10,410),(21,344,151),(11,44,24),(12,574,555),(17,582,577),(22,268,258),(23,491,79),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,146,22),(18,179,169),(8,505,496),(16,469,466),(19,518,323),(14,46,150),(5,162,136),(6,454,437),(9,175,173),(10,135,131),(20,245,44),(21,50,434),(11,525,515),(12,407,400),(17,192,190),(22,381,373),(23,135,344),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,122,54),(18,202,204),(8,318,320),(16,400,401),(19,222,28),(14,263,45),(5,198,204),(6,101,110),(9,464,465),(10,347,349),(20,494,293),(21,276,87),(11,568,573),(12,205,208),(17,338,341),(22,494,495),(23,100,298),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,119,83),(18,336,427),(8,18,94),(16,451,480),(19,104,513),(14,193,2),(5,443,172),(6,370,97),(9,96,120),(10,383,404),(20,260,70),(21,57,446),(11,1,77),(12,380,469),(17,442,454),(22,64,109),(23,143,354),(24,0,98),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [372570, 373298, 375090, 380858, 381780, 382748, 384540, 391230, 391470, 391524, 392198, 392490, 393990, 534240, 535740, 543398, 545190, 550958, 551880, 553140, 560408, 561570, 562590, 564090, 570780, 571074, 572964, 573540, 580230, 582990, 588758, 589680, 589920, 590648, 590940, 732690, 733614, 734190, 740880, 741174]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,66,106),(18,215,309),(8,464,3),(16,369,394),(19,218,32),(14,292,102),(5,58,255),(6,217,414),(9,438,462),(10,348,374),(20,509,317),(21,259,77),(11,541,40),(12,565,72),(17,162,174),(22,441,481),(23,168,378),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,130,60),(18,345,1),(8,502,56),(16,187,213),(19,416,217),(13,42,95),(3,6,76),(4,3,66),(9,106,132),(10,289,322),(20,390,200),(21,121,521),(11,484,567),(12,545,49),(17,156,171),(22,142,188),(23,126,339),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,14,164),(18,264,378),(8,44,150),(16,224,258),(19,227,42),(14,74,216),(5,125,384),(6,432,239),(9,18,53),(10,229,263),(20,387,199),(21,142,549),(11,49,153),(12,165,276),(17,461,486),(22,70,130),(23,83,288),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,140,74),(18,22,212),(8,338,478),(16,285,329),(19,443,253),(13,34,99),(3,77,54),(4,63,41),(9,348,394),(10,483,24),(20,47,465),(21,354,180),(11,170,348),(12,528,104),(17,470,508),(22,254,348),(23,497,104),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,92,143),(18,47,254),(8,59,224),(16,438,492),(19,292,109),(14,12,178),(5,259,202),(6,281,227),(9,23,69),(10,100,151),(20,280,98),(21,63,456),(11,60,242),(12,355,533),(17,98,124),(22,365,456),(23,147,363),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,102,120),(18,55,272),(8,13,190),(16,177,226),(19,589,420),(13,100,33),(3,91,83),(4,115,103),(9,31,77),(10,23,68),(20,409,229),(21,123,540),(11,545,131),(12,520,112),(17,389,426),(22,445,525),(23,132,351),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,152,60),(18,406,194),(8,88,284),(16,208,275),(19,418,230),(14,220,63),(5,403,418),(6,339,356),(9,441,502),(10,474,31),(20,408,226),(21,147,565),(11,107,325),(12,141,345),(17,117,147),(22,368,473),(23,90,303),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,28,20),(7,64,38),(18,203,59),(8,105,352),(16,426,508),(19,472,304),(14,154,28),(5,76,238),(6,178,347),(9,444,21),(10,345,417),(20,298,128),(21,65,473),(11,124,403),(12,330,5),(17,328,377),(22,53,191),(23,156,376),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,9,60),(18,72,382),(8,8,264),(16,340,419),(19,583,424),(14,265,123),(5,144,315),(6,25,200),(9,294,367),(10,311,389),(20,541,365),(21,267,105),(11,80,359),(12,517,196),(17,63,104),(22,429,549),(23,178,400),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,124,22),(18,117,421),(8,16,274),(16,516,73),(19,286,115),(15,95,29),(5,270,439),(6,83,260),(9,268,345),(10,126,211),(20,185,18),(21,460,298),(11,156,438),(12,266,534),(17,384,437),(22,203,345),(23,413,22),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,73,13),(18,211,71),(8,55,321),(16,167,241),(19,174,11),(13,24,107),(3,37,94),(4,84,5),(9,456,33),(10,248,339),(20,425,255),(21,131,554),(11,13,301),(12,497,177),(17,59,102),(22,132,266),(23,137,361),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,37,68),(18,228,87),(8,432,151),(16,357,435),(19,175,12),(14,51,244),(5,105,305),(6,298,22),(9,242,318),(10,41,109),(20,536,361),(21,290,128),(11,174,461),(12,130,410),(17,499,541),(22,175,320),(23,110,333),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,125,120),(18,120,5),(8,132,405),(16,195,290),(19,596,438),(14,39,240),(5,217,452),(6,256,14),(9,370,449),(10,198,278),(20,421,254),(21,153,584),(11,175,479),(12,118,412),(17,345,398),(22,59,209),(23,96,314),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,115,143),(18,341,432),(8,510,423),(16,158,122),(19,539,527),(14,291,262),(5,120,320),(6,301,33),(9,97,66),(10,11,489),(20,176,162),(21,365,351),(11,583,478),(12,340,228),(17,8,267),(22,382,17),(23,193,493),(24,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,36,29),(18,246,350),(8,226,134),(16,515,486),(19,366,355),(14,286,259),(5,230,7),(6,259,24),(9,236,206),(10,171,139),(20,55,45),(21,229,221),(11,586,491),(12,320,230),(17,456,146),(22,260,513),(23,177,473),(24,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,123,149),(18,36,243),(8,199,172),(16,464,455),(19,130,127),(13,57,52),(3,123,108),(4,59,46),(9,248,241),(10,462,456),(20,77,73),(21,215,208),(11,495,475),(12,88,70),(17,387,100),(22,20,318),(23,223,524),(24,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,7,90),(18,392,163),(8,272,266),(16,502,501),(19,544,543),(14,107,105),(5,54,43),(6,158,144),(9,155,154),(10,411,410),(20,75,72),(21,236,234),(11,58,52),(12,295,293),(17,112,397),(22,547,249),(23,181,486),(24,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,134,164),(18,161,437),(8,6,53),(16,37,49),(19,161,164),(13,50,58),(3,53,87),(4,125,24),(9,483,496),(10,134,154),(20,326,331),(21,449,453),(11,196,245),(12,74,115),(17,119,414),(22,140,470),(23,586,285),(24,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,85,68),(18,185,29),(8,289,340),(16,197,214),(19,9,17),(14,48,64),(5,179,318),(6,459,138),(9,160,176),(10,270,296),(20,553,562),(21,143,148),(11,76,133),(12,483,547),(17,320,53),(22,242,569),(23,244,545),(24,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,59,99),(18,207,63),(8,68,135),(16,128,150),(19,318,326),(14,264,284),(5,213,386),(6,111,292),(9,447,470),(10,481,500),(20,195,207),(21,377,385),(11,120,207),(12,284,361),(17,490,194),(22,366,100),(23,202,510),(24,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,107,60),(18,319,267),(8,47,185),(16,25,62),(19,339,358),(13,110,128),(3,132,97),(4,89,55),(9,410,445),(10,382,418),(20,341,352),(21,452,468),(11,265,405),(12,41,179),(17,349,93),(22,442,207),(23,591,299),(24,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,3,149),(18,220,171),(8,233,376),(16,96,144),(19,310,329),(14,293,20),(5,69,432),(6,224,115),(9,429,467),(10,482,18),(20,218,237),(21,355,375),(11,94,258),(12,63,209),(17,283,33),(22,308,79),(23,267,576),(24,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,31,157),(18,358,327),(8,113,267),(16,112,169),(19,498,515),(14,86,128),(5,39,420),(6,21,410),(9,375,425),(10,207,246),(20,215,232),(21,381,401),(11,201,369),(12,262,428),(17,133,457),(22,57,450),(23,208,518),(24,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,118,45),(18,269,248),(8,354,501),(16,475,4),(19,321,337),(14,78,124),(5,140,94),(6,442,400),(9,2,57),(10,378,422),(20,111,129),(21,245,264),(11,203,384),(12,245,429),(17,21,319),(22,536,337),(23,191,502),(24,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,28,22),(18,53,100),(8,368,42),(16,176,243),(19,382,411),(14,14,89),(5,277,383),(6,288,393),(9,9,72),(10,233,315),(20,583,13),(21,154,177),(11,219,458),(12,438,96),(17,216,569),(22,232,54),(23,255,565),(24,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,89,6),(18,409,24),(8,287,493),(16,260,330),(19,183,213),(15,22,62),(5,8,118),(6,185,304),(9,334,399),(10,39,97),(20,490,515),(21,561,6),(11,247,493),(12,371,26),(17,273,38),(22,386,205),(23,507,218),(24,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,51,54),(18,439,70),(8,490,211),(16,155,228),(19,347,378),(15,101,137),(5,61,218),(6,354,51),(9,13,78),(10,74,150),(20,247,282),(21,322,349),(11,15,294),(12,367,40),(17,204,559),(22,551,399),(23,144,461),(24,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,91,106),(18,413,56),(8,398,97),(16,460,20),(19,504,528),(14,222,299),(5,422,130),(6,350,64),(9,432,4),(10,93,174),(20,124,153),(21,251,279),(11,271,534),(12,221,493),(17,238,9),(22,237,72),(23,197,513),(24,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,1,83),(18,209,364),(8,410,173),(16,165,256),(19,556,2),(14,158,267),(5,87,416),(6,191,57),(9,434,26),(10,478,62),(20,597,38),(21,160,194),(11,288,22),(12,411,153),(17,471,220),(22,523,402),(23,260,575),(24,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,63,164),(18,126,316),(8,431,228),(16,443,34),(19,81,129),(14,41,151),(5,235,164),(6,263,184),(9,352,455),(10,340,441),(20,141,179),(21,252,296),(11,336,97),(12,197,556),(17,502,245),(22,524,423),(23,200,522),(24,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,20,74),(18,343,147),(8,180,20),(16,505,107),(19,296,341),(13,18,73),(3,109,125),(4,14,32),(9,182,302),(10,65,185),(20,384,440),(21,467,515),(11,460,295),(12,553,378),(17,509,262),(22,116,23),(23,8,334),(24,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,139,143),(18,363,180),(8,445,308),(16,146,273),(19,146,188),(14,303,113),(5,368,450),(6,96,173),(9,356,478),(10,202,331),(20,19,64),(21,163,209),(11,353,181),(12,385,220),(17,122,501),(22,221,134),(23,265,587),(24,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,86,164),(18,249,60),(8,360,215),(16,54,185),(19,259,314),(14,87,217),(5,441,67),(6,406,27),(9,200,324),(10,167,290),(20,270,313),(21,373,425),(11,304,132),(12,567,413),(17,430,201),(22,578,502),(23,281,10),(24,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,147,120),(18,371,200),(8,407,269),(16,398,1),(19,454,500),(13,84,2),(3,124,18),(4,60,85),(9,369,488),(10,110,234),(20,156,196),(21,237,284),(11,234,79),(12,549,395),(17,423,199),(22,299,215),(23,249,571),(24,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,113,6),(18,383,218),(8,242,98),(16,71,200),(19,455,501),(14,200,6),(5,402,57),(6,214,320),(9,147,275),(10,406,29),(20,263,310),(21,395,448),(11,398,246),(12,185,31),(17,265,57),(22,342,259),(23,224,549),(24,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,24,83),(18,58,108),(8,335,378),(16,391,406),(19,214,426),(14,116,25),(5,419,73),(6,221,331),(9,12,24),(10,381,396),(20,500,105),(21,471,93),(11,216,267),(12,392,447),(17,364,376),(22,535,560),(23,301,105),(24,0,195),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,72,83),(18,425,48),(8,138,198),(16,439,458),(19,481,82),(15,48,10),(5,165,304),(6,166,313),(9,226,244),(10,19,38),(20,516,125),(21,412,34),(11,555,27),(12,521,576),(17,200,209),(22,147,180),(23,235,37),(24,0,196),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,112,136),(18,398,25),(8,24,82),(16,230,250),(19,34,242),(14,110,23),(5,68,210),(6,163,321),(9,138,157),(10,42,51),(20,382,587),(21,328,542),(11,218,282),(12,375,448),(17,231,244),(22,433,463),(23,280,85),(24,0,197),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,21,114),(18,192,337),(8,37,159),(16,446,484),(19,95,315),(14,50,300),(5,191,42),(6,9,318),(9,144,183),(10,414,449),(20,274,489),(21,246,451),(11,229,366),(12,561,110),(17,464,497),(22,118,181),(23,352,154),(24,0,198),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,82,99),(18,102,266),(8,484,74),(16,13,52),(19,506,122),(15,38,11),(5,391,232),(6,379,230),(9,461,499),(10,205,236),(20,171,379),(21,70,275),(11,268,394),(12,501,42),(17,526,549),(22,262,334),(23,596,412),(24,0,199),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [741848, 742140, 743064, 743640, 749408, 750570, 751298, 758858, 760074, 760748, 762540, 768308, 770490, 771414, 771990, 778920, 779648, 780864, 781440, 788370, 789390, 790890, 932064, 932640, 939570, 948780, 949020, 949074, 950040, 950964, 957308, 958230, 958470, 959198, 967680, 968940, 969864, 977370, 979314, 979890]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,32,90),(18,199,353),(8,519,124),(16,182,220),(19,408,19),(13,116,85),(3,75,32),(4,38,133),(9,153,195),(10,329,371),(20,405,16),(21,316,532),(11,109,261),(12,134,275),(17,176,197),(22,187,257),(23,335,138),(24,0,200),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,161,143),(18,214,370),(8,374,487),(16,377,418),(19,409,20),(14,266,202),(5,229,98),(6,118,452),(9,435,475),(10,98,137),(20,514,134),(21,478,110),(11,285,424),(12,368,508),(17,34,56),(22,236,311),(23,308,111),(24,0,201),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,44,143),(18,136,308),(8,181,325),(16,427,473),(19,66,282),(15,110,89),(5,445,331),(6,81,433),(9,148,190),(10,244,295),(20,526,148),(21,420,53),(11,39,186),(12,499,59),(17,446,477),(22,451,517),(23,240,47),(24,0,202),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,84,29),(18,105,286),(8,67,216),(16,217,268),(19,219,445),(14,257,195),(5,341,247),(6,76,446),(9,64,108),(10,264,321),(20,400,15),(21,335,557),(11,287,440),(12,351,509),(17,494,518),(22,119,198),(23,283,98),(24,0,203),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,43,106),(18,326,116),(8,357,4),(16,278,334),(19,431,52),(13,111,92),(3,137,11),(4,94,108),(9,393,451),(10,7,64),(20,53,283),(21,559,187),(11,413,28),(12,120,327),(17,504,534),(22,309,420),(23,95,511),(24,0,204),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,109,29),(18,229,31),(8,516,202),(16,347,414),(19,402,23),(14,294,261),(5,83,143),(6,237,297),(9,411,473),(10,99,168),(20,528,163),(21,457,100),(11,250,476),(12,133,363),(17,422,463),(22,174,290),(23,383,186),(24,0,205),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,3,149),(18,352,171),(8,34,252),(16,173,233),(19,581,209),(13,45,22),(3,19,41),(4,12,35),(9,73,141),(10,48,112),(20,414,41),(21,319,547),(11,182,420),(12,111,344),(17,415,460),(22,484,595),(23,342,150),(24,0,206),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,14,164),(18,34,378),(8,400,133),(16,264,350),(19,15,246),(13,35,29),(3,86,22),(4,70,10),(9,319,405),(10,232,333),(20,67,306),(21,566,205),(11,477,187),(12,99,396),(17,143,188),(22,592,152),(23,103,519),(24,0,207),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,26,54),(18,416,331),(8,35,336),(16,511,81),(19,277,509),(15,23,18),(5,26,301),(6,195,7),(9,310,402),(10,166,254),(20,192,436),(21,81,306),(11,395,110),(12,454,173),(17,409,467),(22,247,417),(23,9,433),(24,0,208),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,141,45),(18,64,428),(8,77,379),(16,156,247),(19,168,413),(13,103,97),(3,103,52),(4,121,69),(9,0,90),(10,282,384),(20,437,66),(21,323,563),(11,255,571),(12,91,409),(17,82,127),(22,177,346),(23,347,162),(24,0,209),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,27,149),(18,418,356),(8,154,461),(16,191,296),(19,585,226),(14,223,218),(5,437,311),(6,362,240),(9,417,11),(10,226,337),(20,435,65),(21,346,5),(11,418,155),(12,298,53),(17,374,438),(22,102,281),(23,297,115),(24,0,210),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,152,60),(18,191,194),(8,434,265),(16,246,363),(19,193,448),(13,94,102),(3,28,30),(4,40,42),(9,245,351),(10,477,75),(20,86,329),(21,572,222),(11,538,352),(12,77,465),(17,380,451),(22,295,492),(23,106,531),(24,0,211),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,78,157),(18,244,270),(8,485,343),(16,335,457),(19,356,5),(14,53,70),(5,139,194),(6,312,368),(9,209,332),(10,307,421),(20,554,202),(21,489,150),(11,480,312),(12,287,116),(17,164,222),(22,514,128),(23,325,146),(24,0,212),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,126,157),(18,159,198),(8,317,157),(16,388,514),(19,22,263),(15,15,25),(5,353,435),(6,274,343),(9,424,41),(10,450,61),(20,569,223),(21,437,91),(11,238,64),(12,424,257),(17,10,78),(22,124,343),(23,256,76),(24,0,213),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,0,45),(18,131,176),(8,201,45),(16,180,307),(19,171,427),(14,43,65),(5,256,339),(6,271,359),(9,343,459),(10,468,79),(20,446,96),(21,352,19),(11,483,328),(12,273,117),(17,44,107),(22,406,16),(23,305,125),(24,0,214),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,23,45),(18,257,366),(8,119,29),(16,309,449),(19,350,7),(14,88,125),(5,458,243),(6,415,203),(9,184,329),(10,308,446),(20,573,233),(21,474,137),(11,444,364),(12,67,557),(17,573,66),(22,460,106),(23,398,216),(24,0,215),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,86,164),(18,377,60),(8,165,85),(16,127,279),(19,534,191),(13,86,108),(3,128,72),(4,62,7),(9,350,491),(10,243,398),(20,464,127),(21,331,12),(11,389,305),(12,35,542),(17,565,62),(22,163,427),(23,358,182),(24,0,216),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,98,54),(18,317,10),(8,353,293),(16,376,3),(19,198,463),(15,87,105),(5,171,5),(6,168,3),(9,347,490),(10,173,330),(20,588,248),(21,439,108),(11,310,230),(12,393,316),(17,229,315),(22,424,75),(23,262,86),(24,0,217),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,138,106),(18,289,433),(8,241,178),(16,172,318),(19,361,21),(14,191,242),(5,71,374),(6,165,15),(9,264,413),(10,195,352),(20,463,126),(21,356,35),(11,544,482),(12,253,182),(17,268,354),(22,90,362),(23,311,136),(24,0,218),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,160,106),(18,401,182),(8,160,162),(16,298,467),(19,529,196),(14,234,301),(5,275,278),(6,322,324),(9,105,280),(10,37,197),(20,591,259),(21,481,157),(11,516,518),(12,32,33),(17,210,303),(22,148,455),(23,405,229),(24,0,219),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,21,114),(18,96,337),(8,37,46),(16,313,484),(19,124,394),(14,22,93),(5,234,264),(6,122,143),(9,58,228),(10,259,439),(20,585,256),(21,499,178),(11,11,30),(12,241,247),(17,67,157),(22,500,208),(23,336,171),(24,0,220),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,111,164),(18,440,263),(8,288,313),(16,152,331),(19,537,210),(14,9,90),(5,345,406),(6,80,133),(9,186,361),(10,432,94),(20,478,149),(21,362,54),(11,12,45),(12,226,250),(17,522,42),(22,392,99),(23,317,149),(24,0,221),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,146,22),(18,142,169),(8,475,143),(16,166,222),(19,156,577),(15,112,46),(5,2,56),(6,88,134),(9,130,197),(10,390,447),(20,242,60),(21,517,341),(11,184,407),(12,571,202),(17,3,310),(22,314,126),(23,348,257),(24,0,248),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,20,74),(18,112,147),(8,373,31),(16,468,12),(19,311,135),(14,260,109),(5,357,425),(6,85,146),(9,52,111),(10,408,469),(20,118,538),(21,445,271),(11,434,54),(12,434,75),(17,37,350),(22,584,410),(23,403,306),(24,0,249),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,46,74),(18,237,339),(8,303,19),(16,76,171),(19,486,322),(14,297,174),(5,95,322),(6,247,456),(9,395,476),(10,231,328),(20,243,79),(21,568,397),(11,399,93),(12,213,510),(17,564,300),(22,43,493),(23,479,404),(24,0,250),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,70,114),(18,62,276),(8,427,240),(16,154,267),(19,548,403),(14,18,243),(5,309,280),(6,300,277),(9,479,79),(10,3,106),(20,6,458),(21,353,201),(11,513,308),(12,1,387),(17,505,252),(22,566,469),(23,462,392),(24,0,251),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,16,136),(18,384,154),(8,341,149),(16,61,179),(19,69,511),(14,118,24),(5,378,354),(6,137,117),(9,323,430),(10,476,71),(20,257,106),(21,575,417),(11,466,262),(12,190,572),(17,203,578),(22,340,234),(23,490,411),(24,0,252),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,131,99),(18,422,193),(8,346,155),(16,237,351),(19,368,205),(15,24,131),(5,45,19),(6,205,175),(9,299,406),(10,304,413),(20,510,349),(21,173,29),(11,539,341),(12,529,317),(17,553,304),(22,120,9),(23,109,34),(24,0,253),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,44,143),(18,78,308),(8,221,32),(16,80,193),(19,256,102),(14,233,133),(5,340,342),(6,411,413),(9,272,381),(10,199,319),(20,252,100),(21,13,443),(11,554,372),(12,394,198),(17,60,407),(22,88,587),(23,427,350),(24,0,254),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,92,143),(18,8,254),(8,23,399),(16,135,249),(19,519,371),(15,103,57),(5,90,108),(6,373,390),(9,481,92),(10,355,463),(20,275,122),(21,530,378),(11,327,122),(12,525,338),(17,482,241),(22,302,204),(23,359,274),(24,0,255),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,91,106),(18,197,56),(8,204,81),(16,497,111),(19,287,139),(13,96,67),(3,36,85),(4,44,88),(9,229,357),(10,95,227),(20,394,249),(21,88,526),(11,92,557),(12,145,18),(17,527,291),(22,161,95),(23,212,134),(24,0,256),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,42,6),(18,224,82),(8,465,365),(16,140,280),(19,138,587),(14,163,91),(5,116,310),(6,211,395),(9,404,36),(10,228,377),(20,24,484),(21,357,220),(11,575,462),(12,564,458),(17,144,525),(22,265,206),(23,467,402),(24,0,257),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,154,29),(18,90,408),(8,381,283),(16,46,190),(19,251,107),(14,269,198),(5,188,389),(6,54,253),(9,247,378),(10,200,343),(20,277,135),(21,579,432),(11,530,421),(12,163,54),(17,453,228),(22,26,567),(23,494,420),(24,0,258),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,52,149),(18,234,101),(8,425,332),(16,390,8),(19,450,300),(13,27,134),(3,51,116),(4,87,20),(9,414,50),(10,142,283),(20,168,9),(21,438,294),(11,471,367),(12,136,30),(17,447,225),(22,344,286),(23,451,387),(24,0,259),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,12,68),(18,375,349),(8,499,479),(16,126,294),(19,327,181),(14,307,268),(5,397,338),(6,109,58),(9,335,485),(10,473,119),(20,39,508),(21,363,232),(11,50,26),(12,543,519),(17,381,181),(22,552,541),(23,474,410),(24,0,260),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,153,99),(18,396,381),(8,311,300),(16,50,221),(19,29,492),(14,203,155),(5,436,407),(6,233,198),(9,113,286),(10,163,336),(20,290,154),(21,23,465),(11,95,85),(12,343,329),(17,545,330),(22,74,69),(23,438,371),(24,0,261),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,35,99),(18,324,320),(8,111,108),(16,105,281),(19,294,162),(15,88,68),(5,183,177),(6,181,169),(9,337,494),(10,316,484),(20,305,177),(21,543,408),(11,452,445),(12,475,474),(17,366,175),(22,287,284),(23,368,295),(24,0,262),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,100,149),(18,404,41),(8,457,511),(16,22,216),(19,24,497),(14,235,219),(5,293,455),(6,330,30),(9,87,284),(10,164,361),(20,307,182),(21,3,455),(11,63,136),(12,113,183),(17,343,167),(22,13,51),(23,500,441),(24,0,263),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,5,157),(18,33,132),(8,153,237),(16,88,295),(19,476,352),(15,6,3),(5,6,209),(6,90,302),(9,255,442),(10,43,224),(20,319,189),(21,546,427),(11,521,10),(12,452,535),(17,36,434),(22,574,19),(23,374,307),(24,0,264),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,48,45),(18,3,110),(8,36,129),(16,403,82),(19,33,507),(14,11,4),(5,361,119),(6,87,315),(9,171,368),(10,53,249),(20,186,61),(21,463,342),(11,162,270),(12,303,398),(17,71,472),(22,251,310),(23,424,362),(24,0,265),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [985658, 986580, 986820, 987548, 987840, 988764, 989340, 1129298, 1130514, 1136858, 1147230, 1147524, 1148198, 1148490, 1149414, 1149990, 1155758, 1157648, 1157940, 1158864, 1159440, 1165208, 1166130, 1166370, 1166424, 1167098, 1168890, 1174658, 1175580, 1175820, 1175874, 1177764, 1178340, 1185324, 1186290, 1187790, 1327748, 1328040, 1328964, 1329540]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,4,120),(18,223,390),(8,331,460),(16,453,157),(19,233,123),(13,3,10),(3,5,115),(4,96,64),(9,497,210),(10,302,6),(20,445,327),(21,103,577),(11,302,446),(12,79,215),(17,76,496),(22,452,519),(23,228,172),(24,0,266),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,124,22),(18,253,421),(8,51,205),(16,97,317),(19,86,575),(14,278,289),(5,38,405),(6,392,307),(9,175,386),(10,436,131),(20,76,555),(21,374,262),(11,185,350),(12,492,68),(17,274,116),(22,540,22),(23,489,431),(24,0,267),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,71,45),(18,119,304),(8,491,115),(16,6,229),(19,203,87),(14,56,66),(5,99,28),(6,248,149),(9,17,232),(10,402,102),(20,322,203),(21,8,472),(11,130,307),(12,93,251),(17,18,416),(22,315,400),(23,506,446),(24,0,268),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,134,164),(18,262,437),(8,6,166),(16,349,49),(19,400,283),(13,74,79),(3,23,3),(4,13,128),(9,185,400),(10,351,52),(20,205,92),(21,449,332),(11,66,245),(12,74,236),(17,11,414),(22,18,103),(23,469,417),(24,0,269),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,98,54),(18,273,10),(8,392,522),(16,26,248),(19,401,284),(14,169,186),(5,70,15),(6,40,445),(9,464,181),(10,121,349),(20,316,198),(21,31,496),(11,232,409),(12,292,466),(17,432,256),(22,62,153),(23,445,394),(24,0,270),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,145,54),(18,189,393),(8,200,364),(16,78,306),(19,59,541),(15,70,80),(5,286,246),(6,457,422),(9,178,396),(10,267,497),(20,332,220),(21,552,441),(11,581,167),(12,425,11),(17,260,105),(22,274,367),(23,384,319),(24,0,271),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,18,106),(18,160,372),(8,79,257),(16,385,93),(19,212,103),(14,153,182),(5,176,154),(6,455,434),(9,93,315),(10,291,10),(20,201,90),(21,469,360),(11,233,430),(12,277,468),(17,293,136),(22,544,44),(23,432,373),(24,0,272),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,46,74),(18,365,339),(8,100,435),(16,148,254),(19,165,200),(13,46,87),(3,25,8),(4,15,134),(9,49,151),(10,326,425),(20,442,486),(21,529,573),(11,486,264),(12,270,51),(17,101,161),(22,224,418),(23,543,564),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,57,129),(18,306,291),(8,295,92),(16,397,509),(19,429,470),(15,33,92),(5,296,263),(6,2,436),(9,44,149),(10,240,362),(20,565,4),(21,47,85),(11,404,189),(12,36,422),(17,357,429),(22,478,65),(23,452,475),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,56,90),(18,46,95),(8,454,329),(16,240,371),(19,185,235),(13,37,93),(3,96,127),(4,74,110),(9,292,415),(10,2,122),(20,93,147),(21,175,226),(11,173,33),(12,254,106),(17,401,492),(22,341,556),(23,310,337),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,145,54),(18,232,393),(8,234,191),(16,387,27),(19,223,291),(14,165,5),(5,135,32),(6,220,98),(9,387,42),(10,375,21),(20,338,403),(21,459,522),(11,125,81),(12,62,9),(17,271,359),(22,133,419),(23,568,1),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,28,20),(7,40,38),(18,139,314),(8,147,106),(16,476,114),(19,36,99),(15,98,19),(5,327,221),(6,113,8),(9,207,359),(10,161,324),(20,235,302),(21,282,338),(11,159,111),(12,578,536),(17,322,417),(22,283,555),(23,220,253),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,154,29),(18,242,408),(8,189,152),(16,120,287),(19,525,590),(13,28,98),(3,58,27),(4,93,71),(9,398,54),(10,275,442),(20,472,535),(21,539,17),(11,17,574),(12,216,180),(17,4,92),(22,210,489),(23,554,584),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,119,83),(18,256,427),(8,18,512),(16,316,480),(19,526,592),(14,55,227),(5,174,89),(6,325,251),(9,177,340),(10,60,216),(20,577,43),(21,116,171),(11,179,142),(12,453,417),(17,424,529),(22,250,532),(23,532,559),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,1,83),(18,172,364),(8,372,350),(16,370,11),(19,189,255),(15,17,100),(5,387,323),(6,291,225),(9,391,51),(10,209,376),(20,594,58),(21,59,117),(11,533,508),(12,575,550),(17,254,346),(22,466,150),(23,463,498),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,41,136),(18,143,346),(8,262,245),(16,162,324),(19,351,421),(14,47,221),(5,291,233),(6,286,242),(9,308,468),(10,222,397),(20,470,533),(21,560,44),(11,180,157),(12,436,419),(17,288,386),(22,139,437),(23,515,542),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,0,45),(18,355,176),(8,0,30),(16,211,399),(19,552,31),(13,20,104),(3,121,7),(4,22,43),(9,134,312),(10,472,133),(20,131,190),(21,186,258),(11,321,354),(12,200,237),(17,296,400),(22,327,40),(23,323,360),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,127,90),(18,389,235),(8,231,286),(16,106,300),(19,117,182),(13,89,36),(3,136,39),(4,68,105),(9,326,1),(10,14,194),(20,493,557),(21,544,33),(11,87,138),(12,194,246),(17,224,332),(22,503,231),(23,557,595),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,92,143),(18,400,254),(8,59,117),(16,305,492),(19,118,184),(14,204,76),(5,456,121),(6,243,371),(9,97,291),(10,299,489),(20,593,68),(21,120,185),(11,252,316),(12,426,479),(17,87,184),(22,542,279),(23,538,570),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,139,143),(18,329,180),(8,414,467),(16,355,28),(19,383,457),(15,90,26),(5,199,356),(6,194,346),(9,314,498),(10,444,117),(20,8,89),(21,64,126),(11,6,68),(12,551,27),(17,514,35),(22,158,487),(23,470,508),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,11,29),(18,301,156),(8,310,370),(16,145,338),(19,531,13),(14,194,67),(5,97,272),(6,190,361),(9,236,421),(10,465,139),(20,491,556),(21,569,62),(11,254,330),(12,408,481),(17,548,72),(22,439,172),(23,517,553),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,138,106),(18,66,433),(8,41,163),(16,198,411),(19,143,221),(13,80,44),(3,68,20),(4,127,79),(9,60,263),(10,196,407),(20,145,221),(21,193,274),(11,385,509),(12,174,299),(17,554,84),(22,14,390),(23,327,372),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,89,6),(18,86,24),(8,323,436),(16,361,51),(19,594,75),(14,127,33),(5,228,88),(6,28,352),(9,240,439),(10,338,40),(20,367,454),(21,470,555),(11,277,406),(12,4,140),(17,172,284),(22,125,491),(23,579,23),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,36,29),(18,411,350),(8,226,356),(16,277,486),(19,111,187),(14,237,129),(5,307,167),(6,336,206),(9,71,288),(10,300,1),(20,14,101),(21,104,174),(11,221,368),(12,192,331),(17,491,26),(22,485,256),(23,2,43),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,148,157),(18,6,388),(8,232,362),(16,444,143),(19,414,489),(15,81,32),(5,426,295),(6,397,266),(9,55,261),(10,118,341),(20,272,347),(21,292,371),(11,303,441),(12,532,85),(17,217,340),(22,269,39),(23,234,271),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,100,149),(18,94,41),(8,279,408),(16,90,312),(19,303,388),(13,12,109),(3,84,47),(4,39,9),(9,248,450),(10,237,456),(20,505,580),(21,551,52),(11,151,309),(12,166,311),(17,483,25),(22,196,565),(23,563,7),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,150,90),(18,9,415),(8,347,482),(16,132,352),(19,120,201),(14,13,245),(5,379,302),(6,94,17),(9,155,371),(10,189,410),(20,504,579),(21,576,72),(11,326,485),(12,381,546),(17,187,306),(22,129,511),(23,527,562),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,111,164),(18,231,263),(8,84,299),(16,186,423),(19,331,423),(13,4,113),(3,12,26),(4,99,119),(9,483,213),(10,434,154),(20,161,246),(21,197,288),(11,442,69),(12,148,369),(17,196,324),(22,316,127),(23,331,386),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,62,68),(18,260,285),(8,361,22),(16,348,63),(19,177,272),(14,279,207),(5,52,117),(6,401,10),(9,160,392),(10,57,296),(20,383,479),(21,477,574),(11,340,556),(12,566,207),(17,410,560),(22,425,233),(23,582,32),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,7,90),(18,125,163),(8,272,471),(16,261,501),(19,297,391),(14,57,304),(5,115,197),(6,254,326),(9,500,237),(10,34,257),(20,28,132),(21,107,192),(11,293,522),(12,164,399),(17,134,264),(22,183,594),(23,6,52),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,122,54),(18,164,204),(8,280,477),(16,432,160),(19,586,79),(15,2,109),(5,242,321),(6,305,386),(9,477,212),(10,367,82),(20,285,377),(21,299,386),(11,375,3),(12,505,144),(17,473,27),(22,559,388),(23,237,279),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,82,99),(18,195,266),(8,484,188),(16,326,52),(19,149,240),(15,72,36),(5,298,423),(6,5,125),(9,162,401),(10,409,130),(20,46,146),(21,70,159),(11,135,394),(12,501,159),(17,392,549),(22,143,563),(23,482,529),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,123,149),(18,167,243),(8,391,76),(16,116,366),(19,306,407),(14,157,92),(5,190,329),(6,1,136),(9,75,325),(10,426,160),(20,517,5),(21,580,86),(11,388,48),(12,359,21),(17,436,585),(22,426,248),(23,530,573),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,94,114),(18,322,18),(8,322,69),(16,421,174),(19,172,279),(15,65,42),(5,59,352),(6,216,45),(9,403,159),(10,81,358),(20,303,404),(21,305,404),(11,436,158),(12,480,210),(17,125,269),(22,255,123),(23,243,291),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,5,157),(18,423,132),(8,194,483),(16,266,10),(19,68,170),(14,311,273),(5,360,215),(6,419,282),(9,375,133),(10,499,246),(20,42,151),(21,132,235),(11,448,191),(12,346,92),(17,213,365),(22,229,96),(23,550,3),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,95,45),(18,325,49),(8,426,209),(16,102,378),(19,488,593),(14,302,270),(5,16,364),(6,377,273),(9,2,274),(10,146,422),(20,531,32),(21,585,101),(11,449,211),(12,333,94),(17,94,236),(22,114,586),(23,535,583),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,121,13),(18,75,12),(8,441,396),(16,380,17),(19,441,91),(13,105,126),(3,118,74),(4,126,81),(9,456,103),(10,178,339),(20,175,430),(21,58,301),(11,100,43),(12,321,265),(17,474,259),(22,393,360),(23,53,185),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,85,68),(18,89,29),(8,289,229),(16,56,214),(19,442,93),(14,236,288),(5,375,237),(6,423,295),(9,242,388),(10,470,109),(20,281,539),(21,206,458),(11,273,210),(12,552,498),(17,305,115),(22,438,408),(23,29,161),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,133,68),(18,20,407),(8,87,40),(16,110,274),(19,97,362),(15,104,128),(5,122,14),(6,384,275),(9,448,100),(10,104,258),(20,300,551),(21,145,399),(11,20,559),(12,97,43),(17,152,546),(22,35,6),(23,558,89),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,4,120),(18,435,390),(8,504,472),(16,420,58),(19,252,516),(14,229,285),(5,30,382),(6,381,284),(9,370,19),(10,123,278),(20,172,428),(21,76,321),(11,276,223),(12,538,500),(17,182,583),(22,321,300),(23,12,139),(24,0,57),(0,0,0)]
] = true := by decide +kernel

private def list22_4 : List ℕ := [1336230, 1336470, 1336524, 1338990, 1344758, 1346648, 1348440, 1355130, 1355424, 1356390, 1357314, 1357890, 1363658, 1364580, 1365548, 1365840, 1367340, 1373108, 1374270, 1376214, 1376790, 1383480, 1383720, 1384448, 1384740, 1526198, 1534974, 1535940, 1536864, 1537440, 1544130, 1544370, 1545098, 1546314, 1546890, 1553820, 1554840, 1556340, 1563270, 1563324]
private lemma col22_ok_4 : checkRows22 orbitTable list22_4 [
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,82,99),(18,240,266),(8,517,7),(16,118,301),(19,319,580),(14,168,246),(5,153,200),(6,226,279),(9,373,46),(10,502,170),(20,50,321),(21,570,240),(11,290,313),(12,132,158),(17,404,211),(22,1,11),(23,69,207),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,30,120),(18,103,134),(8,437,459),(16,30,207),(19,436,100),(14,272,27),(5,223,288),(6,69,120),(9,214,385),(10,471,128),(20,301,564),(21,188,450),(11,235,266),(12,319,347),(17,128,535),(22,375,391),(23,92,232),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,142,83),(18,148,175),(8,443,466),(16,203,383),(19,128,399),(15,99,132),(5,347,400),(6,121,177),(9,191,365),(10,298,475),(20,544,216),(21,382,69),(11,323,342),(12,80,101),(17,465,266),(22,155,169),(23,328,459),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,144,13),(18,150,205),(8,17,61),(16,409,74),(19,446,112),(14,49,131),(5,303,413),(6,296,403),(9,297,474),(10,370,44),(20,184,456),(21,80,334),(11,339,386),(12,513,559),(17,428,233),(22,2,31),(23,15,153),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,104,90),(18,362,37),(8,315,404),(16,463,149),(19,45,328),(13,21,68),(3,126,63),(4,27,91),(9,116,317),(10,90,297),(20,439,120),(21,289,567),(11,464,560),(12,279,382),(17,439,248),(22,194,245),(23,430,560),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,65,136),(18,394,83),(8,514,101),(16,356,43),(19,199,485),(13,90,135),(3,4,92),(4,73,23),(9,306,5),(10,136,354),(20,194,482),(21,66,325),(11,240,370),(12,271,397),(17,358,186),(22,378,446),(23,61,203),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,116,74),(18,307,19),(8,58,196),(16,395,85),(19,26,308),(14,196,306),(5,110,447),(6,199,66),(9,218,428),(10,84,303),(20,193,480),(21,83,350),(11,402,537),(12,485,37),(17,90,512),(22,307,380),(23,24,164),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,26,54),(18,92,331),(8,73,270),(16,87,323),(19,80,377),(14,130,271),(5,250,271),(6,35,62),(9,223,443),(10,466,183),(20,82,373),(21,581,269),(11,422,31),(12,89,291),(17,297,142),(22,589,94),(23,80,230),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,28,20),(7,87,38),(18,13,261),(8,515,183),(16,181,413),(19,494,179),(15,83,1),(5,442,11),(6,404,428),(9,38,267),(10,255,492),(20,574,273),(21,392,97),(11,443,59),(12,17,231),(17,351,193),(22,141,244),(23,340,487),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,1,83),(18,118,364),(8,410,62),(16,18,256),(19,392,76),(14,26,161),(5,290,330),(6,141,201),(9,12,243),(10,157,396),(20,325,11),(21,224,504),(11,467,88),(12,476,107),(17,455,286),(22,113,223),(23,45,192),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,49,83),(18,45,303),(8,219,424),(16,67,314),(19,49,346),(15,8,69),(5,41,100),(6,102,172),(9,226,452),(10,310,38),(20,340,30),(21,161,447),(11,224,450),(12,14,243),(17,280,130),(22,324,443),(23,574,121),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,88,136),(18,15,281),(8,104,324),(16,379,101),(19,204,502),(14,16,152),(5,395,20),(6,100,189),(9,138,374),(10,332,51),(20,213,507),(21,89,369),(11,469,101),(12,464,108),(17,314,170),(22,590,117),(23,27,174),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,48,45),(18,239,110),(8,395,116),(16,434,178),(19,422,116),(13,5,76),(3,17,80),(4,101,34),(9,466,217),(10,56,317),(20,466,173),(21,300,15),(11,2,297),(12,232,516),(17,323,178),(22,184,333),(23,439,581),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,163,114),(18,265,146),(8,120,397),(16,77,336),(19,268,566),(14,281,117),(5,66,300),(6,409,179),(9,144,397),(10,193,449),(20,99,396),(21,586,285),(11,487,188),(12,66,358),(17,555,393),(22,288,448),(23,87,241),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,7,90),(18,271,163),(8,71,358),(16,328,70),(19,570,274),(13,75,6),(3,34,113),(4,16,86),(9,153,409),(10,101,371),(20,228,530),(21,74,358),(11,380,82),(12,223,531),(17,255,120),(22,363,516),(23,70,227),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,139,143),(18,279,180),(8,445,197),(16,2,273),(19,571,276),(14,172,10),(5,96,366),(6,60,323),(9,435,189),(10,399,137),(20,339,36),(21,227,524),(11,531,253),(12,455,168),(17,111,562),(22,411,557),(23,49,201),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,61,29),(18,173,88),(8,148,439),(16,367,115),(19,396,94),(14,160,7),(5,208,53),(6,11,317),(9,64,330),(10,50,321),(20,224,529),(21,94,384),(11,532,275),(12,440,169),(17,576,421),(22,294,462),(23,33,184),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,18,106),(18,387,372),(8,429,244),(16,422,188),(19,3,313),(13,70,11),(3,102,90),(4,77,65),(9,393,165),(10,294,64),(20,487,188),(21,307,28),(11,62,451),(12,203,579),(17,584,443),(22,479,67),(23,443,593),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,84,29),(18,288,286),(8,67,428),(16,494,268),(19,565,281),(14,208,71),(5,414,410),(6,157,152),(9,411,187),(10,400,168),(20,353,69),(21,210,508),(11,499,311),(12,219,22),(17,519,373),(22,353,538),(23,112,269),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,28,20),(7,156,38),(18,354,376),(8,309,136),(16,42,337),(19,425,133),(15,138,82),(5,127,170),(6,387,425),(9,68,353),(10,262,47),(20,374,87),(21,168,475),(11,363,169),(12,554,374),(17,180,69),(22,312,515),(23,585,141),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,32,90),(18,330,353),(8,193,25),(16,353,131),(19,576,293),(14,305,184),(5,33,81),(6,383,438),(9,489,281),(10,284,67),(20,244,552),(21,99,400),(11,4,431),(12,415,239),(17,214,99),(22,576,195),(23,38,194),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,110,68),(18,121,225),(8,207,102),(16,47,364),(19,35,359),(14,250,144),(5,156,363),(6,231,429),(9,492,300),(10,152,464),(20,137,449),(21,9,314),(11,21,506),(12,7,490),(17,444,317),(22,275,518),(23,101,263),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,56,90),(18,438,95),(8,112,9),(16,482,282),(19,155,474),(14,29,247),(5,226,444),(6,71,287),(9,341,135),(10,115,431),(20,376,97),(21,217,531),(11,564,465),(12,195,95),(17,165,54),(22,36,285),(23,120,277),(24,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,118,45),(18,128,248),(8,158,65),(16,303,99),(19,342,63),(13,63,17),(3,62,130),(4,95,31),(9,0,307),(10,66,384),(20,261,578),(21,82,389),(11,501,408),(12,171,81),(17,160,51),(22,355,591),(23,81,246),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,82,99),(18,140,266),(8,517,440),(16,499,301),(19,343,64),(14,136,35),(5,189,431),(6,335,103),(9,289,84),(10,364,158),(20,370,94),(21,238,558),(11,65,562),(12,401,300),(17,20,485),(22,398,41),(23,55,222),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,30,120),(18,255,134),(8,251,345),(16,98,304),(19,108,582),(13,30,26),(3,64,133),(4,97,36),(9,369,61),(10,45,234),(20,499,375),(21,155,43),(11,329,426),(12,376,478),(17,247,367),(22,545,305),(23,165,409),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,53,22),(18,310,297),(8,253,421),(16,437,151),(19,406,288),(15,13,20),(5,178,150),(6,39,13),(9,95,322),(10,155,386),(20,278,170),(21,486,380),(11,528,113),(12,124,308),(17,242,375),(22,322,112),(23,440,75),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,133,68),(18,410,407),(8,126,314),(16,288,513),(19,295,178),(14,206,230),(5,29,23),(6,255,252),(9,67,296),(10,54,276),(20,20,512),(21,317,213),(11,547,144),(12,577,186),(17,333,481),(22,292,86),(23,142,396),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,12,68),(18,342,349),(8,468,123),(16,333,45),(19,551,451),(15,93,102),(5,231,254),(6,213,229),(9,290,7),(10,206,435),(20,33,525),(21,256,149),(11,314,512),(12,121,318),(17,177,301),(22,496,303),(23,72,324),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,55,120),(18,312,328),(8,367,11),(16,125,359),(19,113,6),(14,199,225),(5,132,161),(6,209,245),(9,204,431),(10,218,454),(20,511,398),(21,179,79),(11,548,160),(12,563,187),(17,208,342),(22,173,575),(23,122,379),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,131,99),(18,99,193),(8,382,86),(16,341,72),(19,169,70),(14,132,185),(5,269,446),(6,46,238),(9,208,446),(10,87,344),(20,389,296),(21,95,582),(11,558,249),(12,162,445),(17,440,5),(22,467,306),(23,188,442),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,77,120),(18,424,67),(8,296,521),(16,252,510),(19,290,180),(14,239,287),(5,333,62),(6,358,77),(9,47,295),(10,55,312),(20,34,540),(21,302,199),(11,519,208),(12,350,38),(17,159,292),(22,227,68),(23,210,458),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,140,74),(18,109,212),(8,338,48),(16,69,329),(19,477,380),(13,14,38),(3,95,16),(4,48,107),(9,216,460),(10,8,250),(20,524,426),(21,164,71),(11,454,140),(12,324,19),(17,153,289),(22,533,389),(23,175,428),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,151,129),(18,51,162),(8,503,250),(16,321,57),(19,141,39),(15,9,28),(5,55,289),(6,112,348),(9,211,457),(10,443,182),(20,52,550),(21,260,166),(11,381,72),(12,100,391),(17,418,580),(22,189,38),(23,77,332),(24,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,25,13),(18,21,138),(8,409,141),(16,109,373),(19,298,192),(14,17,73),(5,411,187),(6,107,363),(9,124,379),(10,459,208),(20,521,424),(21,183,92),(11,16,331),(12,539,255),(17,459,28),(22,471,325),(23,129,389),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,50,13),(18,135,333),(8,334,127),(16,238,522),(19,471,386),(14,59,134),(5,152,91),(6,267,207),(9,471,246),(10,293,58),(20,54,561),(21,308,218),(11,580,371),(12,323,109),(17,391,566),(22,520,416),(23,215,472),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,76,22),(18,282,40),(8,214,12),(16,255,19),(19,62,569),(14,173,254),(5,109,82),(6,67,29),(9,423,196),(10,27,301),(20,51,558),(21,324,242),(11,83,473),(12,530,313),(17,230,396),(22,278,170),(23,155,416),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,162,74),(18,178,399),(8,444,277),(16,94,384),(19,482,395),(14,162,248),(5,224,222),(6,19,18),(9,52,336),(10,184,469),(20,542,450),(21,190,109),(11,86,488),(12,515,314),(17,114,270),(22,160,60),(23,133,401),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,20,74),(18,295,147),(8,373,255),(16,225,12),(19,56,574),(14,210,308),(5,433,123),(6,162,329),(9,395,193),(10,28,328),(20,71,586),(21,310,231),(11,53,523),(12,297,170),(17,61,218),(22,216,151),(23,219,485),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,28,20),(7,135,38),(18,334,186),(8,380,263),(16,404,189),(19,353,270),(15,66,111),(5,86,252),(6,236,388),(9,372,169),(10,363,143),(20,323,241),(21,500,430),(11,128,5),(12,50,511),(17,382,571),(22,593,529),(23,450,108),(24,0,126),(0,0,0)]
] = true := by decide +kernel

private def list22_5 : List ℕ := [1564290, 1565214, 1571558, 1572720, 1572774, 1573448, 1573740, 1574664, 1581930, 1582170, 1582224, 1582898, 1584114, 1724940, 1726440, 1732208, 1733130, 1733370, 1733424, 1734098, 1734390, 1735890, 1741658, 1742820, 1743548, 1743840, 1744764, 1745340, 1752030, 1752270, 1752324, 1754214, 1760558, 1761720, 1762448, 1764240, 1770930, 1771170, 1771224, 1771898]
private lemma col22_ok_5 : checkRows22 orbitTable list22_5 [
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,49,83),(18,434,303),(8,254,142),(16,242,33),(19,243,166),(14,315,97),(5,394,107),(6,435,147),(9,346,142),(10,252,49),(20,63,581),(21,327,255),(11,149,37),(12,503,384),(17,493,80),(22,562,508),(23,160,425),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,96,83),(18,360,247),(8,57,488),(16,299,84),(19,508,432),(15,139,37),(5,141,346),(6,394,127),(9,59,358),(10,405,201),(20,85,1),(21,273,195),(11,504,397),(12,44,523),(17,308,510),(22,178,121),(23,88,357),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,95,45),(18,98,49),(8,238,195),(16,141,472),(19,273,195),(13,131,53),(3,50,14),(4,52,19),(9,304,117),(10,149,485),(20,209,143),(21,413,337),(11,291,236),(12,259,204),(17,352,556),(22,37,7),(23,547,214),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,158,136),(18,2,403),(8,415,383),(16,209,29),(19,237,167),(14,31,156),(5,248,157),(6,75,450),(9,323,139),(10,253,71),(20,88,12),(21,315,248),(11,115,84),(12,272,240),(17,287,498),(22,509,488),(23,226,495),(24,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,108,99),(18,42,441),(8,419,393),(16,386,201),(19,532,466),(15,134,44),(5,367,284),(6,128,49),(9,299,115),(10,78,413),(20,334,271),(21,507,444),(11,209,161),(12,20,573),(17,50,221),(22,296,273),(23,456,117),(24,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,56,90),(18,133,95),(8,454,430),(16,32,371),(19,433,363),(13,64,119),(3,66,44),(4,98,78),(9,486,311),(10,203,32),(20,567,506),(21,175,114),(11,56,33),(12,254,217),(17,281,492),(22,218,201),(23,189,455),(24,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,19,143),(18,149,114),(8,304,278),(16,227,44),(19,435,364),(14,139,276),(5,207,142),(6,342,283),(9,272,91),(10,494,319),(20,84,7),(21,333,272),(11,222,197),(12,477,456),(17,135,318),(22,261,246),(23,167,437),(24,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,67,143),(18,68,54),(8,103,83),(16,284,100),(19,88,27),(15,58,118),(5,424,380),(6,303,264),(9,481,309),(10,124,463),(20,104,27),(21,277,211),(11,569,550),(12,15,584),(17,568,168),(22,474,465),(23,94,366),(24,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,17,6),(18,284,344),(8,2,49),(16,292,129),(19,312,248),(14,69,232),(5,454,106),(6,131,269),(9,404,253),(10,22,377),(20,459,392),(21,112,60),(11,241,296),(12,71,114),(17,219,435),(22,447,468),(23,209,483),(24,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,132,29),(18,158,226),(8,448,494),(16,196,40),(19,428,367),(14,176,8),(5,63,186),(6,448,108),(9,247,88),(10,495,343),(20,108,37),(21,318,261),(11,194,248),(12,249,302),(17,547,154),(22,202,230),(23,233,501),(24,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,78,157),(18,201,270),(8,456,500),(16,375,215),(19,121,60),(15,50,124),(5,180,313),(6,42,164),(9,221,65),(10,323,165),(20,350,297),(21,514,454),(11,278,332),(12,581,56),(17,276,503),(22,579,5),(23,460,127),(24,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,27,149),(18,292,356),(8,489,14),(16,16,381),(19,16,549),(13,123,59),(3,10,57),(4,75,117),(9,414,262),(10,440,283),(20,584,527),(21,182,124),(11,118,190),(12,227,285),(17,543,149),(22,512,537),(23,195,466),(24,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,28,20),(7,40,38),(18,238,314),(8,147,217),(16,270,114),(19,278,216),(15,122,51),(5,240,412),(6,215,382),(9,408,258),(10,373,214),(20,121,56),(21,282,225),(11,47,111),(12,578,73),(17,206,417),(22,166,200),(23,102,381),(24,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,70,114),(18,417,276),(8,427,130),(16,9,267),(19,387,478),(14,209,141),(5,47,192),(6,262,416),(9,58,301),(10,191,439),(20,330,431),(21,424,512),(11,98,377),(12,78,335),(17,484,316),(22,159,298),(23,247,594),(24,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,155,164),(18,318,187),(8,125,385),(16,374,108),(19,194,302),(14,201,137),(5,148,336),(6,218,405),(9,186,433),(10,366,94),(20,219,318),(21,281,379),(11,99,387),(12,61,337),(17,339,195),(22,42,186),(23,231,577),(24,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,116,74),(18,81,19),(8,412,177),(16,428,183),(19,415,510),(13,82,69),(3,81,40),(4,135,92),(9,15,282),(10,86,365),(20,476,576),(21,493,22),(11,231,565),(12,416,154),(17,344,207),(22,228,405),(23,36,397),(24,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,67,143),(18,107,54),(8,140,447),(16,66,343),(19,258,369),(14,135,94),(5,283,160),(6,56,399),(9,192,453),(10,220,498),(20,113,210),(21,191,295),(11,112,470),(12,244,583),(17,579,431),(22,338,507),(23,287,44),(24,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,14,164),(18,429,378),(8,44,369),(16,503,258),(19,381,483),(14,241,205),(5,350,241),(6,366,257),(9,30,298),(10,192,460),(20,348,460),(21,403,501),(11,67,428),(12,433,188),(17,279,150),(22,98,277),(23,313,64),(24,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,128,129),(18,26,414),(8,50,375),(16,163,431),(19,72,173),(15,84,64),(5,17,359),(6,418,311),(9,8,279),(10,25,285),(20,595,115),(21,16,119),(11,147,497),(12,176,526),(17,46,500),(22,483,56),(23,540,294),(24,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,77,120),(18,115,67),(8,93,417),(16,322,79),(19,561,71),(13,15,137),(3,99,70),(4,49,25),(9,201,463),(10,129,412),(20,239,344),(21,266,368),(11,7,373),(12,406,167),(17,277,148),(22,413,582),(23,275,31),(24,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,42,6),(18,130,82),(8,465,258),(16,520,280),(19,562,73),(14,30,313),(5,316,225),(6,161,74),(9,480,250),(10,428,188),(20,345,457),(21,429,534),(11,164,527),(12,45,402),(17,129,7),(22,459,29),(23,254,4),(24,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,130,60),(18,28,1),(8,169,495),(16,360,124),(19,390,493),(14,21,309),(5,430,372),(6,116,68),(9,109,383),(10,80,369),(20,236,343),(21,287,390),(11,165,540),(12,29,403),(17,16,458),(22,339,522),(23,236,588),(24,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,88,136),(18,252,281),(8,446,312),(16,416,192),(19,588,106),(13,7,1),(3,24,49),(4,113,132),(9,437,227),(10,334,107),(20,497,2),(21,498,37),(11,306,127),(12,388,222),(17,24,475),(22,521,138),(23,42,408),(24,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,152,60),(18,141,194),(8,88,481),(16,487,275),(19,555,74),(14,60,52),(5,168,274),(6,276,376),(9,454,249),(10,429,213),(20,362,488),(21,407,520),(11,134,576),(12,405,256),(17,542,402),(22,396,8),(23,321,74),(24,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,50,13),(18,277,333),(8,137,1),(16,311,91),(19,150,264),(13,77,72),(3,43,78),(4,26,57),(9,121,418),(10,380,162),(20,251,369),(21,268,383),(11,71,524),(12,379,238),(17,537,399),(22,101,331),(23,278,41),(24,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,12,68),(18,287,349),(8,499,386),(16,507,294),(19,152,266),(14,175,166),(5,131,262),(6,72,204),(9,407,199),(10,147,452),(20,358,483),(21,435,550),(11,237,91),(12,16,471),(17,368,243),(22,144,377),(23,259,16),(24,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,62,68),(18,216,285),(8,327,203),(16,36,344),(19,417,524),(15,73,71),(5,343,36),(6,31,174),(9,114,416),(10,306,88),(20,380,503),(21,366,483),(11,584,455),(12,146,13),(17,202,95),(22,357,580),(23,190,548),(24,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,102,120),(18,184,272),(8,213,91),(16,346,139),(19,567,83),(14,164,159),(5,245,401),(6,26,192),(9,35,339),(10,327,111),(20,250,366),(21,291,409),(11,239,102),(12,2,472),(17,235,126),(22,25,264),(23,242,597),(24,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,10,99),(18,420,127),(8,227,167),(16,41,372),(19,30,160),(14,104,119),(5,373,220),(6,333,183),(9,39,354),(10,187,5),(20,142,265),(21,198,320),(11,259,193),(12,191,129),(17,466,347),(22,326,583),(23,302,62),(24,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,125,120),(18,300,5),(8,132,75),(16,477,290),(19,144,271),(14,211,228),(5,448,306),(6,171,32),(9,382,198),(10,148,479),(20,381,513),(21,414,538),(11,212,141),(12,377,315),(17,179,85),(22,84,359),(23,326,84),(24,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,72,83),(18,340,48),(8,138,80),(16,133,458),(19,447,563),(15,67,77),(5,101,428),(6,246,91),(9,355,174),(10,493,309),(20,29,166),(21,27,144),(11,292,226),(12,127,76),(17,530,406),(22,472,136),(23,552,318),(24,0,179),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,33,129),(18,368,93),(8,366,330),(16,24,358),(19,595,126),(15,140,4),(5,159,64),(6,402,306),(9,44,363),(10,36,362),(20,393,522),(21,372,495),(11,57,14),(12,123,86),(17,449,334),(22,45,329),(23,196,556),(24,0,180),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,32,90),(18,106,353),(8,519,10),(16,389,220),(19,365,496),(13,132,13),(3,56,69),(4,53,67),(9,292,123),(10,288,122),(20,519,57),(21,509,68),(11,439,456),(12,339,354),(17,506,390),(22,510,222),(23,51,426),(24,0,181),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,97,13),(18,7,274),(8,174,208),(16,461,302),(19,333,468),(14,32,77),(5,266,332),(6,84,155),(9,305,145),(10,395,223),(20,397,537),(21,422,553),(11,281,315),(12,353,386),(17,425,327),(22,384,93),(23,330,97),(24,0,182),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,158,136),(18,137,403),(8,223,260),(16,286,121),(19,517,55),(13,65,81),(3,73,100),(4,100,130),(9,472,316),(10,342,175),(20,288,420),(21,280,418),(11,215,251),(12,328,370),(17,419,321),(22,87,414),(23,289,57),(24,0,183),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,46,74),(18,52,339),(8,303,349),(16,319,171),(19,338,479),(14,126,187),(5,334,12),(6,309,440),(9,384,238),(10,277,125),(20,286,419),(21,304,442),(11,379,433),(12,544,8),(17,138,58),(22,12,354),(23,251,19),(24,0,184),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,122,54),(18,290,204),(8,318,418),(16,14,401),(19,404,540),(14,72,147),(5,9,294),(6,140,431),(9,387,256),(10,144,21),(20,174,314),(21,214,348),(11,392,511),(12,137,264),(17,353,275),(22,313,66),(23,312,82),(24,0,185),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,69,74),(18,166,76),(8,220,337),(16,445,315),(19,512,61),(14,179,251),(5,80,369),(6,453,290),(9,231,94),(10,113,496),(20,411,559),(21,426,571),(11,345,468),(12,326,457),(17,89,19),(22,71,444),(23,338,107),(24,0,186),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,28,20),(7,15,38),(18,206,122),(8,225,342),(16,103,485),(19,206,357),(15,52,91),(5,196,34),(6,53,341),(9,207,70),(10,453,324),(20,59,212),(21,41,172),(11,425,542),(12,84,199),(17,412,329),(22,461,219),(23,561,343),(24,0,187),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,132,29),(18,298,226),(8,268,388),(16,271,137),(19,101,249),(13,125,19),(3,15,110),(4,76,33),(9,398,269),(10,63,442),(20,304,447),(21,283,433),(11,284,412),(12,304,437),(17,83,15),(22,387,146),(23,296,67),(24,0,188),(0,0,0)]
] = true := by decide +kernel

private def list22_6 : List ℕ := [1773114, 1779458, 1780620, 1780674, 1782564, 1783140, 1923098, 1930658, 1932548, 1932840, 1933764, 1934340, 1940108, 1941270, 1943790, 1949558, 1950774, 1951740, 1952664, 1959930, 1960224, 1962114, 1962690, 1968458, 1969674, 1970348, 1971564, 1972140, 1979070, 1979798, 1981014, 1981590, 2122764, 2123340, 2130030, 2130270, 2139480, 2139774, 2140448, 2140740]
private lemma col22_ok_6 : checkRows22 orbitTable list22_6 [
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,142,83),(18,245,175),(8,443,33),(16,518,383),(19,370,514),(15,123,12),(5,257,126),(6,223,89),(9,391,265),(10,501,376),(20,429,571),(21,382,533),(11,202,342),(12,80,211),(17,336,266),(22,30,412),(23,204,578),(24,0,189),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,141,45),(18,419,428),(8,77,276),(16,362,247),(19,131,289),(13,118,23),(3,82,89),(4,137,6),(9,134,25),(10,247,133),(20,549,116),(21,525,96),(11,561,172),(12,283,486),(17,383,312),(22,497,304),(23,58,444),(24,0,190),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,41,136),(18,323,346),(8,262,450),(16,433,324),(19,96,254),(14,316,95),(5,355,398),(6,367,408),(9,152,48),(10,360,238),(20,433,582),(21,431,2),(11,411,34),(12,301,518),(17,311,253),(22,369,176),(23,346,114),(24,0,191),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,153,99),(18,357,381),(8,271,458),(16,86,500),(19,397,546),(15,115,14),(5,18,60),(6,421,458),(9,126,22),(10,176,69),(20,81,238),(21,46,189),(11,489,103),(12,52,268),(17,79,22),(22,149,550),(23,567,353),(24,0,192),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,115,143),(18,391,432),(8,480,164),(16,504,402),(19,545,110),(15,40,96),(5,75,158),(6,123,219),(9,314,215),(10,221,117),(20,444,596),(21,387,548),(11,269,496),(12,46,278),(17,14,539),(22,332,145),(23,211,589),(24,0,193),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,154,29),(18,361,408),(8,381,54),(16,297,190),(19,105,267),(14,96,213),(5,434,74),(6,119,232),(9,236,131),(10,239,139),(20,312,474),(21,311,464),(11,500,148),(12,495,138),(17,45,575),(22,597,435),(23,264,40),(24,0,194),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,14,164),(18,123,378),(8,400,246),(16,48,350),(19,54,373),(13,16,101),(3,105,122),(4,50,72),(9,185,469),(10,266,52),(20,547,266),(21,364,90),(11,154,577),(12,482,312),(17,413,12),(22,280,192),(23,390,239),(24,0,222),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,25,13),(18,259,138),(8,218,128),(16,147,465),(19,78,410),(13,8,106),(3,31,104),(4,114,47),(9,427,234),(10,461,260),(20,197,523),(21,26,326),(11,447,357),(12,470,372),(17,139,309),(22,397,350),(23,145,5),(24,0,223),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,152,60),(18,280,194),(8,434,371),(16,38,363),(19,231,557),(13,78,40),(3,46,131),(4,28,109),(9,106,422),(10,4,322),(20,563,295),(21,370,106),(11,225,143),(12,462,383),(17,81,246),(22,564,530),(23,395,250),(24,0,224),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,117,114),(18,294,210),(8,282,210),(16,234,39),(19,232,559),(14,177,83),(5,147,438),(6,79,374),(9,389,203),(10,286,92),(20,78,401),(21,535,265),(11,390,320),(12,102,23),(17,515,106),(22,10,572),(23,367,225),(24,0,225),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,163,114),(18,221,146),(8,78,21),(16,293,92),(19,503,224),(15,75,30),(5,358,206),(6,38,351),(9,98,419),(10,438,242),(20,91,416),(21,466,202),(11,139,74),(12,229,160),(17,331,536),(22,225,190),(23,290,159),(24,0,226),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,39,164),(18,190,124),(8,498,452),(16,75,408),(19,57,389),(14,167,80),(5,261,114),(6,34,365),(9,18,342),(10,455,263),(20,560,294),(21,391,127),(11,391,333),(12,87,24),(17,371,572),(22,499,475),(23,349,205),(24,0,227),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,162,74),(18,402,399),(8,259,256),(16,136,479),(19,262,597),(13,71,47),(3,117,114),(4,83,80),(9,348,180),(10,186,24),(20,217,548),(21,30,345),(11,517,514),(12,446,441),(17,378,1),(22,85,82),(23,151,17),(24,0,228),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,63,164),(18,305,316),(8,431,438),(16,204,34),(19,229,564),(14,212,140),(5,3,24),(6,186,210),(9,366,202),(10,287,116),(20,95,432),(21,510,253),(11,361,374),(12,461,473),(17,307,521),(22,548,554),(23,435,293),(24,0,229),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,9,60),(18,348,382),(8,8,39),(16,59,419),(19,239,578),(14,310,253),(5,78,151),(6,407,20),(9,441,293),(10,179,31),(20,575,315),(21,396,141),(11,453,490),(12,64,98),(17,41,223),(22,193,212),(23,355,217),(24,0,230),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,137,136),(18,113,219),(8,307,384),(16,119,491),(19,453,186),(13,133,115),(3,61,120),(4,56,122),(9,276,128),(10,424,273),(20,231,572),(21,36,361),(11,578,75),(12,421,502),(17,47,239),(22,385,432),(23,158,28),(24,0,231),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,146,22),(18,57,169),(8,475,28),(16,368,222),(19,114,460),(15,135,113),(5,396,173),(6,145,389),(9,268,125),(10,359,211),(20,354,112),(21,129,462),(11,498,8),(12,178,280),(17,298,528),(22,27,80),(23,59,537),(24,0,232),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,62,68),(18,157,285),(8,361,453),(16,206,63),(19,8,354),(14,142,101),(5,244,48),(6,364,151),(9,242,99),(10,245,109),(20,114,452),(21,545,297),(11,520,41),(12,48,156),(17,394,39),(22,596,58),(23,382,245),(24,0,233),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,110,68),(18,79,225),(8,168,285),(16,263,123),(19,269,18),(15,59,39),(5,457,276),(6,319,129),(9,448,320),(10,401,258),(20,130,471),(21,480,233),(11,286,400),(12,175,294),(17,227,452),(22,211,270),(23,304,180),(24,0,234),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,59,99),(18,296,63),(8,68,247),(16,269,150),(19,487,238),(14,75,58),(5,27,10),(6,150,132),(9,373,259),(10,281,170),(20,481,234),(21,312,78),(11,536,126),(12,218,414),(17,507,132),(22,179,276),(23,423,292),(24,0,235),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,119,83),(18,213,427),(8,508,161),(16,354,235),(19,301,51),(15,53,47),(5,211,203),(6,63,52),(9,191,74),(10,73,475),(20,378,138),(21,134,479),(11,563,163),(12,152,348),(17,557,183),(22,328,430),(23,66,544),(24,0,236),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,80,129),(18,250,35),(8,212,406),(16,245,138),(19,459,208),(15,125,120),(5,273,308),(6,234,265),(9,376,271),(10,120,20),(20,144,501),(21,485,250),(11,349,551),(12,149,364),(17,488,123),(22,504,3),(23,309,187),(24,0,237),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,121,13),(18,217,12),(8,96,306),(16,35,442),(19,14,374),(14,280,274),(5,169,212),(6,228,278),(9,297,188),(10,138,44),(20,3,363),(21,410,170),(11,582,217),(12,6,224),(17,520,158),(22,182,297),(23,364,238),(24,0,238),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,79,90),(18,426,293),(8,387,90),(16,89,519),(19,215,579),(13,120,124),(3,88,1),(4,2,54),(9,116,29),(10,393,297),(20,267,26),(21,48,393),(11,114,401),(12,366,47),(17,531,173),(22,370,506),(23,169,48),(24,0,239),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,92,143),(18,367,254),(8,23,298),(16,339,249),(19,484,244),(15,116,127),(5,37,239),(6,426,167),(9,112,27),(10,320,219),(20,386,165),(21,136,490),(11,42,335),(12,128,420),(17,198,445),(22,15,164),(23,68,555),(24,0,240),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,41,136),(18,11,346),(8,64,339),(16,506,417),(19,379,142),(13,54,60),(3,106,33),(4,51,118),(9,306,222),(10,437,354),(20,25,391),(21,388,165),(11,492,195),(12,360,65),(17,450,110),(22,539,91),(23,414,286),(24,0,241),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,53,22),(18,397,297),(8,253,513),(16,232,151),(19,38,412),(15,41,54),(5,85,335),(6,126,385),(9,303,219),(10,368,271),(20,159,520),(21,486,263),(11,416,113),(12,124,431),(17,131,375),(22,197,356),(23,316,198),(24,0,242),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,93,74),(18,369,278),(8,139,422),(16,21,459),(19,190,560),(14,99,120),(5,449,253),(6,124,396),(9,218,136),(10,385,303),(20,23,388),(21,415,184),(11,55,378),(12,570,289),(17,169,411),(22,477,28),(23,370,248),(24,0,243),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,116,74),(18,39,19),(8,58,411),(16,153,85),(19,375,147),(14,146,188),(5,185,146),(6,285,249),(9,62,501),(10,212,145),(20,164,532),(21,537,313),(11,32,414),(12,356,139),(17,113,360),(22,526,122),(23,449,341),(24,0,244),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,11,29),(18,170,156),(8,109,455),(16,490,429),(19,554,336),(13,112,129),(3,48,42),(4,29,17),(9,233,170),(10,159,96),(20,40,418),(21,394,176),(11,552,355),(12,334,126),(17,108,355),(22,240,440),(23,418,300),(24,0,245),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,24,83),(18,104,108),(8,302,118),(16,219,170),(19,220,4),(15,106,133),(5,365,371),(6,41,44),(9,226,167),(10,83,38),(20,178,545),(21,492,278),(11,481,289),(12,103,496),(17,370,55),(22,490,89),(23,322,206),(24,0,246),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,65,136),(18,73,83),(8,182,5),(16,5,474),(19,384,163),(14,249,295),(5,267,285),(6,36,59),(9,138,82),(10,103,51),(20,35,417),(21,423,203),(11,117,529),(12,548,357),(17,403,91),(22,171,376),(23,377,261),(24,0,247),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,103,157),(18,230,4),(8,390,394),(16,15,365),(19,584,520),(15,76,141),(5,376,388),(6,48,61),(9,81,426),(10,59,403),(20,406,336),(21,578,502),(11,298,300),(12,306,309),(17,478,372),(22,92,401),(23,407,369),(24,0,273),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,141,45),(18,196,428),(8,281,291),(16,325,161),(19,145,77),(14,171,312),(5,279,299),(6,43,70),(9,2,344),(10,76,422),(20,279,208),(21,491,436),(11,535,543),(12,161,172),(17,517,408),(22,374,73),(23,448,421),(24,0,274),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,53,22),(18,431,297),(8,297,359),(16,23,392),(19,202,148),(14,108,275),(5,404,113),(6,349,65),(9,9,364),(10,457,315),(20,167,107),(21,405,340),(11,549,38),(12,349,430),(17,141,65),(22,61,404),(23,512,488),(24,0,275),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,0,45),(18,311,176),(8,201,275),(16,450,307),(19,325,261),(14,214,54),(5,21,195),(6,196,378),(9,349,205),(10,423,269),(20,407,346),(21,38,562),(11,502,579),(12,537,25),(17,448,356),(22,434,168),(23,534,505),(24,0,276),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,24,83),(18,145,108),(8,335,474),(16,7,406),(19,393,344),(14,256,121),(5,219,149),(6,261,187),(9,434,313),(10,181,62),(20,180,136),(21,411,359),(11,25,198),(12,322,494),(17,379,302),(22,358,137),(23,516,496),(24,0,277),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,85,68),(18,61,29),(8,248,403),(16,95,493),(19,197,157),(15,136,78),(5,415,349),(6,154,92),(9,252,129),(10,490,372),(20,74,22),(21,230,181),(11,51,228),(12,260,432),(17,441,361),(22,501,291),(23,170,140),(24,0,278),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,34,60),(18,153,129),(8,294,442),(16,265,142),(19,90,46),(13,66,9),(3,79,67),(4,112,90),(9,440,331),(10,91,491),(20,308,262),(21,482,440),(11,507,89),(12,487,83),(17,103,43),(22,436,220),(23,503,481),(24,0,279),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,163,114),(18,165,146),(8,120,292),(16,456,336),(19,92,47),(14,145,19),(5,260,214),(6,372,328),(9,225,104),(10,391,261),(20,415,371),(21,67,20),(11,70,260),(12,125,305),(17,544,468),(22,476,263),(23,478,453),(24,0,280),(0,0,0)]
] = true := by decide +kernel

private def list22_7 : List ℕ := [2141664, 2148930, 2149170, 2151114, 2151690, 2157458, 2158620, 2158674, 2159640, 2161140, 2166908, 2167830, 2168070, 2168124, 2170014, 2170590, 2178248, 2179464, 2180040]
private lemma col22_ok_7 : checkRows22 orbitTable list22_7 [
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,47,114),(18,85,74),(8,463,99),(16,512,393),(19,360,317),(15,60,5),(5,13,453),(6,327,308),(9,436,327),(10,33,416),(20,438,385),(21,1,541),(11,432,18),(12,258,449),(17,362,295),(22,76,480),(23,415,393),(24,0,281),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,161,143),(18,302,370),(8,374,66),(16,517,418),(19,572,533),(14,79,296),(5,46,181),(6,160,314),(9,356,266),(10,420,331),(20,187,158),(21,416,376),(11,90,356),(12,296,558),(17,48,581),(22,47,482),(23,521,504),(24,0,282),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,111,164),(18,177,263),(8,288,506),(16,425,331),(19,84,53),(14,180,81),(5,104,265),(6,6,156),(9,200,102),(10,392,290),(20,441,402),(21,49,10),(11,46,317),(12,484,157),(17,335,282),(22,421,243),(23,539,528),(24,0,283),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,17,6),(18,258,344),(8,497,230),(16,496,407),(19,536,505),(15,126,85),(5,292,25),(6,244,427),(9,360,277),(10,256,169),(20,451,413),(21,7,556),(11,494,177),(12,233,512),(17,30,567),(22,379,217),(23,419,406),(24,0,284),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,58,60),(18,222,321),(8,402,122),(16,291,194),(19,98,65),(14,283,189),(5,182,393),(6,241,441),(9,283,194),(10,272,190),(20,324,291),(21,505,476),(11,137,435),(12,90,373),(17,68,23),(22,49,498),(23,464,447),(24,0,285),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,16,136),(18,430,154),(8,144,451),(16,342,272),(19,309,280),(13,121,88),(3,93,59),(4,4,104),(9,101,34),(10,17,451),(20,570,546),(21,138,118),(11,279,19),(12,450,193),(17,74,32),(22,238,110),(23,268,258),(24,0,286),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,81,60),(18,335,65),(8,328,107),(16,415,345),(19,275,247),(14,1,255),(5,390,297),(6,380,293),(9,118,56),(10,108,46),(20,455,427),(21,56,25),(11,104,472),(12,463,225),(17,13,558),(22,104,581),(23,546,536),(24,0,287),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,28,22),(18,373,100),(8,333,114),(16,65,521),(19,568,538),(15,117,94),(5,51,417),(6,439,344),(9,95,32),(10,448,386),(20,110,80),(21,239,216),(11,192,546),(12,206,560),(17,325,285),(22,486,372),(23,179,166),(24,0,288),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,110,68),(18,32,225),(8,207,518),(16,430,364),(19,465,444),(14,111,40),(5,351,287),(6,180,106),(9,67,6),(10,356,276),(20,448,422),(21,75,55),(11,213,570),(12,82,442),(17,427,385),(22,464,351),(23,492,477),(24,0,289),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,30,120),(18,374,134),(8,437,249),(16,276,207),(19,285,257),(14,100,36),(5,4,429),(6,130,99),(9,204,140),(10,9,454),(20,335,311),(21,513,488),(11,214,585),(12,69,443),(17,290,257),(22,352,239),(23,471,457),(24,0,290),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,154,29),(18,144,408),(8,189,38),(16,327,287),(19,490,473),(13,48,25),(3,38,65),(4,116,8),(9,28,484),(10,241,204),(20,589,568),(21,146,130),(11,343,178),(12,423,261),(17,299,272),(22,527,457),(23,272,266),(24,0,291),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,108,99),(18,168,441),(8,449,326),(16,488,440),(19,345,330),(14,42,317),(5,128,251),(6,443,93),(9,208,163),(10,388,344),(20,222,204),(21,428,406),(11,227,73),(12,248,105),(17,532,511),(22,32,553),(23,533,526),(24,0,292),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,55,120),(18,44,328),(8,367,235),(16,405,359),(19,461,449),(14,148,98),(5,201,325),(6,294,412),(9,47,3),(10,357,312),(20,469,453),(21,61,42),(11,171,36),(12,439,290),(17,234,212),(22,407,330),(23,551,541),(24,0,293),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,1,83),(18,77,364),(8,372,243),(16,53,11),(19,159,137),(15,34,16),(5,324,451),(6,345,4),(9,20,482),(10,172,127),(20,123,109),(21,247,228),(11,263,105),(12,181,39),(17,586,561),(22,185,107),(23,183,176),(24,0,294),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,128,129),(18,111,414),(8,50,473),(16,470,431),(19,316,299),(15,107,97),(5,381,84),(6,50,222),(9,211,172),(10,217,182),(20,485,467),(21,16,4),(11,35,497),(12,176,57),(17,516,500),(22,364,301),(23,429,422),(24,0,295),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,2,13),(18,80,395),(8,476,377),(16,259,223),(19,469,458),(14,252,215),(5,282,459),(6,47,235),(9,124,89),(10,235,208),(20,351,337),(21,518,503),(11,283,150),(12,34,506),(17,550,533),(22,34,571),(23,476,468),(24,0,296),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,88,136),(18,332,281),(8,446,413),(16,205,192),(19,228,225),(13,39,31),(3,134,107),(4,136,102),(9,137,122),(10,30,15),(20,368,360),(21,498,494),(11,176,127),(12,388,341),(17,489,475),(22,409,383),(23,523,520),(24,0,297),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,101,22),(18,275,241),(8,95,63),(16,452,441),(19,495,491),(15,27,21),(5,193,111),(6,420,338),(9,130,119),(10,458,447),(20,502,498),(21,24,18),(11,96,61),(12,150,119),(17,163,155),(22,52,33),(23,436,434),(24,0,298),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,140,74),(18,251,212),(8,509,486),(16,244,236),(19,50,48),(14,68,61),(5,92,35),(6,417,353),(9,52,45),(10,480,469),(20,364,359),(21,527,523),(11,346,324),(12,10,568),(17,189,185),(22,336,323),(23,484,480),(24,0,299),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3 ++ (list22_4 ++ (list22_5 ++ (list22_6 ++ (list22_7)))))))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (forall_append (checkRows22_sound orbitTable_ok col22_ok_3) (forall_append (checkRows22_sound orbitTable_ok col22_ok_4) (forall_append (checkRows22_sound orbitTable_ok col22_ok_5) (forall_append (checkRows22_sound orbitTable_ok col22_ok_6) (checkRows22_sound orbitTable_ok col22_ok_7)))))))

set_option maxRecDepth 4096 in
private def list23 : List ℕ := [138840, 144608, 145824, 157740, 164670, 165398, 175140, 176064, 176640, 182408, 183330, 183624, 185514, 186090, 192780, 193074, 194964, 195540, 335790, 344948, 353724, 363120, 363174, 363848, 365640, 371408, 382074, 390308, 561330, 561624, 563514, 569858, 571020, 571748, 572040, 579308, 580470, 580524, 582414, 592440, 732398, 739958, 750330, 750624, 752514, 760020, 761040, 761964, 769230, 769470, 769524, 770198, 777758, 778974, 779940, 788130, 789098, 790314, 938408, 940298, 940590, 941514, 942090, 947858, 949748, 958524, 959490, 967974, 968648, 970440, 976208, 977130, 978098, 978390, 1137780, 1138020, 1138074, 1139964, 1140540, 1146308, 1156680, 1168314, 1184108, 1185270, 1187214, 1335308, 1337198, 1345680, 1347864, 1354208, 1364820, 1374030, 1374324, 1374998, 1382558, 1385664, 1527414, 1527990, 1534680, 1534920, 1545390, 1553874, 1563030, 1565790, 1572480, 1581008, 1584690, 1724648, 1725864, 1742580, 1742874, 1752998, 1770008, 1773690, 1781640, 1924890, 1931580, 1931820, 1950720, 1953240, 1961190, 1970640, 1977908, 1979124, 1980090, 2121548, 2130998, 2132214, 2132790, 2139720, 2142240, 2149224, 2149898, 2150190, 2160564, 2176358, 2177280, 2177520, 2178540]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [146498, 146790, 148290, 154980, 156240, 157164, 172958, 184590, 193748, 194040, 335498, 343058, 345240, 346740, 352508, 365064, 372624, 373590, 374514, 382020, 383040, 383964, 393414, 533948, 535164, 541508, 542430, 542670, 542724, 543690, 544614, 552120, 552174, 552848, 554064, 554640, 562298, 581198, 581490, 589974, 591864, 741120, 751590, 753090, 759780, 778680, 787208, 788424, 930848, 931140, 939330, 939624, 951540, 960414, 960990, 966758, 967920, 977424, 986874, 1129590, 1131090, 1138748, 1139040, 1147470, 1156920, 1156974, 1167390, 1176548, 1176840, 1185030, 1185998, 1337490, 1338414, 1345920, 1345974, 1346940, 1355370, 1356098, 1364874, 1366764, 1375290, 1383774, 1386240, 1526490, 1533758, 1535648, 1543208, 1544424, 1552658, 1553580, 1554548, 1555764, 1562108, 1563998, 1575240, 1583190, 1735314, 1751108, 1753290, 1754790, 1761480, 1761774, 1762740, 1763664, 1772190, 1780380, 1781348, 1923390, 1924314, 1931874, 1941030, 1941324, 1941998, 1942290, 1943214, 1950480, 1951448, 1959008, 1960170, 1960898, 1969380, 1969620, 1978830, 2121840, 2129108, 2130324, 2131290, 2138558, 2148008, 2158380, 2159348, 2168798, 2169090, 2177574]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([137048, 137340, 138264, 138840, 144608, 145530, 145770, 145824, 146498, 146790, 147714, 148290, 154058, 154980, 155220, 155274, 155948, 156240, 157164, 157740, 163508, 164430, 164670, 164724, 165398, 165690, 166614, 167190, 172958, 173880, 174120, 174174, 174848, 175140, 176064, 176640, 182408, 183330, 183570, 183624, 184298, 184590, 185514, 186090, 191858, 192780, 193020, 193074, 193748, 194040, 194964, 195540] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([137048, 137340, 138264, 138840, 144608, 145530, 145770, 145824, 146498, 146790, 147714, 148290, 154058, 154980, 155220, 155274, 155948, 156240, 157164, 157740, 163508, 164430, 164670, 164724, 165398, 165690, 166614, 167190, 172958, 173880, 174120, 174174, 174848, 175140, 176064, 176640, 182408, 183330, 183570, 183624, 184298, 184590, 185514, 186090, 191858, 192780, 193020, 193074, 193748, 194040, 194964, 195540] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([138840, 144608, 145824, 157740, 164670, 165398, 175140, 176064, 176640, 182408, 183330, 183624, 185514, 186090, 192780, 193074, 194964, 195540, 335790, 344948, 353724, 363120, 363174, 363848, 365640, 371408, 382074, 390308, 561330, 561624, 563514, 569858, 571020, 571748, 572040, 579308, 580470, 580524, 582414, 592440, 732398, 739958, 750330, 750624, 752514, 760020, 761040, 761964, 769230, 769470, 769524, 770198, 777758, 778974, 779940, 788130, 789098, 790314, 938408, 940298, 940590, 941514, 942090, 947858, 949748, 958524, 959490, 967974, 968648, 970440, 976208, 977130, 978098, 978390, 1137780, 1138020, 1138074, 1139964, 1140540, 1146308, 1156680, 1168314, 1184108, 1185270, 1187214, 1335308, 1337198, 1345680, 1347864, 1354208, 1364820, 1374030, 1374324, 1374998, 1382558, 1385664, 1527414, 1527990, 1534680, 1534920, 1545390, 1553874, 1563030, 1565790, 1572480, 1581008, 1584690, 1724648, 1725864, 1742580, 1742874, 1752998, 1770008, 1773690, 1781640, 1924890, 1931580, 1931820, 1950720, 1953240, 1961190, 1970640, 1977908, 1979124, 1980090, 2121548, 2130998, 2132214, 2132790, 2139720, 2142240, 2149224, 2149898, 2150190, 2160564, 2176358, 2177280, 2177520, 2178540] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([146498, 146790, 148290, 154980, 156240, 157164, 172958, 184590, 193748, 194040, 335498, 343058, 345240, 346740, 352508, 365064, 372624, 373590, 374514, 382020, 383040, 383964, 393414, 533948, 535164, 541508, 542430, 542670, 542724, 543690, 544614, 552120, 552174, 552848, 554064, 554640, 562298, 581198, 581490, 589974, 591864, 741120, 751590, 753090, 759780, 778680, 787208, 788424, 930848, 931140, 939330, 939624, 951540, 960414, 960990, 966758, 967920, 977424, 986874, 1129590, 1131090, 1138748, 1139040, 1147470, 1156920, 1156974, 1167390, 1176548, 1176840, 1185030, 1185998, 1337490, 1338414, 1345920, 1345974, 1346940, 1355370, 1356098, 1364874, 1366764, 1375290, 1383774, 1386240, 1526490, 1533758, 1535648, 1543208, 1544424, 1552658, 1553580, 1554548, 1555764, 1562108, 1563998, 1575240, 1583190, 1735314, 1751108, 1753290, 1754790, 1761480, 1761774, 1762740, 1763664, 1772190, 1780380, 1781348, 1923390, 1924314, 1931874, 1941030, 1941324, 1941998, 1942290, 1943214, 1950480, 1951448, 1959008, 1960170, 1960898, 1969380, 1969620, 1978830, 2121840, 2129108, 2130324, 2131290, 2138558, 2148008, 2158380, 2159348, 2168798, 2169090, 2177574] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h23 hrem q hq
  have hq' : q % 198450 ∈ ([137048, 137340, 138264, 138840, 144608, 145530, 145770, 145824, 146498, 146790, 147714, 148290, 154058, 154980, 155220, 155274, 155948, 156240, 157164, 157740, 163508, 164430, 164670, 164724, 165398, 165690, 166614, 167190, 172958, 173880, 174120, 174174, 174848, 175140, 176064, 176640, 182408, 183330, 183570, 183624, 184298, 184590, 185514, 186090, 191858, 192780, 193020, 193074, 193748, 194040, 194964, 195540] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
