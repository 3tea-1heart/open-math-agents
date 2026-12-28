import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 3240*q + 209 on 52 classes mod 198450.
   Unconditionally proves 276/572 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (151 finite column-23 checks) and H2 (145 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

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
private def orb2 : Orbit := (10082827755, 2331868421, [
  (119,8443381888,0), (1080,8617267541,0), (7560,5998351241,0), (7679,193795543,0), (8640,2200922606,1), (15120,9664834061,0), 
  (15239,2027036953,1), (16200,5867405426,1), (22680,3248489126,1), (22799,3860278363,1), (23760,9533888246,1), (30240,6914971946,0), 
  (30359,5693519773,0), (31320,3117543311,0), (37800,498627011,1), (37919,7526761183,1), (38880,6784026131,0), (45360,4165109831,1), 
  (45479,9360002593,1), (46440,367681196,0), (52920,7831592651,1), (53039,1110416248,0), (54000,4034164016,1), (60480,1415247716,0), 
  (60599,2943657658,1), (61560,7700646836,0), (68040,5081730536,0), (68159,4776899068,1), (69120,1284301901,0), (75600,8748213356,0), 
  (75719,6610140478,0), (76680,4950784721,1), (83160,2331868421,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 91991951206, [
  (31500,340156983706,1), (257400,5198378956,0), (622559,124936627778,1), (638219,246162234203,0), (748559,22456220903,0), (767700,1465534456,1), 
  (850619,93940193078,1), (882000,214173481831,1), (995519,137766552578,1), (1098119,213430718078,1), (1108800,132673043581,1), (1134119,132823989953,1), 
  (1213380,194894031256,1), (1449000,10422386206,1), (1624500,212544065581,1), (1772219,42411138578,0), (2055719,81294935453,0), (2449559,255759002153,0), 
  (2551619,327242974328,1), (2788380,28125746881,1), (2792819,38678294078,0), (2835000,151095322456,1), (2835119,6840488078,0), (3042000,242095751206,1), 
  (3076319,77562090953,0), (3150119,289568895578,0), (3433619,328452692453,1), (3457559,154488313403,1), (3473219,275713919828,1), (3638880,261428528131,1), 
  (3867059,90891703403,0), (3892500,116112249331,1), (4210319,233097278453,1), (4216619,281866200578,0), (4252619,201259472453,0), (4331880,331764996256,0), 
  (4453200,293871686956,0), (4459500,271647436831,0), (4793400,171621029581,0), (4851119,163585393703,1), (4890719,110846621078,1), (5056380,290980213756,1), 
  (5134619,202469190578,1), (5284559,285310687778,1), (5303700,167888185081,1), (5310000,145663934956,0), (5568059,324194484653,0), (5643900,45637527706,0), 
  (5749380,2030398756,1), (5911319,107113776578,0), (5917619,155882698703,1), (5953500,287966287456,0), (5985000,176845036831,0), (6210900,201172715206,1), 
  (6495300,173112192331,1), (6552119,37601891828,0), (6591719,344149402328,0), (6721200,197439870706,1), (6804119,191927361203,1), (6949019,235753720703,1), 
  (6985559,159327185903,1), (7232519,274637517578,1), (7335119,350301683078,0), (7402500,206396722456,1), (7578000,49232118706,1), (7710059,19172700278,0), 
  (7725719,140398306703,1), (7993559,58056497153,1), (8017380,264884865631,1), (8428500,282534899956,1), (8478900,104740898956,1), (8741880,224100083131,1), 
  (8746319,136665462203,1), (8752619,185434384328,1), (8788500,347069658706,0), (8788619,104827656203,0), (9029819,175549259078,0), (9103500,313716001831,1), 
  (9411059,252475481528,0), (9434880,294436551256,0), (9592380,98116581256,0), (9839700,334310835706,1), (9846000,312086585581,1), (10163819,331084446578,0), 
  (10170119,20567085578,1), (10206000,17335061206,1), (10285380,168453049381,0), (10406700,130559740081,1), (10413000,108335489956,0), (10746900,8309082706,0), 
  (10804619,261572561828,0), (10828559,87608182778,0), (10844219,208833789203,0), (11088000,139516591831,0), (11238059,24011572778,1), (11263500,341638271206,0), 
  (11521559,62895369653,0), (11587619,214986069953,1), (11598300,135783747331,0), (11860380,1684765006,0), (11864819,205100944703,1), (11871119,253869866828,0), 
  (11938500,13533089956,0), (12114000,215654769331,1), (12164400,37860768331,0), (12474000,280189528081,1), (12545219,82850287328,0), (12553380,72021233131,1), 
  (12655559,218430557153,0), (12674700,34127923831,0), (12939059,257314354028,0), (13005119,50118771203,1), (13120380,227556420631,0), (13277880,31236450631,0), 
  (13531500,245206454956,0), (13679219,238385474828,0), (13923119,330008044328,0), (13962719,277269271703,1), (14128380,264539231881,0), (14206500,276387556831,1), 
  (14356559,92447055278,0), (14422619,244537755578,0), (14695380,60788136256,0), (14706119,283421552453,0), (14742119,202814824328,1), (14942700,296982390706,0), 
  (14983319,273536427203,1), (15057000,150404054956,1), (15057119,126256948703,0), (15283800,68903616706,1), (15340619,165140745578,0), (15380219,112401972953,1), 
  (15388380,131124604381,1), (15545880,294090917506,1), (15624000,305939242456,1), (15648059,30060163403,1), (15774059,286866039653,1), (15799500,148774638706,1), 
  (15840119,79670456828,0), (16123619,118554253703,1), (16159500,213309397456,1), (16238880,5141102506,0), (16400819,108669128453,0), (16700400,204283418956,1), 
  (16797719,306820957328,1), (16963380,323642603131,1), (17041500,335490928081,0), (17041619,39157243703,1), (17065559,224479147778,0), (17191559,121998740903,0), 
  (17210700,200550574456,1), (17217000,178326324331,1), (17475059,160882537778,1), (17551800,331758083581,1), (17818319,303088112828,1), (17824619,351857034953,1), 
  (17860500,320628676831,1), (18117900,233835104581,1), (18402300,205774581706,0), (18459119,233576228078,0), (18498719,180837455453,0), (18506880,267995569381,1), 
  (18628200,230102260081,1), (18742500,83523924331,1), (18856019,72441773828,0), (18892559,355301522153,1), (18994619,67499211203,1), (19139519,111325570703,1), 
  (19231380,227210786881,1), (19235819,138220814078,0), (19819800,235326267331,1), (19845000,146429266831,0), (19900559,254030833403,1), (19916219,15970156703,0), 
  (19924380,297547255006,1), (20081880,101227285006,0), (20160000,113075609956,0), (20273519,266860758203,1), (20310059,190434223403,0), (20695500,20445764956,1), 
  (20896200,133670443831,1), (20936819,12237312203,0), (21010500,346378391206,1), (21236400,11419786456,0), (21318059,89163534653,0), (21746700,7686941956,0), 
  (21974519,140877256328,1), (22077119,216541421828,0), (22087800,138894451081,1), (22113000,49997450581,0), (22113119,135934693703,1), (22320000,140997879331,0), 
  (22735559,283582519028,0), (22995000,172178981206,1), (23145059,219985909028,1), (23164200,37238627581,1), (23170500,15014377456,0), (23428559,258869705903,1), 
  (23505300,168446136706,0), (23609880,230667124381,1), (23767380,34347154381,0), (23845500,46195479331,1), (24021000,248317158706,0), (24071400,70523157706,0), 
  (24355800,42462634831,1), (24381000,312851917456,1), (24581700,66790313206,1), (24588000,44566063081,0), (24617880,267649935631,0), (24921900,303825938956,0), 
  (24922800,197997822331,0), (25027380,260218810006,0), (25195619,284976904328,0), (25586219,75073527953,0), (25798500,342403603081,1), (25854059,352018001528,1), 
  (25869719,113957324828,1), (26113500,309049946206,0), (26263559,288421391528,1), (26289000,151885342456,1), (26329619,81225808703,1), (26365619,619080578,1), 
  (26613119,120109605578,0), (26649119,39502877453,0), (26856000,307420529956,1), (26964119,322231284953,0), (27189900,207394122706,1), (27271559,187150702778,1), 
  (27681059,123554092778,1), (27700200,203661278206,1), (28030619,314528589953,1), (28041300,334868787331,0), (28267200,359196465706,1), (28273500,336972215581,0), 
  (28665119,196247783078,1), (28689059,22283404028,0), (28704719,143509010453,1), (28870380,356304992506,1), (28917000,119988284956,1), (28972559,61167200903,0), 
  (29098559,317973077153,1), (29117700,233212963831,0), (29124000,210988713706,0), (29457900,110962306456,1), (29458800,5134189831,1), (29563380,67355177506,1), 
  (29720880,230321490631,0), (29725319,139776165953,0), (30024900,266497493956,0), (30334500,149539970581,0), (30516059,153105778403,0), (30535200,262764649456,1), 
  (30618119,224589750578,1), (30901619,263473547453,1), (30980880,96906863131,1), (31138380,259873176256,1), (31216500,271721501206,1), (31500119,225799468703,1), 
  (31524059,51835089653,1), (31539719,173060696078,1), (31988880,133889674381,0), (32180519,103548811328,1), (32242500,347859678706,1), (32283119,179212976828,0), 
  (32292900,170065677706,0), (32464019,142432608203,0), (32555880,289424861881,0), (32560319,169327851578,1), (32566619,218096773703,0), (32602500,53108154331,0), 
  (32809500,144108583081,1), (32843819,208211648453,0), (32917619,60932169953,0), (33201119,99815966828,0), (33248880,475046881,0), (33406380,163441360006,1), 
  (33453000,286410935581,0), (33484500,175289684956,0), (33634559,221541260903,1), (33653700,40349331331,1), (33977819,4460552828,0), (33984119,53229474953,1), 
  (34020119,331909029953,0), (34099380,233777828131,1), (34220700,195884518831,1), (34618619,294234951203,1), (34642559,120270572153,0), (34870500,315962621206,0), 
  (34926059,159154369028,1), (35077500,47676766831,1), (35154119,128157934328,1), (35299019,171984293828,1), (35335559,95557759028,0), (35401619,247648459328,1), 
  (35411400,306936642706,0), (35516880,263329513756,1), (35674380,67009543756,0), (35678819,237763334078,1), (35752500,78857868706,0), (35928000,280979548081,1), 
  (35978400,103185547081,0), (36488700,99452702581,1), (36495000,77228452456,1), (36571619,322576918703,1), (36603000,312160649956,1), (36716519,7116995078,1), 
  (36753059,289976743403,0), (36819119,82781160578,0), (36829800,230660211706,1), (36855119,2174432453,0), (36934380,292881199381,0), (37096319,72896035328,1), 
  (37102619,121664957453,1), (37170000,108409554331,0), (37453619,323786636828,1), (37705500,15779709331,1), (37776719,309931661078,1), (37784880,166897697506,0), 
  (38020500,341712335581,0), (38134019,201535979453,0), (38196000,184547731831,0), (38246400,6753730831,1), (38272619,196593416828,1), (38520119,316083941828,1), 
  (38556000,249082490581,1), (38763000,340082919331,1), (38797319,306198816578,0), (38871000,215728833706,0), (38871119,158919338078,1), (39097800,134228395456,0), 
  (39154619,197803134953,0), (39178559,23838755903,1), (39202380,196449383131,1), (39462059,62722552778,1), (39607200,236323667581,1), (39613500,214099417456,0), 
  (39654119,112332846203,1), (39835019,75552477578,1), (39948300,8244893581,1), (39973500,278634176206,0), (39973619,70609914953,0), (40052880,70465881256,0), 
  (40180500,10348321831,1), (40514400,269608197706,1), (40824000,152650674331,1), (40855619,71819633078,0), (41005559,154661130278,1), (41289059,193544927153,1), 
  (41355119,345635627453,0), (41364900,143624695831,1), (41365800,37796579206,1), (41391119,265028899328,1), (41627880,262983880006,1), (41638619,25233141203,1), 
  (41674500,26667172456,0), (41931900,299159883331,0), (42241500,182202359956,1), (42297059,92274238403,0), (42312719,213499844828,0), (42320880,333320348131,1), 
  (42423059,349080114653,1), (42478380,137000378131,1), (42670019,105104163203,0), (42706559,28677628403,0), (42783300,67348264831,0), (42808619,100161600578,0), 
  (42887880,129569252506,1), (42953519,143987960078,1), (43407119,62487521828,1), (43690619,101371318703,0), (43730219,48632546078,1), (43738380,3585750631,0), 
  (43895880,166552063756,1), (43974000,178400388706,0), (44509500,85770543706,1), (44509619,333464381828,1), (44710200,198995222581,1), (44716500,176770972456,0), 
  (44750819,44899701578,0), (44824500,52416886831,0), (45050400,76744565206,0), (45132059,121825924028,0), (45147719,243051530453,1), (45360000,319073324956,0), 
  (45541559,58229314028,0), (45607619,210320014328,1), (45788519,173539645703,0), (45884819,200434889078,1), (45891119,249203811203,0), (45901800,204219229831,1), 
  (46006380,266440217506,1), (46127700,228546908206,0), (46168319,239318685953,1), (46467900,106296250831,0), (46525619,130923004328,0), (46549559,316244908403,1), 
  (46565219,78184231703,1), (46730880,225655435006,1), (46833059,355128705278,0), (46984500,80339156206,1), (47061119,324132270578,0), (47206019,8672346953,0), 
  (47344619,3729784328,0), (47423880,295991903131,0), (47585819,74451387203,1), (48226619,4939502453,0), (48266219,311487012953,1), (48274380,170008401256,1), 
  (48402000,109890841831,0), (48431880,332974714381,0), (48478619,159264971828,1), (48510000,344823039331,1), (48623519,203091331328,1), (48660059,126664796528,0), 
  (48726119,278755496828,0), (48735900,9864434581,0), (48762119,198148768703,0), (48841380,325543588756,0), (48907019,241975128203,0), (49003319,268870371578,1), 
  (49252500,343193623081,0), (49360619,160474689953,0), (49612500,48442098706,0), (49644119,199358486828,1), (49668059,25394107778,0), (49691880,199560086881,0), 
  (49849380,3240116881,0), (49927500,15088441831,1), (50077559,321083780903,1), (50179619,33281469953,0), (50670000,13459025581,0), (50778000,248391223081,1), 
  (50778119,354893674328,1), (51061619,34491188078,0), (51109380,229111772506,1), (51369059,258696889028,0), (51514200,268986056956,1), (51520500,246761806831,0), 
  (51561119,308307182453,0), (51742019,271526813828,0), (51838319,298422057203,0), (51844619,347190979328,0), (51855300,40907282956,0), (51880500,311296565581,1), 
  (51880619,266584251203,1), (51959880,103128270631,0), (52081200,65234961331,0), (52121819,337305854078,1), (52421400,302270587081,1), (52912559,350635466528,1), 
  (52931700,298537742581,1), (52938000,276313492456,0), (53014619,62833155578,1), (53196059,30232980278,1), (53262119,182323680578,1), (53271900,176287085206,0), 
  (53534880,295646269381,1), (53539319,172438555328,1), (53545619,221207477453,0), (53788500,150329990581,0), (54180119,102926670578,1), (54219719,50187897953,1), 
  (54227880,6696454381,0), (54330059,185768167778,0), (54385380,169662767506,0), (54463500,181511092456,0), (54715619,296135936828,0), (54794880,162231641881,0), 
  (54860519,339962296328,1), (54963119,56340178703,1), (55030500,337046279956,1), (55314119,258461858078,1), (55338059,84497479028,1), (55353719,205723085453,1), 
  (55540800,333313435456,1), (55566000,244416434956,1), (55621559,123381275903,0), (55994519,136211200703,0), (56031059,59784665903,0), (56056500,53898174331,1), 
  (56106900,235390456456,1), (56380619,250759163078,1), (56416500,118432933081,0), (56416619,170152434953,1), (56623500,209433361831,1), (56657819,240874037828,0), 
  (57015119,132478356203,1), (57062880,65799825631,0), (57220380,228766138756,0), (57298500,240614463706,1), (57322559,356684057153,0), (57467700,105674110081,0), 
  (57514619,47008067453,1), (57695519,10227698828,1), (57798119,85891864328,0), (58041000,238985047456,0), (58075319,76006739078,0), (58374900,138958640206,1), 
  (58432619,326897340578,1), (58637880,258317824381,0), (58716000,270166149331,1), (58891500,113001545581,1), (59149559,128220148403,1), (59215619,280310848703,0), 
  (59225400,12975138331,0), (59226300,266433304831,1), (59251619,199704120578,0), (59492819,270425723453,1), (59499119,319194645578,0), (59535000,255303898081,1), 
  (59566500,144182647456,0), (59792400,168510325831,0), (60076800,140449802956,0), (60133619,200913838703,0), (60157559,26949459653,1), (60309000,142553231206,0), 
  (60633119,115443549953,0), (60642900,42526823956,0), (60643800,295984990456,1), (61159500,16569729331,0), (61291559,182484647153,1), (61307219,303710253578,0), 
  (61519500,81104488081,0), (61590719,342594050453,0), (61834500,47750831206,0), (62050619,309862534328,0), (62231519,273082165703,1), (62334119,348746331203,0), 
  (62611319,338861205953,1), (62685000,281053612456,0), (62685119,191581727453,1), (63220500,188423767456,0), (63649019,108214866953,0), (63745319,135110110328,1), 
  (63751619,183879032453,0), (63762300,73569672331,0), (63787500,343958954956,1), (63787619,103272304328,1), (63866880,135790660006,0), (63988200,97897350706,1), 
  (63994500,75673100581,0), (64328400,334932976456,1), (64386119,65598225578,1), (64638000,217975453081,0), (64669619,104482022453,1), (64693559,289803926528,0), 
  (64819559,187323519653,1), (64845000,308975881831,0), (65205119,297691288703,0), (65284380,165342345631,1), (65452619,57895530578,1), (65488500,91991951206,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 183889916443, [
  (73199,103897085909,1), (100919,357944804834,1), (103500,71484883318,0), (226019,284285315084,0), (441000,79854157693,0), (452819,11165525834,1), 
  (667919,34431614834,0), (724500,115627250818,0), (724619,145794809084,0), (793019,320058408209,1), (850619,353347875959,0), (951419,231961302959,0), 
  (1019819,46938618959,0), (1105020,13540866418,0), (1270199,99576664034,0), (1291619,181567902209,0), (1360019,355831501334,0), (1417500,3469098943,0), 
  (1561619,113058355334,1), (1575119,19811307209,0), (1631700,86386635568,1), (1716300,19501567318,0), (1837199,135349757159,0), (1845119,310588043459,0), 
  (1870319,280241400209,0), (1943100,191834555068,1), (2088000,321896535193,0), (2128619,148831448459,0), (2371500,357669628318,0), (2404199,171122850284,0), 
  (2412119,346361136584,0), (2687699,9366255284,0), (2695619,184604541584,1), (2992500,42525712693,0), (3505500,141475717693,0), (3984300,305686312318,0), 
  (4267800,341459405443,0), (4819619,244473244709,0), (5103000,109233026443,1), (5103119,82716649709,1), (5137020,242868859543,1), (5176199,66568640909,1), 
  (5317200,192150563068,1), (5386619,280246337834,1), (5401800,125265494818,1), (5487419,158859764834,1), (5544000,5197267693,1), (5544119,270222959084,1), 
  (5628600,297598482568,0), (5670119,118489742834,0), (5743199,102341734034,0), (5773500,68374179568,0), (5827619,108466364084,1), (5953619,316019430959,0), 
  (6026699,299871422159,0), (6054419,194632857959,0), (6057000,104147272693,1), (6237000,252325398943,0), (6394619,144239457209,1), (6406319,207139862084,0), 
  (6451200,335242935568,0), (6535800,268357867318,1), (6593699,335644515284,0), (6621419,230405951084,1), (6746519,156746461334,0), (6804119,190035929084,1), 
  (6904919,68649356084,0), (7030019,354276149459,0), (7058520,46203255793,0), (7223699,295551000284,1), (7256819,81156360209,1), (7313519,192519554459,1), 
  (7405020,169767321418,0), (7507199,133794405284,0), (7515119,309032691584,0), (7528500,255608919568,0), (7585200,119049024943,0), (7597019,30762959459,1), 
  (7669800,52163956693,1), (7812000,291382012693,0), (7823819,116929453334,0), (8082119,344805784709,0), (8325000,31045734568,0), (8357699,7810903409,0), 
  (8365619,183049189709,1), (8641199,205340591534,1), (9030600,8303033818,0), (9216119,57065687834,0), (9314100,44076126943,0), (9459000,174138107068,0), 
  (9499619,254595375959,1), (9610020,8874810793,1), (9853200,45947486818,1), (9922500,358089326443,0), (9937800,338348701693,0), (9956520,132438876418,0), 
  (10080000,218280474568,0), (10562699,226769884034,0), (10593000,317230479568,0), (10773119,81161297834,0), (10846199,65013289034,1), (11056500,141895415818,1), 
  (11355300,157927884193,1), (11413199,100786382159,1), (11497500,37859657068,1), (11582100,330260871943,1), (11727000,101036568943,0), (11781119,304440700334,0), 
  (11878020,295059555793,1), (12007919,31320911084,0), (12190500,284987788318,0), (12359819,43827915209,0), (12416519,155191109459,1), (12547199,172332568409,1), 
  (12574919,67094004209,0), (12700019,352720797584,0), (12757619,26723982209,0), (12861000,244128941443,0), (13012020,78865645168,0), (13177199,132239053409,0), 
  (13358520,202429710793,1), (13460699,329768741534,1), (13482119,52473696584,0), (13623300,84826346068,1), (13752119,343250432834,1), (13777319,312903789584,0), 
  (13995000,27935030818,1), (14027699,6255551534,0), (14035619,181493837834,0), (14278500,63708123943,0), (14311199,203785239659,1), (14319119,19737242834,0), 
  (14458500,211886250193,1), (14492520,345522083293,0), (14602619,217266930959,1), (14672700,294803786818,0), (14886119,55510335959,1), (14984100,40965423193,1), 
  (15267600,76738516318,1), (15280020,5764107043,0), (15412500,206800496443,0), (15891300,11724807943,0), (16174800,47497901068,1), (16401600,219830888818,0), 
  (16516199,63457937159,1), (16546500,349892868943,1), (16726500,138784712068,0), (16940700,221702248693,0), (17010119,115379039084,0), (17044020,308193638293,1), 
  (17083199,99231030284,0), (17224200,257475341818,0), (17308800,190590273568,1), (17366699,296760718409,0), (17535600,3636978193,0), (17548020,291948852043,0), 
  (17577119,151152132209,1), (17650199,135004123409,0), (17933699,332533811534,0), (17964000,169472051443,0), (18018119,338658441584,1), (18086519,153635757584,1), 
  (18301500,177841325818,1), (18301619,176901846584,0), (18370019,351165445709,0), (18427619,25168630334,0), (18500699,9020621534,0), (18585000,213614418943,1), 
  (18585119,15145251584,0), (18653519,189408850709,1), (18937019,27652255709,0), (19130699,328213389659,0), (19152119,50918344709,0), (19163819,113818749584,1), 
  (19278000,101456267068,0), (19422119,341695080959,1), (19435500,320933698318,1), (19435619,248448032834,0), (19697699,4700199659,0), (19730819,149591842709,1), 
  (19981199,202229887784,1), (19989119,18181890959,1), (20099520,254620407043,1), (20232000,96370513318,0), (20272619,215711579084,0), (20412000,244548639568,1), 
  (20556119,53954984084,0), (20729520,54671282668,1), (21123119,89728077209,1), (21221100,109400905693,0), (21233520,38426496418,1), (21366000,239462885818,1), 
  (21517020,74199589543,0), (21863520,197763655168,0), (21987000,283605253318,0), (22128300,80160290443,0), (22469699,259432273409,1), (22500000,23268975193,1), 
  (22680000,171447101443,1), (22680119,113823687209,0), (22753199,97675678409,0), (22894200,254364638068,1), (22963619,311353375334,0), (22997520,340856027668,0), 
  (23320199,133448771534,0), (23530619,347126468459,1), (23634000,166361347693,1), (23914919,63983300459,1), (23917500,202134440818,0), (24040019,349610093834,1), 
  (24131520,124662117043,0), (24198419,261512988584,0), (24255000,210503715193,0), (24481919,99756393584,0), (24538619,211119587834,1), (24550319,274019992709,1), 
  (24623100,179391740068,0), (24664619,59386371584,1), (24768000,309453720193,1), (24833819,112263397709,1), (25084199,164901442784,0), (25117319,309793085834,1), 
  (25174019,61869996959,0), (25265520,267754489543,1), (25375619,178383134084,0), (25389000,353596087693,1), (25389119,85136085959,1), (25445700,217036193068,1), 
  (25530300,150151124818,0), (25651199,200674535909,0), (25757100,322484112568,1), (25934699,38917940909,1), (25942619,214156227209,0), (26053020,287282796418,1), 
  (26226119,52399632209,0), (26399520,51560578918,1), (26509619,249929320334,0), (26683020,87333672043,0), (26793119,88172725334,0), (26891100,106290201943,1), 
  (27174600,142063295068,1), (27187020,71088885793,0), (27319500,272125275193,1), (27360119,123945818459,0), (27783000,96790211443,0), (27798300,77049586693,0), 
  (28308600,285155667568,1), (28604520,249954351418,1), (28847700,287027027443,1), (28917119,148041428459,0), (28951020,14232133918,1), (29301419,224184543584,0), 
  (29358000,135846825193,0), (29455020,357273630793,1), (29484119,183814521584,0), (29767500,347201863318,1), (29840699,5909917784,1), (29871000,234796830193,1), 
  (29993519,186298146959,1), (30085020,157324506418,0), (30220319,272464640834,1), (30334619,57831019709,1), (30492119,47807640959,1), (30503819,110708045834,0), 
  (30721500,342116109568,1), (31005000,18602919568,1), (31037699,1589495909,1), (31059119,83580734084,1), (31070819,146481138959,0), (31219020,300416878918,0), 
  (31321199,199119184034,0), (31342500,26972193943,0), (31399200,249698582443,1), (31411019,96087738209,1), (31637819,182254232084,0), (31855500,125922198943,1), 
  (31896119,50844280334,1), (32006520,319945185793,1), (32139000,161695292068,1), (32171699,73135682159,0), (32179619,248373968459,0), (32319000,309873418318,1), 
  (32353020,84222968293,1), (32455199,270665370284,1), (32463119,86617373459,0), (32636520,119996061418,0), (32760000,205837659568,0), (32844600,138952591318,1), 
  (33030119,122390466584,0), (33128100,174725684443,0), (33273000,304787664568,1), (33667200,176597044318,0), (33770520,263088433918,0), (34035300,145485069193,0), 
  (34558020,282616740793,1), (34587119,146486076584,1), (34660199,130338067784,1), (35169300,288577441693,0), (35396100,101624146318,0), (35595119,10479195959,1), 
  (35721000,20577969568,1), (35721119,218032262834,0), (35794199,201884254034,1), (35947019,22986200084,1), (36173819,109152693959,0), (36230519,220515888209,0), 
  (36445500,311601587068,0), (36457319,306682382084,1), (36530100,244716518818,0), (36675000,15492215818,1), (36958500,51265308943,1), (37012619,279555070334,1), 
  (37138500,199443435193,0), (37172520,333079268293,0), (37274699,35807237159,1), (37282619,211045523459,1), (37296000,59634583318,1), (37364519,292062074459,1), 
  (37591319,18942285209,0), (37809000,158584588318,0), (38092500,194357681443,0), (38125199,269110018409,0), (38408699,107353423409,1), (38590020,152658450793,1), 
  (38713500,238500048943,0), (38798100,171614980693,1), (39377520,172186757668,1), (39620700,209259433693,0), (39847500,22306138318,1), (40215600,350480446318,1), 
  (40330199,128782715909,0), (40511520,315279130168,1), (40540619,342460412834,1), (40824000,305207362693,1), (40858020,79556912668,0), (41038200,28838616193,1), 
  (41107619,18947222834,1), (41122800,321239831068,0), (41180699,2799214034,1), (41208419,256846932959,0), (41265000,201171603943,1), (41265119,8923844084,1), 
  (41349600,134286535693,0), (41391119,216476910959,0), (41464199,200328902159,1), (41491919,95090337959,1), (41548619,206453532209,0), (41674500,53240358943,0), 
  (41674619,54720315959,0), (41775419,292620026084,0), (41832119,44696937209,1), (41900519,218960536334,0), (41992020,222649285168,1), (42115500,308490883318,0), 
  (42115619,242226625334,0), (42256800,105045920443,1), (42399119,80470030334,0), (42410819,143370435209,0), (42467519,254733629459,0), (42483600,277378908193,0), 
  (42625919,166636524209,0), (42779520,242177592043,0), (42912000,83927698318,0), (42944699,34251885284,0), (43092000,232105824568,1), (43126020,6455374543,0), 
  (43249500,92296972693,0), (43249619,313772811584,0), (43318019,128750127584,0), (43390800,248138292943,1), (43511699,70024978409,1), (43519619,245263264709,0), 
  (43803119,83506669709,0), (43913520,25983681418,1), (44046000,227020070818,0), (44078699,105798071534,1), (44086619,281036357834,1), (44260020,149547747043,0), 
  (44543520,185320840168,1), (44653619,316809450959,0), (44667000,271162438318,0), (45035100,240050463193,0), (45047520,169076053918,1), (45180000,10826160193,0), 
  (45220619,352582544084,0), (45331020,204849147043,1), (45574200,241921823068,0), (45643500,194777379568,1), (45658800,175036754818,0), (45677520,328413212668,0), 
  (45801000,54968527693,1), (45942300,210809847943,1), (46465020,347941519543,0), (46494119,179148465959,1), (46567199,163000457159,0), (46777619,17391870959,0), 
  (47076300,353902220443,0), (47161919,93534986084,0), (47303100,166948925068,0), (47599020,131747608918,0), (47628119,250694652209,1), (47731500,332783998318,0), 
  (47854019,55648589459,1), (47911500,121675841443,0), (47945520,255311674543,1), (48069119,78914678459,1), (48080819,141815083334,1), (48195119,286467745334,0), 
  (48295919,165081172334,0), (48352500,17640082693,0), (48352619,276444366584,0), (48364319,339344771459,0), (48421019,91421682584,1), (48478619,124711150334,1), 
  (48704519,288951370709,1), (48865500,116590087693,0), (48919619,312217459709,0), (49045500,264768213943,1), (49181699,68469626534,0), (49203119,150460864709,0), 
  (49259700,347685750568,0), (49465199,265999314659,1), (49486500,160732455193,0), (49748699,104242719659,1), (49867020,58646070793,1), (50032199,301772407784,0), 
  (50040119,117724410959,1), (50179500,48574303318,1), (50497020,217983229543,0), (50607119,153497504084,1), (50620500,303824827693,0), (50890619,351027192209,0), 
  (50988600,272712852568,0), (51133500,43488549568,1), (51174119,189270597209,1), (51527700,274584212443,0), (51597000,227439768943,1), (51612300,207699144193,0), 
  (51754500,87630917068,1), (52267500,186580922068,1), (52418520,21317625793,0), (52731000,11245858318,0), (52765020,144881691418,1), (52945200,94163394943,1), 
  (53014619,51609612209,1), (53256600,199611314443,1), (53298119,249139300334,0), (53371199,232991291534,0), (53401500,329673294568,1), (53552520,164409998293,0), 
  (53581500,118565137693,1), (53685000,6160104568,0), (53807519,251622925709,0), (53865000,154338230818,1), (54022619,274889014709,1), (54034319,337789419584,1), 
  (54091019,89866330709,0), (54163800,170370699193,1), (54221699,107007789659,0), (54249419,1769225459,1), (54306119,113132419709,1), (54317819,176032824584,1), 
  (54374519,287396018834,1), (54532919,199298913584,1), (54686520,307502370793,1), (54851699,66914274659,0), (54884819,211805917709,1), (54999000,297430603318,1), 
  (55033020,71780153293,1), (55135199,264443962784,0), (55143119,80395965959,0), (55156500,157621751443,1), (55156619,346435200959,1), (55225019,161412516959,0), 
  (55418699,102687367784,0), (55426619,277925654084,1), (55451819,247579010834,0), (55524600,126509776318,1), (55669500,256571756443,1), (55820520,91308460168,0), 
  (55993619,313698747209,1), (56450520,250645618918,1), (56560619,349471840334,1), (56942100,305375241943,0), (57087000,76150938943,1), (57127619,25958650334,1), 
  (57550500,260102158318,1), (57565800,240361533568,1), (57584520,34451708293,1), (57708000,120293306443,0), (57849300,276134626693,1), (58221000,219243311443,1), 
  (58474199,195662846534,0), (58684500,43908247693,1), (58684619,50054260334,0), (58968119,247583948459,0), (59125619,237560569709,0), (59222520,161299294543,1), 
  (59251619,85827353459,1), (59324699,69679344659,0), (59355000,3049400818,0), (59409119,75803974709,1), (59635919,161970468584,0), (59692619,273333662834,1), 
  (59761019,88310978834,1), (59852520,320636453293,0), (59919419,213873584,1), (59976000,47191768318,0), (59976119,111577067834,1), (60032700,269918156818,0), 
  (60259500,82964861443,1), (60271319,12720877709,1), (60328019,124084071959,0), (60554819,210250565834,1), (60952500,330092992693,1), (60986520,104442542668,0), 
  (61096619,276370302209,1), (61166700,53724246193,0), (61178519,357386853209,1), (61393500,226057233943,0), (61655699,136905109034,0), (61939199,334434797159,1), 
  (61947119,150386800334,0), (62120520,247534915168,1), (62222699,172678202159,1), (62300700,196816618693,1), (62404020,283308008293,1), (62527500,9863323318,0), 
  (62612100,302264538193,0), (62895600,338037631318,0), (62908020,267063222043,1), (63040500,108813328318,0), (63434700,339908991193,1), (63504000,292764547693,1), 
  (63538020,67114097668,1), (63661500,152955695818,0), (63802800,308797016068,1), (64029600,121843720693,1), (64354500,40797543943,1), (64568700,123715080568,0), 
  (64638000,76570637068,1), (64711199,229880587784,0), (64852200,159488173693,0), (64936800,92603105443,1), (64994699,68123992784,0), (65022419,322171711709,0), 
  (65079119,74248622834,0), (65163600,264936093193,0), (65176020,193961683918,0), (65278199,265653680909,0), (65305919,160415116709,0), (65488500,183889916443,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1058696914275, 741547937474, [
  (16200,835828924274,0), (22680,26583787574,0), (38880,120864774374,0), (45360,370316551949,1), (45479,46323167062,0), (61560,464597538749,1), 
  (68040,714049316324,0), (84240,808330303124,1), (90720,1057782080699,1), (106920,93366153224,0), (113400,342817930799,0), (129600,437098917599,1), 
  (136080,686550695174,1), (136199,733788695812,1), (152280,780831681974,1), (158760,1030283459549,0), (174960,65867532074,1), (181440,315319309649,0), 
  (197640,409600296449,0), (204120,659052074024,0), (204239,720039385237,0), (220320,753333060824,1), (226800,1002784838399,1), (243000,38368910924,0), 
  (249480,287820688499,1), (265680,382101675299,0), (272160,631553452874,0), (288360,725834439674,1), (294840,975286217249,1), (294959,348807999712,1), 
  (311040,10870289774,0), (317520,260322067349,0), (333720,354603054149,0), (340200,604054831724,0), (362880,947787596099,1), (362999,335058689137,1), 
  (379080,1042068582899,1), (385560,232823446199,1), (401760,327104432999,0), (408240,576556210574,0), (424440,670837197374,0), (430920,920288974949,1), 
  (447120,1014569961749,1), (453600,205324825049,0), (453719,1022524217887,0), (469800,299605811849,0), (476280,549057589424,0), (492480,643338576224,0), 
  (498960,892790353799,0), (515160,987071340599,0), (521640,177826203899,1), (521759,1008774907312,0), (537840,272107190699,0), (544320,521558968274,0), 
  (560520,615839955074,1), (567000,865291732649,1), (583200,959572719449,1), (589680,150327582749,1), (605880,244608569549,1), (612360,494060347124,1), 
  (612479,637543521787,1), (635040,837793111499,1), (651240,932074098299,1), (657720,122828961599,1), (673920,217109948399,1), (680400,466561725974,1), 
  (680519,623794211212,1), (696600,560842712774,0), (719280,904575477149,0), (725760,95330340449,1), (741960,189611327249,0), (748440,439063104824,0), 
  (764640,533344091624,0), (771120,782795869199,1), (771239,252562825687,1), (793800,67831719299,0), (810000,162112706099,1), (816480,411564483674,1), 
  (832680,505845470474,0), (839279,238813515112,0), (861840,40333098149,1), (884520,384065862524,1), (900720,478346849324,1), (907200,727798626899,1), 
  (923400,822079613699,1), (929880,12834476999,0), (929999,926279043862,1), (946080,107115463799,1), (952560,356567241374,0), (968760,450848228174,1), 
  (975240,700300005749,1), (991440,794580992549,1), (997920,1044032770124,1), (998039,912529733287,0), (1014120,79616842649,1), (1020600,329068620224,1), 
  (1036800,423349607024,1), (1043280,672801384599,1), (1059480,767082371399,1), (1065960,1016534148974,1), (1082160,52118221499,0), (1088640,301569999074,0), 
  (1088759,541298347762,1), (1111320,645302763449,0), (1127520,739583750249,0), (1134000,989035527824,1), (1150200,24619600349,1), (1156680,274071377924,0), 
  (1156799,527549037187,1), (1172880,368352364724,0), (1179360,617804142299,1), (1195560,712085129099,0), (1202040,961536906674,1), (1218240,1055817893474,1), 
  (1224720,246572756774,1), (1240920,340853743574,1), (1247400,590305521149,0), (1247519,156317651662,0), (1270080,934038285524,0), (1286280,1028319272324,0), 
  (1292760,219074135624,0), (1308960,313355122424,1), (1315440,562806899999,0), (1315559,142568341087,0), (1331640,657087886799,1), (1338120,906539664374,0), 
  (1354320,1000820651174,0), (1360800,191575514474,0), (1377000,285856501274,0), (1383480,535308278849,1), (1399680,629589265649,1), (1406160,879041043224,0), 
  (1406279,830033869837,1), (1422360,973322030024,0), (1428840,164076893324,1), (1445040,258357880124,1), (1467720,602090644499,1), (1474200,851542422074,0), 
  (1474319,816284559262,1), (1490400,945823408874,0), (1519560,480311036549,1), (1535760,574592023349,0), (1542240,824043800924,0), (1558440,918324787724,1), 
  (1564920,109079651024,1), (1565039,445053173737,1), (1587600,452812415399,0), (1603800,547093402199,1), (1610280,796545179774,1), (1632960,81581029874,0), 
  (1633079,431303863162,1), (1649160,175862016674,1), (1655640,425313794249,1), (1671840,519594781049,1), (1678320,769046558624,0), (1694520,863327545424,0), 
  (1701000,54082408724,1), (1717200,148363395524,1), (1723680,397815173099,0), (1723799,60072477637,1), (1739880,492096159899,1), (1746360,741547937474,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 683126320024, [
  (1336619,829312966787,0), (1360800,742851832024,1), (1579500,1060410246274,1), (1701000,757783210024,0), (1846919,840511500287,0), (2313479,173238882737,0), 
  (2430000,19879841899,1), (2551500,795111655024,0), (3061800,817508722024,1), (4252500,869768545024,0), (4252619,431365079912,0), (4864979,229231550237,0), 
  (5103000,907096990024,0), (5419019,918901234787,0), (6804119,487357747412,1), (7416479,285224217737,1), (7533000,243850511899,0), (7654500,1019082325024,0), 
  (7824719,509754814412,1), (8991119,997290969287,0), (9234000,318507401899,1), (10084500,355835846899,1), (10206000,53208810649,1), (10522019,1030886569787,1), 
  (10716300,75605877649,1), (11542619,1053283636787,1), (11907000,127865700649,0), (11907119,599343082412,0), (13073519,9020387912,1), (13267800,187591212649,1), 
  (14337000,542478071899,0), (14458500,239851035649,0), (14458619,655335749912,1), (14604419,42615988412,1), (15070979,453202220237,1), (15479219,677732816912,0), 
  (15819300,299576547649,0), (16645619,87410122412,1), (16888500,654463406899,1), (17010000,351836370649,1), (17155919,98608655912,1), (17739000,691791851899,0), 
  (17860500,389164815649,1), (18030719,733725484412,0), (19197119,143402789912,1), (19221300,448890327649,0), (19440000,766448741899,1), (19561619,767321084912,0), 
  (20173979,565187555237,1), (20412000,501150150649,0), (21772800,560875662649,0), (21991500,878434076899,0), (22113000,575807040649,1), (22113119,823313752412,1), 
  (22725479,621180222737,0), (22842000,915762521899,1), (23473800,635532552649,1), (24324300,672860997649,0), (24664500,687792375649,0), (25276979,677172890237,0), 
  (25685219,901703486912,0), (27094500,24545897524,1), (27828479,733165557737,1), (27945000,61874342524,0), (28236719,957696154412,0), (28382519,344976392912,0), 
  (28576800,859503222649,1), (29403119,367373459912,1), (29427300,896831667649,1), (29767500,911763045649,0), (29767619,991291754912,0), (30496500,173859677524,1), 
  (30788219,1013688821912,0), (31128300,971488557649,0), (31978800,1008817002649,0), (32197500,248516567524,1), (32319000,1023748380649,0), (32319119,1047284422412,0), 
  (32931479,845150892737,1), (33048000,285845012524,0), (33169500,1061076825649,1), (33339719,1069681489412,0), (33679800,5615043274,0), (34506119,479358794912,0), 
  (34870500,57874866274,1), (35016419,490557328412,0), (35599500,397830347524,1), (35721000,95203311274,0), (37081800,154928823274,0), (37300500,472487237524,0), 
  (37422119,81410908037,0), (37567919,546549995912,0), (38034479,957136227737,1), (38272500,207188646274,1), (38588519,568947062912,1), (38782800,229585713274,0), 
  (39609119,591344129912,0), (39852000,584472572524,1), (39973500,281845536274,1), (40585979,1013128895237,1), (41140019,624939730412,0), (41334300,341571048274,1), 
  (42160619,647336797412,0), (42184800,378899493274,0), (42525000,393830871274,0), (42525119,193396243037,1), (43137479,1069121562737,1), (43254000,733786352524,1), 
  (43375500,431159316274,0), (43691519,680932397912,1), (43885800,453556383274,0), (44712119,703329464912,0), (44955000,808443242524,1), (45688979,47255380862,1), 
  (45805500,845771687524,1), (46243019,736925065412,0), (47263619,759322132412,0), (47506500,920428577524,0), (47628000,617801541274,1), (47628119,305381578037,0), 
  (48240479,103248048362,1), (48648719,327778645037,0), (48794519,792917732912,1), (49839300,714855498274,0), (50058000,1032413912524,0), (50179500,729786876274,1), 
  (50179619,361374245537,1), (50325419,826513333412,0), (50908500,1069742357524,0), (51540300,789512388274,1), (52366619,871307467412,0), (52609500,66540398149,1), 
  (52731000,841772211274,0), (52876919,882506000912,0), (53460000,103868843149,1), (53581500,879100656274,0), (54942300,938826168274,0), (55282500,953757546274,1), 
  (55282619,473359580537,1), (55894979,271226050862,0), (56449019,960895735412,0), (56643300,1013483058274,0), (57469619,983292802412,0), (57493800,1050811503274,0), 
  (57834119,529352248037,0), (57979919,994491335912,1), (58446479,327218718362,0), (59000519,1016888402912,0), (60264000,402496403149,1), (60385500,99869366899,0), 
  (60385619,585344915537,1), (60997979,383211385862,1), (61552019,1072881070412,1), (61746300,159594878899,0), (62596800,196923323899,1), (62815500,514481738149,0), 
  (62937119,641337583037,1), (63549479,439204053362,1), (63666000,551810183149,0), (63957719,663734650037,0), (65124119,73411955537,0), (65148300,308908658899,0), 
  (65367000,626467073149,1), (65488500,323840036899,0), (65488619,697330250537,1), (66655019,107007556037,0), (67675619,129404623037,0), (67918500,738452408149,1), 
  (68040000,435825371899,1), (68040119,753322918037,0), (68185919,140603156537,0), (68652479,551189388362,1), (68769000,775780853149,0), (70227119,185397290537,0), 
  (70470000,850437743149,1), (70591619,809315585537,1), (70737419,196595824037,1), (71320500,887766188149,0), (72802800,644864663899,0), (73143000,659796041899,0), 
  (73143119,865308253037,0), (73755479,663174723362,1), (74503800,719521553899,1), (75330119,297382625537,0), (75573000,1074408413149,0), (75694500,771781376899,0), 
  (75694619,921300920537,0), (75840419,308581159037,1), (76423500,33878008774,1), (76861019,330978226037,0), (77881619,353375293037,1), (77905800,868835333899,0), 
  (78124500,108534898774,1), (78246000,883766711899,0), (78391919,364573826537,0), (78858479,775160058362,0), (78975000,145863343774,1), (79096500,921095156899,1), 
  (79412519,386970893537,0), (79606800,943492223899,0), (80676000,220520233774,0), (80797619,1033286255537,1), (81648000,1033080491899,1), (81818219,1055683322537,0), 
  (83008800,14947154524,1), (83227500,332505568774,1), (83349000,29878532524,0), (83961479,887145393362,0), (84369719,33817140662,0), (84709800,89604044524,0), 
  (85779000,444490903774,1), (85900500,141863867524,1), (85900619,67412741162,1), (86046419,532551829037,0), (86629500,481819348774,0), (86751000,179192312524,1), 
  (86921219,89809808162,1), (88087619,577345963037,1), (88452000,253849202524,1), (88597919,588544496537,0), (89181000,593804683774,0), (91003500,365834537524,1), 
  (91615979,1055123395862,0), (91854000,403162982524,1), (92364300,425560049524,1), (93214800,462888494524,0), (93433500,780446908774,1), (93555119,235390743662,0), 
  (94167479,33257213987,0), (94284000,817775353774,0), (94721519,722926898537,0), (94915800,537545384524,0), (96106500,589805207524,1), (96106619,291383411162,0), 
  (96252419,756522499037,1), (96718979,89249881487,1), (96957000,627133652524,1), (97273019,778919566037,0), (98293619,801316633037,1), (98317800,686859164524,0), 
  (98536500,1004417578774,0), (98658000,701790542524,1), (98658119,347376078662,0), (99270479,145242548987,0), (99387000,1041746023774,1), (99678719,369773145662,0), 
  (100018800,761516054524,0), (100845119,857309300537,0), (100869300,798844499524,1), (101088000,38544064399,0), (101209619,403368746162,1), (101821979,201235216487,0), 
  (102230219,425765813162,1), (102376019,890904901037,0), (102570300,873501389524,0), (103396619,913301968037,1), (103639500,150529399399,1), (103761119,459361413662,1), 
  (103906919,924500501537,0), (104490000,187857844399,0), (105948119,969294635537,1), (106191000,262514734399,0), (106312500,1037746547524,1), (106312619,515354081162,1), 
  (106458419,980493169037,1), (106924979,313220551487,1), (107041500,299843179399,0), (108499619,1025287303037,0), (108742500,374500069399,1), (109009919,1036485836537,0), 
  (109476479,369213218987,0), (109593000,411828514399,0), (110224800,131598545149,1), (111415500,183858368149,1), (111415619,627339416162,1), (112027979,425205886487,1), 
  (112144500,523813849399,1), (112266000,221186813149,1), (112582019,37016721662,0), (112776300,243583880149,0), (113967119,683332083662,0), (114112919,70612322162,1), 
  (114817500,333172148149,1), (114987719,705729150662,0), (115133519,93009389162,1), (115327800,355569215149,1), (116154119,115406456162,0), (116178300,392897660149,0), 
  (116397000,710456074399,0), (116518619,739324751162,1), (117130979,537191221487,0), (117247500,747784519399,0), (117685019,149002056662,0), (118705619,171399123662,1), 
  (118729800,504882995149,0), (118948500,822441409399,0), (119070000,519814373149,0), (119799000,859769854399,0), (120090719,817714485662,0), (120430800,579539885149,1), 
  (121257119,227391791162,0), (121621500,631799708149,1), (121621619,851310086162,0), (122233979,649176556487,0), (122350500,971755189399,1), (122642219,873707153162,0), 
  (122982300,691525220149,0), (123808619,283384458662,1), (124051500,1046412079399,0), (124173000,743785043149,0), (124902000,5881675024,0), (125023500,781113488149,1), 
  (126360119,339377126162,1), (126603000,80538565024,1), (126724500,855770378149,1), (126724619,963295421162,0), (126870419,350575659662,0), (127336979,761161891487,1), 
  (127575000,893098823149,1), (128085300,915495890149,0), (128935800,952824335149,1), (129154500,192523900024,0), (129276119,1019288088662,0), (130442519,428965394162,0), 
  (131463119,451362461162,0), (131706000,304509235024,0), (131827500,1882198774,1), (131827619,1075280756162,0), (132556500,341837680024,0), (132848219,19818973787,1), 
  (134014619,507355128662,0), (134038800,98936155774,1), (134257500,416494570024,1), (134379119,53414574287,0), (134991479,929139893987,1), (135108000,453823015024,1), 
  (135399719,75811641287,1), (135739800,173593045774,1), (136566119,563347796162,1), (136809000,528479905024,1), (136930500,225852868774,0), (136930619,109407241787,0), 
  (137076419,574546329662,0), (138097019,596943396662,0), (138291300,285578380774,0), (139141800,322906825774,1), (139482000,337838203774,1), (139482119,165399909287,0), 
  (139627919,630538997162,0), (140094479,1041125228987,1), (140842800,397563715774,0), (141669119,675333131162,0), (141912000,752450575024,1), (142179419,686531664662,1), 
  (142645979,19259047112,0), (142762500,789779020024,1), (142884000,487151983774,1), (143054219,243789643787,0), (144463500,864435910024,0), (144585000,561808873774,1), 
  (144585119,277385244287,0), (144730919,742524332162,0), (145314000,901764355024,1), (145605719,299782311287,0), (147015000,976421245024,1), (147136619,333377911787,0), 
  (147748979,131244382112,1), (147987000,711122653774,0), (149688000,785779543774,1), (149688119,389370579287,1), (149833919,854509667162,0), (150300479,187237049612,0), 
  (150538500,823107988774,1), (150708719,411767646287,0), (150854519,876906734162,1), (151875119,899303801162,1), (152118000,122533065649,1), (152851979,243229717112,0), 
  (152968500,159861510649,0), (154426619,955296468662,0), (154450800,994818835774,1), (154669500,234518400649,0), (154791119,501355914287,1), (154936919,966495002162,1), 
  (155403479,299222384612,0), (155520000,271846845649,1), (155957519,988892069162,0), (157002300,28945321399,1), (157221000,346503735649,0), (157342500,43876699399,0), 
  (157342619,557348581787,0), (157488419,1022487669662,1), (157954979,355215052112,0), (158071500,383832180649,0), (159529619,1067281803662,0), (159894000,155862034399,0), 
  (160039919,621487787,0), (160623000,495817515649,0), (162324000,570474405649,1), (162445619,669333916787,0), (163057979,467200387112,1), (163174500,607802850649,1), 
  (163296000,305175814399,1), (163466219,691730983787,1), (163806300,327572881399,0), (164632619,101408289287,1), (164656800,364901326399,1), (164875500,682459740649,1), 
  (165609479,523193054612,1), (165847500,417161149399,1), (166357800,439558216399,0), (167184119,157400956787,0), (167548500,491818039399,1), (167548619,781319251787,0), 
  (168160979,579185722112,1), (168569219,803716318787,1), (168909300,551543551399,1), (169978500,906430410649,1), (170100000,603803374399,1), (170100119,837311919287,1), 
  (170712479,635178389612,0), (170829000,943758855649,1), (170950500,641131819399,0), (171266519,246989224787,1), (172287119,269386291787,1), (172651500,715788709399,0), 
  (172651619,893304586787,1), (173263979,691171057112,0), (174012300,775514221399,0), (174838619,325378959287,0), (175081500,52542231274,0), (175203000,827774044399,1), 
  (175203119,949297254287,0), (175815479,747163724612,1), (177633000,164527566274,1), (178605000,977087824399,1), (179965800,1036813336399,0), (180184500,276512901274,1), 
  (180306119,1061282589287,0), (180451919,448562827787,0), (180918479,859149059612,0), (181035000,313841346274,0), (181472519,470959894787,1), (182736000,388498236274,1), 
  (182857500,85871200024,1), (183003419,504555495287,0), (183469979,915141727112,1), (183586500,425826681274,0), (184218300,145596712024,0), (185044619,549349629287,0), 
  (185409000,197856535024,1), (185409119,95409074912,0), (186021479,971134394612,1), (186259500,235184980024,1), (186575519,582945229787,0), (186769800,257582047024,0), 
  (187596119,605342296787,1), (187620300,294910492024,0), (187839000,612468906274,0), (187960619,151401742412,0), (188689500,649797351274,1), (188811000,347170315024,0), 
  (188981219,173798809412,1), (189321300,369567382024,1), (190147619,661334964287,0), (190512000,421827205024,1), (190657919,672533497787,1), (191241000,761782686274,1), 
  (191678519,694930564787,1), (191872800,481552717024,1), (192699119,717327631787,0), (192723300,518881162024,0), (192942000,836439576274,0), (193063619,263387077412,0), 
  (193209419,728526165287,1), (193675979,61253547737,0), (193914000,571140985024,1), (195250619,773320299287,0), (195493500,948424911274,0), (195615000,645797875024,1), 
  (195615119,319379744912,0), (195760919,784518832787,1), (196227479,117246215237,0), (196344000,985753356274,1), (196465500,683126320024,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 1129097516401, [
  (1349460,85643050501,0), (1701119,3227884461113,0), (3436139,3019031811338,0), (4025819,580986640238,1), (4293119,648444472988,0), (4536119,709769775488,0), 
  (4853639,143186194463,0), (5386500,1692134895151,1), (6804119,1282139265488,0), (7298219,1406834047238,1), (9287460,1936511781751,1), (9956639,1431017546963,0), 
  (11890919,2565882264488,0), (12133800,2942015661901,1), (14231819,3156649345238,1), (14742119,51855932363,1), (15705900,1511403007276,0), (17860500,443187339526,1), 
  (19209960,2633309421751,0), (19845000,2522692796401,1), (20162639,773103703838,0), (23247000,1006224718276,0), (23417100,1092080141776,0), (27147960,1250601604876,0), 
  (27199919,3195799773863,0), (29767619,610227255488,0), (29994300,2256105485026,0), (33566400,825492830401,1), (34870619,1898058607988,0), (35721000,2990853710776,1), 
  (37405919,2537885930738,1), (37705500,1836782619526,1), (41107500,320314541401,0), (41277600,406169964901,1), (41708639,2977037310713,1), (42565619,606449972363,0), 
  (42808619,667775274863,1), (43126139,101191693838,0), (45008460,564691428001,0), (47401319,1826823492113,1), (47854800,1570195308151,0), (50673719,2652670899113,0), 
  (51426900,139582653526,1), (51914639,2319123467588,1), (53014619,9861431738,1), (53581500,2304943533901,1), (55566000,1150872442651,1), (57874619,1236367481738,0), 
  (59138100,2953836336151,1), (62868960,3112357799251,0), (62977619,2524198834238,1), (65472419,3153805273238,0), (65715300,884285131276,0), (67813319,510995805863,1), 
  (68080619,578453638613,1), (69287400,2687249024776,1), (70575419,1208060077613,1), (71442000,1619033357026,1), (73426500,464962265776,0), (73426619,1927610293613,1), 
  (76188719,2624674565363,0), (80729460,2426447622376,0), (87147900,2001338847901,0), (90651960,3123245262376,1), (91287000,3012628637026,0), (91287119,3201443479238,1), 
  (91604639,2634859898213,0), (93555119,540236421113,0), (94689000,1496160558901,0), (95290139,331383771338,0), (96147119,1194372981113,1), (96707639,689114702588,1), 
  (98589960,1740537445501,0), (98658119,1828067773613,0), (100982819,2414746500863,1), (101810639,1976946055088,1), (106353119,536459137988,0), (107163000,247213003276,0), 
  (108864119,1170153930488,0), (111456119,1824290490488,1), (112016639,1319032211963,0), (112549500,810250382026,1), (112719600,896105805526,1), (114461219,2582680064738,0), 
  (116450460,1054627268626,0), (119053919,508151733863,1), (119296800,2060131148776,0), (121662119,1166376647363,1), (121905119,1227701949863,1), (122868900,629518494151,0), 
  (124156919,1795983086363,0), (125023500,2794879374526,0), (126372960,1751424908626,1), (127008000,1640808283276,0), (127008119,2515533302363,0), (129770219,3212597574113,0), 
  (130410000,124340205151,1), (130580100,210195628651,0), (131827619,498241920488,0), (134310960,368717091751,0), (138665639,1577220623213,1), (144233460,1065514731751,1), 
  (144568919,480155400113,0), (144868500,954898106401,1), (148270500,2672006576401,0), (148440600,2757861999901,1), (148871639,919306780088,1), (152171460,2916383463001,0), 
  (152239619,2415990782363,1), (153974639,2207138132588,0), (154564319,3002669509613,0), (155017800,688310795026,1), (157836719,594940368488,0), (158589900,2491274688526,0), 
  (159077639,261392936963,1), (159934619,1124382146738,1), (160744500,1423059020776,0), (162093960,379604554876,0), (162729000,268987929526,1), (162939719,1882771720988,1), 
  (164180639,1549224289463,0), (164770319,2344755666488,0), (165037619,2412213499238,1), (166131000,1986096399526,0), (166301100,2071951823026,0), (167548619,3045908291738,1), 
  (168042719,3170603073488,0), (170140619,466468303613,1), (170701139,3194786573213,0), (172635419,1096074742613,0), (172878300,2400618151,1), (176450400,1805364511651,0), 
  (178605000,737148843901,1), (180589500,2816654300776,0), (180589619,3103456311113,0), (180907139,2536872730088,1), (183991500,1300186222651,0), (184161600,1386041646151,1), 
  (187892460,1544563109251,0), (190512119,2373996281738,0), (190738800,2550066989401,0), (192247139,2165143631963,0), (194310900,1119454334776,0), (196465500,51238667026,1), 
  (197814960,2241360749251,0), (198450000,2130744123901,0), (200718119,1716082438613,0), (201852000,614276045776,1), (202453139,1507229788838,1), (203310119,2370218998613,0), 
  (203553119,2431544301113,1), (207556139,2795061141338,0), (208599300,1864156812526,0), (211418219,1182863377238,0), (212659139,849315945713,0), (213759119,1773630457988,0), 
  (214076639,1207046876963,0), (214326000,2598905038276,1), (215675460,1555450572376,0), (216521219,2470694729738,1), (217762139,2137147298213,1), (218619119,3000136507988,0), 
  (218862119,3061461810488,1), (219712500,3161942417026,0), (219882600,14221292401,0), (223454819,986933479613,0), (223613460,172742755501,1), (226216919,1683997751363,0), 
  (226459800,1178246635651,1), (229068119,2403547967363,0), (231319919,2971829103863,0), (232186500,1912994861401,1), (233535960,869540395501,0), (233660819,329019636488,1), 
  (233928119,396477469238,1), (234171000,758923770151,1), (234171119,457802771738,0), (236422919,1026083908238,1), (236933219,1154867043488,1), (237573000,2476032240151,1), 
  (237743100,2561887663651,1), (238990619,1674087937988,0), (239031119,1684308821738,1), (241473960,2720409126751,0), (241525919,2313915260738,1), (244093619,2961919290488,1), 
  (245828639,2753066640713,0), (247892400,2295300352276,1), (249196619,1016174094863,1), (250047000,1227084684526,0), (251396460,183630218626,0), (251731919,1656001417613,1), 
  (252031500,73013593276,1), (254299619,2304005447363,1), (255433500,1790122063276,1), (255603600,1875977486776,1), (256034639,2095152797588,1), (257134619,3019467309863,0), 
  (259334460,2034498949876,0), (261994619,1012396811738,1), (262180800,3040002830026,0), (262237619,1073722114238,0), (266240639,1437238954463,0), (267097619,2300228164238,0), 
  (267340619,2361553466738,1), (267907500,541174507651,0), (269256960,2731296589876,0), (269892000,2620679964526,1), (270102719,3058617738488,0), (271933319,287025135863,0), 
  (272443619,415808271113,1), (272761139,3082801238213,0), (273294000,1104211886401,1), (273464100,1190067309901,1), (275205719,1112872542863,1), (277194960,1348588773001,1), 
  (277864139,1137056042588,0), (279798419,2271920760113,0), (280041300,2354092653151,0), (280308719,2400703895363,0), (284901419,326175564488,0), (285768000,3088840878901,1), 
  (287117460,2045386413001,1), (287242319,916942645238,0), (287752500,1934769787651,1), (287752619,1045725780488,0), (291154500,418301709526,0), (291324600,504157133026,1), 
  (292572119,2262010946738,1), (295055460,662678596126,1), (297675119,316265751113,0), (297901800,1668182476276,1), (299410139,107413101338,1), (304513139,1395244453838,0), 
  (305613000,1248859610776,0), (307881119,2891928456113,0), (309015000,2965968080776,0), (309185100,3051823504276,0), (310473119,312488467988,1), (310716119,373813770488,0), 
  (311033639,3040806737588,0), (315576119,1600319820488,0), (315762300,982272299401,1), (315819119,1661645122988,0), (318581219,2358709394738,1), (319334400,2785236192901,0), 
  (320922119,2949476475488,1), (321489000,1717020525151,0), (325782119,942405977363,0), (326025119,1003731279863,1), (326342639,437147698838,1), (326875500,2280057903901,1), 
  (327045600,2365913327401,1), (328787219,1700795551613,1), (330776460,2524434790501,0), (330885119,2230237329863,1), (333622800,296362122526,0), (335720819,217034301488,1), 
  (335988119,284492134238,0), (336231119,345817436738,0), (337194900,2099326016026,1), (338993219,1042881708488,1), (340698960,3221232430501,0), (341334000,3110615805151,0), 
  (344736000,1594147727026,0), (346153619,2849933955488,1), (346194119,2860154839238,1), (348636960,1838524613626,0), (351256619,904188759863,0), (355055400,1413415839151,0), 
  (356359619,2192020112363,1), (358094639,1983167462588,0), (358559460,2535322253626,1), (359194500,2424705628276,1), (359194619,2907481974863,0), (359512139,2340898393838,0), 
  (362596500,908237550151,1), (364615139,395153198213,0), (366565619,1534106269238,1), (369343800,2158118316901,0), (369400619,2249568131738,1), (372162719,2946632403488,1), 
  (372915900,727505662276,0), (373403639,2613084971963,1), (374821139,2970815903213,1), (375070500,2892866542651,0), (376771619,876192426113,0), (377265719,1000887207863,0), 
  (378506639,667339776338,1), (379096319,1462871153363,0), (379363619,1530328986113,0), (379606619,1591654288613,1), (379924139,1025070707588,1), (380627100,308182796776,1), 
  (382368719,2288718560363,1), (384357960,466704259876,0), (385027139,2312902060088,1), (387204300,1472208140026,1), (389302319,804957310238,1), (390776400,41595485401,1), 
  (392064419,1502021581988,0), (392574719,1630804717238,0), (394280460,1163501899876,0), (394915500,1052885274526,1), (397167419,2789852934488,1), (399775619,214501299863,1), 
  (402218460,3014370631126,1), (402270419,844107738863,1), (405064800,786297963151,1), (406573139,1283259118838,0), (411676139,2571090471338,0), (412476419,186193895738,0), 
  (416178000,2084083567651,1), (416348100,2169938991151,0), (416779139,625345275713,0), (417636119,1488334485488,1), (417879119,1549659787988,0), (418196639,983076206963,1), 
  (420078960,2328460454251,0), (421882139,1913176628213,0), (423299639,2270907559463,1), (425744219,300978864113,0), (426497400,1903351679776,0), (426985139,3201007980713,1), 
  (427574819,762962809613,0), (427842119,830420642363,1), (428402639,325162363838,1), (430001460,3025258094251,0), (432088139,1255262785088,1), (432677819,2050794162113,0), 
  (432945119,2118251994863,0), (433188119,2179577297363,1), (433505639,1612993716338,0), (434038500,1398173390776,1), (434208600,1484028814276,0), (435456119,2751946787363,0), 
  (435950219,2876641569113,1), (437780819,105048966488,1), (437939460,1642550277376,0), (438048119,172506799238,1), (440785800,2648054157526,0), (442883819,1392880318988,1), 
  (443151119,1460338151738,0), (443394119,1521663454238,0), (444357900,1217441502901,0), (446512500,149225835151,1), (447861960,2339347917376,1), (447986819,2680711671488,1), 
  (448254119,2748169504238,1), (448497000,2228731292026,0), (448497119,2809494806738,1), (448814639,2242911225713,0), (450748919,144199395113,1), (451259219,272982530363,1), 
  (451899000,712263213901,0), (452069100,798118637401,0), (453357119,802424308613,1), (458646300,1962143980651,1), (460154639,1871182127588,1), (462218400,531531326026,0), 
  (465257639,3159013480088,0), (465722460,1653437740501,0), (466057919,774116904488,1), (466357500,1542821115151,0), (466357619,849751444238,1), (468625619,1422120934238,1), 
  (469759500,26353037026,0), (471217619,2076257494238,0), (476053319,63054465863,1), (476506800,1276233803776,0), (479325719,888901872863,0), (480078900,3079197697276,0), 
  (480566639,555354441338,0), (481156319,1350885818363,1), (481423619,1418343651113,0), (481666619,1479668953613,1), (481984139,913085372588,0), (482233500,2010982029526,0), 
  (486259319,2638717170863,1), (486526619,2706175003613,0), (487620000,2574019408276,1), (487790100,2659874831776,1), (489037619,106293247988,0), (491520960,2818396294876,1), 
  (491629619,760429807988,1), (494124419,1390036246988,1), (494367300,590323626901,0), (494634719,1518819382238,1), (496465319,1980803327738,0), (496732619,2048261160488,1), 
  (499227419,2677867599488,0), (499737719,2806650734738,0), (500094000,1325071852651,0), (501443460,281617386751,1), (501835619,102515964863,1), (502078500,171000761401,0), 
  (502078619,163841267363,0), (504840719,860905539113,1), (505480500,1888109231401,0), (505650600,1973964654901,1), (506898119,1380126433613,1), (509433419,2019953756363,1), 
  (513736139,2459105136338,1), (517104119,722212590488,0), (518839139,513359940713,0), (519303960,2829283758001,1), (519639419,1362039913238,0), (519939000,2718667132651,1), 
  (519939119,1437674452988,1), (520256639,871090871963,0), (522207119,2010043942988,1), (523341000,1202199054526,1), (524799119,2664180502988,1), (527241960,1446575941126,0), 
  (527310119,64298747363,1), (529045139,3089022645713,0), (529634819,650977474613,0), (529902119,718435307363,1), (530088300,2452079821276,0), (530462639,213177028838,0), 
  (532907219,1476824881613,1), (533660400,1021467166651,1), (535005119,2006266659863,0), (535248119,2067591962363,1), (535565639,1501008381338,1), (535815000,3186828047026,0), 
  (537164460,2143373581126,0), (540108119,60521464238,0), (540351119,121846766738,0), (541201500,516288877651,1), (542619119,694216256738,0), (543113219,818911038488,1), 
  (545102460,760665764251,1), (545771639,843094538213,1), (548216219,2106742390988,1), (552808919,32214060113,0), (553675500,2500917870151,1), (555024960,1457463404251,1), 
  (555149819,622981140863,0), (555417119,690438973613,1), (555660000,1346846778901,0), (555977639,185180695088,0), (558422219,1448828547863,1), (559062000,3063955248901,0), 
  (559232100,3149810672401,1), (560479619,1968049442363,1), (560520119,1978270326113,0), (562962960,74755587376,1), (563014919,2607876765113,1), (565582619,22304246738,1), 
  (565809300,1080259467526,0), (567317639,3047028145088,0), (569381400,2883223361026,1), (571536000,1815007693276,1), (572420639,1101282949463,1), (572885460,771553227376,0), 
  (573220919,1949962921988,1), (573520500,660936602026,0), (573838139,1459013880713,1), (575788619,2597966951738,0), (576922500,2378045072026,0), (580823460,2622421958626,1), 
  (582626639,443369106338,0), (583483619,1306358316113,1), (583669800,394349290651,0), (586488719,2064747890363,0), (587241900,2197313184151,0), (587729639,1731200458838,1), 
  (588586619,2594189668613,0), (589396500,1129097516401,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1521881954224, [
  (3163860,921640558624,1), (3288600,1152952489474,0), (3588300,322883413099,0), (3855719,1637473919012,0), (6804119,59724977012,1), (7371000,2256008039224,0), 
  (7518539,722118233537,1), (8691300,84914576224,0), (9711900,1977466737724,1), (11963819,532240876637,0), (13494600,677014815724,1), (14175119,2582505718262,0), 
  (14503860,2548538619874,1), (14814900,1739497900849,0), (15309000,807975443599,0), (15456539,2692749059162,1), (17577000,1780070365474,1), (18897300,2842553450599,0), 
  (20412000,570006606724,0), (21716219,2029422591512,1), (22680000,1542101528599,0), (22680119,767410080137,1), (22923000,606890665474,1), (23700600,201077141974,1), 
  (25379039,1114066906037,1), (25515000,332037769849,1), (28026000,368921828599,1), (30618000,94068932974,0), (32035619,2974454390762,0), (33129000,130952991724,0), 
  (33317039,3084697731662,0), (34915860,1596663272374,0), (35721000,3089676644224,0), (36333360,991631392999,1), (38232000,3126560702974,1), (40540619,1159358752637,0), 
  (42525119,843622322012,1), (42881400,2047457572099,1), (43335000,2888591866099,0), (45121860,1120725598624,0), (45643500,2088030036724,0), (46539360,515693719249,0), 
  (47684819,1316138221637,0), (49896119,132826515137,0), (50224860,882756761749,0), (51177539,243069856037,1), (56745360,39756045499,1), (57437219,2813319936512,1), 
  (58401119,1551307425137,0), (60385619,1235570994512,1), (61100039,1897964251037,0), (62272800,2436606611224,1), (64581419,2970099405512,1), (65545319,1708086894137,0), 
  (66298500,200943826099,0), (67375800,2198637774349,0), (67756619,524775187637,1), (68396400,857613387724,1), (68890500,3159667478599,0), (69038039,635018528537,1), 
  (71158500,898185852349,0), (75297719,3205268609012,1), (76261619,1943256097637,0), (76504500,2958582700474,0), (78960539,2289912923537,1), (82441919,128471529887,0), 
  (83394360,952747596124,1), (83405819,2100035566637,1), (84811860,347715716749,0), (85617119,916723860137,0), (86710500,2482645026724,1), (88497360,714778759249,1), 
  (89302500,2207792131099,0), (89914860,109746879874,0), (91813500,2244676189849,1), (93158219,363640733387,1), (94122000,1444114360474,1), (94122119,2335204770137,1), 
  (96106619,2019468339512,0), (96821039,2681861596037,0), (96916500,2006707352974,1), (99225000,1206145523599,0), (100302419,520420202387,0), (100545300,2268628608724,0), 
  (103477619,1308672532637,0), (103806360,872248624,0), (104759039,1418915873537,1), (105223860,2629416917374,1), (105348600,2860728848224,1), (107163000,2991689476099,0), 
  (109431000,730207849849,1), (110326860,2391448080499,0), (110451600,2622760011349,1), (111018719,755589405887,0), (113967119,2411417012012,1), (114681539,3073810268537,0), 
  (115854300,1554722098099,1), (116874900,213697711474,0), (118162919,912368874887,1), (119126819,2883932911637,1), (119880000,2552635861099,1), (120657600,2146822337599,0), 
  (121666860,784769593624,0), (122619539,1810864546037,1), (124983000,2314667024224,1), (125760600,1908853500724,1), (126060300,1078784424349,1), (128879219,1147538078387,1), 
  (129843000,3011909050474,0), (129843119,3119102115137,0), (130863600,1670884663849,1), (131872860,308831919874,1), (132542039,232182392912,1), (136975860,70863082999,0), 
  (136987319,42305036012,1), (138393360,2699407751749,1), (139198619,2092569877637,1), (140292000,1600760513599,0), (143496360,2461438914874,1), (145395000,1362791676724,1), 
  (146739719,1539486750887,0), (147181860,2828501957374,0), (147703619,277474239512,1), (150044400,283688545849,1), (152806500,324261010474,1), (153883919,1696266219887,0), 
  (154126800,1386744095599,0), (154847819,434253708512,1), (155601000,886854002974,1), (157059119,2484518550137,0), (158340539,2594761891037,0), (158805360,1747532404249,1), 
  (159229800,1148775258724,0), (160250400,3041327420224,0), (163012500,3081899884849,1), (164332800,910806421849,1), (164600219,1931435423387,0), (165847500,1871836126099,1), 
  (167548619,353686481387,1), (168263039,1016079737912,1), (169435800,672837584974,1), (171744419,2088214892387,1), (174919619,2876467222637,1), (175559400,2327420909599,1), 
  (176201039,2986710563537,1), (181156500,1157929615474,1), (183424619,1061371584512,0), (184445100,789000150724,1), (185409119,745635153887,1), (185454360,2660523954874,0), 
  (186123539,1408028410412,1), (191362500,681991941724,0), (191974860,1817523238624,1), (192780119,34839347012,1), (194061539,145082687912,0), (197077860,1579554401749,0), 
  (201285119,1453320257012,0), (203625900,2635380580849,1), (203984039,1799977082912,1), (205866360,1708648607374,0), (207283860,1103616727999,1), (207465419,2872112237387,1), 
  (207708300,504859582474,0), (208429319,1610099726012,0), (209182500,4969489849,1), (210640619,426788019512,0), (211922039,537031360412,1), (217489860,627679054249,1), 
  (218181719,3107281440887,0), (221130119,1529532498887,0), (221697000,1962046534849,1), (221844539,2191925755412,0), (222717600,621022148224,0), (224037900,1683505233349,0), 
  (226800000,1724077697974,1), (227820600,383053311349,0), (228120300,2786560783099,1), (228501119,818736692012,1), (229140900,1445536396474,0), (231903000,1486108861099,1), 
  (233223300,2548591946224,1), (234738000,276045102349,0), (236042219,265653565262,0), (237006000,1248140024224,1), (237006119,2237217602012,1), (238990619,1921481171387,0), 
  (239035860,1778639441749,0), (239841000,38076265474,0), (242352000,74960324224,0), (243186419,422433034262,1), (244138860,1540670604874,0), (244150319,2393997071012,1), 
  (244944000,3033683976724,1), (245556360,935638725499,1), (246361619,1210685364512,0), (247455000,3070568035474,1), (249241860,1302701767999,1), (250659360,697669888624,1), 
  (252558000,2832599198599,1), (253902719,657602237762,1), (254344860,1064732931124,0), (254866500,2032037369224,1), (254866619,2629166274512,0), (256851119,2313429843887,1), 
  (257207400,1753496067724,0), (257565539,2975823100412,1), (257661000,2594630361724,1), (262010819,2785945743512,0), (262764000,2356661524849,0), (264222119,1602634037012,0), 
  (265968360,3217339926124,1), (266392800,2618582780599,0), (267907500,346035936724,1), (270175500,1318130858599,1), (271071360,2979371089249,1), (271196100,3210683020099,1), 
  (271763219,1049550910262,1), (272516400,1039589557099,0), (274711619,2705378516387,1), (275426039,134195224787,1), (276299100,2972714183224,1), (276598800,2142645106849,1), 
  (279871319,3177894416012,0), (281402100,2734745346349,0), (282082619,1994582709512,0), (282722400,563651883349,1), (283364039,2104826050412,0), (285727500,2902590032974,0), 
  (286804800,1666707433099,1), (288319500,2627737137349,1), (289623719,1441499582762,0), (290587619,179487071387,0), (292617360,896754928624,0), (293286539,526143897287,0), 
  (295933500,2426652359224,1), (296767919,1598279051762,1), (298525500,2151799463599,1), (299137860,53754212374,0), (301036500,2188683522349,1), (301224539,2496774722912,1), 
  (303628500,1913830626724,1), (304240860,3049361923624,1), (306139500,1950714685474,1), (307484219,1833448255262,0), (308448000,1150152856099,1), (308448119,571435743887,0), 
  (309343860,2811393086749,0), (310432619,255699313262,0), (310788900,871611554599,1), (311147039,918092569787,1), (314628419,1990227724262,1), (314871300,1974667104349,0), 
  (315592319,728215212887,1), (317803619,2778480054512,1), (319085039,2888723395412,1), (319674600,2566767343849,0), (320994900,395673880849,1), (323757000,436246345474,1), 
  (324777600,2328798506974,1), (325344719,2225396927762,1), (328293119,647647985762,0), (328860000,198277508599,1), (331200900,3153312755224,1), (332488919,2382176396762,1), 
  (333452819,1120163885387,0), (335664119,3170428727012,1), (336303900,2915343918349,0), (340386300,784822919974,1), (341901000,1745852624224,1), (343205219,2617345600262,1), 
  (344169119,1355333088887,1), (346868039,1701989914787,0), (347004000,1507883787349,1), (350349419,2774125069262,1), (351301860,3010478126749,0), (353524619,328800851387,0), 
  (354618000,1306799009224,1), (354806039,439044192287,0), (362029500,268268342974,1), (362029619,1747281761387,1), (362925360,1929508573624,0), (364014119,1431545330762,0), 
  (364728539,2093938587287,0), (366610860,2296571616124,0), (367132500,30299506099,0), (368028360,1691539736749,0), (368209919,3166073741762,1), (368452800,1092782591224,0), 
  (369927000,592892498599,0), (371385119,720749523887,0), (377338500,2787938380474,1), (378234360,1215602062999,1), (378926219,167666397137,0), (379679400,2509397078974,1), 
  (380173500,1577874621724,0), (381874619,1823494003262,0), (382441500,2549969543599,1), (383761800,378876080599,1), (384782400,2271428242099,1), (386070419,324445866137,1), 
  (387034319,2296009902887,1), (387544500,2312000706724,0), (387787500,1376789843599,1), (390527039,1222941537287,0), (393967800,3136514954974,0), (395482500,863968111099,0), 
  (396786719,559615069637,0), (397993500,900852169849,0), (399735119,2215442675762,1), (400449539,2877835932287,0), (403096500,662883332974,0), (403930919,716394538637,0), 
  (405688500,388030437349,1), (407106119,1504646868887,0), (408199500,424914496099,1), (409986360,1890624776749,1), (413302500,186945659224,0), (415611000,2619960377974,1), 
  (415611119,2923127778887,0), (417595619,2607391348262,0), (418310039,36208056662,1), (420192360,1414687102999,0), (420714000,2381991541099,0), (421609860,809655223624,1), 
  (423508500,2944584533599,1), (424966619,1896595541387,1), (425295360,1176718266124,1), (426248039,2006838882287,1), (426712860,571686386749,1), (427137300,3206505789349,0), 
  (428157900,1865481402724,1), (428652000,933958945474,0), (430920000,1906053867349,1), (431815860,333717549874,0), (431940600,565029480724,0), (433260900,1627512565849,1), 
  (433471619,81499903262,0), (433755000,695990108599,0), (436023000,1668085030474,1), (436170539,428156729162,1), (438363900,1389543728974,0), (439651919,1500291883637,0), 
  (440615819,238279372262,1), (441369000,494905330474,0), (442827119,2288544213887,0), (443155860,1960615611124,1), (443961000,220052434849,0), (444108539,2398787554787,0), 
  (447549300,2254630441849,0), (450368219,1735461087137,0), (451332119,473448575762,1), (451575000,18967656724,1), (452352600,2846730681349,0), (453316619,157712145137,0), 
  (454031039,820105401662,0), (457512419,1892240556137,1), (458464860,1246709100499,1), (458476319,630228044762,0), (459270000,2739722472349,1), (460687619,2680492886387,1), 
  (461781000,2776606531099,1), (464373000,2501753635474,1), (468228719,2127409759637,0), (469192500,1738075864849,0), (469192619,865397248262,0), (470088360,165739547374,1), 
  (471177119,549660817637,0), (471533400,1459534563349,1), (471987000,2300668857349,0), (475191360,3161347258624,1), (475372919,2284189228637,0), (475615800,2562590113099,0), 
  (476336819,1022176717262,1), (477090000,2062700020474,0), (478548119,3072441558887,0), (479829539,3182684899787,0), (481739400,983596889599,1), (482233500,52074432349,0), 
  (485397360,2685409584874,0), (485522100,2916721515724,1), (486089219,2519358432137,0), (489037619,941609490137,0), (489752039,1604002746662,0), (490924800,1848683602474,0), 
  (491945400,507659215849,1), (493233419,2676137901137,0), (494197319,1414125389762,1), (495728100,2440783841974,1), (496027800,1610714765599,0), (496408619,230813683262,1), 
  (496737360,1078731097999,0), (497048400,269690378974,1), (497690039,341057024162,1), (499810500,310262843599,0), (500053500,2608628528599,1), (501130800,1372745928724,0), 
  (504913619,1649294593262,1), (506943360,602793424249,0), (507612539,1995951419162,0), (510259500,2132690854849,0), (511093919,3068086573637,1), (512046360,364824587374,1), 
  (514269119,622762355762,0), (515362500,1894722017974,1), (515550539,733005696662,0), (517149360,126855750499,0), (517954500,1619869122349,0), (518566860,2755400419249,0), 
  (520465500,1656753181099,1), (522252360,3122463461749,1), (522774000,856191351724,0), (522774119,2041243265762,1), (523669860,2517431582374,0), (524758619,1725506835137,0), 
  (525114900,577650050224,1), (525473039,2387900091662,0), (528772860,2279462745499,1), (529918319,2198022734762,1), (530671500,1180815507349,1), (532129619,1014711028262,1), 
  (532458360,2646525787999,0), (533411039,1124954369162,1), (533875860,2041493908624,0), (534000600,2272805839474,0), (535320900,101712376474,1), (538083000,142284841099,1), 
  (539403300,1204767926224,1), (539670719,461627901512,0), (540634619,2433191938262,0), (542619119,2117455507637,0), (543186000,3137892552349,1), (543333539,2779848764162,1), 
  (544506300,966799089349,1), (547778819,2589971407262,1), (548289000,2899923715474,0), (548532000,1964712852349,0), (549309600,1558899328849,1), (549609300,728830252474,0), 
  (549990119,1406659700762,0), (551124000,1689859956724,1), (551271539,1516903041662,0), (553392000,2661954878599,1), (553635000,1726744015474,0), (554412600,1320930491974,0), 
  (554712300,490861415599,0), (556227000,1451891119849,0), (557531219,853576574012,0), (558495000,2423986041724,1), (558495119,2825140610762,1), (558738000,1488775178599,1), 
  (559515600,1082961655099,0), (561194039,3171797436662,1), (561330000,1213922282974,0), (564675419,1010356043012,1), (565639319,2981920079762,0), (568944000,1012837504849,1), 
  (569132039,1908851714162,0), (571536000,737984609224,1), (572148360,1873515906124,0), (575391719,1245525246512,1), (576355619,3217089283262,1), (577251360,1635547069249,0), 
  (578340119,2901352852637,1), (580936860,2002610111749,1), (582535919,1402304715512,1), (583499819,140292204137,0), (585711119,2190557045762,0), (587457360,1159609395499,1), 
  (587582100,1390921326349,0), (589396500,1521881954224,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 1426602279499, [
  (432119,12258865382462,1), (472619,9228817736837,0), (750600,7749166902874,0), (850619,4301981447462,0), (1282619,4676524991837,0), (1598940,7667171714599,1), 
  (1701119,10731806098712,0), (2133119,11106349643087,0), (2173500,3152005959499,0), (2173619,8076301997462,0), (2551619,3149465708087,1), (2889119,1252677064337,0), 
  (2983619,3524009252462,1), (3024119,493961606837,1), (3402119,9579290359337,0), (3704400,1077477628624,0), (3739619,7682501715587,0), (3834119,9953833903712,0), 
  (4077000,12582993150124,1), (4252500,9676188624499,1), (4252619,1996949968712,0), (4590119,100161324962,0), (5003100,1986588205999,1), (5440619,6529985976212,0), 
  (5851440,1904593017724,0), (5853600,834072466624,1), (6291119,12959810627462,0), (6701940,752077278349,1), (6804119,7274258880587,0), (7141619,5377470236837,1), 
  (7276500,10249076565124,0), (7363440,9197119508974,1), (7654500,5066125666999,0), (7724700,12310702881874,0), (8213940,8044603769599,1), (8329500,6820414453249,0), 
  (9166619,8008903416212,1), (9255600,10236174550999,0), (10206119,4969227401837,1), (10954440,9001663623349,0), (11056619,11399052053087,0), (11907000,13315712011999,1), 
  (12568619,5703871937462,0), (12582000,1057835756374,0), (12757619,10246536313712,1), (12827700,5395608445624,0), (13608119,2664195923087,0), (15206940,3239084926474,0), 
  (16229700,785545488124,1), (17482619,11715825384962,0), (17860500,5248101836374,0), (18292619,7163532639962,0), (18333119,4133484994337,1), (18611100,11570666459749,1), 
  (18711119,13218813746837,1), (19183619,10563309645587,0), (19899119,3739684712462,0), (19993619,6011016900587,1), (20034119,2980969254962,0), (20309940,10336155532099,0), 
  (20749619,10169509363712,0), (20844119,12440841551837,1), (20884500,5820989776999,1), (20884619,9410793906212,0), (20971440,4769032720849,0), (21262500,638038878874,1), 
  (21564900,4898977185499,1), (21937500,2392327665124,0), (22585619,8258278166837,0), (23301119,1434653233712,0), (23395619,3705985421837,1), (23711940,5726092574599,0), 
  (24246119,10135810073087,0), (24286500,1210926819499,0), (24562440,4573576835224,1), (24664619,2178926138087,0), (25002119,282137494337,0), (25515000,8887625223874,0), 
  (25585200,2120037396874,1), (26074440,11866103326474,0), (26176619,10495911064337,1), (26190000,10641914010124,0), (26667900,11996047791124,1), (27553619,5559446406212,0), 
  (28066619,13886059701212,1), (28728119,1761054934337,1), (29578619,8190879585587,1), (29767500,3125046526999,1), (29767619,12733543961837,1), (29837700,10369623741874,0), 
  (30069900,7385984833624,0), (30326940,6103524629599,0), (30618000,1972530787624,0), (30618119,5151203571212,0), (30920400,6233469094249,1), (31177440,4951008890224,1), 
  (31293000,3726819573874,0), (32219100,7142579671624,0), (32791500,3697934467624,0), (32791619,1343183730587,0), (33642119,7773008381837,0), (34090200,4607045044999,1), 
  (34492619,190667991212,0), (34695000,13128921658249,1), (34870500,10222117132624,1), (34940700,3454529305624,1), (35343119,6620492642462,1), (36193619,13050317293712,1), 
  (36909119,6226692360587,1), (37003619,8498024548712,0), (37319940,1298005786474,1), (37422119,541140613712,1), (37759619,12656517011837,0), (37854119,915684158087,0), 
  (38170440,145490047099,1), (38610119,5074176621212,1), (38704619,7345508809337,0), (39123000,4459538435749,1), (39123119,13400789916212,0), (39193200,11704115650624,0), 
  (39425400,8720476742374,0), (39460619,11504001272462,0), (39555119,13775333460587,0), (39595619,10745285814962,1), (39682440,7438016538349,1), (39798000,6213827221999,1), 
  (39973500,3307022696374,1), (40405619,6192993069962,1), (40648500,5061311482624,0), (41161619,10351485533087,1), (41674619,4665933786212,0), (42997500,3879910636999,1), 
  (43445700,5941536953749,0), (43713119,1616629403087,1), (43934940,1675437841474,1), (44050500,451248525124,1), (44887619,11830402973087,1), (44901000,13310897827624,1), 
  (44976600,3867008622874,1), (45414119,464113663712,0), (45927119,8790726958712,1), (46399500,13282012721374,0), (46675440,2632497695224,1), (47628000,6946546083874,1), 
  (47628119,7638211219337,1), (47930400,11207484390499,0), (48187440,9925024186474,1), (48303000,8700834870124,1), (48478619,55870828712,1), (48548700,13038607559374,1), 
  (48780900,10054968651124,0), (50079600,10964079228499,0), (50652119,10260016029962,0), (51502500,6366918285124,0), (51950700,8428544601874,1), (52555500,2938256173249,0), 
  (52731000,31451647624,0), (53406000,1785740433874,1), (54013619,10985032196837,1), (54054119,7954984551212,0), (54432119,3028148261837,1), (54769619,1131359618087,1), 
  (55180440,5119505343349,0), (55282619,9457972913087,0), (55714619,9832516457462,0), (55755119,6802468811837,0), (56030940,3966989603974,0), (56565119,2250176066837,1), 
  (56605500,13463988890749,1), (56605619,13232293463087,0), (56983619,8305457173712,0), (57415619,8680000718087,1), (57456119,5649953072462,0), (57542940,11259516095224,0), 
  (57658500,10035326778874,1), (58171619,12838493181212,0), (58306619,12079777723712,1), (59022119,5256152790587,0), (59116619,7527484978712,1), (59432940,13369091688349,1), 
  (59435100,12298571137249,0), (60385619,6000425694962,1), (60944940,6649453137724,0), (61236000,2518459295749,0), (61306200,9763036510624,1), (61795440,5496937398349,0), 
  (61911000,4272748081999,0), (62388900,5626881862999,0), (62837100,7688508179749,0), (63274619,9380945963087,1), (63787619,3695394216212,1), (64260000,3091347236374,1), 
  (64638119,10125218867462,1), (65299619,12012379142462,0), (66047940,13746523743349,0), (66409200,2847942074374,0), (66641400,13876468207999,0), (67189619,1390362737462,0), 
  (67851119,3277523012462,1), (67940100,773413743499,1), (68040119,7820187388712,0), (68512619,5164683287462,0), (68788440,691418555224,1), (69363119,11594507938712,0), 
  (69811200,12250044158749,1), (70416000,6759755730124,1), (70591500,3852951204499,0), (70893900,8113889511124,1), (71064119,10441992199337,0), (71266500,5607239990749,1), 
  (71442000,2700435465124,1), (71874119,5889699454337,1), (72630119,10048191917462,0), (73143119,4362640170587,1), (73575119,4737183714962,1), (73615500,4425839145124,0), 
  (73615619,1707136069337,1), (74425619,11167008366212,1), (74466000,3273323405749,1), (74466119,8136960720587,1), (74552940,2221366349599,1), (74844000,12102537549499,0), 
  (74844119,3210124431212,1), (75276119,3584667975587,0), (75519000,13856826335749,1), (76126619,10014492626837,1), (76882619,160820048087,1), (77295600,2107905652249,0), 
  (77395619,8487433343087,0), (77827619,8861976887462,1), (77868000,12675425490124,1), (78143940,2025910463974,0), (78805440,10470952694599,1), (79166700,13584536067499,1), 
  (79434119,5438128959962,0), (79771500,8094247638874,0), (80608619,1639737488087,1), (81135119,4285613220587,0), (82498619,5029886124962,0), (83160119,6917046399962,1), 
  (83349000,577380155749,0), (83419200,7821957370624,1), (83651400,4838318462374,1), (85050119,10307195036837,0), (85900619,2724854646212,0), (87223500,14009917398874,0), 
  (87223619,6499175196212,1), (87671700,2059378673749,0), (88276500,10581255286999,0), (88522200,906862934374,0), (89127000,9428739547624,1), (89775119,11776484108087,1), 
  (90153119,6849647818712,0), (90490619,4952859174962,0), (90625619,4194143717462,0), (91341119,11382683826212,1), (91435619,13654016014337,1), (91476119,10623968368712,1), 
  (92286119,6071675623712,0), (92326500,7094822962624,1), (92326619,3041627978087,0), (93006900,6172810371124,1), (93136619,12501500274962,1), (93177119,9471452629337,0), 
  (93263940,4890350167099,1), (93379500,3666160850749,0), (93555119,4544616339962,1), (94027619,1889112238712,1), (94230000,2513645111374,0), (94305600,7081920948499,0), 
  (94743119,9077652347462,0), (94837619,11348984535587,1), (95153940,6999925760224,1), (95593619,1495311956837,0), (96004440,5847410020849,0), (96444119,7925136608087,1), 
  (96579000,1332244265749,0), (96665940,280287209599,1), (96957000,10161458409499,1), (97027200,3393870582499,1), (97259400,410231674249,1), (97294619,342796217462,0), 
  (97516440,13139936512099,0), (97632000,11915747195749,0), (98482500,10763231456374,0), (99319619,2974229396837,0), (99508619,7516893773087,1), (99981000,10734346350124,0), 
  (100170119,9404054048087,1), (101020619,1821713657462,1), (101209619,6364378033712,1), (101279700,11643456927499,0), (101768940,7377357815224,1), (101871119,8251538308712,1), 
  (102060000,3246363973249,0), (102130200,10490941188124,0), (102362400,7507302279874,1), (102735000,5000652759499,1), (102910619,5211862294337,1), (103661100,8416412857249,0), 
  (104509440,8334417668974,0), (105084000,3819251913874,1), (105532200,5880878230624,0), (105934619,7833667104962,0), (106312500,11495950318249,1), (106382700,4728362491249,1), 
  (106785119,251326714337,0), (106987500,13250239104499,0), (107595119,9711199011212,0), (107635619,6681151365587,0), (108013619,1754315076212,0), (108351119,13869691474337,1), 
  (108761940,2571838972099,0), (109336500,12068838258874,1), (109336619,5528635626212,0), (109714619,601799336837,1), (110052119,12717175734962,0), (110187119,11958460277462,0), 
  (110273940,9864365463349,1), (110565119,7031623988087,1), (111037619,4376119886837,0), (111415619,13461448639337,0), (111888119,10805944538087,1), (112166100,10903420505374,1), 
  (112603619,3982319604962,0), (113016600,9750904765999,1), (113454119,10412144256212,1), (113864940,9668909577724,1), (114887700,7215370139374,1), (115155119,9259628516837,1), 
  (116418600,5140841808499,0), (116856119,8107112777462,1), (117180119,11891061696212,1), (118117440,3906330880849,0), (118219619,8851385681837,0), (118881119,10738545956837,1), 
  (119070000,8220379269499,1), (119070119,1269045291212,1), (119731619,3156205566212,0), (119920500,7067863530124,1), (119920619,7698869942462,0), (119990700,300275703124,0), 
  (120222900,11328801836749,1), (120595500,8822152316374,0), (120771119,116529551837,1), (121432619,2003689826837,1), (122369940,12155917225849,1), (122944500,7640751470749,1), 
  (123392700,9702377787499,0), (123881940,5436278675224,0), (125496119,1585818623087,0), (125774100,6475333717249,0), (125874119,10671147375587,0), (126211619,8774358731837,1), 
  (126306119,11045690919962,0), (126622440,6393338528974,1), (126724619,3088806984962,1), (127156619,3463350529337,1), (127197119,433302883712,0), (127472940,5240822789599,0), 
  (127912619,7621842992462,1), (128007119,9893175180587,1), (128047619,6863127534962,0), (128495700,2787283351249,1), (128763119,39502601837,0), (128898119,13292952186212,1), 
  (128984940,12533349280849,1), (129100500,11309159964499,0), (129276119,8366115896837,0), (129708119,8740659441212,1), (130026600,712755020374,0), (130464119,12899151904337,0), 
  (130874940,630759832099,1), (130877100,13572404322874,0), (130977119,7213600157462,0), (131314619,5316811513712,1), (131409119,7588143701837,1), (131725440,13490409134599,1), 
  (131827619,13643424808712,0), (132678000,3792292481374,1), (132748200,11036869696249,0), (133339619,7948244693087,0), (134190119,365904302462,1), (134203500,4394065528249,0), 
  (134279100,8962341365374,0), (134716619,3011780034962,0), (135229619,11338393329962,1), (135891119,13225553604962,0), (135977940,7727830437724,0), (136080119,3756052939337,0), 
  (136930500,12041878826374,1), (136930619,10185877590587,1), (137605500,13796167612624,1), (137781000,10889363086999,1), (137851200,4121775259999,0), (138340440,13867841189599,1), 
  (138456000,12643651873249,0), (139293119,10920522126212,0), (139954500,12614766766999,0), (140230440,1965251740849,0), (141253200,13523877344374,0), (141858000,8033588915749,1), 
  (142033500,5126784390124,1), (142708500,6881073176374,1), (142884000,3974268650749,1), (143356619,10502650922462,0), (144072119,3679025989337,0), (144922619,10108850640587,1), 
  (145057500,5699672330749,1), (145057619,9350135183087,0), (145333440,9062322346474,1), (145435619,4423298893712,0), (145773119,2526510249962,0), (145867619,4797842438087,1), 
  (145908000,4547156591374,0), (145994940,3495199535224,0), (146286119,10853123544962,0), (146588400,3625143999874,0), (146845440,2342683795849,1), (146961000,1118494479499,1), 
  (147136500,12223854995749,1), (147568619,3645326698712,0), (147811500,13978143781999,0), (147887100,4534254577249,0), (148324619,7803819161837,1), (148419119,10075151349962,1), 
  (148735440,4452259388974,1), (148737600,3381738837874,0), (149175119,221478771212,0), (149269619,2492810959337,1), (149310000,13949258675749,0), (150160500,12796742936374,0), 
  (151200119,2852911950587,1), (152139600,12783840922249,1), (152901119,1700396211212,0), (153562500,8186679978874,0), (153751619,8130220862462,0), (153838440,11549329994599,1), 
  (154602119,547880471837,1), (155093400,6112151647999,0), (155452619,6977705123087,0), (155641619,11520369499337,0), (156200940,3677175704599,0), (156492119,3938029108712,1), 
  (157153619,5825189383712,0), (157242600,5868746485999,1), (157342619,10367853759962,1), (157815000,2424101281999,0), (158665500,1271585542624,1), (158665619,130009268087,0), 
  (159113700,3333211859374,1), (159602940,13079277788974,1), (159894000,8948283946999,0), (160196400,13209222253624,1), (161176619,8437365825587,1), (161932619,12595858288712,0), 
  (162027119,855025434962,1), (162445619,6910306541837,0), (162918000,9521171887624,0), (162918119,4254802440587,0), (163296119,13340131193087,1), (163633619,11443342549337,0), 
  (163728119,13714674737462,0), (163768500,8368656148249,1), (163768619,10684627091837,0), (164146619,5757790802462,0), (164216700,10430282464999,0), (164619119,3102286701212,1), 
  (164821500,4939994036374,1), (165429119,12562158998087,0), (165672000,3787478296999,0), (165747600,8355754134124,1), (166185119,2708486419337,0), (166595940,8273758945849,1), 
  (166598100,7203238394749,1), (167035619,9138311070587,1), (167130119,11409643258712,0), (167446440,7121243206474,1), (168701400,1684064859874,1), (168958440,401604655849,0), 
  (169060619,11769744249962,1), (169074000,13189580381374,1), (169551900,531549120499,1), (169911119,4187403859337,0), (169924500,12037064641999,0), (170950619,1147727844962,1), 
  (171423000,12008179535749,0), (171612119,3034888119962,0), (172651619,14007377147462,0), (172721700,12917290113124,1), (172953900,9933651204874,0), (173210940,8651191000849,0), 
  (173326500,7427001684499,0), (174061440,7498675261474,1), (174352619,12854861408087,1), (175203119,5272521017462,1), (175675500,6245600838874,0), (175675619,2617016916212,1), 
  (176526000,5093085099499,1), (176526119,9046841567462,1), (177376619,1464501176837,0), (177463440,2888612303974,0), (177579000,1664422987624,1), (178227119,7894325828087,1), 
  (178605000,11617267764499,1), (179037119,3342033083087,0), (179077619,311985437462,1), (179793119,7500525546212,0), (180203940,3845672157724,0), (180778500,13342671444499,0), 
  (181494119,6348009806837,0), (181588619,8619341994962,0), (181629000,12190155705124,0), (181629119,5589294349337,0), (181715940,11138198648974,0), (182007000,7007204806999,1), 
  (182309400,11268143113624,1), (182682000,8761493593249,0), (183195119,5195494067462,1), (183532500,7608977853874,0), (183608100,12177253690999,1), (184045619,11625318718712,0), 
  (184456440,12095258502724,0), (184896119,4042978328087,1), (185306940,10942742763349,1), (185409119,12369591623087,0), (185881500,6427577008249,1), (186259500,1244626110124,0), 
  (186597119,2890462588712,1), (187412400,4353048677374,1), (187860600,6414674994124,0), (188298119,1737946849337,0), (188811119,10064560144337,1), (189661619,2482219753712,0), 
  (191173619,10799204679962,1), (191664900,12602635022374,0), (192037500,10095985501999,1), (192213119,7759528665587,1), (193063619,177188274962,1), (193811940,13429750411474,0), 
  (194386500,8914584656374,0), (195439500,5485922544499,0), (195615000,2579118018874,1), (196087619,2798993085587,1), (196465500,1426602279499,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 10130779201028, [
  (1444079,3872527505089,0), (1530900,5981722539278,0), (1701000,5520716243528,0), (2376119,3543660942064,0), (3024000,1935111721028,0), (3231900,1371659581778,1), 
  (3469500,727714279778,0), (4725119,360522233314,1), (5076000,10385930972903,0), (5513519,3962880117439,1), (5594400,8980959404903,0), (5696579,12122113850089,1), 
  (5778119,12945763026439,0), (5926500,8080899494153,1), (5953619,8037220637689,0), (6444900,6675927926153,0), (6547079,10969598110714,1), (6804119,6884704898314,0), 
  (8745419,13595485349689,0), (8977619,8610108578314,0), (9147719,8379605430439,1), (9828000,11519189974778,0), (10273500,10311792533528,0), (10678500,9214158496028,0), 
  (10881119,6030668590189,0), (11056619,1122126201439,0), (11907000,5884668582278,1), (11974500,5701729576028,0), (12379500,4604095538528,0), (12689579,7316595006964,1), 
  (12730500,3652812706028,0), (13540079,6164079267589,1), (13848419,6680390913439,1), (14080619,1695014142064,1), (14431500,13054914790403,0), (14458619,10524228285814,1), 
  (15052079,13456605758839,1), (15133619,268089893314,1), (17860500,3761613272903,1), (18333000,2481040229153,1), (18711119,4761649588939,1), (19183500,176008750403,0), 
  (19304579,7694027061964,0), (19386119,8517676238314,0), (19391400,13624721653028,0), (19561500,13163715357278,0), (19629000,12980776351028,0), (20034000,11883142313528,1), 
  (20241900,11319690174278,1), (20412000,10858683878528,1), (20479500,10675744872278,1), (20884500,9578110834778,0), (21092400,9014658695528,1), (21235500,8626828002278,1), 
  (21330000,8370713393528,0), (21735000,7273079356028,1), (22045079,8651086915714,1), (22086000,6321796523528,1), (22180500,6065681914778,0), (22353419,9167398561564,1), 
  (22523519,8936895413689,1), (22936500,4016765044778,1), (23557079,1931448365089,1), (23787000,1711733566028,1), (24664619,10706204455189,0), (27688500,5150024046653,1), 
  (27688619,11279092395814,0), (28066619,6096141497689,0), (28741619,9852168147064,0), (28746900,2281540428653,0), (28984500,1637595126653,1), (29389500,539961089153,0), 
  (29767500,13527667696028,1), (29835000,13344728689778,1), (30447900,11683642513028,1), (30550079,11138094563839,0), (30591000,11295811819778,1), (31090619,6669029438314,0), 
  (31400579,9985578824464,1), (31879019,10271387322439,0), (32292000,6685748862278,0), (32319119,333562800814,1), (32912579,3265940273839,0), (32994119,4089589450189,0), 
  (33660900,2975745815528,1), (34511400,670714336778,1), (34802579,5375515866964,1), (35361900,12377847899903,0), (35513219,675947593564,0), (35721000,11404612386653,1), 
  (36193500,10124039342903,0), (36314579,12668042358214,1), (36571619,8583149145814,1), (37044000,7819007864153,0), (37165079,11515526618839,0), (37395000,6867725031653,0), 
  (37422119,7430633406439,0), (37894500,5513976385403,0), (38097119,11186660055814,0), (38102400,4950524246153,0), (38272500,4489517950403,1), (38952900,2645492767403,1), 
  (39096000,2257662074153,1), (39190500,2001547465403,1), (39595619,9156037086439,1), (40384019,12758394970564,0), (40797000,11659764158528,1), (41234519,11605879231189,1), 
  (41417579,5752947921964,0), (41499119,6576597098314,1), (41674619,1668054709564,0), (42165900,7949761111778,0), (43866900,3339698154278,0), (44018219,3162955241689,1), 
  (44158079,6710007775714,0), (44636519,6995816273689,1), (45076500,61431162278,1), (45927119,9917641054564,1), (45994500,11585625719153,0), (46602119,13673667703939,1), 
  (46607400,9924539542403,0), (46777500,9463533246653,0), (46777619,8765125315189,0), (46845000,9280594240403,1), (47250000,8182960202903,0), (47452619,12521151964564,1), 
  (47457900,7619508063653,1), (47695500,6975562761653,1), (48308400,5314476584903,1), (48451500,4926645891653,0), (48546000,4670531282903,1), (49121219,10260025847314,0), 
  (49801619,9338013255814,1), (49922579,8239955570089,0), (50152500,316582934153,0), (50854619,7911089007064,0), (51705119,6758573267689,0), (53203619,4727950298314,0), 
  (53513579,8044499684464,0), (53581500,5035446458528,1), (53821919,8560811330314,1), (53992019,8330308182439,0), (54175079,2477376873214,1), (54432119,12404648702689,0), 
  (54904500,1449841936028,1), (55107119,2148510310189,1), (55282500,425383501028,1), (55755000,13156975499153,1), (56106000,12205692666653,0), (56813400,10288491881153,1), 
  (57626219,12747033495439,0), (57807000,7595629709153,1), (57901500,7339515100403,1), (58244519,2567729485564,0), (58306619,11825020903939,0), (58476719,11594517756064,1), 
  (58924919,1645716894064,0), (59095019,1415213746189,0), (59359619,10398096655189,0), (59508000,2985566751653,1), (59535119,5489554266439,0), (60210119,9245580915814,0), 
  (60876900,13287728746778,0), (61727400,10982697268028,0), (61878719,6984454798564,0), (62326919,11047818978439,0), (62497019,10817315830564,0), (63409500,6423857232278,0), 
  (63409619,4909926467689,1), (63787500,5399398797278,0), (64462619,3483002218939,0), (65110500,1813794274778,0), (65556000,606396833528,0), (65961000,13520927837903,1), 
  (66168900,12957475698653,1), (66312000,12569645005403,0), (66406500,12313530396653,0), (67162500,10264613526653,1), (68040119,7976561914564,1), (68633579,10908939387589,1), 
  (68715119,11732588563939,1), (69381900,4249579001153,0), (70232400,1944547522403,1), (70523579,13018514980714,1), (71064119,8549449855189,0), (71234219,8318946707314,0), 
  (71374079,11865999241339,0), (71682419,12382310887189,0), (71914500,11397872528528,1), (72035579,6298876430089,0), (72765000,9092841049778,1), (72886079,5146360690714,0), 
  (72972900,8529388910528,0), (73116000,8141558217278,0), (73615500,6787809571028,0), (73823400,6224357431778,0), (73966500,5836526738528,0), (74061000,5580412129778,0), 
  (74817000,3531495259778,0), (75316500,2177746613528,1), (75667500,1226463781028,0), (75934919,6619732190314,0), (76105019,6389229042439,0), (76337219,1403852271064,1), 
  (76518000,12933597344153,1), (76955519,5236713303064,1), (77138579,13395947035714,1), (77220119,207431170189,1), (77368500,10628565865403,1), (77395619,9311053823314,1), 
  (78070619,13067080472689,0), (78246119,8158538083939,1), (78737400,6918562818653,1), (79587900,4613531339903,1), (79879079,340841847589,1), (80187419,857153493439,0), 
  (80357519,626650345564,1), (80419500,2359722782903,0), (80419619,9883941763939,0), (80589719,9653438616064,1), (81037919,13716802795939,0), (81270000,54691304153,1), 
  (81270119,8731426024564,0), (81648000,13042397911028,0), (81648119,3548475126439,0), (82323119,7304501775814,1), (82328400,11198372728028,1), (82498500,10737366432278,1), 
  (83322000,8505510556028,0), (83349000,8432334953528,1), (83416500,8249395947278,0), (84029400,6588309770528,0), (84131579,8590428192589,1), (84172500,6200479077278,0), 
  (84672119,4121363067064,0), (85290419,7954224099064,0), (85460519,7723720951189,0), (85643579,1870789641964,1), (86575619,1541923078939,0), (89094719,12140446264189,1), 
  (89234579,1675333756339,1), (89542919,2191645402189,0), (89775000,5028706600403,1), (90153119,6035482774564,0), (90625500,2723675121653,1), (91003500,1699216686653,1), 
  (91476000,418643642903,1), (91827000,13479525852278,1), (91921500,13223411243528,0), (92772000,10918379764778,0), (93177000,9820745727278,0), (93487079,9924920101339,1), 
  (93622500,8613348286028,1), (93965519,10210728599314,0), (94027619,5455854975814,0), (94378500,6564431416028,0), (94645919,9288716007814,0), (94816019,9058212859939,0), 
  (94896900,5159459848028,1), (95080619,4028930727064,0), (95229000,4259399937278,1), (95747400,2854428369278,1), (95931119,2876414987689,1), (96597900,549396890528,1), 
  (97739579,4162341404464,1), (98047919,4678653050314,0), (99130500,7697690417903,1), (99130619,12552925581439,1), (99251579,11454867895714,0), (100183619,11126001332689,1), 
  (100188900,4829206799903,0), (100426500,4185261497903,0), (101034119,9973485593314,0), (101039400,2524175321153,1), (101182500,2136344627903,0), (101209500,2063169025403,0), 
  (101277000,1880230019153,1), (101992079,12411927749464,0), (102033000,13843478191028,1), (102842579,11259412010089,1), (103383119,6790346884564,1), (103761119,1607395986439,1), 
  (104354579,4539773459464,1), (104436119,5363422635814,0), (105286619,4210906896439,1), (106244579,6649349052589,0), (106785119,2180283927064,1), (106955219,1949780779189,1), 
  (107095079,5496833313214,1), (107403419,6013144959064,0), (107635500,12671705714153,0), (108486000,10366674235403,0), (108837000,9415391402903,1), (108864000,9342215800403,1), 
  (108864119,8704466592064,1), (108931500,9159276794153,1), (109336500,8061642756653,1), (109539119,12460493241439,1), (109714500,7037184321653,1), (110538000,4805328445403,0), 
  (111347579,13746419658214,1), (111483000,2244182357903,0), (111826019,20063114314,1), (111888119,9277354532689,1), (112058219,9046851384814,1), (112506419,13110215564689,1), 
  (113089500,11902399051028,0), (113116619,2941887895189,1), (113607900,10497427483028,1), (113710079,5874265368214,1), (113791619,6697914544564,0), (114458400,8192396004278,1), 
  (115460219,4436788427314,0), (115600079,7983840961339,0), (115908419,8500152607189,1), (116078519,8269649459314,1), (116140500,3633555968528,1), (116140619,3514775835814,1), 
  (116310719,3284272687939,1), (118049400,12472205913653,1), (118287000,11828260611653,1), (118692000,10730626574153,0), (118899900,10167174434903,0), (119070000,9706168139153,1), 
  (119893500,7474312262903,1), (120703079,1068746525089,1), (121364579,9513788755714,1), (122215079,8361273016339,1), (122963400,13166411300528,1), (124105079,10470848609464,0), 
  (124664400,8556348343028,1), (124815719,5771280336064,1), (125263919,9834644515939,1), (125434019,9604141368064,0), (125496000,6302539786028,1), (125874119,13678481888314,0), 
  (126346500,3997508307278,0), (126554400,3434056168028,0), (126697500,3046225474778,1), (126724500,2973049872278,1), (126724619,12525966148939,1), (126792000,2790110866028,0), 
  (127399619,2269827756439,0), (127548000,741193996028,0), (127575000,668018393528,0), (127642500,485079387278,0), (128398500,12448327559153,1), (128493000,12192212950403,0), 
  (128898000,11094578912903,1), (129208079,3555754173214,0), (129516419,4072065819064,1), (129686519,3841562671189,1), (129748619,13098854089564,1), (130099500,7838264601653,1), 
  (130537019,2689046931814,1), (130950000,5533233122903,1), (131570579,9695764925089,0), (133320719,8258287984189,0), (133768919,12321652164064,0), (133939019,12091149016189,1), 
  (134171219,7105772244814,1), (134379000,10252096647278,1), (134619419,11169136424689,1), (134851500,8971523603528,1), (134972579,5085701967589,1), (135229500,7947065168528,0), 
  (135297000,7764126162278,1), (135904619,4756835404564,1), (136080000,5642033689778,0), (136760400,3798008506778,0), (136998000,3154063204778,0), (137403000,2056429167278,1), 
  (137610900,1492977028028,1), (137754000,1105146334778,1), (139482119,9250395100189,1), (140823900,6797245372403,0), (141007619,11853906010189,0), (141965579,280183124464,1), 
  (142816079,13139832426964,1), (142884000,1213946901653,1), (143124419,13656144072814,0), (143294519,13425640924939,0), (143734619,3487816403314,0), (144207000,11640507421028,1), 
  (144328079,6420193876339,1), (144409619,7243843052689,0), (144414900,11077055281778,0), (144558000,10689224588528,1), (144585119,2335300663939,0), (144652500,10433109979778,1), 
  (145057500,9335475942278,1), (145260119,6091327313314,0), (145265400,8772023803028,1), (145435500,8311017507278,1), (146353500,5823047022278,0), (146758619,4060704343939,1), 
  (147204000,3518015543528,0), (147376919,7893565375939,0), (147779219,2677685456689,1), (147960000,1469098673528,1), (148227419,6741049636564,1), (148478400,64127105528,0), 
  (148580579,657615179464,1), (148662119,1481264355814,1), (148810500,13176232236653,0), (148837619,10584887008939,0), (149431079,13517264481964,0), (149512619,328748616439,0), 
  (149688119,9432371269564,1), (151029900,7161197711153,0), (151629419,2130986679064,1), (151861619,11157774949564,0), (152031719,10927271801689,1), (152479919,978470939689,1), 
  (152712000,2602357675403,0), (152712119,10005259210189,1), (152833079,8907201524464,0), (153765119,8578334961439,0), (153770400,13746039099278,0), (153940619,3669792572689,0), 
  (154008000,13102093797278,0), (154413000,12004459759778,1), (154615619,7425819222064,1), (154620900,11441007620528,1), (154764000,11053176927278,1), (154791000,10980001324778,1), 
  (154858500,10797062318528,0), (155471400,9135976141778,1), (155573579,9864261378214,0), (155614500,8748145448528,1), (155709000,8492030839778,0), (156114119,5395196252689,0), 
  (156284219,5164693104814,1), (156902519,8997554136814,0), (156964619,4242680513314,0), (157085579,3144622827589,0), (158684400,428079444278,0), (159826079,4101682681339,0), 
  (160366619,13644782597689,1), (160385400,9830181528653,0), (160676579,2949166941964,1), (160984919,3465478587814,0), (162418500,4320058660403,1), (162918000,2966310014153,0), 
  (163125900,2402857874903,1), (163296000,1941851579153,1), (163976400,97826396153,1), (164119500,13722160744778,1), (164619119,7882203900814,1), (165064500,11161014657278,0), 
  (165469619,6729688161439,1), (166087919,10562549193439,1), (166338900,7707126219278,1), (166671000,6807066308528,0), (166698119,394221523939,0), (167189400,5402094740528,1), 
  (168039900,3097063261778,0), (168890400,792031783028,0), (169041719,1889122056064,1), (169181579,5436174590089,1), (169489919,5952486235939,0), (169660019,5721983088064,0), 
  (169722000,12550388267903,1), (169722119,967109464564,1), (170100000,11525929832903,1), (170572500,10245356789153,1), (170572619,13826758767064,0), (171018000,9037959347903,1), 
  (171625619,12399834518314,0), (171630900,7376873171153,1), (171801000,6915866875403,1), (172273500,5635293831653,1), (172476119,11247318778939,1), (172481400,5071841692403,1), 
  (172719000,4427896390403,1), (173124000,3330262352903,1), (173331900,2766810213653,0), (173434079,13685760935089,0), (173475000,2378979520403,0), (173569500,2122864911653,0), 
  (174325500,73948041653,0), (174592919,13049556841564,0), (174763019,12819053693689,1), (175176000,11781081604778,1), (175878119,6637255821439,1), (176544900,8071078558028,0), 
  (176728619,5484740082064,1), (177395400,5766047079278,0), (177686579,7923182238214,1), (178227119,3454117112689,1), (178245900,3461015600528,1), (178397219,3223613964814,1), 
  (178537079,6770666498839,0), (178845419,7286978144689,0), (179198579,1203543687589,1), (179928000,12914340606653,1), (180049079,51027948214,0), (180130619,874677124564,0), 
  (180279000,11963057774153,0), (180306000,11889882171653,1), (180778500,10609309127903,0), (181129500,9658026295403,0), (181224000,9401911686653,0), (181629000,8304277649153,0), 
  (181836900,7740825509903,1), (181980000,7352994816653,1), (182074500,7096880207903,0), (182479619,11703703457689,1), (182649719,11473200309814,1), (182789579,1008087801964,1), 
  (182925000,4791848729153,1), (183330119,10551187718314,1), (183681000,2742931859153,1), (183948419,371883708439,0), (184118519,141380560564,1), (184383119,9124263469564,0), 
  (185409119,3063205341439,0), (187042079,9257674146964,0), (187350419,9773985792814,1), (187520519,9543482644939,1), (187582500,6181222339778,1), (187582619,4788609021439,1), 
  (187752719,4558105873564,0), (188433000,3876190861028,0), (188433119,3636093282064,0), (188811000,2851732426028,1), (188811119,12465307425814,1), (188878500,2668793419778,0), 
  (189283500,1571159382278,1), (189486119,2209169033314,1), (189491400,1007707243028,1), (190336619,1056653293939,0), (190579500,12070895504153,0), (190984500,10973261466653,1), 
  (191192400,10409809327403,1), (191335500,10021978634153,1), (192145079,2342579710714,0), (192186000,7716947155403,1), (192623519,2628388208689,1), (192685619,11885679627064,0), 
  (192806579,10787621941339,1), (193063619,6702728728939,1), (195547079,11744681795089,1), (196397579,10592166055714,1), (196465500,10130779201028,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 16540610516662, [
  (2303759,1257652586306,1), (2546640,9669536982337,1), (2818800,15866432136787,1), (4276919,21619572764906,0), (5953619,1524204346781,0), (6804119,5952291134906,0), 
  (7484400,10401947736412,0), (8976420,11045276822812,1), (9015419,17465316784031,1), (10507320,1764492184687,0), (10546200,17062275535537,0), (13608000,23722603334662,0), 
  (14993219,1747775069156,1), (16630920,15085147782937,1), (17520419,11302390514531,0), (17918939,11936014205231,0), (18200819,14844859945031,0), (20037780,25098343175137,1), 
  (23644019,17962718313656,1), (24042539,18596342004356,0), (24178619,24349215305531,1), (24251400,12044932579912,0), (25267259,19928407564181,0), (26025300,10098654120787,1), 
  (26161380,13197101698012,0), (26705819,8681933675531,0), (27041040,12508365224587,0), (27313200,18705260379037,0), (27556200,817869482662,1), (28329059,10647622926056,0), 
  (28844100,9424475740912,0), (29767619,24623046112781,1), (30102840,19168693023712,0), (30375000,143691102787,1), (30618000,7478197281787,1), (31390859,1366838287931,1), 
  (31633740,9887908385587,1), (31905900,16084803540037,1), (33436800,6804018901912,0), (34452659,17307950725181,0), (34695540,16548236184712,1), (39633300,17280646938787,1), 
  (40882439,5384872107731,0), (41125320,17923976025187,1), (41164319,8293717847531,0), (42656220,8643191387062,1), (43944239,21325984544981,1), (44187120,24584303824312,0), 
  (44226000,14660190099787,1), (45718020,15303519186187,0), (47594099,21592536305456,0), (48779820,21963846985312,0), (49669319,2130791578031,0), (50067839,2764415268731,0), 
  (50349600,2758948622662,1), (50349719,5673261008531,0), (51292559,4096480828556,1), (52186680,6755145302137,0), (53265719,24458401007156,0), (53717699,3030967029206,0), 
  (55112400,10317025524037,1), (55248480,13415473101262,1), (56191439,9424743067856,1), (56327519,15177616369031,1), (57416159,10756808627681,0), (57931200,9642847144162,0), 
  (58174200,16977353323162,0), (59189940,19387064426962,0), (59389319,5896831730906,1), (59462100,362062506037,1), (59841299,9691294828331,0), (60993000,16303174943287,0), 
  (61066019,11023360388156,1), (62903099,410510190206,0), (64127819,1742575750031,0), (65512919,12557159530031,1), (66601559,8136351788681,0), (66844440,23426935387087,1), 
  (67189619,17683688187281,0), (70251419,8402903549156,1), (71101919,12830990337281,1), (76093139,12154385608481,0), (77905800,12258104664037,1), (79154939,2873600970356,1), 
  (79291019,8626474271531,0), (79742999,12420937368956,1), (80967600,18918432463162,1), (81818219,18181089716906,1), (82216739,18814713407606,0), (82352819,24567586708781,0), 
  (82804799,3140152730831,1), (84880019,8900305078781,1), (85414619,15286802070656,1), (85730400,1254612289162,0), (85866599,19081265168081,0), (86503259,10865994329306,1), 
  (87261300,17195724726412,1), (87397380,20294172303637,0), (88476419,6006017432531,1), (88549200,580433909287,1), (89565059,1585209691181,0), (90323100,23856052525537,0), 
  (91338840,1043866553962,1), (91538219,21947129869781,0), (91611000,7240761708412,0), (91990080,17673715464637,0), (92869740,16984978991212,0), (93141900,23181874145662,0), 
  (94065419,6279848239781,0), (94400640,7704194353087,0), (95051999,16460808329081,0), (96203700,4620304869412,1), (100189019,12940176038906,1), (103250819,3659391400781,1), 
  (103931100,5816148268162,1), (105462119,15172417049906,1), (108242039,2982786671981,0), (108484920,13119805153687,0), (111303839,18923899109231,0), (111439919,24676772410406,1), 
  (111585719,21832744849031,1), (113077620,10499348314687,1), (113116500,575234590162,1), (114647400,16516347027412,1), (115590359,10975180030931,0), (117028919,24950603217656,0), 
  (118015499,9909666231581,0), (119546280,1950974430637,0), (120698100,7459133111662,1), (121713959,17635507830056,1), (122608080,8611302229762,0), (123152519,6389033941406,1), 
  (124139099,16569994030706,1), (124775759,8354723191931,0), (125018640,23863678193587,0), (125290800,4838676272662,1), (125363819,17902059590531,0), (126549540,14582893555462,0), 
  (128080440,5302108917337,1), (128595600,18833510250787,1), (129883500,2218219433662,1), (131414400,18159331870912,1), (132337919,3768577102406,0), (137329139,3091972373606,0), 
  (137610900,3414062832412,0), (137611019,6000818113406,1), (139102920,4057391918812,0), (140390939,19033084810856,0), (140672700,10074390631537,1), (142164720,10717719717937,1), 
  (142203600,793605993412,0), (143588819,15505173473906,1), (143734619,12661145912531,1), (144040799,19299636571331,1), (145226520,17378047517062,0), (145265400,7453933792537,0), 
  (146514539,471515534606,0), (146796300,23395046229787,1), (146796419,3380361274406,0), (147739259,1803581094431,0), (148633380,2169345833887,1), (149712419,22165501273031,0), 
  (150028200,15012010693912,1), (150164280,18110458271137,1), (150801059,17744693531681,0), (151695180,8829673633012,1), (152239619,6498219643031,1), (152638139,7131843333731,1), 
  (152774219,12884716634906,1), (152847000,14337832314037,0), (153090000,21672338493037,0), (153862859,8463908893556,1), (154377900,5057047675912,1), (154620900,12391553854912,0), 
  (154756980,15490001432137,0), (155301419,22439332080281,1), (155636640,14801264958712,1), (156151800,3110769216787,1), (156287999,7398395094206,1), (156924659,24405021330806,0), 
  (157167540,5520480320587,0), (157439700,11717375475037,1), (158698440,21461592757837,1), (158970600,2436590836912,0), (160501500,18377703274162,0), (160574519,24671573091281,1), 
  (160744500,490312377787,0), (161760240,2900023481587,0), (161959619,10264259795906,0), (163563300,25038031073287,1), (165021419,983475157781,1), (169478039,19142270512481,0), 
  (169720920,20216875759312,0), (169759800,10292762034787,0), (171251820,10936091121187,0), (171290700,1011977396662,0), (172821600,16953089833912,1), (174352500,7672305195787,1), 
  (175601639,580701236231,1), (175883519,3489546976031,0), (177414300,14332632994912,1), (178264919,15888189982781,1), (178799519,22274686974656,1), (179888159,17853879233306,1), 
  (181326719,6607405344656,0), (181861319,12993902336531,0), (182949959,8573094595181,0), (183708000,12609925258162,1), (183844080,15708372835387,0), (184787039,23182141472606,1), 
  (184923119,3713117698406,0), (184995900,21216531516412,1), (185238900,3329140620037,0), (186011759,24514207032431,1), (186905880,22368700634512,0), (187450319,13267733143781,0), 
  (187785540,21679964161087,0), (188057700,2654962240162,1), (189588600,18596074677412,1), (189661619,24780758792906,1), (191046719,10373445497531,1), (191119500,9315290039287,0), 
  (192378240,19059507322087,0), (192650400,34505401162,1), (192723419,15499974154781,0), (193909140,9778722683962,1), (194181300,15975617838412,0), (195197159,21893750193431,1), 
  (195440040,497938045837,1), (195712200,6694833200287,1), (197170319,17033773296656,1), (198847019,22160301953906,1), (199697519,1366491666656,1), (201626939,9970671575981,1), 
  (201869820,1873677886312,1), (201908700,17171461237162,1), (204688739,689886937856,1), (206501400,14551004398162,0), (209563200,21211332197287,0), (210948419,13103088038156,0), 
  (211094100,11930547559162,1), (212037059,8682280296806,1), (212931180,15926744238637,1), (213475619,22657703483531,0), (214010219,3822303400031,0), (214326000,3547512023287,0), 
  (216537419,13376918845406,0), (216935939,14010542536106,0), (217072019,19763415837281,0), (217144800,2873333643412,0), (218675700,18814446080662,1), (219599219,4096134207281,0), 
  (219934440,3336766288087,1), (220133819,10482631199156,1), (220206600,9533661442537,1), (220449600,16868167621537,0), (220585799,14277094296581,1), (221737500,252876804412,1), 
  (221810519,15609159856406,0), (222996240,9997094087212,1), (223195619,1201846561031,0), (223647599,4996309658456,0), (224284259,22002935895056,1), (224872319,6328375218281,0), 
  (225042300,14247710782537,1), (226330200,22854317040787,0), (227861100,13573532402662,1), (227934119,22269487655531,1), (230995919,12988703017406,1), (232526700,8109048002287,0), 
  (233775839,799072639481,0), (234018720,8752377088687,1), (234057719,3707918379281,0), (235549620,24693489525937,1), (237119400,5488591163287,1), (238650300,21429703600537,0), 
  (242961239,23400512875856,1), (243243119,1087461540281,0), (244185959,24732578435681,0), (245624519,13486104547031,1), (246474900,10426211225662,0), (246611099,23667064636331,0), 
  (248005800,1145426587537,1), (249084839,4838943599606,0), (249220919,10591816900781,0), (249293700,9752032845787,1), (249536700,17086539024787,0), (249672780,20184986602012,1), 
  (249672899,14386279998206,1), (250309559,6171009159431,0), (251067600,7805754386662,0), (251748119,20146432346156,1), (252734580,1623417325762,0), (252734699,5105495360081,0), 
  (253886400,7131576006787,1), (255145140,16875793289587,0), (255344519,17252144699906,1), (255417300,23072688444037,1), (256948200,13791903805912,0), (257021219,22378673357156,0), 
  (258406319,7971360061781,0), (259494959,3550552320431,0), (259737840,14255336450587,1), (260933519,17525975507156,0), (261468119,23912472499031,0), (266206500,5706962566537,0), 
  (267698520,6350291652937,1), (268986539,7568586140231,1), (269229420,22291404090187,1), (269268300,12367290365662,0), (270760320,13010619452062,1), (272184419,4040674803281,0), 
  (273822120,19670947251187,1), (275391900,466048888537,1), (275392019,17137759679156,0), (276334859,15560979499181,0), (278308019,10701002602406,0), (278623800,17304910428037,0), 
  (278759999,14495465699831,0), (280154700,8024125789912,0), (281369819,1420217964281,1), (281685600,23965238227162,0), (281821799,5214681061706,1), (283352580,17782901166262,1), 
  (284232240,17094164692837,0), (284431619,17361330401531,1), (284504400,23291059847287,1), (284747400,5403668950912,1), (285763140,7813380054712,0), (286035300,14010275209162,1), 
  (287566200,4729490571037,0), (287809200,12063996750037,1), (290555219,24021658200656,0), (291643859,19600850459306,0), (291886740,21134035652962,0), (295293719,19867402219781,1), 
  (296144219,24295489007906,1), (298073639,7677771841856,0), (298316520,22509775493437,1), (298355519,10586617581656,0), (299847420,13228990855312,1), (302909220,19889318654437,0), 
  (304333319,20090972942156,0), (304479119,17246945380781,0), (304785299,23885436039581,1), (305971020,1327749378187,1), (306860519,4423691312156,0), (307395119,10810188304031,1), 
  (307540800,7344748090912,1), (307540919,7966160742656,0), (308483759,6389380562681,0), (310908780,2060160132262,0), (312439680,18001272569512,1), (313382639,11717642801981,1), 
  (313518719,17470516103156,0), (313970580,8720487931387,0), (314607359,13049708361806,0), (315122400,14228646612412,0), (315365400,21563152791412,0), (315501480,24661600368637,1), 
  (316381140,23972863895212,0), (316653300,4947861974287,1), (317032380,15380815730512,0), (319107719,17744346910406,1), (319442940,5411294618962,1), (319642319,24130843902281,0), 
  (320730959,19710036160931,0), (321489000,9661911314287,0), (322504740,12071622418087,0), (324380819,19976587921406,0), (325765919,5569274626031,0), (327442619,10695803283281,0), 
  (330222539,23728069980731,1), (330465420,4166577620437,1), (330504300,19464360971287,1), (330504419,1415018645156,1), (332035200,10183576333162,1), (333284339,14447285342606,1), 
  (333566100,902791695037,1), (335058120,1546120781437,1), (335097000,16843904132287,1), (336482219,10919374005656,1), (336628019,8075346444281,0), (336934199,14713837103081,1), 
  (338119920,8206448580562,1), (339009419,20473989451031,1), (339689700,14223447293287,0), (339689819,24016458881531,1), (339995999,5433052464956,1), (340632659,22439678701556,0), 
  (341526780,18219643972762,0), (342071219,11193204812906,1), (342605819,17579701804781,0), (342921600,5840411757412,1), (343057799,21374164902206,0), (343694459,13158894063431,1), 
  (344452500,21781524194662,1), (345133019,1912420174781,1), (345667619,8298917166656,0), (347514300,3219954918412,1), (348194819,17853532612031,1), (348530040,5629666022212,1), 
  (348729419,24240029603906,0), (349181280,22259514932887,1), (349181399,2812595625956,0), (350333100,2545776538537,0), (351256619,8572747973906,0), (351591840,12289993821337,1), 
  (351791219,14959244965781,1), (352107000,599498079412,0), (352243199,18753708063206,0), (353637900,16540610516662,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (25221897075375, 12702611787097, [
  (850500,13151486338222,1), (2381400,3870701700097,1), (3912300,19811814137347,0), (4014479,20616173498036,1), (5205179,1593597926036,1), (5443200,10531029499222,1), 
  (6974100,1250244861097,1), (8266979,17534710363286,0), (17792579,16685488239536,1), (24494400,15541440029347,0), (25106879,4323240466661,0), (26025300,6260655391222,1), 
  (28168679,20264352903911,1), (29087100,12920983190347,0), (30618000,3640198552222,1), (31468500,4089073103347,1), (32148900,19581310989472,1), (32999400,20030185540597,1), 
  (36061200,1468616264347,1), (37354079,17643896064911,1), (40415879,8363111426786,1), (46879679,16794673941161,0), (53003279,23455001740286,1), (56065079,14174217102161,1), 
  (57255779,20373538605536,0), (59126879,4893432464036,0), (61236000,19799682392722,1), (62188679,20834544901286,1), (63379379,1811969329286,0), (66679200,17628100104847,0), 
  (68312279,2272975625036,0), (69502979,8472297128411,1), (69741000,24288427903972,0), (88792200,4076941358722,0), (89404679,11201939669036,0), (91275779,20943730602911,0), 
  (92466479,1921155030911,0), (94915800,17397596956972,1), (95766300,17846471508097,0), (96446700,8116812318847,1), (98590079,8581482830036,0), (98828100,24506799307222,1), 
  (99508500,14777140117972,1), (100359000,15226014669097,0), (100461179,18323273763911,0), (101651879,24522595267286,0), (101889900,5945230030972,0), (103420800,21886342468222,0), 
  (111177479,23673373143536,1), (114239279,14392588505411,0), (120362879,21052916304536,0), (120941100,10955640561097,0), (122472000,1674855922972,0), (124002900,17615968360222,1), 
  (124615379,17971453169786,1), (127064700,24276296159347,1), (127677179,8690668531661,0), (127915200,24725170710472,1), (130738979,24631780968911,0), (130977000,6163601434222,0), 
  (133800779,15350996330786,1), (134038800,12823929233347,0), (146388179,5220989568911,1), (153702479,18080638871411,1), (155573579,2600532729911,0), (157682700,15213882924472,0), 
  (159826079,24740966670536,1), (161595000,22323085274722,1), (162887879,15460182032411,1), (166187700,19702628435722,0), (167718600,10421843797597,1), (185851379,8909039934911,1), 
  (186769800,15432254327722,1), (188913179,24850152372161,0), (190784279,9370046230661,0), (191362500,12811797488722,0), (191974979,15569367734036,1), (192213000,13260672039847,1), 
  (193743900,3979887401722,0), (198336600,1359430562722,1), (213747779,2818904133161,1), (216809579,18760016570411,1), (218000279,24959338073786,1), (218918700,22310953530097,1), 
  (219871379,9479231932286,0), (220449600,13030168891972,1), (221980500,3749384253847,1), (222933179,198447294161,0), (223511400,19690496691097,1), (224123879,6397768797536,1), 
  (224361900,20139371242222,0), (225892800,10858586604097,0), (227185679,22338881234786,1), (228104100,17070039852097,1), (228954600,17518914403222,1), (230485500,8238129765097,1), 
  (232016400,24179242202347,0), (242834879,2928089834786,0), (249536700,13248540295222,1), (252598500,19908868094347,0), (254129400,10628083456222,0), (255082079,16248745433036,0), 
  (257191200,17288411255347,0), (259334579,13167282298286,0), (259572600,8456501168347,0), (260253000,23948739054472,0), (262396379,3886497660161,1), (265458179,19827610097411,0), 
  (278045579,9697603335536,1), (282298079,6616140200786,0), (283216500,10846454859472,1), (284169179,16357931134661,1), (285359879,22557252638036,0), (287230979,7077146496536,0), 
  (288659700,8674872571597,1), (291721500,15335200370722,0), (293252400,6054415732597,1), (293354579,13737474295661,1), (294545279,19936795799036,0), (294783300,21995528169847,1), 
  (296314200,12714743531722,1), (297607079,10656011160911,1), (304070879,19087573675286,1), (313256279,16467116836286,0), (314446979,22666438339661,0), (316318079,7186332198161,0), 
  (320570579,4104869063411,1), (320808600,15553571773972,1), (321489000,5823912584722,1), (322339500,6272787135847,0), (324550800,12484240383847,0), (326694179,10765196862536,0), 
  (329755979,1484412224411,0), (336219779,9915974738786,1), (339281579,635190100661,0), (345405179,7295517899786,1), (349657679,4214054765036,0), (352107000,21983396425222,1), 
  (352957500,22432270976347,1), (353637900,12702611787097,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (42036495125625, 25806154928933, [
  (2211419,29596288361329,0), (4762919,5939386342579,0), (4981619,37540847984329,0), (5511240,37947604949633,1), (6804119,20643060828079,0), (7654500,9974228193308,1), 
  (9817200,37128538876808,0), (9865919,662077430704,0), (11348100,17147555479433,1), (11464740,11621719113383,1), (11907000,15190878382058,0), (12636119,8606637053704,0), 
  (13165740,22115678214008,1), (13437900,37246390110308,0), (13729500,23431799195183,1), (14458619,33745345023079,0), (17520419,13764361625704,0), (19119240,37826287503383,1), 
  (19561500,41395446772058,1), (19561619,28468036111204,0), (20290619,21708921248704,1), (20820240,6283751478383,0), (27216119,41570320306204,1), (27945119,34811205443704,1), 
  (30496619,11154303424954,0), (30618000,4514943112058,1), (34428240,6162434032133,1), (34870500,9731593300808,0), (36401400,31787105029058,0), (40435200,15837327059933,0), 
  (40483919,11034719085079,1), (42082740,32367002422133,0), (42525000,35936161690808,1), (44055900,15955178293433,0), (45076619,2081491551829,1), (45805619,37358871814954,0), 
  (45927000,14887584766433,1), (48089700,5400324308,0), (48138419,24137003280079,1), (49620600,22060912052558,0), (50908619,32081562903079,0), (52002000,28345155768308,0), 
  (53460119,8424660884329,1), (53581500,41092153156433,0), (55744200,26209968714308,1), (57834000,4272308219558,1), (58563119,3147351972454,0), (59092740,11197108051508,0), 
  (59364900,26327819947808,0), (59656500,12513229032683,0), (60385619,28286059941829,1), (61114619,21526945079329,0), (63398700,10378041978683,0), (63447419,8305076544454,1), 
  (65046240,26907717340883,0), (65488500,30476876609558,1), (65488619,23008751029954,0), (67019400,10495893212183,0), (67311000,38717797422683,0), (68890500,9428299685183,1), 
  (73143119,36111035224954,0), (73653419,39786953846329,0), (73872119,29351920362454,1), (74965500,22885870687058,1), (76423619,5695018343704,0), (78707700,20750683633058,1), 
  (80238600,769700235683,1), (80355240,37280358995258,0), (80797500,40849518263933,0), (80797619,7176824294329,0), (81526619,417709431829,0), (82056240,5737822970258,0), 
  (84078119,18797302538704,1), (84199500,19800941339558,1), (86410919,5575434003829,1), (88452000,25017591528308,0), (89181119,13519993626829,0), (89710740,31942391360258,0), 
  (96616919,37057311305704,1), (97637400,31241176520933,0), (98658119,9724490665579,1), (99387119,2965375803079,0), (99508500,30173582993933,0), (101671200,15291398551808,1), 
  (101719919,31780002393829,0), (103202100,37346910280058,1), (104271419,8123100375079,1), (104490119,39724562016829,0), (105019740,278537889008,1), (109374419,2845791463204,0), 
  (111415619,17549465948704,0), (112144619,10790351086204,0), (114817500,40546224648308,1), (116980200,25664040206183,1), (117028919,15948075658204,1), (118511100,5683056808808,1), 
  (119799119,23892635281204,0), (120328740,10651179543383,1), (121621619,6994848124954,0), (122350619,235733262454,1), (124634700,9832113470558,1), (126165600,31887625198808,0), 
  (126282240,26361788832758,0), (126724500,29930948101433,0), (126724619,1717539213079,0), (127234919,5393457834454,0), (128255400,9949964704058,0), (128547000,38171868914558,0), 
  (130005119,13338017457454,1), (132289200,36036681860558,0), (133936740,10529862097133,1), (134889419,18495742029454,0), (135108119,8060708545579,1), (136201500,22339942178933,1), 
  (137659619,26440301652454,1), (141591240,36734430487133,0), (142033500,40303589755808,0), (142033619,27922107603079,1), (142762619,21162992740579,1), (143292240,5191894462133,0), 
  (143564400,20322606358433,0), (143856000,6508015443308,1), (145314119,39542585847454,0), (147598200,4372828389308,1), (147646919,26320717312579,1), (149129100,26428340117558,0), 
  (149245740,20902503751508,0), (149688119,41024391798079,1), (150198419,2663815293829,1), (150417119,34265276935579,0), (151218900,4490679622808,1), (153090000,3423086095808,1), 
  (155252700,30577396779308,1), (156900240,5070577015883,1), (158071619,5331066004954,0), (160623119,23710659111829,0), (160744500,29627654485808,0), (165507419,28868383683829,0), 
  (165726119,18433350199954,1), (166255740,41769104506508,0), (166527900,14863321277183,0), (166819500,1048730362058,1), (168277619,36812943306829,0), (170610419,23591074771954,0), 
  (172092600,20969055036308,1), (172651619,38294749257454,1), (173161919,41970667878829,1), (173380619,31535634394954,1), (174474000,27253298752058,1), (176053500,40000296140183,0), 
  (179747100,5137128300683,0), (179863740,41647787060258,0), (180306119,9360538326829,0), (181035119,2601423464329,1), (181836900,25235962931558,1), (182128500,11421372016433,0), 
  (183586619,20981016571204,1), (185870700,9286184962433,1), (187401600,31341696690683,1), (187960500,29385019593308,1), (187960619,22462822521829,0), (188470919,26138741143204,0), 
  (188689619,15703707659329,0), (189219240,36309819425258,0), (189491400,9404036195933,1), (189783000,37625940406433,1), (191241119,34083300766204,1), (191362500,8336442668933,0), 
  (193573919,20861432231329,0), (196344119,28805991854329,1), (197145900,35608604585933,1), (199017000,34541011058933,1), (202710600,41714338345058,1), (202827240,36188501979008,1), 
  (203269619,6630895786204,0), (203998619,41908276049329,0), (204800400,19776677850308,0), (205092000,5962086935183,0), (205821119,25010488893079,1), (206550119,18251374030579,0), 
  (206671500,18709084323308,1), (208834200,3826899881183,0), (210924119,19733179981204,1), (211434419,23409098602579,1), (212746500,32166655325183,1), (213475619,38112773088079,0), 
  (214204619,31353658225579,0), (214326000,2877157587683,1), (216537419,18131789690704,1), (219307619,26076349313704,1), (219837240,15018607608383,1), (220401000,16334728589558,1), 
  (221130119,9178562157454,1), (221980500,29081725977683,1), (225674100,36255053263808,0), (226233119,3901253245579,1), (226743419,7577171866954,1), (226962119,39178633508704,0), 
  (227491740,41223175998383,0), (227763900,14317392769058,1), (228055500,502801853933,0), (229635000,13249799242058,0), (231797700,40404109925558,0), (231846419,2299862955079,0), 
  (233328600,20423126528183,0), (233887619,17003537440579,0), (234616619,10244422578079,1), (235146240,25391249262758,1), (235418400,40521961159058,1), (235710000,26707370243933,1), 
  (236439119,35383130547454,1), (237168119,28624015684954,1), (241099740,41101858552133,1), (241542000,2634522695183,1), (242271119,23346706773079,0), (244822619,41726299879954,1), 
  (244944000,23622440896433,1), (247155419,28504431345079,0), (249196619,1171610704954,0), (249925619,36448990968079,0), (250455240,35763890917133,0), (254809919,41606715540079,1), 
  (256292100,14963841446933,0), (256408740,9438005080883,0), (256851119,14273894899954,0), (258381900,35062676077808,0), (260131619,25894373144329,0), (262415700,19112898108683,1), 
  (264505619,27376179094954,0), (265015919,31052097716329,1), (265234619,20617064232454,0), (266328000,5416158427058,1), (267907500,18163155815183,1), (273418740,30304605835883,1), 
  (277773419,38877072999454,1), (279372240,3978719999633,1), (281637000,15788800081433,0), (282366119,29923845466204,1), (283095119,23164730603704,1), (285379200,13653613027433,1), 
  (286910100,35709124755683,1), (287469000,33752447658308,0), (287469119,24646536554329,0), (287979419,28322455175704,1), (288198119,17887421691829,0), (288727740,40677247490258,0), 
  (289291500,41993368471433,1), (290020619,989634535579,1), (290749619,36267014798704,1), (293033700,39858181417433,1), (294681240,14351361654008,0), (295123619,37748820749329,0), 
  (295852619,30989705886829,1), (296382240,24845320754633,0), (296946000,26161441735808,1), (298404119,7332803868079,0), (302335740,40555930044008,0), (302778000,2088594187058,0), 
  (304600500,10329515000183,1), (306180000,23076512388308,1), (310432500,28293162577058,0), (310432619,21916894013704,1), (310942919,25592812635079,0), (312255000,36534083390183,0), 
  (313834500,7244585652683,1), (315997200,34398896336183,0), (316045919,20315503723204,1), (317528100,14417912938808,0), (317644740,8892076572758,0), (318597419,38695096830079,0), 
  (318816119,28260063346204,0), (319345740,19386035673383,1), (321367619,4603161327454,1), (323700419,33417787918204,0), (325741500,38665804231433,0), (326251919,9760885899454,0), 
  (327000240,3554108937758,1), (328293119,24464560384954,1), (329022119,17705445522454,0), (331306200,2735042864933,0), (331354919,4483576987579,0), (332837100,24790554593183,0), 
  (332953740,19264718227133,1), (333396119,19187251473079,1), (333906419,22863170094454,0), (334125119,12428136610579,0), (334654740,29758677327758,0), (334926900,2852894098433,0), 
  (335218500,31074798308933,0), (336676619,30807729717454,1), (339009419,17585861182579,0), (340491600,8958627857558,1), (340608240,3432791491508,0), (341050500,7001950760183,0), 
  (341560919,35965454289454,0), (342309240,13926750592133,1), (342873000,15242871573308,0), (344331119,1873518786829,0), (346615200,13107684519308,0), (348705000,33206519150183,1), 
  (348705119,3355324737454,0), (349434119,38632705000579,1), (350527500,41447439963308,0), (351256619,21734917844329,0), (351985619,14975802981829,0), (356359500,17374592414558,0), 
  (356359619,16457608932454,1), (357618240,24299392246508,1), (357890400,39430104142808,0), (359761500,38362510615808,1), (363455100,3499342776308,0), (363571740,40010001535883,0), 
  (364014000,1542665678933,1), (364014119,29559893127454,0), (366565619,5902991108704,0), (367294619,41180371371829,1), (369627419,27958502836954,1), (371109600,29703911166308,0), 
  (371226240,24178074800258,1), (372397619,35903062459954,0), (373491000,35988154882058,0), (374220119,19005275303704,0), (375070500,6698657144558,1), (377233200,33852967828058,0), 
  (377281919,41060787031954,0), (379323000,11915307333308,0), (381874619,32107559498704,0), (382725000,32903225534558,0), (386418600,40076552820683,1), (386977619,26830250586829,0), 
  (387487919,30506169208204,1), (387706619,20071135724329,1), (388236240,3008180429633,1), (388800000,4324301410808,0), (389529119,3173348568079,1), (390379500,17071298798933,0), 
  (392542200,2189114356808,1), (392590919,25228860296329,1), (394189740,18718789719008,0), (394632119,39932534781829,1), (395361119,33173419919329,0), (396162900,2306965590308,0), 
  (396454500,30528869800808,0), (397183619,16275632763079,0), (397912619,9516517900579,0), (400196700,28393682746808,1), (402286500,6456022252058,1), (402286619,10998323851204,0), 
  (402796919,14674242472579,0), (403015619,4239208988704,0), (403545240,13380822084008,1), (404838119,29377916958079,0), (405567119,22618802095579,1), (409941119,24100608046204,0), 
  (410670119,17341493183704,0), (411199740,39585390474008,0), (413221619,35721086290579,0), (415554419,22499217755704,1), (417595500,16828663906433,0), (417595619,37202892241204,1), 
  (419418000,25069584719558,1), (420147119,13545990222454,1), (420876119,6786875359954,0), (423160200,22934397665558,1), (423208919,35601501950704,0), (424691100,2953414268183,0), 
  (425250119,8268681310579,0), (425760419,11944599931954,0), (425979119,1509566448079,0), (426508740,7921537002758,0), (427072500,9237657983933,1), (428530619,19889159554954,1), 
  (430814700,7102470929933,1), (430863419,6667291020079,1), (432904619,21370965505579,1), (433414919,25046884126954,1), (433633619,14611850643079,1), (434163240,34126105392758,1), 
  (435456119,39750558612454,1), (438517919,19769575215079,0), (440559000,11369378825183,0), (440559119,34473249700579,0), (441817740,18294178657133,0), (442381500,19610299638308,1), 
  (443110619,10816347681829,0), (443839619,4057232819329,1), (446123700,17475112584308,1), (447654600,39530624312558,1), (448213500,37573947215183,0), (448723919,9214957391329,0), 
  (448942619,40816419033079,1), (449744400,17592963817808,1), (450036000,3778372902683,0), (451494119,17159517014329,1), (455309100,23698697576933,1), (455868000,21742020479558,1), 
  (455868119,18641322964954,1), (456378419,22317241586329,0), (456597119,11882208102454,1), (459148619,30261801209329,0), (461481419,17039932674454,0), (463080240,2340934475258,0), 
  (463522500,5910093743933,1), (464251619,24984492297454,1), (464781240,12834893575883,1), (465345000,14151014557058,0), (466803119,1327590278704,0), (469087200,12015827503058,1), 
  (471177119,2809396229329,1), (472707900,12133678736558,0), (472999500,40355582947058,1), (474579000,11066085209558,1), (476741700,38220395893058,1), (478831619,15911680424329,0), 
  (479560619,9152565561829,1), (481383119,34291273531204,1), (484444919,14310290133829,0), (486996419,32689883240704,1), (487215119,22254849756829,0), (487744740,7375608494633,0), 
  (488308500,8691729475808,0), (489766619,40634442863704,0), (492099419,27412574328829,0), (493698240,23086217784008,1), (494140500,26655377052683,1), (494140619,79753688704,0), 
  (494650919,3755672310079,0), (495399240,33580176884633,0), (495963000,34896297865808,0), (496692119,18459346795579,1), (497421119,11700231933079,0), (497542500,5606800128308,1), 
  (499705200,32761110811808,1), (499753919,40514858523829,1), (501236100,12780127414433,0), (501795000,10823450317058,0), (501795119,13182037883704,0), (502305419,16857956505079,0), 
  (502524119,6422923021204,1), (503053740,17748250149008,0), (503617500,19064371130183,0), (505075619,24802516128079,1), (507359700,16929184076183,0), (509007240,33458859438383,0), 
  (509449500,37028018707058,0), (509449619,26284322078704,1), (510178619,19525207216204,1), (510708240,1916323413383,0), (510980400,17047035309683,1), (511272000,3232444394558,0), 
  (512001119,2627420059954,1), (515062919,24682931788204,1), (517104119,39386606273704,0), (517833119,32627491411204,1), (522717419,37785215983204,1), (524199600,7320842333183,0), 
  (524758500,5364165235808,0), (524758619,10452395343079,0), (525487619,3693280480579,0), (527310119,28831988449954,1), (530323200,11469898994933,1), (531854100,33525410723183,1), 
  (532413119,23554679538079,1), (533142119,16795564675579,0), (533671740,38493533457758,1), (534235500,39809654438933,1), (535815000,10520156701433,1), (538026419,21953289247579,0), 
  (540796619,29897848870579,0), (542619119,13000061714329,0), (547163100,1861557251933,0), (547722000,41941375280183,0), (547722119,7722752802454,1), (548232419,11398671423829,1), 
  (548451119,963637939954,1), (548980740,6829679986508,0), (549252900,21960391882808,1), (549544500,8145800967683,0), (550273619,26102345909329,0), (551124000,20892798355808,0), 
  (554934240,22540289275883,1), (555376619,20825036997454,0), (556635240,33034248376508,1), (556907400,6128465147183,1), (557199000,34350369357683,0), (558657119,32445515241829,1), 
  (560941200,32215182303683,0), (562588740,6708362540258,0), (563031000,10277521808933,1), (563031119,33927321192454,0), (563541419,37603239813829,1), (563760119,27168206329954,1), 
  (565582619,10270419173704,1), (566311619,3511304311204,0), (568644419,32325930901954,0), (570243240,32912930930258,0), (570685500,36482090198933,0), (570685619,4993110261829,1), 
  (571414619,40270490524954,1), (572508000,2686515886433,1), (573966119,16613588506204,1), (578340119,18095394456829,1), (580162500,28891084276433,0), (581620619,29715872701204,0), 
  (581742000,41638081664558,1), (583953419,16494004166329,1), (585435600,6774913825058,1), (585994619,31197678651829,1), (587253240,11743036559633,1), (587817000,13059157540808,0), 
  (588546119,7540776633079,0), (589396500,25806154928933,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (54970801318125, 40071064963141, [
  (6758640,11748542817916,0), (6804119,46089458879108,1), (7209000,50522807370016,0), (11861640,31499956278541,1), (11907119,28479764950358,1), (12312000,15303419512516,0), 
  (13770119,37756772305358,1), (14742000,29944168905016,0), (15309000,44354504026891,1), (16964640,51251369739166,1), (17415000,35054832973141,1), (19799640,13361442712291,1), 
  (19845119,1086907727858,1), (22518000,54806246433766,0), (24154319,41187300839483,0), (24948119,38448015117233,1), (28123319,27490872228233,0), (28512119,41855124495983,0), 
  (29030400,41271485540266,0), (30796200,34319773677016,1), (32319119,13011790553483,1), (33615119,24245430567233,0), (34133400,6052097682766,1), (34182119,22288797908483,0), 
  (35899200,54071187137641,1), (38718119,6635736638483,1), (39236400,25803511143391,1), (44566319,25719326442608,1), (48535319,12022897831358,0), (54027119,8777456170358,1), 
  (55290600,30179115915391,1), (60623640,6460346442916,0), (60669000,42794486096266,1), (61236000,2234019900016,1), (64978319,10251352045733,0), (65726640,26211759903541,0), 
  (67994640,28882299072916,1), (68445000,12685762306891,1), (70829640,45963173364166,1), (70875000,27326511699391,1), (70875119,44873173712858,0), (71442000,41736846821266,0), 
  (73548000,32437175767516,0), (74050319,33916030823858,0), (75006119,46323650432858,1), (76723200,47170090868266,1), (86184119,47014893244733,1), (94851119,32812308694733,1), 
  (96114600,23278019646016,0), (99954119,15202614765983,0), (105802319,34286204570108,1), (106320600,7810045249141,0), (106596119,31546918847858,0), (107163000,15084337091266,0), 
  (108818640,21981202803541,0), (111699119,13937224919108,0), (113921640,41732616264166,1), (114372000,25536079498141,0), (114874319,2980082030108,0), (115830119,15387701639108,0), 
  (116756640,3842689237291,0), (117369000,54587164012516,0), (119024640,6513228406666,0), (119070119,43471801673483,1), (120366119,54705441687233,0), (120933119,52748809028483,0), 
  (121859640,23594102697916,1), (122472000,19367776155016,1), (124578000,10068105101266,1), (126214319,18818230173233,0), (126962640,43345516158541,1), (127008119,16078944450983,0), 
  (131317319,1208536244483,0), (132111119,53440051840358,0), (132856200,44552433662641,0), (135675119,1876359900983,1), (137959200,9333045805141,1), (139482119,28003827276608,0), 
  (140778119,39237467290358,0), (141296400,36036171129016,1), (141345119,37280834631608,0), (143062200,29084459265766,1), (145881119,21627773361608,0), (146399400,816783271516,1), 
  (147420119,610970054108,0), (152523119,37972077443483,0), (155698319,27014934554483,0), (161190119,23769492893483,1), (162453600,5192388043516,0), (162729000,53027146081891,1), 
  (167786640,36444419889166,1), (167832000,17807758224391,0), (172141319,25243388768858,0), (175608000,42669835753141,1), (177992640,20976445492291,1), (180711000,7450447895641,0), 
  (181602119,8301518496608,1), (183886200,22183362996391,1), (185814000,27201861356266,1), (186705119,45662625885983,0), (187272119,43705993227233,1), (188989200,41934776457016,0), 
  (193347119,7036128649733,0), (203277600,53262093092266,0), (207117119,30194651489108,1), (212965319,49278241293233,1), (213483600,37794118695391,0), (213759000,30658075415641,0), 
  (213759119,46538955570983,1), (221130119,21102731007233,0), (221535000,549351626266,0), (222037319,17972118753233,1), (223919640,33826762683541,0), (223965000,15190101018766,1), 
  (226187640,36497301852916,1), (229022640,53578176144166,1), (229635000,49351849601266,1), (231741000,40052178547516,1), (234125640,18358788286666,0), (234171119,31070981174108,1), 
  (236844000,4832790690016,0), (238480319,16200572967608,0), (239274119,13461287245358,0), (242838119,16868396624108,1), (243356400,46268831114641,0), (245122200,39317119251391,0), 
  (246645119,42995863999733,0), (247941119,54229504013483,1), (248459400,11049443257141,0), (248508119,52272871354733,1), (250225200,4097731393891,0), (253044119,36619810084733,0), 
  (254583119,15603006777233,1), (258892319,732598570733,1), (259686119,52964114166608,0), (264513600,15425048029141,1), (267057119,27527889602858,0), (268353119,38761529616608,1), 
  (273456119,21151835687858,1), (274995000,47791831670641,0), (277668000,52902495738766,1), (279304319,40235425491983,1), (280052640,31209105477916,1), (280665000,26982778935016,0), 
  (282320640,33879644647291,0), (282771000,17683107881266,1), (283273319,26538996880733,0), (285768000,46734192395641,1), (287874000,37434521341891,1), (288376319,8929302951983,1), 
  (289332119,21336922560983,1), (291049200,52167436442641,1), (292572119,49421022595358,0), (292977000,2215133484391,0), (293868119,5683861290983,0), (294435119,3727228632233,0), 
  (300510119,22028165372858,1), (304592400,8431786051516,1), (305613119,4418471444108,1), (307881119,51562742127233,0), (312984119,33953048198483,0), (315543600,48026778681016,1), 
  (320646600,12807390823516,0), (320922000,5671347543766,1), (320922119,6560190975983,1), (321489000,20081682665641,1), (324097319,50573849405108,0), (326025119,43921298365358,0), 
  (331082640,8840034811666,1), (331128000,45174174465016,0), (331695000,4613708268766,0), (333801000,50284838533141,0), (336185640,28591448272291,0), (338453640,31261987441666,0), 
  (338904000,15065450675641,1), (340540319,48802303619483,0), (341334119,46063017897233,0), (345643319,31192609690733,0), (346437119,28453323968483,1), (352285200,14330391379516,0), 
  (353808119,3017099404733,0), (355104119,14250739418483,0), (355622400,41033516703391,0), (357388200,34081804840141,1), (360207119,51611846807858,0), (361746119,30595043500358,0), 
  (371676600,45409121475391,1), (376083119,51796933680983,1), (376779600,10189733617891,1), (377622000,17464025460016,1), (384380640,44112304632916,0), (387261000,42556517259391,0), 
  (392318640,25973791066666,1), (392364119,34878482564108,1), (395037000,12447793470016,1), (395928119,38285591942858,0), (396495119,36328959284108,1), (400140000,32199206930641,0), 
  (401031119,20675898014108,1), (401549400,53883833894641,1), (401598119,18719265355358,1), (406652400,18664446037141,1), (406879319,39759487818233,1), (407673119,37020202095983,1), 
  (408418200,11712734173891,1), (412776119,19410508167233,0), (415951319,8453365278233,0), (416340119,22817617545983,0), (417603600,3288637348516,1), (420147119,48945084921608,0), 
  (421443119,5207923617233,0), (427291319,24291513421358,1), (427809600,42791464269766,0), (428085000,35655420990016,0), (428085119,21552227699108,0), (430307640,1991820506041,0), 
  (435456119,51086804453483,0), (437319119,5393010490358,0), (438245640,38824108257916,1), (438291000,20187446593141,0), (438858000,34597781715016,1), (440559119,33477110524733,0), 
  (440964000,25298110661266,1), (443394000,39938860053766,1), (446067000,45049524121891,0), (447703319,8823539024483,1), (448451640,23356133861041,0), (451170000,9830136264391,1), 
  (452806319,46184646413858,0), (457164119,46852470070358,1), (460971119,18009136127858,0), (462267119,29242776141608,1), (462834119,27286143482858,1), (467888400,35798202292141,0), 
  (473218319,30716672016983,1), (474012119,27977386294733,0), (481383119,2541161730983,0), (483246119,11818169085983,1), (483942600,40173807064141,1), (484218000,33037763784391,1), 
  (489321000,52789177245016,1), (489888000,12228711048766,0), (493630319,15248697620108,0), (494424119,12509411897858,0), (494991000,31980124509391,1), (499481640,987063194791,1), 
  (499527119,49870519287233,1), (500094000,51731537970016,0), (501749640,3657602364166,0), (502200000,42431866916266,0), (505375200,2193980698891,0), (507303000,7212479058766,1), 
  (508194119,35667934737233,1), (514836119,52012238819108,0), (515581200,41696807620141,1), (523114319,23445402001358,1), (524766600,33272710794766,0), (527310119,8966320326608,0), 
  (529869600,53024124255391,1), (534454319,39283550144483,1), (535248119,36544264422233,0), (537470640,31975893952291,1), (538423319,25587121533233,0), (542619119,11108039858483,0), 
  (543024000,35530770646891,1), (544482119,20385047213483,1), (545454000,50171520039391,0), (547676640,16507919555416,1), (547722119,48469147247858,0), (548127000,311382789391,1), 
  (549018119,4731985943483,1), (549585119,2775353284733,0), (550511640,33588793846666,1), (550557000,14952132181891,0), (551124000,29362467303766,1), (552779640,36259333016041,1), 
  (559969319,6205881818858,1), (563938319,47480254525733,0), (564327119,6873705475358,0), (569430119,44234812864733,1), (569948400,46030862277766,1), (569997119,42278180205983,1), 
  (574533119,26625118935983,1), (575051400,10811474420266,0), (581175119,42969423017858,0), (588546119,17533198454108,0), (589842119,28766838467858,1), (590409119,26810205809108,0), 
  (591948000,22461371034391,0), (596438640,46439111037916,0), (598706640,49109650207291,0), (601541640,11219723180416,0), (602154000,6993396637516,1), (604762319,16544305731983,1), 
  (607257000,26744810098141,1), (608912640,33641675810416,1), (609363000,17445139044391,0), (610821119,11342231412233,0), (612538200,32178054145141,0), (614061119,39426331446608,1), 
  (615875400,3910378150891,1), (615924119,48703338801608,1), (621205319,14772759946358,0), (621999119,12033474224108,1), (627102119,49394581613483,1), (630277319,38437438724483,0), 
  (630666119,52801690992233,0), (634473119,23958357049733,1), (637032600,28037396383516,0), (641617319,54275586867608,1), (642411119,51536301145358,0), (644633640,6989166080416,1), 
  (649736640,26740579541041,0), (649782119,26100076581608,1), (653184000,39595127289391,1), (656748119,17767390007858,1), (660393000,50046869696266,0), (662029319,38807612470733,0), 
  (662777640,28353479435416,0), (667132319,21197918541983,1), (671101319,7501489930733,0), (671490119,21865742198483,1), (672008400,1292720945266,1), (676593119,4256048269733,0), 
  (677160119,2299415610983,0), (678877200,14092422542641,1), (681696119,41617155659108,1), (683235119,20600352351608,0), (687544319,5729944145108,0), (688338119,2990658422858,1), 
  (691513319,47004316851983,0), (697005119,43758875190983,0), (698268600,45171152638516,1), (698544000,38035109358766,1), (702108119,26149181262233,1), (703601640,21452383166041,0), 
  (705869640,24122922335416,0), (706320000,7926385569391,1), (708704640,41203796626666,0), (708750000,22567134961891,1), (708750119,42493485344108,1), (713853000,42318548422516,0), 
  (714420000,1758082226266,0), (716075640,8654947938541,1), (717984119,26334268135358,1), (721629000,12209824633141,0), (723087119,8724574206608,0), (724804200,26942739733891,1), 
  (728368319,29764796669483,1), (737440319,53429475447608,1), (737829119,12822926397233,1), (738396119,10866293738483,0), (741636119,38950393772858,0), (743499119,48227401127858,1), 
  (744195600,3050668511641,0), (748780319,14296822272608,0), (749574000,15666038692516,1), (750141000,30076373814391,0), (756899640,1753851669166,0), (759734640,18834725960416,1), 
  (759780000,198064295641,0), (763344119,34716059389733,1), (763911119,32759426730983,0), (765450000,34359812878141,1), (767105640,41256678590416,0), (767556000,25060141824391,0), 
  (769986119,51060363471608,0), (774295319,36189955265108,0), (778264319,22493526653858,0), (779171400,31276794391516,1), (780937200,24325082528266,1), (782460119,8014444979108,1), 
  (783756119,19248084992858,1), (784323119,17291452334108,0), (786040200,44076495988891,1), (788859119,1638391064108,1), (795501119,17982695145983,0), (798676319,7025552256983,0), 
  (800328600,433011306016,1), (804168119,3780110595983,0), (805431600,20184424766641,1), (805707000,13048381486891,1), (810810000,32799794947516,1), (813032640,54106995781666,0), 
  (815119319,5254006471358,0), (815867640,16217068754791,1), (816480000,11990742211891,1), (820970640,35968482215416,0), (823689000,22442484618766,0), (824191319,28918685249483,1), 
  (826864200,37175399719516,1), (828387119,14439603574733,1), (828792000,42193898079391,0), (829683119,25673243588483,0), (830201400,8907723725266,1), (836325119,42017547670358,1), 
  (837070200,21707425322641,0), (841428119,24407853741608,0), (844603319,13450710852608,0), (844992119,27814963120358,1), (845559119,25858330461608,1), (846255600,13283328497266,0), 
  (850662119,8248636532858,1), (856737000,45650112138766,0), (856737119,26549573273483,1), (859912319,15592430384483,0), (864513000,15541388349391,1), (865015319,52953537773858,0), 
  (865971119,10390356064733,0), (866897640,48818799406666,0), (867510000,44592472863766,0), (872000640,13599411549166,1), (872046000,49933551202516,0), (874719000,73413952516,0), 
  (877103640,33350825009791,1), (882252119,48442706265983,0), (882997200,34557742513891,1), (888100200,54309155974516,1), (890919119,34240121715983,1), (891437400,26041479980266,0), 
  (891486119,32283489057233,0), (893203200,19089768117016,0), (896022119,16630427787233,0), (901870319,35714017591358,1), (902664119,32974731869108,0), (905839319,22017588980108,1), 
  (911898119,16815514660358,0), (912594600,50168498212891,0), (913437000,2471988736891,0), (916434119,1162453390358,0), (917973000,7813067075641,0), (920195640,29120267909791,1), 
  (920646000,12923731143766,1), (925749000,32675144604391,0), (926251319,6549614583233,1), (928133640,10981754343541,1), (931354319,43910721972608,1), (935550119,29431640297858,0), 
  (936846119,40665280311608,1), (937364400,38891797171516,0), (937413119,38708647652858,0), (942694319,4778068797608,1), (943488119,2038783075358,0), (952722119,40850367184733,1), 
  (955962119,13963665900983,0), (957825119,23240673255983,0), (963106319,44280895718858,0), (963624600,27799427546641,1), (963900000,20663384266891,1), (963900119,41541609996608,1), 
  (967075319,30584467107608,0), (971225640,6751197243541,1), (974060640,23832071534791,1), (974106000,5195409870016,1), (974673000,19605744991891,0), (976328640,26502610704166,1), 
  (976779000,10306073938141,0), (978237119,7772698859108,1), (979163640,43583484995416,0), (979776000,39357158452516,1), (981431640,46254024164791,0), (981882000,30057487398766,1), 
  (983518319,28812921321983,1), (984266640,8364097137916,0), (984312119,26073635599733,0), (986985000,49808900859391,0), (989415119,8463941670983,1), (990160200,9571014642016,1), 
  (992590319,52477600100108,1), (992979119,11871051049733,1), (993497400,36274139965891,0), (995263200,29322428102641,0), (998082119,49232158439108,0), (998649119,47275525780358,0), 
  (1000366200,49073841563266,1), (1003703400,20806165569016,1), (1009033319,50706054314483,1), (1009827119,47966768592233,1), (1019061119,31807551383483,1), (1020033000,18045727061266,0), 
  (1025136000,37797140521891,0), (1025703000,52207475643766,0), (1029445319,35238079917608,0), (1033414319,21541651306358,0), (1035342000,22329166125016,0), (1035342119,14889100266608,1), 
  (1037564640,43636366959166,0), (1038906119,18296209645358,0), (1042713119,44423677020983,1), (1043118000,47191243653766,0), (1044009119,686515716608,0), (1044576119,53700684375983,1), 
  (1049630400,33656482760266,0), (1049857319,19770105520733,1), (1050651119,17030819798483,0), (1054733400,53407896220891,0), (1058022119,46565396552858,0), (1060581600,18280674071641,1), 
  (1064988119,38232709979108,1), (1070269319,4302131123858,0), (1070787600,2812699674766,0), (1071630000,10086991516891,1), (1076166119,38923952790983,0), (1080297119,40374429510983,1), 
  (1081223640,53816144981041,1), (1081836000,49589818438141,0), (1085400119,22764735582233,0), (1086372000,54930896776891,1), (1089045000,5070759526891,0), (1091429640,38348170584166,1), 
  (1100660400,11287412094016,1), (1102426200,4335700230766,1), (1103949119,52990555148483,1), (1105245119,9253393844108,0), (1105812119,7296761185358,1), (1107529200,24087113691391,1), 
  (1110348119,46614501233483,1), (1116990119,7988003997233,0), (1120165319,52001662426358,1), (1124361119,37522580751608,0), (1125657119,48756220765358,0), (1130760119,31146526836608,1), 
  (1132253640,31447074314791,0), (1132866000,27220747771891,0), (1134521640,34117613484166,0), (1134972000,17921076718141,1), (1137402000,32561826110641,1), (1139624640,53869026944791,1), 
  (1140075000,37672490178766,0), (1140577319,36533688029483,1), (1142505000,52313239571266,0), (1143072000,11752773375016,0), (1149876119,4444912425983,1), (1151172119,15678552439733,0), 
  (1153456200,36937430882641,1), (1158559200,1718043025141,0), (1162917119,14413162592858,0), (1165185119,6586631957858,1), (1167048119,15863639312858,1), (1167744600,48264747517891,0), 
  (1172847600,13045359660391,1), (1177950600,32796773121016,1), (1178226000,25660729841266,0), (1178226119,16554882124733,1), (1178793000,40071064963141,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 68091636966979, [
  (119,62255967412952,0), (243119,54890265319202,1), (748440,486276869704,0), (826200,65646223871854,0), (1701000,44374076225104,1), (1701119,10696052756702,1), 
  (1944119,3330350662952,0), (2187000,14911267850104,0), (2449440,56170984698454,1), (3402000,20656515483229,0), (3402119,38538406671077,0), (3645119,31172704577327,1), 
  (3888000,70595975678854,0), (4228200,18211102388104,1), (5103000,76341223311979,0), (5103119,66380760585452,1), (5346119,59015058491702,1), (5589000,46878414936979,1), 
  (5783400,50973745301104,1), (5851440,8735863214704,1), (6609600,48528332205979,0), (6804000,52623662570104,0), (6804119,14820845929202,1), (7047119,7455143835452,0), 
  (7290000,23160854195104,1), (7552440,64420571043454,1), (8505000,28906101828229,0), (8505119,42663199843577,1), (8748119,35297497749827,1), (10206119,70505553757952,0), 
  (10449119,63139851664202,1), (10886400,59223331646104,1), (11712600,56777918550979,1), (11907000,60873248915104,1), (11907119,18945639101702,1), (12150119,11579937007952,1), 
  (12393000,31410440540104,1), (12587400,35505770904229,1), (12733200,58427835819979,0), (13608000,37155688173229,0), (13608119,46787993016077,0), (13851119,39422290922327,0), 
  (14094000,7692879798229,1), (14288400,11788210162354,1), (15114600,9342797067229,0), (15309000,13438127431354,1), (15309119,74630346930452,0), (15552119,67264644836702,1), 
  (16135200,10992714336229,1), (16815600,65027504895979,0), (17010000,69122835260104,0), (17010119,23070432274202,0), (17253119,15704730180452,1), (17690400,43755357249229,0), 
  (17758440,1517475162829,0), (18711119,50912786188577,0), (18954119,43547084094827,0), (19197000,15942466143229,0), (20412119,78755140102952,1), (21160440,33484622249704,1), 
  (21238200,19242300681229,1), (22113119,27195225446702,1), (22861440,9767061507829,0), (22939200,74927008509979,1), (23814000,53654860863229,1), (23814119,55037579361077,1), 
  (24057119,47671877267327,0), (24562440,65451769336579,0), (24640200,51209447768104,0), (25515000,29937300121354,0), (25515119,3477664704827,1), (25758119,75514231181702,1), 
  (26001000,474491746354,1), (26263440,41734208594704,1), (27021600,2124409015354,0), (27216119,31320018619202,0), (27459119,23954316525452,1), (28042200,3774326284354,0), 
  (28722600,57809116844104,0), (28917000,61904447208229,1), (28917119,59162372533577,1), (29160119,51796670439827,1), (29597400,36536969197354,0), (29665440,73701355681579,1), 
  (30618000,38186886466354,1), (30618119,7602457877327,1), (30861119,236755783577,0), (31104000,8724078091354,1), (31366440,49983794939704,0), (31444200,35741473371229,0), 
  (32319000,14469325724479,0), (32319119,35444811791702,0), (32562119,28079109697952,0), (33067440,26266234197829,1), (34020000,70154033553229,0), (34020119,63287165706077,0), 
  (34700400,44786555542354,1), (34768440,2548673455954,0), (34846200,67708620458104,1), (35526600,42341142447229,0), (35721000,46436472811354,0), (35721119,11727251049827,1), 
  (35964119,4361548956077,1), (36207000,16973664436354,1), (36469440,58233381284704,0), (37422000,22718912069479,1), (37422119,39569604964202,1), (37665119,32203902870452,1), 
  (37908000,72658372265104,0), (38102400,76753702629229,0), (38170440,34515820542829,0), (39123000,78403619898229,0), (39123119,67411958878577,1), (39366119,60046256784827,0), 
  (39871440,10798259800954,0), (39949200,75958206803104,0), (40629600,50590728792229,0), (40824000,54686059156354,1), (41067119,8486342128577,1), (41572440,66482967629704,0), 
  (41650200,52240646061229,0), (42525000,30968498414479,1), (42525119,43694398136702,0), (42768119,36328696042952,0), (43011000,1505690039479,1), (43273440,42765406887829,1), 
  (43351200,28523085319354,0), (44031600,3155607308479,1), (44226000,7250937672604,0), (44226119,71536752051077,1), (44469119,64171049957327,1), (44712000,57190397868229,1), 
  (44974440,19047846145954,0), (46170119,12611135301077,1), (46413000,33472837126354,1), (46675440,74732553974704,1), (47433600,35122754395354,0), (47628000,39218084759479,1), 
  (47628119,47819191309202,0), (47871119,40453489215452,1), (48376440,51014993232829,1), (49329000,15500524017604,0), (49329119,75661545223577,0), (49815000,65439984213229,0), 
  (50009400,69535314577354,1), (50077440,27297432490954,0), (51030000,71185231846354,1), (51030119,24101630567327,0), (51273119,16735928473577,1), (51856200,68739818751229,0), 
  (52536600,43372340740354,1), (52731119,51943984481702,1), (52974119,44578282387952,1), (53217000,18004862729479,0), (53411400,22100193093604,0), (53479440,59264579577829,0), 
  (54237600,19654779998479,0), (54432000,23750110362604,0), (54432119,384069825452,1), (54675119,72420636302327,1), (54918000,73689570558229,0), (55180440,35547018835954,0), 
  (55258200,21304697267479,0), (55938600,75339487827229,0), (56133000,32549620729,0), (56133119,28226423739827,1), (56376119,20860721646077,1), (56619000,49972009816354,0), 
  (56881440,11829458094079,1), (57834000,55717257449479,1), (57834119,56068777654202,0), (58320000,26254449074479,0), (59340600,27904366343479,0), (59535000,31999696707604,0), 
  (59535119,4508862997952,0), (59778119,76545429474827,1), (60021000,2536888332604,0), (60215400,6632218696729,1), (60283440,43796605180954,1), (61236000,8282135965729,0), 
  (61236119,32351216912327,1), (61479119,24985514818577,1), (61722000,58221596161354,0), (61916400,62316926525479,1), (61984440,20079044439079,0), (62742600,59871513430354,1), 
  (62937000,63966843794479,1), (62937119,60193570826702,1), (63180119,52827868732952,0), (63423000,34504035419479,0), (63617400,38599365783604,0), (63685440,75763752267829,0), 
  (63763200,61521430699354,0), (64443600,36153952688479,1), (64638000,40249283052604,0), (64638119,8633656170452,0), (64881119,1267954076702,0), (65318400,14881805041729,1), 
  (66144600,12436391946604,0), (66339000,16531722310729,1), (66339119,36476010084827,0), (66582119,29110307991077,0), (66825000,66471182506354,0), (67019400,70566512870479,0), 
  (67087440,28328630784079,0), (67165200,14086309215604,0), (67845600,68121099775354,0), (68040119,64318363999202,0), (68526000,42753621764479,0), (68788440,4611070042204,0), 
  (69741119,12758449342952,0), (69984119,5392747249202,1), (70227000,19036061022604,0), (71247600,20685978291604,1), (71442119,40600803257327,0), (71685119,33235101163577,1), 
  (72190440,36578217129079,0), (72268200,22335895560604,1), (73143000,1063747913854,0), (73143119,68443157171702,0), (73386119,61077455077952,1), (73629000,51003208109479,0), 
  (73823400,55098538473604,1), (74649600,52653125378479,0), (74844000,56748455742604,1), (74844119,16883242515452,0), (75087119,9517540421702,0), (75592440,68545364215954,0), 
  (76350600,28935564636604,1), (76545119,44725596429827,1), (76788119,37359894336077,1), (77031000,3568086625729,1), (77293440,44827803474079,0), (77371200,30585481905604,1), 
  (78246000,9313334258854,0), (78246119,72567950344202,0), (78489119,65202248250452,1), (78732000,59252794454479,1), (78926400,63348124818604,0), (78994440,21110242732204,0), 
  (79072200,6867921163729,1), (79947119,21008035687952,0), (80190119,13642333594202,1), (80433000,35535233712604,1), (80695440,76794950560954,0), (80773200,62552628992479,1), 
  (81891119,41484687508577,1), (82328400,15913003334854,0), (82396440,53077389819079,0), (83592119,69327041422952,1), (84097440,29359829077204,0), (85050000,73247628432604,1), 
  (85050119,25132828860452,0), (85293119,17767126766702,1), (85798440,5642268335329,1), (86556600,45434737326604,0), (86751000,49530067690729,1), (86751119,52975182774827,0), 
  (86994119,45609480681077,0), (87237000,20067259315729,1), (88257600,21717176584729,1), (88452000,25812506948854,0), (88452119,1415268118577,0), (88695119,73451834595452,0), 
  (88938000,75751967144479,1), (89200440,37609415422204,1), (90153000,2094946206979,0), (90153119,29257622032952,0), (90639000,52034406402604,0), (90901440,13891854680329,0), 
  (90979200,79051801682479,1), (91659600,53684323671604,0), (91854000,57779654035729,0), (91854119,57099975947327,0), (92097119,49734273853577,1), (92602440,69576562509079,1), 
  (93555119,5540061291077,0), (93798119,77576627767952,0), (94235400,8694615282979,1), (95061600,6249202187854,1), (95256000,10344532551979,1), (95256119,33382415205452,1), 
  (95499119,26016713111702,1), (96004440,22141441025329,0), (96082200,7899119456854,0), (96957000,66029240380729,0), (96957119,61224769119827,0), (97200119,53859067026077,0), 
  (97443000,36566432005729,0), (97705440,77826148854079,0), (98658119,9664854463577,0), (98901119,2299152369827,0), (99484200,39866266543729,0), (100359000,18594118896979,1), 
  (100359119,37507208377952,1), (100602119,30141506284202,1), (100845000,68533579092604,0), (101107440,30391027370329,0), (102060119,65349562292327,0), (102303119,57983860198577,0), 
  (102546000,44816018350729,0), (102740400,48911348714854,0), (102886200,71833413630604,1), (103761119,13789647636077,1), (104004119,6423945542327,1), (104247000,21098457608854,1), 
  (104509440,62358174457204,0), (104587200,48115852888729,1), (105462119,41632001550452,1), (105948000,76783165437604,1), (106210440,38640613715329,1), (107163000,3126144500104,0), 
  (107163119,69474355464827,0), (107406119,62108653371077,1), (107649000,53065604695729,0), (107911440,14923052973454,0), (107989200,680731404979,0), (108864000,58810852328854,0), 
  (108864119,17914440808577,0), (109107119,10548738714827,1), (109350000,29348043953854,1), (109544400,33443374317979,1), (109612440,70607760802204,1), (110370600,30997961222854,0), 
  (110565119,45756794722952,1), (110808119,38391092629202,0), (111051000,5630483211979,0), (111391200,32647878491854,0), (112266119,73599148637327,0), (112509119,66233446543577,0), 
  (112752000,61315191040729,0), (112946400,65410521404854,0), (113092200,8930317749979,1), (113967000,67060438673854,0), (113967119,22039233981077,1), (114793200,64615025578729,0), 
  (115668000,43342877931979,1), (115668119,49881587895452,0), (115911119,42515885801702,0), (116416440,55139786405329,0), (117369119,77723941809827,1), (118195200,17179904094979,0), 
  (119070000,75310025018854,1), (119070119,26164027153577,0), (119313119,18798325059827,0), (119818440,7704664921579,0), (120771000,51592464276979,1), (120771119,54006381067952,0), 
  (121014119,46640678974202,0), (121257000,22129655901979,1), (122277600,23779573170979,1), (122472000,27874903535104,1), (122472119,2446466411702,1), (122715119,74483032888577,1), 
  (123152400,2507425524229,1), (123298200,25429490439979,1), (124173000,4157342793229,0), (124173119,30288820326077,0), (124416119,22923118232327,0), (124659000,54096802988854,1), 
  (124921440,15954251266579,0), (124999200,1711929698104,0), (125874119,58131174240452,1), (126117119,50765472146702,1), (126360000,30379242246979,0), (126554400,34474572611104,0), 
  (126622440,71638959095329,0), (127380600,32029159515979,1), (127575000,36124489880104,0), (127575119,6571259584202,0), (127818119,78607826061077,1), (129276000,12406929138229,1), 
  (129276119,34413613498577,1), (129519119,27047911404827,1), (129762000,62346389333854,0), (129956400,66441719697979,1), (130782600,63996306602854,1), (130977000,68091636966979,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 89653584529627, [
  (4252500,88258433897752,0), (4252619,57250265089076,1), (6804119,69442668437201,0), (7314300,67076407782502,1), (12315359,75600742008851,1), (13914180,108292796971477,0), 
  (15503400,38447223573877,1), (22477500,46247935367752,1), (22963500,56897874042127,1), (25976819,24141000901076,1), (30924180,102712194443977,0), (39244619,62319601235951,1), 
  (45484859,107992500157601,0), (50179619,24494554601576,0), (52186680,95736441284602,1), (52731119,36686957949701,0), (53775900,25890867887002,0), (59365019,118831000805576,1), 
  (62208119,45941745992201,0), (65488500,42946367723377,1), (71903819,117494775790451,0), (73143119,8116699357826,1), (75150180,62980730797102,0), (75694619,20309102705951,1), 
  (85171619,29563890748451,1), (90459180,83180085597727,1), (91411859,75236789670101,0), (92160180,57400128269602,1), (94867319,101116920546701,1), (96106619,117848329490951,0), 
  (99022500,21135223994002,1), (105292019,86075290318076,1), (106822800,9207985921252,0), (110419200,12351840885502,0), (113422680,50424375110227,0), (114375359,58858934426351,0), 
  (119070119,101470474247201,0), (121621619,113662877595326,1), (121986000,114488998883377,0), (127016219,52966026130076,0), (127132859,119820951166976,0), (129786300,102561760810627,0), 
  (136386180,17668664622727,1), (137338859,42481079182601,0), (145435500,92383227070252,1), (150096359,103443095923226,0), (151219019,53319579830576,1), (153396180,12088062095227,0), 
  (154062119,106539810394076,1), (160258500,101932643196502,1), (167548619,80907167107826,1), (173059859,87065240679476,1), (174182519,36941724586826,1), (187960500,78431720751502,0), 
  (191556900,81575575715752,1), (194618700,60393549600502,1), (195906719,3832460398826,0), (196023359,70687385435726,1), (197146019,20563869343076,1), (197622180,98466083825227,1), 
  (198531000,89376287509627,1), (199989119,73784099906576,1), (206229359,119456998828226,0), (206671500,47071160895877,0), (210924000,45676010264002,1), (212931180,118665438625852,1), 
  (213475619,48151456620326,0), (214520400,48819865228252,0), (221494500,56620577022127,0), (229192859,103079143584476,1), (232648319,2849789084201,1), (232891200,47837193913627,0), 
  (236439119,31773601376576,1), (241950359,37931674948226,1), (244458000,23864866534627,1), (244944000,34514805209002,1), (245916119,41028389419076,0), (249196500,33119654577127,1), 
  (251203680,106109082938977,1), (252156359,86701288340726,0), (252904680,80329125610852,1), (255854700,15081483426127,0), (264797219,80808380044451,1), (266036519,97539788988701,0), 
  (271163700,35280838226752,1), (275119859,70323433096976,1), (275868180,47573415123352,1), (279814619,112934972917826,0), (282730500,11308510847752,0), (287760719,64430524800701,0), 
  (289000019,81161933744951,1), (290530800,125490758151877,1), (291177180,67772769923977,1), (297130680,40597661963977,0), (301538819,79825708729826,1), (305694000,104662285737127,1), 
  (310724219,48052669556951,0), (314028900,117060928743877,1), (314140680,35017059436477,0), (325741500,8006943203377,0), (325741619,80179262430326,1), (333687719,31674814313201,1), 
  (333804359,98529739350101,0), (334927019,48406223257451,1), (336992400,84305218256377,1), (343966500,92105930050252,1), (344452500,102755868724627,1), (348705000,101360718092752,0), 
  (352301400,104504573057002,0), (352413180,22460703749602,0), (355363200,83322546941752,0), (356651219,15296959069451,1), (360733619,85248598577201,0), (366973859,4812012121976,1), 
  (370429319,30692142998576,1), (371668500,68605007605252,1), (373675680,15484950590227,0), (375376680,115814478638977,1), (382239000,79549574363377,1), (389937359,114543642255101,0), 
  (393392819,14314287754826,0), (397183619,43238100047201,0), (406660619,52492888089701,0), (412900859,98165787011351,0), (416356319,124045917887951,0), (416599200,38010480767377,0), 
  (428652000,24688092062752,1), (429624119,36115032845951,0), (432904500,23292941430877,0), (434911680,96282369792727,1), (435864359,81787931767601,1), (436612680,70502412464602,0), 
  (440559119,124399471588451,1), (443475000,34237508189002,0), (448621859,16640463131351,0), (463522619,108021616344701,0), (471468719,59517168227576,0), (471585359,262607887601,0), 
  (472708019,76248577171826,0), (474885180,57946056777727,1), (481747500,21681152502127,1), (486486119,91643761100951,1), (489547800,9753914429377,1), (494548859,109994238020726,1), 
  (495671519,59870721928076,0), (496147680,50970303618352,1), (497736900,107234215597627,1), (498514619,113090952491576,1), (504711000,115034927391502,1), (513045900,1324085021377,1), 
  (516107700,106251544283002,0), (517395719,26761457740076,0), (517512359,93616382776976,1), (521478119,96713097247826,1), (528160500,92929155578377,0), (531173819,42156641669201,0), 
  (532413000,91534004946502,1), (536009400,94677859910752,1), (536121180,12633990603352,0), (540475859,77238527533226,0), (555376619,42510195369701,1), (557383680,5658237443977,1), 
  (557928119,54702598717826,1), (563439359,60860672289476,1), (566433000,80372799891502,1), (572692680,25857592244602,0), (573747300,57795623144377,0), (574393680,77634916477,0), 
  (577100819,9400931181701,0), (577343700,60939478108627,0), (578340119,26132340125951,1), (581256000,89922216017752,0), (587525519,120468786329951,0), (589056300,77994977945002,1), 
  (590368619,47579531516576,1), (592652700,81138832909252,1), (595656180,119211367133977,1), (597245400,49365793736377,0), (601303619,9754484882201,1), (603855119,21946888230326,1), 
  (604219500,57166505530252,0), (609249719,87359522141951,0), (609366359,28104961801976,0), (610489019,104090931086201,1), (612666180,113630764606477,1), (613332119,31201676272826,1), 
  (615616200,48383122421752,0), (618619680,86455656646477,0), (626818619,5569032986576,1), (627183000,24410795042752,1), (631921500,33665583085252,0), (632213219,70981666898201,1), 
  (635517900,36809438049502,1), (636295619,14823821029076,1), (642492000,44610149843377,0), (642535859,60496719950726,0), (642978000,55260088517752,0), (647230500,53864937885877,1), 
  (647230619,103108259771576,0), (649782119,115300663119701,1), (650292300,32682911770627,0), (655293359,121458736691351,1), (658481400,4053727562002,1), (659259119,124555451162201,1), 
  (665941500,22504378030252,0), (670194000,21109227398377,0), (673255800,126036686660002,0), (673902180,68318698432102,0), (678256859,105080881447601,0), (682222619,108177595918451,1), 
  (688905000,115858152919627,1), (691918319,53621140339826,0), (695164680,61342945272727,1), (695709119,82544952632201,0), (696753900,117606857252002,1), (696865680,35562987944602,1), 
  (701220359,88703026203851,0), (703728000,125407569045877,0), (714881819,37243285096076,0), (718128180,28587234785227,1), (726691500,92651858558377,0), (727177500,103301797232752,1), 
  (728149619,75421885430951,1), (731430000,101906646600877,1), (734491800,80724620485627,1), (735026400,105050501565127,1), (738088200,83868475449877,0), (739084619,37596838796576,0), 
  (750141000,70546086745252,0), (751113119,59044030187201,0), (753397200,104067830250502,0), (758101680,116360407147102,0), (762048119,21218983552826,0), (769994219,98824020812576,0), 
  (771233519,115555429756826,1), (783772319,114219204741701,0), (785011619,4841128309076,0), (787563119,17033531657201,0), (787927500,47339792384002,0), (794197019,99177574513076,0), 
  (797040119,26288319699701,0), (803280359,71961218621351,0), (803722500,78189085859002,1), (807975000,76793935227127,0), (807975119,114572758442201,0), (810526619,655676413451,1), 
  (811036800,55611909111877,1), (816037859,6813749985101,1), (817636680,96828298300852,0), (819225900,26982724903252,0), (820003619,9910464455951,1), (826200000,34783436697127,1), 
  (829699319,81463494254201,1), (834646680,91247695773352,0), (837596700,26000053588627,1), (840600180,64072587813352,1), (841509000,54982791497752,1), (842967119,119642094589076,0), 
  (852662819,65085639010451,0), (853902000,11282514252127,0), (853902119,81817047954701,1), (864472500,22227081010252,1), (865930619,103264239345326,0), (872272800,10299842937502,1), 
  (875626319,48707783766701,1), (875869200,13443697901752,1), (884928359,83789669630726,1), (887922000,121309197127,0), (888894119,86886384101576,1), (892174500,124835643942127,1), 
  (895236300,103653617826877,0), (895770900,1870013529502,0), (898589819,32329928522951,0), (902380619,61253740815326,0), (902745000,9670725323377,1), (909014519,17288298294326,1), 
  (911857619,70508528857826,0), (917145180,38959876439602,1), (918097859,116181427779476,0), (918846180,13179919111477,0), (921553319,15952073279201,1), (925708500,103024500212752,0), 
  (930855359,51033959143226,1), (931978019,910443050576,0), (933508800,91097262140002,0), (934821119,54130673614076,0), (941061359,99803572535726,1), (948672000,70268789725252,1), 
  (953702219,93910664239451,0), (953818859,34656103899476,1), (954941519,110642073183701,1), (957784619,37752818370326,0), (963981000,90468144525877,0), (964024859,83425717291976,0), 
  (968719500,99722932568377,1), (968719619,126037257112826,0), (971271119,12120175084076,0), (976665719,77532808995701,1), (978381180,119757295642102,1), (979970400,49911722244502,1), 
  (980748119,21374963126576,1), (986944500,57712434038377,1), (991683000,66967222080877,0), (995391180,114176693114602,0), (998341200,48929050929877,1), (999629219,61154953751951,1), 
  (999745859,1900393411976,0), (1002253500,77911788839002,0), (1003711619,4997107882826,0), (1014646619,93281546625326,1), (1018242900,37355366557627,0), (1022709359,111632023545101,0), 
  (1026675119,114728738015951,1), (1032915359,34292151560726,1), (1036370819,60172282437326,1), (1036613700,36372695243002,0), (1037610119,76903691381576,0), (1048666500,23050306538377,0), 
  (1049638619,98350882772201,1), (1055878859,17914296316976,1), (1059334319,43794427193576,0), (1063489500,32599722664627,1), (1071630000,116404081427752,1), (1075882500,115008930795877,0), 
  (1077889680,61888873780852,1), (1079590680,36108916452727,1), (1083537119,44147980894076,0), (1086453000,125953497554002,0), (1091483219,121753018153826,0), (1091599859,62498457813851,1), 
  (1094899680,56308271253352,0), (1095565619,65595172284701,0), (1100853180,29133163293352,1), (1105261319,11038716706076,1), (1106500619,27770125650326,1), (1109416500,93197787066502,1), 
  (1114446719,105375162910076,0), (1117863180,23552560765852,1), (1124769359,94890215962601,0), (1125211500,124047080541502,0), (1129464119,11392270406576,1), (1132015619,23584673754701,0), 
  (1137410219,88997307666326,1), (1140714900,72840719585752,0), (1147689000,80641431379627,0), (1148175000,91291370054002,0), (1151188319,104392491595451,1), (1152427500,89896219422127,1), 
  (1156023900,93040074386377,1), (1156135680,10996205078977,1), (1160373719,72619452422576,1), (1162089180,109930582495852,1), (1162998000,100840786180252,1), (1164456119,16461606553451,0), 
  (1170696359,62134505475101,1), (1171138500,58535659566502,1), (1174151819,88014636351701,0), (1175391000,57140508934627,0), (1175391119,104746045295951,0), (1177942619,116938448644076,0), 
  (1178987400,60284363898877,0), (1179099180,104349979968352,1), (1183453859,123096522215726,1), (1186447500,78735014367127,0), (1190700000,77339863735252,1), (1193761800,56157837620002,1), 
  (1197115319,71636781107951,1), (1197358200,59301692584252,1), (1206417359,106718666971976,1), (1208925000,35329365205252,0), (1209411000,45979303879627,0), (1210383119,109815381442826,1), 
  (1213663500,44584153247752,1), (1215670680,117573581609602,0), (1216623359,29378794987601,0), (1217371680,91793624281477,0), (1220078819,55258925864201,1), (1221318119,71990334808451,1), 
  (1229264219,23485886691326,1), (1232374500,13223593392127,1), (1236627000,11828442760252,0), (1240335180,59037913793977,0), (1243042319,38881070620451,1), (1247197500,22773009518377,1), 
  (1256310119,77059670955326,1), (1258594200,13989626409877,1), (1262550359,122732569876976,0), (1269796619,51427027669076,1), (1270161000,116126784407752,0), (1270647000,667237705252,1), 
  (1275191219,116839661580701,0), (1275307859,57585101240726,0), (1276430519,7461585148076,0), (1278607680,46481558107102,1), (1285513859,106354714633226,0), (1290208500,19471441874002,0), 
  (1290208619,22856769077201,0), (1293270300,124398901135627,1), (1298154719,100461806336951,1), (1302237119,44303960467826,0), (1313172000,112825216763377,1), (1316880180,33925202420227,1), 
  (1321118219,84083951093201,1), (1322833680,6750094460227,1), (1323742500,123769783521502,0), (1325200619,27926105224076,1), (1331440859,73599004145726,0), (1334896319,99479135022326,0), 
  (1336135619,116210543966576,1), (1338687119,2293461937826,0), (1339731900,83213361240127,1), (1339843680,1169491932727,0), (1346706000,91014073034002,0), (1348164119,11548249980326,1), 
  (1351444500,100268861076502,1), (1359099119,99832688722826,1), (1361650619,112025092070951,0), (1371127619,121279880113451,1), (1374408000,67513150589002,1), (1377367859,40843293658226,0), 
  (1377469800,46331124473752,1), (1381066200,49474979438002,0), (1382062619,83454833479076,0), (1384614119,95647236827201,0), (1392778800,66530479274377,1), (1393119000,36152590733377,1), 
  (1396375200,69674334238627,0), (1400331359,24465438414476,0), (1400967900,37901295065752,0), (1403786819,50345569291076,1), (1405026119,67076978235326,0), (1407577619,79269381583451,0), 
  (1407942000,45702006859627,1), (1412972219,18572530118201,0), (1413088859,85427455155101,1), (1414211519,35303939062451,0), (1415742300,33774768786877,0), (1416388680,102166265935852,1), 
  (1426750319,33967714047326,1), (1430541119,62891526339701,1), (1430905500,12946296372127,1), (1431391500,23596235046502,0), (1435644000,22201084414627,0), (1436052359,69049599911351,1), 
  (1453504619,46513671095951,0), (1454014800,21218413100002,1), (1459015859,52671744667601,1), (1460138519,2548228574951,1), (1462203900,118698714268252,0), (1462981619,55768459138451,1), 
  (1473916500,9644728727752,0), (1477512900,12788583692002,1), (1477624680,56854199761477,0), (1480574700,117716042953627,0), (1481862719,95548449763826,0), (1481979359,36293889423851,1), 
  (1483102019,112279858708076,0), (1485945119,39390603894701,0), (1492185359,85063502816351,1), (1492627500,104393654249002,1), (1495640819,110943633692951,0), (1498887180,49878446602102,0), 
  (1499431619,13757960608451,0), (1500588180,24098489273977,0), (1504942859,19916034180101,0), (1506065519,95902003464326,1), (1507936500,124593009049627,1), (1508908619,23012748650951,0), 
  (1512189000,123197858417752,0), (1518604319,94565778449201,0), (1518847200,105159687266752,0), (1527906359,3538178936351,0), (1530414000,81187359887752,1), (1530900000,91837298562127,1), 
  (1531872119,6634893407201,1), (1538748900,93586002894502,1), (1538860680,11542133587102,0), (1541810700,72403976779252,0), (1545358619,107111735497826,0), (1550753219,46414884032576,1), 
  (1551992519,63146292976826,0), (1557119700,92603331579877,1), (1558116000,57686437442752,1), (1561712400,60830292407002,0), (1561824180,104895908476477,1), (1568322119,90733880254076,1), 
  (1568686500,68631004200877,0), (1573833359,96891953825726,0), (1574956019,46768437733076,1), (1576486800,56703766128127,1), (1580083200,59847621092377,0), (1583086680,97920155317102,1), 
  (1584039359,19552081841351,0), (1596388500,45130081755877,0), (1596680219,13659173545076,1), (1596796859,80514098581976,0), (1599984900,48273936720127,0), (1600096680,92339552789602,1), 
  (1606959000,56074648514002,1), (1607445000,66724587188377,0), (1611697500,65329436556502,1), (1619643719,123390803678201,0), (1619760359,64136243338226,0), (1621359180,85363799630227,0), 
  (1622948400,15518226232627,1), (1623726119,67232957809076,1), (1629922500,23318938026502,1), (1637722800,11391699953752,1), (1638257400,35717581033252,0), (1641319200,14535554918002,1), 
  (1653372000,1213166213377,0), (1656385319,122408132363576,1), (1657624619,13030055930951,1), (1660176119,25222459279076,0), (1661220900,2961870545752,1), (1668681000,21412521014002,1), 
  (1672933500,20017370382127,0), (1679348819,106030277119826,0), (1680588119,122761686064076,0), (1683139619,8844604035326,1), (1688650859,15002677606976,1), (1692616619,18099392077826,0), 
  (1695897000,113371145271502,1), (1698958800,92189119156252,0), (1702555200,95332974120502,0), (1712737019,74610791647451,0), (1714267800,112388473956877,0), (1714608000,82010585415877,0), 
  (1717864200,115532328921127,1), (1720867680,27495377768977,1), (1722456900,83759289748252,0), (1722568680,1715420440852,0), (1729431000,91560001542127,0), (1734461219,41501527459451,0), 
  (1734577859,108356452496351,0), (1737231300,79632763469377,1), (1737877680,21914775241477,0), (1744783859,31016580511976,0), (1752880500,69454229729002,0), (1761507119,95075311723451,1), 
  (1768189500,89653584529627,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 50117933251864, [
  (145800,110440433740114,0), (6804119,79520631533582,0), (11226600,28899511902739,0), (13923900,9880402543489,0), (15683339,62531336360732,0), (20412119,78125480901707,1), 
  (22599000,68003591041864,0), (22963500,92700356885614,0), (23109300,26913371996989,0), (26637660,74291647591639,0), (28066619,85222551507332,1), (30520919,109517236672082,0), 
  (30992339,76725477571982,0), (31711619,82596895349207,1), (36843660,9144178955389,0), (39366119,89693965954832,1), (43375500,88514904989989,0), (43375619,99416692718582,1), 
  (45450839,20070230173232,0), (47020619,96791036560457,1), (47968319,103674935081957,1), (53105339,27167300778857,0), (54675119,103888107166082,0), (55622819,110772005687582,1), 
  (56546219,7537791354332,1), (57153600,114064359170239,1), (59850900,95045249810989,0), (63277319,117869076293207,1), (64200719,14634861959957,0), (66339000,4987843246864,0), 
  (68526000,27058952932489,1), (69036300,112078219264489,0), (71855219,21731932565582,1), (72564660,33347009482264,0), (75694619,17284781607332,0), (80117100,30537297427114,1), 
  (82770660,94309026222889,1), (82814400,11518188067864,1), (89302500,47570266880614,0), (91489500,69641376566239,0), (91756919,40184316140207,0), (91999800,28551157521364,0), 
  (95528160,75929433116014,1), (99882839,14489627645732,0), (107537339,21586698251357,0), (112266119,37180842792332,0), (114817500,10811080666864,0), (114963300,71133581155114,0), 
  (115191839,28683768856982,1), (118491660,118511856749764,0), (123565619,41652257239832,1), (126044100,115702144694614,1), (137416500,28696738456864,1), (138874619,55846398451082,0), 
  (140745719,85605568016207,0), (147476819,69827367578207,0), (151704900,13155973592239,1), (152239619,88255487663582,0), (160380000,71279162090614,1), (160744500,95975927934364,0), 
  (160890300,30188943045739,1), (174624660,12419750004139,0), (174668400,55738397225989,1), (175956419,118252092802082,0), (181156500,91790476038739,0), (183610919,125349163407707,1), 
  (188811119,108151548848582,0), (191265419,6336748636457,1), (200110619,112622963296082,1), (204120000,8263414295614,0), (204120119,122345690059832,1), (206195339,42999227514482,1), 
  (206307000,30334523981239,0), (208712819,494447046332,1), (210345660,36622580531014,0), (213849839,50096298120107,1), (217290719,30466788695582,0), (217898100,33812868475864,1), 
  (220595400,14793759116614,1), (221504339,57193368725732,1), (224021819,14688588257582,0), (224945219,37563859301207,1), (227083500,50845837929364,0), (228784619,33116708342957,1), 
  (229270500,72916947614989,0), (229780800,31826728570114,1), (244093619,47310849554207,1), (250047000,93428261563114,0), (252501419,63113313481457,1), (260627339,37418624986982,0), 
  (275562000,56669075349364,1), (275707800,116991575837614,0), (275936339,51612766198232,1), (279236160,38260366055389,1), (280665119,67206910739207,0), (284310119,64581254581082,0), 
  (298161000,74554733139364,1), (298671300,33464514094489,1), (299619119,78775395792332,1), (300566819,85659294313832,0), (305329619,104087414399207,0), (309144719,115631635963082,0), 
  (309752100,78033077633989,1), (312449400,59013968274739,0), (316799219,122728706568707,0), (318937500,95066047087489,1), (321124500,117137156773114,0), (321634800,76046937728239,1), 
  (332715600,120615501267739,0), (336700919,15071604766457,1), (337172339,108389331043232,0), (341901119,123983475584207,0), (344452500,58306860873739,0), (344598300,118629361361989,1), 
  (348126660,39898151579764,1), (352009919,29265745977707,1), (352481339,122583472254482,0), (353200619,2345404654832,0), (359285339,58831154250107,1), (360855119,9442475260457,1), 
  (364864500,54121408978114,0), (366939839,65928224855732,0), (367051500,76192518663739,1), (368509619,16539545866082,0), (377111819,30520514993207,0), (378642600,79670863158364,0), 
  (381296160,17333106577264,0), (381874619,48948635078582,0), (385689719,60492856642457,1), (401606100,122253286792114,0), (404303400,103234177432864,0), (413245919,86042310822707,0), 
  (417017160,41535937104139,1), (418446119,68844696263582,0), (420900419,93139381428332,1), (421371839,60347622328232,1), (433755000,55759194502489,1), (435942000,77830304188114,1), 
  (436452300,36740085143239,1), (437400119,80413181316707,1), (443484839,10789445535107,1), (445054619,87510251922332,1), (450186660,18970892101639,1), (451139339,17886516140732,0), 
  (458905500,120412727821864,0), (460363619,101704393133582,0), (462234719,5354077321832,1), (462944160,591298994764,0), (466074119,906926363582,1), (469889219,12451147927457,1), 
  (470496600,123891072316489,0), (473150160,61553315735389,1), (473193900,104871962957239,0), (477543719,19548218533082,1), (479682000,14814556393114,1), (481869000,36885666078739,1), 
  (489037619,22198138180457,0), (496157400,21344901214114,1), (497916839,5208843007607,1), (502645500,57396980026864,0), (505099919,45097672713332,0), (505571339,12305913613232,1), 
  (508871160,85756146262264,0), (510300119,27900058154207,1), (513225839,19402984218857,1), (513945119,25274401996082,1), (520029839,81760151591357,1), (525609000,99979403660614,1), 
  (527684339,88857222196982,1), (531834660,2229084519139,0), (537856319,53449512334457,1), (538779719,76324783378082,1), (542040660,63191101259764,0), (545510819,60546582940082,1), 
  (548572500,16452341917489,0), (550273619,78974703025457,1), (550759500,38523451603114,1), (551269800,123542717935114,0), (557928119,86071773631082,1), (565004160,105773524893514,0), 
  (565047900,22982686738489,0), (565582619,93168844236707,0), (573723000,81105875236864,1), (573990419,108971308163957,1), (581644919,116068378769582,0), (582116339,83276619669482,0), 
  (589770839,90373690275107,0), (594499500,101617189184989,0), (596686500,123688298870614,0), (597051000,22275579337489,1), (598144619,103342178657957,1), (600725160,3866870043514,0), 
  (602154119,113064905421707,0), (605799119,110439249263582,0), (608277600,1057157988364,0), (610931160,64828886784139,0), (610974900,108147534005989,1), (613453619,117536319869207,0), 
  (619650000,40161237127489,0), (620014500,64858002971239,1), (626818619,23835923704832,1), (631241100,43639581622114,0), (633938400,24620472262864,1), (634473119,30932994310457,1), 
  (640426500,60672551075614,0), (642613500,82743660761239,1), (642978000,107440426604989,1), (643123800,41653441716364,1), (656858160,23884248674764,1), (656901900,67202895896614,1), 
  (658189919,60929599448957,0), (658661339,28137840348857,0), (663390000,103254974709364,1), (665844419,68026670054582,1), (666315839,35234910954482,0), (673498919,75123740660207,0), 
  (673970339,42331981560107,0), (674689619,48203399337332,0), (679821660,66466672308514,0), (680774339,104689148932607,1), (682344119,55300469942957,0), (686353619,65023196706707,1), 
  (688540500,41799022651864,0), (688905000,66495788495614,0), (696083339,118883290143857,0), (697653119,69494611154207,1), (698600819,76378509675707,1), (699524219,99253780719332,1), 
  (703363619,94806629761082,0), (706255319,83475580281332,1), (707178719,106350851324957,1), (709317000,62310336599989,1), (712014300,43291227240739,0), (715542660,90669502835389,1), 
  (725748660,25522034199139,0), (725792400,68840681420989,0), (734977800,85873650874489,1), (738506160,7142441092264,1), (739935119,114702690946082,1), (746058600,4332729037114,0), 
  (750515339,113302687616357,0), (755244119,2787346780457,0), (757319339,49550369611982,0), (758169839,120399758221982,0), (761469660,49724864726014,1), (764973839,56647440217607,0), 
  (766543619,7258761227957,0), (772628339,63744510823232,0), (775145819,21239730355082,0), (780394500,86019231809989,1), (781852619,21452902439207,1), (784433160,92307288359764,0), 
  (787563119,46764921046082,1), (794639160,27159819723514,1), (794682900,70478466945364,0), (795217619,53861991651707,1), (799032719,65406213215582,1), (803358000,2492170066864,1), 
  (803868300,87511436398864,0), (817646400,113060890579114,0), (819405839,51066837690107,1), (826321500,45074593700614,0), (826588919,90955667395832,0), (826686000,69771359544364,1), 
  (826831800,3984374655739,0), (827060339,58163908295732,0), (840566160,112324666991014,0), (843088619,78229467284207,1), (847098000,65585907648739,0), (847098119,87952194047957,1), 
  (849285000,87657017334364,0), (849649500,112353783178114,0), (850743119,85326537889832,1), (858397619,92423608495457,1), (860268719,122182778060582,1), (860876100,91135361828989,0), 
  (863573400,72116252469739,1), (864108119,117735627102332,0), (867923219,3170363289332,0), (872248500,4129955591239,1), (876287160,10418012141014,1), (895722300,5622160180114,1), 
  (899250660,53000435774764,1), (900679619,11522202910457,0), (915988619,25716344121707,0), (918175500,89294802858739,0), (918914339,17219270186357,1), (923643119,32813414727332,0), 
  (929766600,92773147353364,0), (932463900,73754037994114,0), (934942619,37284829174832,1), (935890319,44168727696332,0), (941139000,5767741115614,0), (941649300,90787007447614,1), 
  (945177660,12055797665389,0), (951199319,58362868907582,1), (955383660,73017814406014,1), (955962119,76790988992957,0), (964102500,48350164749364,1), (964467000,73046930593114,0), 
  (964612800,7259945704489,1), (979678919,106787594131457,0), (984879119,89589979572332,0), (987066000,90932588383114,0), (987804839,81092905636982,1), (992533619,96687050177957,1), 
  (994987919,120981735342707,1), (995459339,88189976242607,1), (996178619,94061394019832,1), (1007842500,111443902331239,0), (1014068160,13693583189764,1), (1017572339,38631799449482,1), 
  (1019142119,115352605836707,1), (1020089819,122236504358207,0), (1021013219,19002290024957,0), (1024274160,74655599930389,0), (1024317900,117974247152239,1), (1024852619,14555139066707,0), 
  (1025226839,45728870055107,0), (1032507119,21652209672332,0), (1033357500,74684716117489,1), (1033503300,8897731228864,0), (1037031660,56276006823514,0), (1040161619,28749280277957,0), 
  (1055956500,92570373907489,0), (1056466800,51480154862614,0), (1059995160,98858430457264,1), (1076733119,48645341462957,0), (1078920000,9043312164364,0), (1079284500,33740078008114,1), 
  (1082958660,15331368714139,1), (1088032619,53116755910457,1), (1090511100,12521656658989,1), (1093164660,76293385454764,1), (1095687119,60213826516082,0), (1101883500,51625735798114,1), 
  (1102248000,76322501641864,0), (1102393800,10535516753239,0), (1111943819,81291866248832,1), (1116128160,118875809088514,0), (1125211500,118904925275614,1), (1139091660,35348747345389,0), 
  (1139135400,78667394567239,0), (1140423419,3607106095832,1), (1145623500,114719473379989,0), (1148175000,35377863532489,1), (1148549339,104021902978232,0), (1151849160,16969154238514,1), 
  (1153278119,119616047519207,1), (1156203839,111118973583857,0), (1156923119,116990391361082,1), (1162055160,77931170979139,0), (1164577619,124087461966707,0), (1171138500,77960287166239,0), 
  (1172232119,5075047195457,0), (1173179819,11958945716957,1), (1181757719,41931287366207,0), (1185018660,120513594612889,0), (1185062400,37722756457864,1), (1189412219,49028357971832,1), 
  (1191550500,73774835270614,0), (1194102000,120542710799989,0), (1194247800,54755725911364,1), (1200906119,51678277619207,1), (1205328600,99324289450864,0), (1216968419,74577812152082,1), 
  (1220739660,18606939762889,1), (1237477619,71574338804207,1), (1239552839,118337361635732,1), (1240029000,79598072690614,0), (1240174800,13811087801989,1), (1243703160,61189363396639,1), 
  (1247207339,125434432241357,1), (1248777119,76045753251707,1), (1254861839,6422017470107,1), (1262628000,97483730480614,1), (1266666660,103771787030389,0), (1274219100,100962074975239,1), 
  (1277451119,122648983675457,1), (1285591500,13956668737489,0), (1285956000,38653434581239,0), (1286101800,98975935069489,0), (1292760119,10733639509832,0), (1299879900,124525389249739,0), 
  (1301639339,119853829713857,0), (1306368000,34467982685614,1), (1308555000,56539092371239,1), (1308919500,81235858214989,1), (1312593660,62827148921014,0), (1314022619,16435559483582,0), 
  (1316948339,7938485548232,0), (1322799660,123789165661639,1), (1323752339,70295652920732,0), (1329331500,77050406319364,0), (1329331619,30629700694832,0), (1331406839,77392723526357,0), 
  (1331518500,99121516004989,0), (1332976619,28004044536707,1), (1333924319,34887943058207,1), (1335557160,105409572554764,0), (1339061339,84489794131982,0), (1342502219,64860284707457,0), 
  (1345806900,83580751140364,0), (1346715839,91586864737607,0), (1350156719,71957355313082,0), (1353996119,67510204354832,0), (1354992300,100613720593864,1), (1357811219,79054425918707,1), 
  (1368726660,82844527552264,0), (1368770400,53689397239,1), (1369305119,81704345566082,1), (1375258500,36105768209989,1), (1377955800,17086658850739,1), (1381484160,64464934445389,1), 
  (1382913119,80309194934207,0), (1390567619,87406265539832,0), (1393493339,78909191604482,0), (1398222000,78688191843739,1), (1398222119,94503336145457,1), (1400297339,15156873600107,0), 
  (1401147839,86006262210107,1), (1401867119,91877679987332,1), (1405876619,101600406751082,0), (1409521619,98974750592957,0), (1415606339,29351014811357,1), (1423737000,41929005629989,1), 
  (1425778319,120052790325707,0), (1430541119,12371425034207,0), (1434356219,23915646598082,1), (1437617160,84482313076639,0), (1437660900,1691474921614,0), (1442010719,31012717203707,1), 
  (1444149000,37743553734364,1), (1446336000,59814663419989,1), (1446846300,18724444375114,0), (1453504619,33662636851082,0), (1460580660,955251333514,0), (1461912419,49465100778332,1), 
  (1462383839,16673341678232,1), (1467112500,80325977368114,0), (1467112619,32267486219207,0), (1469566919,56562171383957,0), (1469664000,984367520614,1), (1473338160,108685143603514,0), 
  (1477221419,63659241989582,1), (1478412119,36738900666707,1), (1484496839,93224650261982,1), (1490076119,53558698036082,1), (1492263000,18870025310614,1), (1502323319,64914011005082,1), 
  (1503246719,87789282048707,1), (1503854100,22348369805239,0), (1506507660,86120098601014,0), (1507086119,83342131090457,0), (1507460339,114515862078857,1), (1509977819,72011081610707,0), 
  (1513039500,39381339258739,0), (1515226500,61452448944364,0), (1515591000,86149214788114,1), (1518555719,101983423259957,0), (1519265160,67740505494139,0), (1529471160,2593036857889,1), 
  (1536003000,81963762892489,1), (1538190000,104034872578114,1), (1538457419,120435806834582,0), (1538700300,62944653533239,0), (1542228660,110322929127889,1), (1546583339,94741118340107,1), 
  (1551312119,110335262881082,1), (1561518000,45204576678739,1), (1562611619,114806677328582,0), (1565192160,26795867384764,0), (1570266119,121903747934207,0), (1572744600,23986155329614,0), 
  (1575441900,4967045970364,0), (1576350839,52280012152607,0), (1577920619,2891333162957,1), (1584117000,63090234468739,1), (1585575119,9988403768582,0), (1587446219,39747573333707,1), 
  (1588155660,69378291018514,1), (1591285619,35300422375457,1), (1594177319,23969372895707,0), (1595708100,66568578963364,1), (1598405400,47549469604114,1), (1598940119,42397492981082,0), 
  (1602755219,53941714544957,1), (1607080500,105672658102489,1), (1607445000,4259938569364,0), (1607590800,64582439057614,0), (1614249119,56591634192332,0), (1621325160,46813246016014,0), 
  (1622656919,72394098119582,1), (1623128339,39602339019482,1), (1627857000,74486673739,1), (1627857119,55196483560457,0), (1630408500,46842362203114,0), (1630782839,46699409625107,0), 
  (1637965919,86588239330832,1), (1638437339,53796480230732,1), (1644288660,89395669649764,0), (1646811119,66764968613582,0), (1650820500,42656910307489,1), (1650820619,76487695377332,0), 
  (1653007500,64728019993114,0), (1655413319,80745937740707,0), (1657046160,71016076542889,1), (1664598600,68206364487739,1), (1667252160,5868607906639,1), (1667295900,49187255128489,0), 
  (1667830619,106271128431707,0), (1670722319,94940078951957,0), (1671645719,117815349995582,1), (1676335500,5897724093739,0), (1676481300,66220224581989,1), (1680009660,113598500176639,0), 
  (1687562100,110788788121489,1), (1696747500,1712272198114,0), (1699201919,17255318798957,0), (1706856419,24352389404582,1), (1707327839,117670115681357,1), (1710525600,27261726378364,0), 
  (1712056619,7154774845457,1), (1714982339,124767186286982,0), (1719711119,14251845451082,0), (1721786339,61014868282607,0), (1721898000,66365805517489,1), (1725936660,72653862067264,1), 
  (1727365619,21348916056707,1), (1731010619,18723259898582,1), (1733489100,69844150012114,0), (1737095339,75209009493857,0), (1738665119,25820330504207,1), (1744861500,108948229151239,1), 
  (1745226000,7535509618114,1), (1748190719,62676570674957,1), (1759684619,65326490322332,0), (1763499719,76870711886207,0), (1765638000,3350057722489,1), (1767825000,25421167408114,0), 
  (1768189500,50117933251864,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 98387124351317, [
  (4131000,55657386675692,0), (4252500,58109732196317,0), (4981500,72823805320067,1), (6804119,2920503606421,0), (11907119,54419759539546,0), (14094119,76490869225171,0), 
  (19440000,112433951520692,1), (22215179,95393513836021,0), (22963500,57442486241942,0), (25685219,4303522493671,1), (29767619,45502927240171,0), (45222419,75362616975046,0), 
  (48648719,46885946127421,0), (50058000,99877595833817,1), (57834119,13475121430171,1), (58563000,19322811523817,1), (59000519,25246379929171,1), (60021119,35546231115796,1), 
  (65367000,30544675301942,0), (65590679,91753990448521,0), (68185919,117945040608796,1), (68890500,101662695400067,1), (74844000,95718140533817,0), (80676000,87321240146942,0), 
  (80797619,56057545063921,1), (82984619,78128654749546,1), (88452000,118161868090067,1), (91854000,60718057290692,0), (111517679,50809352339146,0), (119070000,105605512403192,1), 
  (119799000,120319585526942,1), (120771000,13828864315067,1), (121621619,89723136398296,1), (126724619,15112906954546,1), (127891019,26884165453546,0), (128911619,37184016640171,1), 
  (134481179,93391775972896,0), (135108000,50986664995067,0), (136080000,70605429160067,0), (137032679,56086661251021,0), (137076419,119582826133171,0), (149566500,90596811195692,0), 
  (149688000,93049156716317,1), (150854519,69466589087296,1), (151389000,1272508628192,1), (151875119,79766440273921,0), (157444679,9864714229771,0), (160039919,36055764390046,0), 
  (163466219,7579093542421,0), (164875500,21263890663817,0), (167548619,48778498288921,1), (180408179,52447137863521,1), (195615000,11159880497567,0), (196781519,28521950977921,0), 
  (199017000,79825555075067,0), (205923179,57724446775396,0), (206671500,108213837497567,0), (210802500,65484099821942,1), (214326000,10492634543192,0), (220765619,81404225798296,0), 
  (228930419,37693549914421,1), (235588500,61324644521942,0), (241420500,52927744135067,0), (243729119,123986649432046,0), (244944000,124045764233192,0), (249075000,81316026557567,1), 
  (249196500,83768372078192,1), (249298679,54084923387896,0), (264505500,14435451546317,1), (264505619,18388478003296,0), (265234500,29149524670067,1), (265672019,30159736502296,1), 
  (266206500,48768288835067,0), (272262179,96667347021646,1), (274813679,59362232299771,1), (274857419,122858397181921,0), (278283719,94381726334296,1), (279814500,71212016391317,0), 
  (280543500,85926089515067,1), (282366119,9471645703921,1), (289656119,83042011322671,1), (295002000,125536235715692,0), (295123500,1879095859442,0), (296824500,36211933148192,0), 
  (297777179,101944655933521,1), (297820919,39331335438796,0), (311161500,73369733828192,0), (318189179,55722708912271,1), (320740679,18417594190396,0), (321489000,29600132327567,0), 
  (325620000,112979880028817,1), (340929000,43646959496942,0), (341050500,46099305017567,0), (343704179,61000017824146,1), (347174219,96019511858671,1), (351256619,11109431228296,0), 
  (356238000,100423524341942,1), (356359500,102875869862567,1), (357526019,74379945660421,0), (358546619,84679796847046,1), (359761500,45432059063192,0), (366667679,103582441457896,1), 
  (366711419,40969120963171,0), (367416000,73820341485692,1), (375070500,102208623908192,0), (380052000,76645304876942,0), (381510119,1152735103921,1), (382725000,4487420953817,0), 
  (386856000,87867168655067,0), (387079679,57360494436646,1), (389674919,83551544596921,1), (390379500,32875703376317,0), (398034000,61263985798817,0), (404473619,43735158737671,0), 
  (409819500,46922530545692,0), (413343000,118040550643817,1), (425250000,106151440911317,1), (425250119,64246472685796,0), (425979000,120865514035067,1), (428652000,48707630111942,0), 
  (433006679,16415856327271,0), (435601919,42606906487546,0), (440559000,36818520379442,0), (441288000,51532593503192,1), (455970179,58998279961021,1), (471177000,24262164692567,0), 
  (471906000,38976237816317,0), (472343519,35073093075421,0), (472878000,58595001981317,1), (473364119,45372944262046,0), (478933679,101580703594771,1), (486364500,78586384016942,0), 
  (487215000,95752802661317,0), (496327619,87955367895796,0), (504448679,106858012506646,1), (505197000,80371483583192,1), (507918719,15768021164296,0), (516982500,66030028330067,1), 
  (518270519,120237940342921,1), (519291119,4428306152671,0), (526459500,5094008185067,0), (527455919,86827115645671,0), (532413000,125258938695692,0), (542254619,47010729786421,0), 
  (543469500,96203410318817,1), (550375679,65913374397271,0), (551124000,124591692741317,0), (556105500,99028373710067,1), (558778500,26870489786942,1), (562909500,110250237488192,1), 
  (563031119,67522043734546,0), (565218119,89593153420171,0), (566433000,55258772209442,1), (570564000,12529034533817,0), (570787679,19691427376021,0), (571414500,29695453178192,0), 
  (572386500,49314217343192,0), (573382919,45882477536296,0), (581742000,112035337054442,0), (586723500,86472018023192,0), (587695500,106090782188192,0), (601182000,126082164223817,1), 
  (601303500,2425024367567,0), (602032500,17139097491317,0), (603855119,101187635068921,0), (608958119,26577405625171,1), (611145119,48648515310796,1), (619266179,67551159921646,0), 
  (619309919,4937839426921,1), (622736219,102570653956171,0), (626818619,17660573325796,1), (631800000,113525808536942,1), (631921500,115978154057567,0), (632650500,4582741804442,1), 
  (633088019,80931087757921,0), (639678179,21329212900396,0), (642229679,110133583555396,1), (642978000,86922625680692,1), (647109000,44192888005067,0), (647959500,61359306649442,1), 
  (649782119,60242996959546,1), (662539500,103421798370692,1), (677848500,34088877838817,0), (679015019,39986449648546,0), (681250500,102754552416317,1), (688156679,69188945446021,0), 
  (688200419,6575624951296,1), (691626719,104208439480546,0), (693036000,88413097163192,0), (695709119,19298358850171,0), (696559500,33421631884442,0), (701978519,82568873282296,1), 
  (702999119,92868724468921,1), (704214000,61809914306942,1), (708568679,22966998424771,0), (711120179,111771369079771,0), (711163919,49158048585046,1), (711868500,90198196729442,1), 
  (716121000,49920804574442,0), (716850000,64634877698192,0), (717822000,84253641863192,1), (723654000,75856741476317,0), (723775619,113380038417046,1), (725962619,9341662725796,0), 
  (733131000,14920721331317,1), (742486500,77641841042567,0), (746739000,37364448887567,1), (746739119,29852976673921,1), (748926119,51924086359546,0), (762048000,94141013732567,0), 
  (762777000,108855086856317,1), (770869019,84206658806671,0), (771889619,94506509993296,1), (777459179,24604783949146,0), (778086000,39522166324442,0), (780054419,50795834109421,1), 
  (792544500,79132312525067,1), (792666119,115017823941421,1), (793395000,96298731169442,1), (794853119,10979448250171,0), (802974179,29882092861021,1), (803722500,52529129668817,1), 
  (807853500,9799391993192,1), (807975000,12251737513817,1), (808704000,26965810637567,0), (815629619,31490762198296,1), (819031500,109305694513817,1), (823386179,109769631216646,0), 
  (825937679,72464516494771,0), (833490119,22573929898921,0), (838471500,123352521683192,0), (840780119,96144295517671,0), (841995000,68361056404442,0), (847948500,62416501538192,0), 
  (848901179,115046940128521,0), (853780500,54019601151317,1), (853902000,56471946671942,1), (856453619,65156353532671,1), (857304000,125137621249442,0), (861556619,116655609465796,1), 
  (862285500,99574302218192,0), (863743619,12617233774546,0), (864958500,27416418295067,1), (869089500,110796165996317,0), (869313179,68824993107271,0), (871908419,95016043267546,1), 
  (876865500,15527308562567,0), (877594500,30241381686317,1), (884398500,41463245464442,0), (884520119,33128547722671,1), (886707119,55199657408296,0), (887922000,112581265562567,0), 
  (892053000,69851527886942,1), (892174500,72303873407567,0), (892276679,111407416741021,1), (892903500,87017946531317,0), (893875500,106636710696317,0), (903231000,43248345030692,0), 
  (907483500,2970952875692,1), (908650019,87482229855421,1), (909670619,97782081042046,0), (910885500,71636627453192,0), (921261719,25594734310546,0), (922792500,59747517720692,0), 
  (923521500,74461590844442,1), (930447119,118293394990171,0), (931613519,3955168112296,1), (938830500,5128670312567,1), (940798919,96653828791921,1), (953289000,44738816513192,0), 
  (953410500,47191162033817,0), (953410619,34766333247046,0), (961167179,113045202265396,1), (964467000,18135633656942,1), (968598000,101515381358192,1), (968719500,103967726878817,0), 
  (971271119,25849500947671,0), (978561119,99419866566421,1), (979776000,74912198501942,1), (984028500,34634806346942,1), (986682179,118322511177271,0), (987430500,103300480924442,1), 
  (990152219,27232519834921,0), (999337500,91411371191942,0), (1000504019,5592953636671,0), (1001524619,15892804823296,0), (1002739500,33967560392567,1), (1009689419,98291614316296,0), 
  (1013115719,69814943468671,1), (1014525000,19626105139442,1), (1023030000,65180806206317,0), (1024488119,58475228457046,1), (1025703000,119132407660067,1), (1032609179,77377873067896,1), 
  (1033357500,21411204705692,1), (1037610000,107243297927567,0), (1040161619,27487286472046,0), (1045143000,7069749452567,0), (1045264619,78986542405171,1), (1048666500,78187769550692,1), 
  (1052797500,35458031875067,0), (1053648000,52624450519442,0), (1063975500,8854849018817,0), (1068228000,94686942240692,1), (1068228119,121568966038921,0), (1068957000,109401015364442,1), 
  (1075984679,73738349680396,1), (1082006219,71452728993046,0), (1083415500,22901676188192,0), (1084266000,40068094832567,0), (1085238000,59686858997567,0), (1086088619,112652133739546,0), 
  (1098948179,116320773314146,0), (1099575000,96844659677567,0), (1101543419,16402338097546,1), (1104969719,114035152626796,0), (1109052119,29125071996421,0), (1114033500,10345320501317,0), 
  (1114155000,12797666021942,1), (1114155119,80624327929546,0), (1115321519,92395586428546,0), (1121911679,32793711571021,1), (1124463179,121598082226021,1), (1124506919,58984761731296,1), 
  (1127933219,30508090883671,0), (1129342500,67121885346317,0), (1130193000,84288303990692,1), (1132015619,71707495630171,1), (1144651500,123898450191317,0), (1144875179,75376135204771,0), 
  (1150896719,73090514517421,0), (1154979119,114289919263921,0), (1161248519,51450948319171,0), (1163484000,125683549757567,0), (1170433919,18040123621921,1), (1171138500,27962346803192,0), 
  (1175269500,111342094504442,0), (1177942619,30762857520796,1), (1183045619,82262113453921,0), (1184212019,94033371952921,1), (1185232619,104333223139546,1), (1186447500,84738911648192,0), 
  (1193397419,60622547255671,0), (1196823719,32145876408046,1), (1199083500,87563875039442,0), (1200055500,107182639204442,1), (1200906119,73345281154546,1), (1208196119,20806161396421,0), 
  (1213542000,1064535863192,0), (1213663500,3516881383817,1), (1215364500,37849718672567,1), (1216360919,103204970889421,1), (1217065500,72182555961317,1), (1224720000,100570838383817,1), 
  (1228972500,60293446228817,1), (1228972619,41317475344546,0), (1229701500,75007519352567,1), (1231159619,63388585030171,1), (1232374500,2849635429442,1), (1236729179,119596344362896,1), 
  (1242750719,117310723675546,1), (1244281500,117070011073817,1), (1246833119,32400643045171,1), (1251936119,83899898978296,1), (1253102519,95671157477296,0), (1254123119,105971008663921,0), 
  (1259469000,45284745021317,0), (1259692679,36069282619771,0), (1262287919,62260332780046,1), (1265714219,33783661932421,1), (1274899500,104513655386942,0), (1274899619,372837235171,1), 
  (1276066019,12144095734171,1), (1276600500,12737007298817,1), (1290087000,32728389334442,0), (1290208500,35180734855067,0), (1290937500,49894807978817,0), (1292760119,117565490312671,0), 
  (1305619679,121234129887271,0), (1308919500,34513488900692,0), (1311641219,118948509199921,1), (1315723619,34038428569546,0), (1321993019,97308943001671,1), (1330182000,85345498879442,1), 
  (1331134679,401953422271,1), (1331178419,63898118304421,0), (1336135500,79400944013192,1), (1366632000,64392242805692,0), (1366753619,44593046393296,0), (1368940619,66664156078921,1), 
  (1370155500,9400777526942,0), (1374510179,122871915411646,0), (1375137000,109946943872567,1), (1376109000,3456222660692,1), (1377105419,22953480195046,1), (1377810000,37789059949442,1), 
  (1385464500,66177342371942,1), (1389717000,25899950216942,1), (1389717119,87175470027046,1), (1391418000,60232787505692,1), (1393119000,94565624794442,0), (1397473679,39344853668521,1), 
  (1400025179,2039738946646,0), (1400068919,65535903828796,0), (1403495219,37059232981171,0), (1404904500,80224169541317,0), (1405026000,82676515061942,1), (1405755000,97390588185692,0), 
  (1412680619,3648408283921,1), (1413847019,15419666782921,0), (1414867619,25719517969546,1), (1420437179,81927277302271,1), (1421064000,28057667653817,0), (1422036000,47676431818817,0), 
  (1422988679,44622162580396,1), (1423032419,108118327462546,1), (1430541119,120841061361421,1), (1435644000,70120159375067,0), (1435644119,46230831917671,0), (1437345000,104452996663817,1), 
  (1437831119,68301941603296,1), (1443400679,124509700936021,0), (1445995919,24591265719421,1), (1450831500,124444378699442,1), (1450953000,787238843192,1), (1460794619,110884365237046,1), 
  (1462009500,97841195843192,1), (1469664000,119992888817,1), (1476468119,79896423252046,0), (1481571000,114340368533192,0), (1484973000,56896557733817,0), (1490926500,50952002867567,1), 
  (1491879179,46259948104771,0), (1495349219,81279442139296,0), (1496758500,42555102480692,0), (1496880000,45007448001317,1), (1504534619,47868617442046,1), (1505263500,88109803547567,0), 
  (1505701019,59639875941046,1), (1506721619,69939727127671,0), (1512067500,99331667325692,0), (1512291179,38001083521,0), (1514842679,88842371738521,1), (1515591000,44340202046942,1), 
  (1518312719,123861865773046,1), (1519843500,4062809891942,1), (1522395119,38951785142671,0), (1523245500,72728484469442,1), (1527376500,29998746793817,1), (1529685119,112522150761421,0), 
  (1535152500,60839374736942,0), (1535881500,75553447860692,1), (1536853500,95172212025692,0), (1537849919,68811474877546,0), (1538554500,3395563937567,0), (1546209000,31783846360067,1), 
  (1550461500,117615939581942,1), (1550461619,6923979332671,0), (1552162500,25839291493817,0), (1553863500,60172128782567,0), (1560769679,47897733629146,0), (1564239719,82917227663671,0), 
  (1565649000,45830673529442,1), (1565770500,48283019050067,0), (1566499500,62997092173817,1), (1568322119,124116632410171,1), (1574591519,61277661465421,0), (1575612119,71577512652046,0), 
  (1581181679,1675786607896,1), (1581808500,119773657018817,0), (1582780500,13282935806942,1), (1587203219,125499651297421,1), (1596267000,33274317842567,0), (1596388500,35726663363192,0), 
  (1597555019,103860085099171,1), (1604145179,44258210241646,1), (1606696679,6953095519771,1), (1611576000,90050882687567,0), (1611697500,92503228208192,1), (1612426500,107217301331942,1), 
  (1614249119,83171994300796,0), (1619352119,8561764857046,0), (1627108679,86840633875396,1), (1629660179,49535519153521,0), (1637212619,125754417934546,0), (1644502619,73215298176421,0), 
  (1645717500,22503061721942,0), (1652667419,29504622292546,0), (1653372000,50891344144442,0), (1656093719,1027951444921,0), (1657503000,8161606468817,0), (1661026500,79279626566942,0), 
  (1665279119,93726612124546,0), (1666445519,105497870623546,0), (1667466119,115797721810171,1), (1668681000,107667908989442,0), (1673035679,45895995766021,0), (1675587179,8590881044146,1), 
  (1682289000,4002151168817,0), (1683139619,84809779825171,1), (1683990000,38334988457567,1), (1688121000,121714736158817,1), (1688242619,10199550381421,1), (1690429619,32270660067046,1), 
  (1691644500,66723270880067,0), (1695775500,23993533204442,1), (1695897000,26445878725067,1), (1695999179,88478419399771,0), (1699299000,95111553302567,1), (1706953500,123499835725067,1), 
  (1711206000,83222443570067,1), (1711206119,52781974015171,1), (1712372519,64553232514171,1), (1712907000,117555280858817,1), (1713393119,74853083700796,0), (1714608000,25778632770692,0), 
  (1726393500,11437177517567,0), (1727244000,28603596161942,1), (1728216000,48222360326942,0), (1734169619,95364397648921,0), (1735336019,107135656147921,1), (1741702500,68213742362567,1), 
  (1741824000,70666087883192,1), (1741926179,47533781290396,1), (1742553000,85380161006942,1), (1743525000,104998925171942,0), (1744477679,10228666568521,1), (1744521419,73724831450671,1), 
  (1752030119,86447565349546,1), (1757011500,124990307207567,0), (1757133000,1333167351317,0), (1758299519,23608594404796,0), (1759320119,33908445591421,0), (1768189500,98387124351317,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (238206805711875, 224798482884683, [
  (2084400,92222392487933,0), (2479680,229752817795208,1), (2646119,88112837913454,0), (3294000,100449063315308,1), (3432359,211874965502554,0), (3882719,158427466923079,1), 
  (4752119,11264012735329,1), (5103119,117559278061579,0), (6604319,18803218033954,1), (6696000,108698649660308,1), (6804119,119621674647829,0), (7212359,110588377600054,0), 
  (10206000,11340436207808,0), (10810800,134557174477433,1), (11799000,121073029177808,0), (12852119,100487217430954,0), (14764680,127205876423333,0), (14958119,23638392252829,0), 
  (15201000,129322615522808,1), (15717359,120900360531304,1), (16934519,10154246953204,1), (17418359,122962757117554,1), (19867680,139580255940833,0), (20442359,232498931365054,1), 
  (20455200,232052881035683,1), (21357119,110799200362204,0), (22113119,138183243924079,0), (23463119,33950375184079,1), (24222359,131212343462554,0), (25164119,36012771770329,1), 
  (25315319,41489580482704,1), (25407000,154071374557808,1), (25558200,6220454841308,1), (25923359,133274740048804,1), (27246359,2541711998179,0), (27820800,175805106202433,0), 
  (28161119,119048786707204,0), (29300400,158219083247933,1), (30618119,148495226855329,1), (31098719,191425812303079,0), (31563000,89596928897183,1), (32119319,49739166827704,0), 
  (32702400,166468669592933,0), (33669119,46324754701579,1), (33912000,174695340420308,0), (34063200,26844420703808,1), (34428359,143586722980054,0), (36666119,129360769638454,0), 
  (37805400,178843049110433,0), (38200680,78166668705833,0), (38367119,131423166224704,0), (39015000,187069719937808,1), (39603719,201737795234329,1), (40824000,85586713312808,1), 
  (40824119,160869606372829,0), (41980680,193202567183333,0), (42174119,56636737632829,0), (42417000,195319306282808,0), (42933359,153898705911304,1), (43303680,90541048223333,1), 
  (45171000,122595274277183,0), (46531800,221177831099933,1), (46872119,141735149155954,0), (47671200,59842766083808,0), (48573000,130844860622183,1), (48573119,143797545742204,1), 
  (49933800,229427417444933,1), (50485680,213826533045833,1), (50830319,72425529276454,1), (51413400,211841394490433,1), (51438359,164210688842554,1), (52655519,53464575264454,0), 
  (53139359,166273085428804,0), (53676000,143219240139683,0), (54356519,55526971850704,1), (54432000,118585058692808,0), (55036800,3594991250558,1), (55588680,226200912563333,1), 
  (56025000,228317651662808,1), (58314719,224424157683079,1), (59184119,77260703495329,1), (59335319,82737512207704,0), (59535000,130959438210308,1), (59918400,232465360352933,1), 
  (61036319,84799908793954,0), (61279200,92841111463808,0), (61644359,176585068360054,0), (63882119,162359115018454,1), (64530000,10734811813433,0), (64681200,101090697808808,1), 
  (65021400,6632934158558,1), (66339119,191805555166579,0), (67284000,176217585519683,1), (67840319,93049495138954,1), (68040000,151583404072808,0), (68040119,193867951752829,0), 
  (68520719,236798537200579,0), (68644800,36593336630558,0), (69390119,89635083012829,1), (69633000,23109191330933,1), (70519680,156537738983333,0), (71366519,76150937713204,1), 
  (71442000,159832990417808,1), (72387119,172671097949704,0), (72598680,29242038576458,1), (73526400,27256900021058,1), (74088119,174733494535954,1), (74736000,35483570848433,1), 
  (74874359,60288816413179,0), (75324719,6841317833704,0), (76194119,97884669357829,0), (76545119,204179934684079,0), (78654359,197209034222554,1), (81648000,184581749452808,0), 
  (82593119,185045477467204,0), (83241000,56107536710933,0), (84127680,189536084363333,1), (84294000,217465517244683,1), (85050000,192831335797808,1), (85050119,214491917615329,0), 
  (85530719,19215697351204,1), (86400119,110259048875329,1), (86551319,115735857587704,1), (86643000,64357123055933,1), (87134400,60255245401058,0), (87159359,207521017153804,1), 
  (89397000,229839896762183,0), (90077519,98837300161954,1), (90153000,205205715315308,0), (90757800,90215647873058,0), (91884359,80912782275679,0), (92632680,210160050225833,1), 
  (94035719,29527680282454,1), (94711680,82864349818958,0), (94905119,120571031806579,0), (95056319,126047840518954,0), (95639400,80879211263558,1), (97365359,219895396671304,1), 
  (97902000,12257056912808,1), (99262800,110839613735558,1), (99814680,95238729336458,0), (100251000,97355468435933,1), (100389359,91224765206929,1), (100402200,187711354431308,0), 
  (100742400,93253590781058,1), (101137680,230784016088333,0), (102060119,235115883477829,0), (102540719,39839663213704,1), (103005000,24631436430308,0), (103561319,136359823450204,0), 
  (103761119,237178280064079,1), (104241719,41902059799954,0), (105354000,109729847953433,0), (107163000,8246841328433,0), (108108000,37005815947808,1), (108319680,115862695198958,1), 
  (108894359,101536748138179,0), (109247400,113877556643558,0), (109809119,218043822847204,0), (110595359,103599144724429,0), (111045719,50151646144954,0), (113422680,128237074716458,1), 
  (113616119,143257394255329,1), (113859000,130353813815933,1), (113967119,11345853869704,1), (114745680,25575555756458,0), (115592519,129773248955704,1), (117293519,131835645541954,0), 
  (117369000,32995600363433,1), (117399359,111848731069429,1), (117973800,156212338633058,1), (119113200,233084079328808,1), (120015000,65879368155308,0), (120771000,41245186708433,1), 
  (121375800,164461924978058,1), (122121119,153569377186579,0), (122472119,21657836800954,0), (122880359,12624539753179,0), (124097519,140085231886954,1), (125118000,78253747672808,1), 
  (125798519,142147628473204,1), (125874000,53619566225933,0), (125904359,122160714000679,1), (126478800,176836304495558,0), (127030680,161235420096458,1), (127467000,163352159195933,0), 
  (127618200,15501239479433,1), (128520119,2523379584079,0), (129276119,29907423145954,0), (130221000,90628127190308,1), (130432680,169485006441458,0), (130626119,163881360117829,0), 
  (130777319,169358168830204,1), (131385359,22936522684429,1), (132478319,171420565416454,0), (132721200,27875618996933,0), (133456680,70948280653958,1), (133623000,98877713535308,0), 
  (135324119,10772965929079,1), (136123200,36125205341933,1), (136463400,179874247403558,0), (136858680,79197866998958,0), (138261719,83149991524954,1), (139282319,179670151761454,1), 
  (139482000,86617911605933,0), (139962719,85212388111204,0), (141075000,196350504575933,0), (141591359,35310902201929,0), (141961680,91572246516458,0), (142808519,162771594335704,1), 
  (144040680,202483351821458,0), (145530119,23147345446579,1), (146178000,208724884093433,0), (147636119,184505325980329,0), (149143680,214857731338958,0), (149488319,192044531278954,0), 
  (149580000,216974470438433,1), (151313519,173083577266954,1), (152334000,144250438432808,0), (153014519,175145973853204,0), (153090000,119616256985933,0), (154035119,33459328377829,0), 
  (154683000,229348849955933,1), (155736000,152500024777808,1), (155736119,35521724964079,1), (156492119,62905768525954,0), (157096800,12875775888683,0), (157842119,196879705497829,1), 
  (157993319,202356514210204,0), (158085000,237598436300933,1), (158601359,55934868064429,0), (159543119,198942102084079,0), (159818519,183395560198204,0), (160302359,57997264650679,0), 
  (160839000,164874404295308,1), (161519519,185457956784454,1), (161595000,140240222848433,0), (161625359,165471042311929,1), (162540119,43771311309079,0), (162751680,9649271007083,1), 
  (164997119,73217751457204,0), (166153680,17898857352083,0), (167106359,66246850995679,0), (168048119,209254085015329,1), (168199319,214730893727704,1), (168291000,24140389624058,0), 
  (168442200,114496275619433,0), (168807359,68309247581929,1), (169177680,157568937276458,1), (170704800,45874121268683,0), (171831359,177845421829429,0), (171844200,122745861964433,0), 
  (172184400,28288098314183,0), (172579680,165818523621458,1), (174447000,197872749675308,1), (174852119,217503671360329,0), (175003319,222980480072704,0), (175586400,36537684659183,0), 
  (175683719,128522716422454,0), (176553119,219566067946579,0), (176704319,225042876658954,0), (176796000,44764355486558,0), (177312359,78621230513179,0), (179550000,210247129192808,1), 
  (179550119,64395277171579,1), (179761680,50897202732083,0), (180689400,48912064176683,0), (181899000,57138735004058,1), (183357119,227815654291579,1), (183708119,95904113905954,1), 
  (185209319,235354859590204,1), (185817359,88933213444429,1), (186187680,198816869001458,0), (188841359,198469387691929,1), (189194400,69536030039183,0), (190404000,77762700866558,1), 
  (190555200,168118586861933,1), (191290680,211191248518958,1), (191457000,913875688433,1), (191457119,78832053275329,0), (192693719,149146682284954,1), (193563119,1983228097204,1), 
  (193714319,7460036809579,0), (193806000,86012287211558,1), (195539519,226705888509454,1), (196023359,101307592961929,0), (197316000,226860879470933,0), (198261119,87081639620329,0), 
  (198472680,96269927629583,1), (198909000,98386666729058,1), (199047359,210843767209429,1), (199795680,231815214381458,1), (199962119,89144036206579,0), (200718119,116528079768454,1), 
  (201874680,104519513974583,0), (202068119,12295211028454,0), (202219319,17772019740829,0), (202419000,1028453276558,0), (202827359,109557179306929,1), (203769119,14357607614704,0), 
  (204528359,111619575893179,1), (205851359,219093353554429,0), (206425800,132494777891183,0), (206977680,116893893492083,0), (207905400,114908754936683,0), (208300680,14232374532083,0), 
  (209223119,126840062699704,1), (209703719,169770648147454,1), (210573119,22607193959704,0), (210724319,28084002672079,1), (211404719,171833044733704,0), (212274119,24669590545954,1), 
  (212425319,30146399258329,1), (212517000,131385012109058,1), (214250519,11185445246329,0), (214326000,29902005484058,0), (215482680,137517859354583,1), (216057359,231467733071929,1), 
  (216972119,109768002069079,0), (217620000,143759391626558,1), (217758359,233530129658179,0), (219078119,32919176890954,0), (219429119,139214442217204,1), (220585680,149892238872083,0), 
  (220779119,34981573477204,0), (221908680,47230719912083,0), (227011680,59605099429583,0), (227178000,87534532310933,1), (229284119,45293556408454,1), (230985119,47355952994704,0), 
  (232281000,99908911828433,0), (232961519,33871807695079,0), (233982119,130391967931579,0), (234630000,185007323351558,0), (234768359,15947289808804,1), (235516680,80229065292083,1), 
  (236439119,159838408079704,1), (237384000,112283291345933,1), (237595680,191140170597083,1), (237789119,55605539339704,0), (238140000,87649109899058,1), (238548359,152867507618179,0), 
  (239490119,57667935925954,0), (239641319,63144744638329,1), (239884200,49530783152558,1), (240619680,92603444809583,1), (241466519,44183790626329,0), (243135000,205631289214058,0), 
  (243286200,57780369497558,1), (243626400,201529411559183,0), (244944119,170150391010954,1), (245424719,213080976458704,0), (246445319,71394330983329,1), (246645119,172212787597204,1), 
  (247028400,209778997904183,1), (249971519,54495773557579,1), (250992000,145281636725933,0), (251203680,224138515977083,1), (251778359,36571255671304,0), (252131400,222153377421683,0), 
  (252526680,121476997017083,0), (252693119,153078330380329,0), (253929719,223392959389954,1), (255150119,182524770528454,1), (256306680,236512895494583,0), (260177519,66870153075079,1), 
  (260253000,141271421141558,1), (261198119,163390313311579,0), (261846000,12797208399683,1), (261997200,103153094395058,0), (263655000,149521007486558,1), (264135719,235767338907454,0), 
  (264811680,18930055645208,1), (265005119,88603884719704,1), (265156319,94080693432079,1), (265356119,194899150045954,1), (265739400,16944917089808,1), (266706119,90666281305954,0), 
  (268002000,186529568450933,1), (268682519,77182136006329,1), (269362800,46905319561808,1), (269914680,31304435162708,1), (270502200,123777060257558,0), (271404119,175764692829079,1), 
  (273105000,198903947968433,0), (273861000,174269766521558,0), (275454000,45795553779683,1), (275970359,198240232515679,1), (276507000,207153534313433,0), (277867800,67529285424308,1), 
  (278208119,184014279174079,0), (278419680,51928401025208,0), (278994359,69569601051304,0), (282366000,194893732384058,0), (282749400,58192848814808,0), (282846719,20246895644329,1), 
  (283867319,116767055880829,0), (283959000,66419519642183,1), (284845680,199848067294583,0), (285692519,97806101868829,0), (286713000,231902293348433,1), (286924680,72552366887708,1), 
  (287499359,79881583982554,1), (290520119,119539833513454,0), (290871000,215517698246558,0), (291475800,100527630804308,0), (292221119,121602230099704,1), (292572119,227897495425954,1), 
  (296004359,90193566913804,1), (296357400,91191194194808,0), (296578800,112902010321808,1), (296919119,206700641622829,0), (297567000,99417865022183,1), (297718200,189773751017558,0), 
  (298620119,208763038209079,1), (299376119,236147081770954,0), (299856719,40870861506829,0), (299980800,121151596666808,0), (300532680,105550712267708,1), (300726119,131914213030954,0), 
  (300877319,137391021743329,1), (302427119,133976609617204,0), (303186359,231238577895679,0), (304479000,10309237914683,0), (304509359,100505549845054,1), (305083800,133525976184308,0), 
  (305635680,117925091785208,1), (306223200,210397716880058,1), (306958680,15263572825208,0), (308826000,47317798879058,1), (309231119,142226195962204,0), (309582000,22683617432183,0), 
  (309990359,1281358528804,0), (311175000,132416210402183,0), (311691359,3343755115054,0), (312061680,27637952342708,0), (312228000,55567385224058,1), (313014359,110817532776304,0), 
  (313588800,154149942046808,0), (314140680,138549057647708,1), (314715359,112879929362554,1), (314728200,231021682742558,1), (315068400,136563919092308,1), (316866719,61494827369329,0), 
  (317331000,67941764741558,1), (317887319,158014987605829,0), (318087000,43307583294683,1), (319680000,153040176264683,1), (319831200,5189256548183,0), (320196359,13655738046304,1), 
  (321489000,51557169639683,0), (322645680,159173023510208,1), (323220359,123191912293804,1), (323573400,157187884954808,0), (323968680,56511504550208,1), (325371719,71806810300579,1), 
  (326241119,162850161824704,1), (326592000,63931549157183,1), (326592119,30938621439079,0), (327196800,187148287426808,0), (327748680,171547403027708,0), (327942119,164912558410954,0), 
  (328293119,33001018025329,1), (328701359,23967720977554,0), (329071680,68885884067708,0), (330939000,100940110121558,1), (331619519,153490809697579,1), (332299800,199522666944308,0), 
  (332640119,11804164222204,0), (333288000,186038521644683,1), (333439200,38187601928183,0), (334174680,81260263585208,0), (334341000,109189696466558,0), (334341119,13866560808454,0), 
  (335577719,84181189818079,0), (336253680,192171368890208,0), (336447119,175224541342204,1), (336598319,180701350054579,1), (336798119,43313000956579,1), (340200000,96929894537183,1), 
  (340230359,143815878156304,0), (341356680,204545748407708,1), (341931359,145878274742554,0), (341944200,58811567790683,1), (342846119,24178543739704,0), (344082719,94493172749329,1), 
  (344547000,133938455501558,0), (345303000,109304274054683,0), (345686400,210810196197308,1), (345711359,44591686840054,0), (347047200,71185947308183,1), (347412359,46654083426304,1), 
  (347949000,142188041846558,1), (348735359,154127861087554,1), (349861680,225169714270208,1), (350298000,227286453369683,1), (350436359,156190257673804,1), (350449200,79435533653183,1), 
  (351184680,122508195310208,1), (352107119,61874570232829,1), (353052000,154562421364058,1), (353457119,195848507204704,0), (353608319,201325315917079,0), (353808119,63936966819079,0), 
  (354191400,231434162059808,1), (354288719,106867552266829,1), (354412800,14938172474933,1), (355158119,197910903790954,0), (355401000,1454027175308,0), (355552200,91809913170683,0), 
  (357134519,184426758491329,1), (358155119,42740113015954,0), (359294400,5601735865433,0), (360504000,13828406692808,0), (361092719,115117138611829,0), (362313000,150552205779683,1), 
  (363906000,22077993037808,1), (364014119,76311346336579,1), (364422359,67278049288804,0), (364792680,155506540690208,0), (367416000,162926585297183,1), (367799400,26225701727933,0), 
  (369160200,124808258550683,0), (369895680,167880920207708,1), (370062119,57176889119704,1), (370818119,84560932681579,1), (372168119,218534869653454,1), (372319319,224011678365829,1), 
  (372411000,42701958900308,1), (372902400,38600081245433,1), (372927359,77590032220054,1), (373869119,220597266239704,1), (375165000,208184732606558,0), (375951359,187126206467554,0), 
  (376525800,68560483717433,1), (377514000,55076338417808,1), (378400680,188504886070208,0), (379323119,94872915612829,0), (381432359,87902015151304,0), (382525319,236386057883329,1), 
  (382768200,157806603930683,0), (384350519,217425103871329,0), (385371119,75738458395954,1), (385582680,73583565180833,0), (386157359,199500585985054,1), (386510400,71598426625433,0), 
  (388308719,148115483991829,1), (389178119,952029804079,0), (389912400,79848012970433,1), (391122000,88074683797808,0), (391638359,100276394668804,1), (392931000,224798482884683,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 990151335232406, [
  (3402119,116603238881803,1), (6804119,349654053128053,1), (10060319,1307755118674678,1), (12111120,1163062665023606,1), (19488600,1536804281822156,1), (21772919,946305385530178,0), 
  (36936119,576223049531803,1), (49329000,2031661611288656,1), (62353800,1835645547169781,0), (71646120,1459016575150481,1), (79947000,1938853764907406,1), (81405000,301016247341156,1), 
  (83008919,853497539148928,0), (98172119,483415203150553,1), (112023000,208208400959906,0), (113967119,1259170947664303,0), (114161519,292437279263803,0), (123589800,1650029854407281,1), 
  (132532319,1122139425912178,1), (135535799,1621905259253953,1), (137236799,1738430666377078,0), (173259000,22592708197406,1), (183708000,433304256944906,0), (184048200,2052079337492531,1), 
  (187887600,1026361126725281,0), (194118120,1087785189625481,0), (198472799,1645622819995828,1), (218505600,933553280344031,0), (224736120,994977343244231,0), (235953119,1346528174496178,1), 
  (236633519,106821586501303,0), (245284200,1866463644730031,0), (255004319,936523733149678,0), (273316799,341156979192703,1), (275902200,1773655798348781,1), (278964000,1335602763429281,1), 
  (278964119,1842829181573053,0), (279741600,747937587581531,1), (282025919,1623802664113303,0), (291988800,1139586699310406,0), (297189119,1253720328114928,1), (310359600,655129741200281,0), 
  (311040000,1748818650888656,0), (312498119,158587740816178,1), (316240319,843715886768428,0), (320944799,1460007127233328,0), (328293119,934343485329928,0), (340200119,1750021335191803,0), 
  (340977600,562321894819031,0), (364218120,95772431639231,1), (370818000,1057179224285531,0), (373734119,65779894434928,1), (374220119,1936668226247428,1), (374414519,969934557846928,1), 
  (382180799,1367199280852078,1), (389529119,841535638948678,0), (393135120,484534188147356,1), (395788799,155541286430203,1), (401436000,964371377904281,0), (402894000,1470395111744906,1), 
  (413343000,1881106660492406,1), (419661119,1068104635352428,1), (423753120,391726341766106,1), (433512000,1377587265363656,1), (434970119,2116833299460553,1), (435650519,877126711465678,0), 
  (443416799,1274391434470828,1), (454021319,1706828858114053,1), (471381120,1914806220711731,0), (484989120,206110649003606,0), (494748000,1191971572601156,0), (496886519,784318865084428,1), 
  (509376600,51878739722156,0), (518260799,2113786845074578,1), (519961799,86451000790828,1), (525366000,1099163726219906,0), (526969919,1252571278588303,0), (536155200,984789104108156,1), 
  (542278919,157438691289553,1), (546225120,20494956241106,1), (557442119,1931217606698053,1), (558122519,691511018703178,0), (563235120,1636382681567981,1), (566773200,891981257726906,0), 
  (573237119,563112099804928,1), (573431519,1740239682811303,0), (576493319,1521213165351553,0), (581197799,2137504405816453,0), (585144119,1378789949666803,1), (593853120,1543574835186731,0), 
  (594805799,925846411394578,1), (600453119,283657362368053,0), (601230600,1917316451985281,0), (613477800,165104312307281,1), (618678119,1838409760316803,0), (628009200,706365564964406,1), 
  (631071000,268312530044906,0), (633987119,743277173018053,1), (634667519,1647431836430053,0), (637729319,1428405318970303,1), (642978000,1185047812633031,0), (646380119,1285982103285553,1), 
  (656041799,833038565013328,0), (661689119,190849515986803,0), (662466600,1731700759222781,1), (663147000,681528417504281,1), (674713800,2123349870951656,0), (692307000,82696837282406,1), 
  (693765000,588720571123031,1), (703669799,1951888713053953,0), (724383000,495912724741781,0), (734832000,906624273489281,0), (735949800,1937734178189156,1), (745242120,1561105206169856,0), 
  (755001000,403104878360531,1), (757139519,1461816143667553,0), (765450000,813816427108031,1), (766567800,1844926331807906,1), (775860120,1468297359788606,1), (784161000,1948134549545531,1), 
  (784161119,5233823224303,0), (796068000,721008580726781,0), (816237000,217489185598031,1), (818375519,1369008297286303,1), (826686000,628200734345531,0), (833490119,1240609378388053,1), 
  (837096120,1282681667026106,0), (841450799,671140432992703,0), (845397119,2056287228249928,1), (846855000,124681339216781,1), (848458919,1837260710790178,0), (854106120,754708140946106,0), 
  (857304000,535392887964281,0), (861483600,1128449757744656,1), (867714120,1189873820644856,1), (878931119,372045787493053,0), (879611519,1276200450905053,0), (884724120,661900294564856,1), 
  (888262200,2061360122130656,1), (892101600,1035641911363406,0), (897982319,2105902597553428,0), (900985799,461807179488328,0), (921942000,1530499240829906,0), (925003919,649320277110178,0), 
  (940167119,279237941111803,1), (952560000,1437691394448656,0), (953337600,850026218600906,0), (955476119,1327966605219928,0), (959218319,2013094751172178,1), (974527319,917962163873428,0), 
  (984636000,1850907281908031,1), (1029105119,1777863689106178,0), (1036113120,679430665547981,0), (1047475919,463704584347678,1), (1057438800,963251791186031,1), (1075032000,1066460008923656,0), 
  (1076490000,1572483742764281,1), (1077948119,1142350912457428,1), (1078628519,2046505575869428,0), (1086394799,299909047467703,1), (1086939000,1983195291511781,0), (1088056800,870443944804781,0), 
  (1096999319,732346471110928,0), (1105650000,973652162542406,0), (1107108000,1479675896383031,0), (1108711919,370896737966428,1), (1114359120,2109702698112356,1), (1115311799,136979717153953,1), 
  (1117557000,1890387445130531,1), (1117897200,1365301274271281,0), (1127967120,401007126404231,0), (1137726000,1386868050001781,0), (1139184119,1049543066076178,1), (1152354600,246775217122781,0), 
  (1154979119,1825298810589928,1), (1158235319,639538624729678,1), (1162939799,1255829865194578,0), (1168344000,1294060203620531,1), (1200420119,956735219694928,0), (1201100519,1860889883106928,0), 
  (1206213120,1831279158968606,0), (1213590600,61159524360281,0), (1216215119,1732490964208678,1), (1216409519,765757295808178,1), (1219471319,546730778348428,0), (1222474799,1046496611690203,0), 
  (1224175799,1163022018813328,1), (1243431119,1453036226771803,0), (1246492919,1234009709312053,1), (1256455800,360000789707906,1), (1261656119,863927373313678,1), (1275507000,969232741286156,0), 
  (1285411799,1070214172432078,1), (1285956000,1379944290033656,0), (1292760119,544550530528678,1), (1296016319,1502651596075303,1), (1299019799,2002417429417078,0), (1304667119,1360228380390553,1), 
  (1305444600,1926597236623406,0), (1306125000,876424894904906,1), (1336743000,783617048523656,1), (1338687119,1546875271446178,1), (1350594119,218691869901178,1), (1360255799,1909609583035828,0), 
  (1378927800,2132630655589781,1), (1384128119,678311680551178,0), (1388220120,1756001683570481,1), (1397979000,598001355761156,0), (1399923119,1454067425064928,0), (1400117519,487333756664428,1), 
  (1408428000,1008712904508656,1), (1409545800,2039822809208531,1), (1418838120,1663193837189231,0), (1423192799,1933327143777703,1), (1427139119,1174612687628053,1), (1428597000,505193509379906,1), 
  (1436800799,721669149355828,0), (1439386200,390818887268156,1), (1457757000,2050223180564906,1), (1460673119,1634232498278053,1), (1470004200,298011040886906,1), (1476468119,266126991384928,1), 
  (1480074120,1477578144426731,1), (1482727799,1723993890273328,1), (1488375119,1081804841246803,1), (1500622200,205203194505656,1), (1521909119,1541424651896803,0), (1522589519,301718063901928,1), 
  (1531240200,112395348124406,0), (1537704119,173319145003678,0), (1537898519,1350446728010053,1), (1540960319,1131420210550303,0), (1543963799,1631186043892078,1), (1565697600,1137730542382781,0), 
  (1577944800,1529379654111656,1), (1588938120,671181079202981,0), (1596996000,2138611605689906,0), (1598940119,80511298622428,0), (1599134519,1257638881628803,0), (1602196319,1038612364169053,0), 
  (1607445000,405461903030531,1), (1610847119,896189148484303,1), (1620508799,443245610212078,1), (1626933600,952114849620281,0), (1629217919,1725891295132678,0), (1638063000,312654056649281,0), 
  (1639180800,1343763961349156,0), (1644381119,1355808959134303,1), (1656774000,1446972179086781,0), (1658232000,1952995912927406,0), (1659690119,260676371835553,1), (1660176119,2131564703648053,0), 
  (1668136799,1562095758252703,1), (1672083119,803381302103053,1), (1681744799,350437763830828,1), (1688850000,1860188066546156,0), (1690453919,1633083448751428,1), (1700416800,1158148268586656,0), 
  (1709709120,781519296567356,0), (1718010000,1261356486324281,1), (1719468000,1767380220164906,0), (1721412119,2038756857266803,0), (1721606519,1072023188866303,1), (1729372799,1469287911871453,0), 
  (1729917000,34230517505531,1), (1740327120,688711450186106,1), (1744681799,374155324572703,1), (1748628000,1168548639943031,1), (1748628119,1759302119829928,1), (1750086000,1674572373783656,1), 
  (1758289799,1306358581557703,1), (1760875200,1560197751671906,0), (1770945120,595903603804856,1), (1782162119,75060679073053,1), (1811322000,1488956681021156,0), (1812925919,1447467755988928,1), 
  (1818573120,2118983482750481,1), (1821771000,1899668229768656,1), (1849191120,2026175636369231,1), (1856568600,256056001760906,1), (1862449319,1716109642752178,1), (1871100119,1573686427067428,1), 
  (1886409000,750913331227406,0), (1886409119,478553839768678,0), (1887186600,163248155379656,0), (1899433800,554897267108531,1), (1913965200,1096158519765656,0), (1917027000,658105484846156,0), 
  (1917804600,70440308998406,0), (1919943119,938173650418678,0), (1920623519,1842328313830678,0), (1923685319,1623301796370928,0), (1928389799,95731785428953,1), (1928934000,1574840767434281,0), 
  (1932336119,1480878580686178,1), (1938994319,528169209072178,1), (1941997799,1027935042413953,1), (1948422600,2121493714024031,1), (1949103000,1071321372305531,0), (1959552000,1482032921053031,0), 
  (1971663120,1654944250844231,0), (1981665119,572392884443053,1), (1981859519,1749520467449428,1), (1989625799,2923939047703,0), (1991287800,276473727964781,0), (2000580120,2043706007352356,1), 
  (2003233799,935127196032703,1), (2008881000,379681945702406,0), (2010339000,885705679543031,0), (2011942919,73911629546428,1), (2027106119,1847690544954928,0), (2042901119,479585038061803,1), 
  (2050861799,2053977344073328,1), (2051406000,1203609381909281,0), (2052523800,90858035202281,0), (2061466319,342553516309678,1), (2066170799,958844756774578,0), (2070117119,200130300624928,0), 
  (2078826120,1330116788509856,0), (2092434120,1765282468208606,0), (2100735000,101258406558656,1), (2103651119,659750111274928,0), (2104331519,1563904774686928,0), (2112982200,492907518287531,1), 
  (2123052120,1672474621827356,0), (2125705799,749511503270203,1), (2127406799,866036910393328,1), (2131353119,107322454243678,1), (2132811000,514474294018031,1), (2134414919,2032157188190803,0), 
  (2153670120,1579666775446106,1), (2164887119,566942264893678,0), (2170680120,1051693249366106,1), (2180682119,1342698009407428,0), (2180876519,375964341006928,0), (2183938319,156937823547178,1), 
  (2201298120,958885402984856,0), (2202250799,1705432320997078,1), (2207898119,1063243271970553,0), (2208675600,1332627019783406,0), (2241918119,1249890163026178,1), (2249878799,680421217630828,0), 
  (2260483319,1112858641274053,1), (2262534120,773269710222356,1), (2263486799,1612624474615828,0), (2269134119,970435425589303,0), (2269911600,1147011327020906,1), (2282158800,1538660438749781,0), 
  (2287359119,381326572131178,0), (2293152120,680461863841106,1), (2299752000,1641868656487406,0), (2301210000,4031138921156,0), (2318463119,61949729346178,1), (2330370000,1549060810106156,1), 
  (2333431919,658601061748303,0), (2342277000,321934841287406,0), (2348595119,288518725749928,1), (2352687120,976415773967981,0), (2360988000,1456252963724906,1), (2362446000,1962276697565531,1), 
  (2363904119,1337247389858053,0), (2372350799,494805524868328,0), (2372895000,229126994906156,1), (2383305120,883607927586731,0), (2391606000,1363445117343656,1), (2393064000,1869468851184281,0), 
  (2400315120,355634401506731,0), (2413923120,790800081205481,1), (2434131000,43511302143656,1), (2438310600,636568171924031,0), (2444191319,834435102130303,0), (2448895799,1450726342595203,0), 
  (2452842119,692011886445553,1), (2464749000,2094564707169281,1), (2468928600,543760325542781,1), (2471212919,1521714033093928,1), (2475159120,605184388442981,0), (2486376119,1151631697095553,0), 
  (2487056519,2055786360507553,1), (2492169120,77210862362981,0), (2495707200,1476670689928781,1), (2502365519,960653773208803,1), (2510131799,1357918496213953,1), (2522787120,2128264267388606,0), 
  (2523739799,146260501792078,0), (2529387000,945809808628031,0), (2529387119,1647932704172428,0), (2530164600,358144632780281,0), (2532448919,1428906186712678,0), (2547612119,1058823850714303,0), 
  (2556943200,1291054997166281,0), (2561463000,1359025696087406,1), (2563407119,1834579595228053,1), (2566663319,648819409367803,0), (2571367799,1265110649832703,0), (2578716119,739447007929303,0), 
  (2581972319,1697548073475928,1), (2584023120,1942648574626106,0), (2603647800,564178051746656,1), (2622699000,1173410003324906,0), (2624157119,2014744668441178,1), (2624643119,1741771748846803,1), 
  (2624837519,775038080446303,1), (2636550119,413588347301803,0), (2646211799,2104506060436453,0), (2654920919,1243290493950178,0), (2664883800,378562358984156,0), (2674176120,1933386964856,0), 
  (2683935000,987794310562406,0), (2685393119,1921936822059928,1), (2685879119,1648963902465553,0), (2693839799,1079494957070203,1), (2695501800,285754512602906,0), (2704794120,2052986791990481,0), 
  (2707447799,2011698214055203,1), (2713095119,1369509165028678,0), (2714553000,894986464181156,0), (2722756799,916565626756453,1), (2725342200,780611842069406,1), (2746629119,1829128975678678,0), 
  (2755620000,1212890166547406,1), (2755960200,687803995688156,0), (2759799600,1805947036327781,1), (2765680319,1419124534332178,1), (2766030120,1867371099227981,1), (2768683799,1918890367673953,0), 
  (2770384799,2035415774797078,1), (2774331119,1276701318647428,0), (2775789000,709370771418656,0), (2777392919,1057674801187678,1), (2783040120,1339397573147981,0), (2786238000,1120082320166156,0), 
  (2792701919,2106403465295803,0), (2796648120,1774563252846731,1), (2807865119,1736321129297428,1), (2808545519,496614541302553,0), (2817196200,502188302925656,1), (2823660119,368215622404303,0), 
  (2823854519,1545343205410678,0), (2831620799,1942607928415828,0), (2844276120,1153781880385481,0), (2850876000,2115188673031781,1), (2863900800,1919172608912906,1), (2874894120,1060974034004231,1), 
  (2878432200,316572610163156,0), (2881494000,2022380826650531,0), (2884410119,548380695617428,1), (2888152319,1233508841569678,1), (2903461319,138376254270928,1), (2905512120,968166187622981,0), 
  (2906464799,638142087612703,0), (2912889600,1341907804421531,0), (2924019000,702447011450531,0), (2925136800,1733556916150406,0), (2930337119,1550705436534928,0), (2942730000,1836765133888031,0), 
  (2954092799,1756992235653328,0), (2955754800,1640749069769156,1), (2965047120,1264120097749856,0), (2973348000,1743957287506781,1), (2986372800,1547941223387906,1), (2991573119,1457897590153678,0), 
  (2995665120,1171312251368606,1), (3005424000,13311923559281,1), (3006882119,362765002854928,1), (3007562519,1266919666266928,1), (3015328799,1664184389272078,1), (3034584119,1954198597230553,0), 
  (3036042000,2064365328584906,0), (3046491000,331215625925531,0), (3056901120,985696558606106,0), (3065202000,1465533748363031,1), (3068798519,1174111819885678,1), (3077109000,238407779544281,0), 
  (3077449200,1857182860091906,1), (3081288600,831464649324656,1), (3083913119,1045712900987428,1), (3087519120,892888712224856,1), (3091873799,476243955592078,0), (3095820119,1861390750849303,0), 
  (3097278000,1878749635822406,1), (3104529120,364915186144856,0), (3107727000,145599933163031,1), (3118137120,800080865843606,1), (3129354119,177149310092428,1), (3130034519,1081303973504428,0), 
  (3145149119,952905054606178,1), (3153109799,383436109210828,0), (3157056119,1768582904468053,1), (3166717799,1315639366195828,0), (3169303200,1578759320948156,0), (3172365000,1140706286028656,0), 
  (3173142600,553041110180906,0), (3175426919,454423799709553,1), (3190590119,84341463711178,0), (3196383120,86491647001106,1), (3202983000,1047898439647406,0), (3203760600,460233263799656,1), 
  (3204441000,1553922173488031,0), (3206385119,860097208224928,0), (3218292119,1675775058086803,1), (3221694119,1908825872333053,0), (3227001120,2137545052026731,0), (3233601119,580642470788053,1), 
  (3234378600,367425417418406,1), (3257619120,2044737205645481,1), (3264219000,862282746884906,0), (3267135119,1040262281438053,1), (3267621119,767289361843678,1), (3275581799,197820416448328,1), 
  (3282930119,1816018025951803,0), (3294837000,769474900503656,0), (3306744000,1686210183091781,1), (3307861800,573458836384781,1), (3313062119,2042587022355553,0), (3317154120,196829864365481,1), 
  (3326913000,1182690787963031,1), (3328857119,674481515462428,0), (3329051519,1851609098468803,1), (3336817799,105012570067078,1), (3337362000,1593402336710531,1), (3338479800,480650990003531,1), 
  (3347422319,537449993710303,1), (3350425799,1037215827052078,0), (3352126799,1153741234175203,0), (3356073000,583859207741156,0), (3356073119,395026778025553,0), (3357531000,1089882941581781,1), 
  (3359134919,176000260565803,0), (3367980000,1500594490329281,1), (3386691000,491051361359906,1), (3398598000,1407786643948031,0), (3398938200,882700473088781,0), (3411661799,944407980670828,1), 
  (3426018120,1534294050548606,0), (3429216000,1314978797566781,0), (3435679919,1131921078292678,1), (3439626120,1969459730247356,0), (3450843119,761838742294303,1), (3451523519,1665993405706303,1), 
  (3466638119,1537594486808053,0), (3472897799,851600134289578,0), (3487254120,1348678357786106,0), (3493854000,166223899025531,0), (3493854119,1258139749371178,0), (3494631600,1722419974584656,0), 
  (3496915919,1039113231911428,1), (3506878800,2114069086313531,0), (3512079119,669030895913053,1), (3521410200,511469087563781,1), (3535834799,875317695031453,0), (3536379000,990151335232406,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (2143861251406875, 1, [
  (6804119,948397771984163,1), (39560519,869525833964288,0), (62188679,666179423121713,1), (62694119,1799872934021663,1), (91854119,1405218615838538,1), (96208679,1277680010944838,0), 
  (97977719,957884796280913,1), (123930119,1614257241259163,0), (126826679,1184872164563588,1), (153090119,1219602923076038,0), (154042679,387755883977963,1), (154548119,1521449394877913,0), 
  (155908919,945628267996913,0), (157444679,1092064318182338,1), (162032519,498294448439288,1), (183708119,1126795076694788,0), (184660679,294948037596713,0), (189831719,679461257137163,0), 
  (190512119,391550693696663,0), (192650519,405486602058038,0), (215278679,202140191215463,0), (217144919,760012575234413,0), (218680679,906448625419838,1), (321489119,709159767979163,0), 
  (322947119,1011006239781038,1), (352107119,616351921597913,0), (361049519,2038904698368038,0), (383677679,1835558287525463,0), (384183119,825390547018538,1), (385543919,249569420137538,1), 
  (416161919,156761573756288,1), (417697679,303197623941713,0), (419466719,2127263660684663,1), (420147119,1839353097244163,0), (422285519,1853289005605538,0), (443961119,337928382454163,1), 
  (444913679,1649942594762963,1), (445419119,639774854256038,0), (448315679,210389777560463,0), (476037119,546967007874788,1), (477397919,2115007132400663,1), (483521519,1667673312843038,0), 
  (506149679,1464326902000463,1), (508015919,2022199286019413,1), (509551679,24774084797963,1), (535815119,59504843310413,1), (537273119,361351315112288,1), (538633919,1929391439638163,0), 
  (540169679,2075827489823588,0), (541938719,1756032275159663,0), (649782119,1143294249384788,1), (682538519,1064422311364913,1), (707032919,1418948284541288,0), (708568679,1565384334726713,0), 
  (734832119,1600115093239163,0), (739186679,1472576488345463,0), (740955719,1152781273681538,1), (741636119,864870710241038,0), (765450119,1507307246857913,1), (766908119,1809153718659788,0), 
  (772254119,772062863859788,0), (774392519,785998772221163,0), (796068119,1414499400476663,1), (797526119,1716345872278538,1), (798886919,1140524745397538,0), (800422679,1286960795582963,1), 
  (802191719,967165580919038,0), (802872119,679255017478538,0), (826686119,1321691554095413,0), (831040679,1194152949201713,1), (832809719,874357734537788,1), (833490119,586447171097288,0), 
  (835628519,600383079458663,1), (858256679,397036668616088,0), (858762119,1530730179516038,0), (860122919,954909052635038,1), (861658679,1101345102820463,1), (864108119,493639324716038,0), 
  (964467119,904056245379788,1), (965419679,72209206281713,1), (965925119,1205902717181663,0), (1057273679,1937646918544838,0), (1059139919,351658051156913,0), (1060675679,498094101342338,1), 
  (1065263519,2048185483006163,1), (1087891679,1844839072163588,0), (1088397119,834671331656663,1), (1089757919,258850204775663,0), (1093062719,85491040297163,1), (1093743119,1941441728263538,1), 
  (1119015119,741863485275413,0), (1123680719,2136544445322788,0), (1124361119,1848633881882288,1), (1150993919,73234512013163,0), (1183147679,126862715817338,1), (1184916719,1950928752560288,1), 
  (1285956119,2073435109783538,0), (1292760119,1338190726785413,1), (1316574119,1980627263402288,0), (1348144679,1055972377922963,1), (1350010919,1613844761941913,1), (1351546679,1760280812127338,0), 
  (1377810119,1795011570639788,0), (1378762679,963164531541713,1), (1379268119,2096858042441663,0), (1386752519,1073703096003038,1), (1408428119,1702203724258538,0), (1409886119,2004050196060413,0), 
  (1411246919,1428229069179413,1), (1415232119,966959341260413,1), (1445169719,1162062058319663,0), (1447988519,888087403240538,0), (1471122119,1818434503297913,0), (1474018679,1389049426602338,0), 
  (1478606519,795279556859288,1), (1500282119,1423780185114788,1), (1503100919,1149805530035663,0), (1504636679,1296241580221088,1), (1607445119,1098952722780413,1), (1608397679,267105683682338,1), 
  (1608903119,1400799194582288,0), (1614249119,363708339782288,0), (1638063119,1006144876399163,1), (1644867119,270900493401038,0), (1647005519,284836401762413,0), (1673035679,785798425124213,0), 
  (1674804719,466003210460288,1), (1699299119,820529183636663,1), (1700251679,2132543395945463,0), (1700757119,1122375655438538,1), (1703653679,692990578742963,1), (1708241519,99220708999913,0), 
  (1729917119,727721337255413,1), (1731375119,1029567809057288,1), (1736721119,2136338205664163,0), (1738859519,6412862618663,0), (1763353919,360938835795038,1), (1764889679,507374885980463,0), 
  (1769477519,2057466267644288,1), (1791153119,542105644492913,0), (1792611119,843952116294788,0), (1821771119,449297798111663,1), (1823229119,751144269913538,1), (1824589919,175323143032538,1), 
  (1826125679,321759193217963,0), (1828575119,1857914666520413,0), (1928934119,124470335777288,0), (1935738119,1533087204186038,1), (1961010119,333508961197913,0), (1966356119,1440279357804788,0), 
  (1991628119,240701114816663,1), (1996293719,1635382074864038,1), (2020788119,1989908048040413,0), (2022246119,147893268435413,0), (2025142679,1862369443146713,0), (2026911719,1542574228482788,0), 
  (2051406119,1897100201659163,0), (2052864119,55085422054163,0), (2054224919,1623125546580038,1), (2055760679,1769561596765463,1), (2057529719,1449766382101538,1), (2058210119,1161855818661038,1), 
  (2082976679,972445316179838,0), (2084842919,1530317700198788,0), (2088147719,1356958535720288,1), (2090966519,1082983880641163,0), (2114100119,2013330980698538,0), (2115460919,1437509853817538,0), 
  (2116996679,1583945904002963,0), (2121584519,990176034259913,1), (2144718119,1920523134317288,0), (2146078919,1344702007436288,0), (2147614679,1491138057621713,0), (2250423119,1293849200181038,0), 
  (2282499119,1502887825601663,1), (2289983519,479732879163038,0), (2312611679,276386468320463,0), (2316013679,980694902524838,1), (2317782719,660899687860913,1), (2342277119,1015425661037288,0), 
  (2343229679,183578621939213,0), (2349081119,280181278039163,0), (2372895119,922617814656038,0), (2374353119,1224464286457913,1), (2379699119,187373431657913,0), (2381837519,201309340019288,1), 
  (2404971119,1131656440076663,0), (2406331919,555835313195663,1), (2407867679,702271363381088,1), (2435589119,1038848593695413,1), (2440935119,1757738895413,1), (2443073519,15693647256788,1), 
  (2465701679,1956208487821088,0), (2466207119,946040747314163,0), (2467567919,370219620433163,0), (2470872719,196860455954663,1), (2471553119,2052811143921038,0), (2572864679,1631381025486713,0), 
  (2573370119,621213284979788,0), (2602530119,226558966796663,1), (2603988119,528405438598538,1), (2611472519,1649111743566788,1), (2634606119,435597592217288,0), (2635966919,2003637716743163,1), 
  (2663766119,40943274034163,1), (2664718679,1352957486342963,0), (2666584919,1910829870361913,1), (2668120679,2057265920547338,1), (2669889719,1737470705883413,0), (2695336679,1260149639961713,1), 
  (2695842119,249981899454788,1), (2698738679,1964458074166088,0), (2726460119,157174053073538,1), (2727820919,1725214177599413,1), (2755620119,1906380986297288,0), (2756572679,1074533947199213,1), 
  (2759974679,1778842381403588,0), (2762424119,1171136603299163,1), (2787190679,981726100817963,0), (2793042119,1078328756917913,0), (2893401119,1488745677581663,1), (2894353679,656898638483588,1), 
  (2894859119,1790592149383538,1), (2924019119,1395937831200413,0), (2930823119,660693448202288,0), (2932961519,674629356563663,0), (2956095119,1604976456621038,0), (2957455919,1029155329740038,0), 
  (2986207679,378475099339838,0), (2986713119,1512168610239788,0), (2989609679,1082783533544213,0), (2994197519,489013663801163,1), (3016825679,285667252958588,0), (3017331119,1419360763858538,0), 
  (3020227679,989975687162963,0), (3046491119,1024706445675413,1), (3047949119,1326552917477288,1), (3050845679,897167840781713,1), (3052614719,577372626117788,0), (3053295119,289462062677288,1), 
  (3055433519,303397971038663,0), (3077109119,931898599294163,0), (3078061679,100051560196088,0), (3083913119,196654216296038,1), (3086051519,210590124657413,1), (3109185119,1140937224714788,0), 
  (3110545919,565116097833788,0), (3113850719,391756933355288,1), (3114531119,103846369914788,0), (3246966119,723301915999163,1), (3277078679,1640661810124838,0), (3278944919,54672942736913,0), 
  (3280480679,201108992922338,0), (3282249719,2025175029665288,1), (3308202119,537686223236663,1), (3312867719,1932367183284038,0), (3313548119,1644456619843538,1), (3338314679,1455046117362338,1), 
  (3344166119,1551648773462288,0), (3368932679,1362238270981088,0), (3370798919,1920110655000038,1), (3372334679,2066546705185463,0), (3374103719,1746751490521538,1), (3374784119,1458840927081038,0), 
  (3376922519,1472776835442413,0), (3399550679,1269430424599838,1), (3401416919,1827302808618788,0), (3402952679,1973738858804213,1), (3405402119,1366033080699788,0), (3407540519,1379968989061163,1), 
  (3429216119,2008469617316663,0), (3430674119,166454837711663,0), (3432034919,1734494962237538,0), (3433570679,1880931012422963,1), (3435339719,1561135797759038,0), (3436020119,1273225234318538,0), 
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

private def list22_0 : List ℕ := [2100, 12210, 19194, 19350, 28350, 29694, 30240, 38250, 39144, 47250, 47544, 47700, 48120, 48594, 50010, 56700, 56994, 58590, 58800, 59460, 66444, 67020, 67494, 200550, 210660, 218220, 218694, 226800, 228144, 228690, 228900, 236250, 236700, 238350, 239010, 245700, 246150, 246570, 247044, 247590]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,0,146),(15,0,23),(6,0,15),(13,0,5),(16,0,3),(11,0,6),(3,0,59),(4,0,66),(7,0,9),(8,0,5),(17,0,2),(18,0,4),(9,0,29),(10,0,18),(14,0,2),(19,0,11),(20,0,2),(21,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,77,21),(15,33,149),(6,52,153),(13,388,419),(16,176,192),(11,122,168),(3,437,214),(4,488,275),(7,323,363),(8,249,274),(17,485,499),(18,253,267),(9,228,332),(10,443,10),(14,209,230),(19,90,152),(20,190,196),(21,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,49,146),(15,169,344),(6,472,147),(13,174,230),(16,66,86),(12,0,28),(3,261,236),(4,191,159),(7,159,217),(8,398,457),(17,297,312),(18,23,40),(9,265,441),(10,16,180),(14,452,484),(19,499,24),(20,482,490),(21,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(5,95,80),(15,135,320),(6,277,430),(13,503,43),(16,293,313),(11,299,366),(3,138,112),(4,501,483),(7,8,55),(8,352,403),(17,458,477),(18,393,421),(9,298,470),(10,124,298),(14,270,298),(19,164,260),(20,352,361),(21,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,123,61),(15,369,263),(6,105,334),(13,76,153),(16,401,431),(11,238,340),(3,374,40),(4,195,411),(7,264,332),(8,333,412),(17,386,419),(18,173,203),(9,302,2),(10,48,304),(14,92,135),(19,74,212),(20,249,269),(21,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,159,14),(15,316,220),(6,30,271),(13,98,189),(16,11,41),(12,120,20),(3,87,347),(4,366,84),(7,85,155),(8,74,151),(17,133,165),(18,185,214),(9,275,538),(10,470,187),(14,169,212),(19,317,435),(20,358,372),(21,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,84,103),(15,19,304),(6,310,61),(13,484,57),(16,4,32),(11,25,133),(3,443,165),(4,387,115),(7,445,54),(8,380,466),(17,195,230),(18,507,10),(9,95,366),(10,40,319),(14,19,72),(19,250,380),(20,475,494),(21,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,41,36),(15,25,2),(6,356,174),(13,478,73),(16,89,123),(11,258,399),(3,243,188),(4,291,235),(7,313,428),(8,315,420),(17,488,530),(18,408,450),(9,420,218),(10,74,418),(14,175,233),(19,153,329),(20,360,378),(21,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,135,75),(15,63,56),(6,67,385),(13,89,204),(16,168,217),(12,44,93),(3,426,385),(4,260,232),(7,24,110),(8,281,383),(17,148,187),(18,191,228),(9,334,149),(10,445,252),(14,386,442),(19,17,208),(20,364,383),(21,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,70,14),(15,262,325),(6,180,71),(13,46,183),(16,191,237),(11,196,370),(3,490,117),(4,520,161),(7,119,244),(8,302,429),(17,418,469),(18,182,226),(9,431,304),(10,5,432),(14,527,56),(19,61,288),(20,260,282),(21,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,128,160),(15,192,258),(6,104,483),(13,134,263),(16,23,70),(12,54,109),(3,169,358),(4,400,42),(7,427,76),(8,122,240),(17,334,373),(18,32,75),(9,452,333),(10,488,365),(14,37,112),(19,209,409),(20,496,524),(21,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(5,12,94),(15,154,231),(6,394,287),(13,466,82),(16,252,301),(11,28,206),(3,24,223),(4,184,373),(7,252,375),(8,75,195),(17,505,16),(18,413,468),(9,482,358),(10,55,485),(14,389,458),(19,413,81),(20,366,390),(21,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(5,3,52),(15,163,243),(6,3,392),(13,443,63),(16,158,212),(11,260,23),(3,39,248),(4,399,65),(7,341,10),(8,141,260),(17,233,279),(18,491,12),(9,133,12),(10,354,242),(14,77,155),(19,454,123),(20,546,17),(21,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,106,133),(15,210,282),(6,111,12),(13,78,218),(16,338,392),(12,105,29),(3,200,429),(4,150,371),(7,414,70),(8,42,159),(17,163,215),(18,198,245),(9,400,291),(10,424,314),(14,67,142),(19,304,519),(20,368,395),(21,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(5,129,94),(15,194,283),(6,206,123),(13,329,475),(16,305,351),(11,46,237),(3,110,371),(4,45,308),(7,56,171),(8,174,300),(17,4,64),(18,270,321),(9,472,376),(10,347,254),(14,542,88),(19,64,308),(20,205,232),(21,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,42,75),(15,10,166),(6,219,187),(13,33,196),(16,358,416),(11,375,186),(3,257,160),(4,410,300),(7,59,198),(8,61,203),(17,433,496),(18,183,240),(9,487,450),(10,534,490),(14,224,305),(19,338,37),(20,268,295),(21,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,100,61),(15,323,92),(6,144,114),(13,116,276),(16,188,242),(12,111,50),(3,500,399),(4,295,201),(7,347,38),(8,322,16),(17,342,393),(18,39,89),(9,515,484),(10,458,436),(14,276,350),(19,472,183),(20,503,534),(21,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,2,118),(15,38,215),(6,419,404),(13,449,91),(16,508,18),(11,164,389),(3,330,266),(4,61,551),(7,228,374),(8,106,253),(17,240,292),(18,523,49),(9,281,255),(10,529,509),(14,158,244),(19,507,218),(20,491,529),(21,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,159,14),(15,40,220),(6,224,213),(13,432,81),(16,460,520),(11,283,92),(3,340,283),(4,442,396),(7,46,186),(8,359,50),(17,91,149),(18,28,80),(9,380,357),(10,394,375),(14,275,353),(19,521,241),(20,23,53),(21,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(5,101,151),(15,324,119),(6,241,231),(13,318,492),(16,478,534),(11,235,43),(3,447,407),(4,491,456),(7,453,130),(8,392,83),(17,27,89),(18,275,333),(9,531,522),(10,325,316),(14,239,324),(19,345,53),(20,212,240),(21,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,74,118),(15,68,319),(6,179,223),(13,103,295),(16,352,420),(12,34,123),(3,267,436),(4,193,331),(7,273,459),(8,86,255),(17,358,420),(18,45,102),(9,32,81),(10,440,495),(14,487,44),(19,197,494),(20,506,542),(21,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(5,112,5),(15,49,300),(6,76,134),(13,413,88),(16,505,21),(11,217,57),(3,158,327),(4,190,352),(7,201,371),(8,107,270),(17,259,315),(18,502,41),(9,248,312),(10,307,359),(14,516,83),(19,443,204),(20,5,31),(21,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,54,87),(15,84,341),(6,183,236),(13,48,235),(16,132,202),(12,91,35),(3,311,503),(4,482,120),(7,268,452),(8,1,172),(17,192,261),(18,206,273),(9,523,39),(10,373,438),(14,510,73),(19,289,29),(20,377,412),(21,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,76,87),(15,138,123),(6,312,452),(13,233,278),(16,243,445),(11,187,114),(3,355,304),(4,451,414),(7,378,431),(8,332,382),(17,300,491),(18,90,277),(9,211,379),(10,39,212),(14,358,110),(19,154,518),(20,101,195),(21,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(5,148,124),(15,173,259),(6,365,110),(13,102,190),(16,427,97),(11,313,284),(3,230,474),(4,389,81),(7,246,312),(8,124,190),(17,255,445),(18,349,35),(9,428,140),(10,499,206),(14,540,322),(19,252,97),(20,286,397),(21,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,158,139),(15,285,53),(6,201,5),(13,203,302),(16,452,125),(11,303,302),(3,505,388),(4,87,519),(7,14,96),(8,288,381),(17,466,154),(18,50,246),(9,150,473),(10,479,257),(14,299,79),(19,355,245),(20,73,184),(21,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,100,61),(15,323,92),(6,307,114),(13,351,455),(16,93,307),(12,121,122),(3,108,5),(4,378,284),(7,73,161),(8,194,283),(17,400,93),(18,282,508),(9,411,201),(10,2,326),(14,290,70),(19,191,73),(20,459,21),(21,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,35,160),(15,129,358),(6,413,290),(13,306,437),(16,108,327),(11,12,45),(3,177,286),(4,97,215),(7,176,292),(8,214,319),(17,160,368),(18,271,503),(9,499,351),(10,98,512),(14,431,236),(19,235,159),(20,351,468),(21,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,74,118),(15,68,319),(6,345,223),(13,333,468),(16,254,488),(12,47,61),(3,446,44),(4,270,426),(7,11,115),(8,408,65),(17,414,117),(18,287,524),(9,478,345),(10,531,379),(14,505,310),(19,452,388),(20,463,27),(21,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(5,157,45),(15,155,28),(6,133,19),(13,209,330),(16,247,481),(11,215,257),(3,232,413),(4,292,460),(7,356,15),(8,259,373),(17,474,174),(18,67,283),(9,297,173),(10,91,523),(14,370,177),(19,390,332),(20,24,144),(21,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,153,103),(15,158,30),(6,423,316),(13,194,322),(16,205,432),(11,328,364),(3,239,430),(4,133,302),(7,158,279),(8,59,170),(17,337,35),(18,104,317),(9,394,267),(10,526,389),(14,482,286),(19,405,354),(20,112,222),(21,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,7,61),(15,267,211),(6,445,400),(13,294,453),(16,270,513),(11,197,269),(3,511,331),(4,528,355),(7,104,247),(8,431,110),(17,175,390),(18,276,520),(9,9,504),(10,72,20),(14,114,467),(19,501,469),(20,354,480),(21,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,114,139),(15,161,103),(6,178,131),(13,201,353),(16,328,25),(11,31,99),(3,46,442),(4,192,31),(7,237,380),(8,196,326),(17,258,473),(18,518,204),(9,68,13),(10,128,69),(14,509,325),(19,314,282),(20,464,30),(21,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,128,160),(15,294,258),(6,454,427),(13,181,335),(16,371,67),(11,102,176),(3,22,467),(4,18,447),(7,92,236),(8,269,414),(17,346,58),(18,108,332),(9,453,417),(10,500,455),(14,171,513),(19,129,112),(20,117,230),(21,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,69,139),(15,199,160),(6,473,443),(13,67,231),(16,386,83),(11,48,119),(3,126,29),(4,62,514),(7,43,178),(8,294,454),(17,290,520),(18,367,72),(9,54,30),(10,425,382),(14,136,488),(19,510,486),(20,305,424),(21,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,141,118),(15,15,47),(6,4,28),(13,275,463),(16,443,136),(11,377,79),(3,278,370),(4,423,504),(7,47,202),(8,175,337),(17,188,416),(18,280,5),(9,74,103),(10,52,78),(14,340,168),(19,219,239),(20,359,489),(21,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,85,36),(15,297,330),(6,215,239),(13,185,363),(16,507,204),(11,218,317),(3,378,482),(4,83,182),(7,164,326),(8,409,117),(17,271,502),(18,525,213),(9,136,165),(10,104,136),(14,195,7),(19,15,28),(20,469,41),(21,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(5,79,151),(15,303,339),(6,314,349),(13,158,341),(16,411,115),(11,33,130),(3,394,508),(4,299,413),(7,257,432),(8,8,169),(17,515,231),(18,58,288),(9,329,361),(10,400,442),(14,418,253),(19,49,69),(20,93,210),(21,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,18,75),(15,340,1),(6,417,447),(13,308,495),(16,48,290),(12,30,67),(3,550,121),(4,41,179),(7,319,35),(8,370,80),(17,444,162),(18,295,20),(9,48,89),(10,474,518),(14,412,243),(19,440,464),(20,471,46),(21,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,104,160),(15,44,86),(6,207,246),(13,177,360),(16,42,284),(11,166,282),(3,351,494),(4,77,208),(7,214,379),(8,224,387),(17,508,227),(18,78,308),(9,418,460),(10,42,89),(14,281,103),(19,381,400),(20,32,154),(21,0,67),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [247800, 255150, 256494, 257040, 257250, 257910, 264894, 265050, 265470, 265944, 266700, 396900, 399000, 406350, 416094, 416670, 417144, 425250, 425544, 425700, 428010, 434700, 435150, 435570, 436800, 446040, 446910, 454050, 454944, 456360, 463050, 463920, 464394, 595350, 597450, 605250, 606900, 614700, 616140, 623700]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,100,61),(15,46,92),(6,13,54),(13,168,352),(16,539,238),(11,287,398),(3,357,507),(4,454,44),(7,30,189),(8,26,186),(17,362,84),(18,113,347),(9,516,11),(10,471,527),(14,387,222),(19,394,416),(20,122,238),(21,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,115,14),(15,147,274),(6,40,145),(13,261,473),(16,65,317),(11,145,300),(3,64,406),(4,307,108),(7,441,151),(8,394,123),(17,205,441),(18,284,15),(9,142,247),(10,29,138),(14,8,398),(19,487,543),(20,365,501),(21,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,150,133),(15,89,230),(6,449,79),(13,296,506),(16,216,472),(12,92,137),(3,333,166),(4,489,315),(7,255,455),(8,132,310),(17,461,186),(18,300,29),(9,111,239),(10,447,30),(14,95,477),(19,162,231),(20,478,55),(21,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,78,61),(15,178,313),(6,242,364),(13,165,375),(16,207,466),(11,352,91),(3,130,527),(4,510,346),(7,138,325),(8,444,164),(17,522,249),(18,83,325),(9,479,56),(10,24,151),(14,496,341),(19,98,167),(20,35,166),(21,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,74,118),(15,180,319),(6,50,170),(13,150,362),(16,155,417),(11,61,205),(3,141,538),(4,334,203),(7,426,140),(8,237,430),(17,370,101),(18,116,363),(9,33,164),(10,446,36),(14,68,445),(19,114,189),(20,125,252),(21,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(5,12,94),(15,75,231),(6,62,190),(13,40,253),(16,170,434),(11,8,144),(3,233,107),(4,392,261),(7,360,86),(8,267,465),(17,317,41),(18,375,99),(9,189,325),(10,374,520),(14,31,419),(19,491,6),(20,315,448),(21,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,145,61),(15,217,41),(6,2,182),(13,339,62),(16,60,320),(12,99,22),(3,72,136),(4,92,145),(7,191,410),(8,421,167),(17,127,369),(18,129,385),(9,233,433),(10,491,143),(14,296,150),(19,346,438),(20,50,186),(21,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(5,33,151),(15,183,12),(6,292,465),(13,156,394),(16,288,12),(11,170,343),(3,496,551),(4,402,471),(7,33,239),(8,374,130),(17,293,14),(18,3,242),(9,249,455),(10,59,260),(14,99,492),(19,4,111),(20,481,62),(21,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(5,24,109),(15,193,24),(6,389,86),(13,133,369),(16,203,470),(11,402,160),(3,512,25),(4,89,162),(7,112,322),(8,445,183),(17,1,275),(18,63,315),(9,451,109),(10,356,19),(14,326,185),(19,38,150),(20,105,228),(21,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,126,30),(15,233,62),(6,9,196),(13,277,8),(16,382,103),(12,16,72),(3,113,198),(4,379,466),(7,184,403),(8,334,96),(17,472,212),(18,303,47),(9,180,387),(10,428,87),(14,319,178),(19,427,539),(20,484,67),(21,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,47,14),(15,312,159),(6,88,281),(13,137,379),(16,323,51),(11,246,15),(3,476,23),(4,245,333),(7,346,99),(8,458,204),(17,381,128),(18,120,378),(9,88,311),(10,426,93),(14,295,153),(19,386,500),(20,133,262),(21,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,29,87),(15,252,181),(6,126,391),(13,69,161),(16,396,245),(11,55,315),(3,78,433),(4,317,123),(7,304,397),(8,364,461),(17,394,270),(18,355,208),(9,513,261),(10,222,525),(14,108,165),(19,118,280),(20,442,92),(21,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,147,30),(15,281,236),(6,136,414),(13,467,51),(16,500,342),(11,368,233),(3,157,7),(4,348,218),(7,286,383),(8,213,296),(17,60,436),(18,178,51),(9,405,182),(10,90,409),(14,166,217),(19,316,463),(20,194,396),(21,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,0,146),(15,0,23),(6,164,15),(13,56,175),(16,20,423),(11,239,121),(3,412,472),(4,213,268),(7,235,344),(8,125,232),(17,412,288),(18,362,218),(9,31,410),(10,191,34),(14,334,396),(19,389,26),(20,446,104),(21,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,34,30),(15,60,175),(6,124,55),(13,127,270),(16,15,428),(12,129,102),(3,427,193),(4,531,303),(7,1,129),(8,150,278),(17,340,225),(18,201,85),(9,125,43),(10,112,37),(14,57,147),(19,254,483),(20,132,338),(21,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(5,73,80),(15,39,153),(6,21,440),(13,433,71),(16,150,29),(11,78,1),(3,295,84),(4,529,318),(7,387,61),(8,163,293),(17,237,105),(18,132,21),(9,342,271),(10,536,452),(14,98,182),(19,505,195),(20,174,382),(21,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,11,160),(15,74,208),(6,130,63),(13,72,222),(16,331,209),(12,48,21),(3,463,251),(4,283,86),(7,462,121),(8,69,206),(17,170,49),(18,380,255),(9,60,539),(10,45,537),(14,91,176),(19,339,22),(20,10,214),(21,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,108,103),(15,273,81),(6,233,243),(13,28,206),(16,348,233),(11,198,146),(3,525,543),(4,536,9),(7,94,250),(8,91,246),(17,440,328),(18,371,250),(9,154,160),(10,148,155),(14,241,330),(19,379,107),(20,456,121),(21,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,4,87),(15,205,16),(6,162,172),(13,111,285),(16,177,63),(12,56,36),(3,201,228),(4,425,448),(7,394,81),(8,357,60),(17,352,248),(18,205,94),(9,186,194),(10,85,95),(14,291,378),(19,520,251),(20,138,345),(21,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,55,21),(15,168,364),(6,442,450),(13,450,100),(16,413,292),(11,34,403),(3,65,98),(4,198,237),(7,227,385),(8,311,12),(17,527,398),(18,71,486),(9,210,224),(10,198,211),(14,94,188),(19,186,462),(20,12,220),(21,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,6,21),(15,207,42),(6,262,293),(13,311,499),(16,471,343),(11,50,16),(3,151,237),(4,79,174),(7,28,185),(8,425,126),(17,38,442),(18,463,340),(9,200,235),(10,502,539),(14,259,351),(19,383,121),(20,399,68),(21,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,81,160),(15,22,309),(6,274,361),(13,19,219),(16,523,409),(11,379,372),(3,299,27),(4,431,164),(7,32,205),(8,297,22),(17,457,349),(18,376,266),(9,216,307),(10,125,219),(14,454,16),(19,93,412),(20,460,129),(21,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(5,26,80),(15,301,216),(6,484,84),(13,429,115),(16,39,475),(11,219,211),(3,400,140),(4,90,377),(7,148,331),(8,71,254),(17,540,424),(18,79,504),(9,266,362),(10,173,270),(14,317,421),(19,448,228),(20,15,227),(21,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,17,36),(15,308,227),(6,98,188),(13,408,92),(16,497,383),(11,37,30),(3,416,170),(4,309,68),(7,243,435),(8,136,307),(17,265,150),(18,138,48),(9,467,17),(10,481,33),(14,535,105),(19,489,271),(20,182,403),(21,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,40,103),(15,51,353),(6,283,383),(13,412,99),(16,76,514),(11,291,292),(3,375,167),(4,468,255),(7,18,194),(8,146,320),(17,113,537),(18,194,96),(9,105,223),(10,3,111),(14,506,78),(19,287,55),(20,211,438),(21,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,16,103),(15,184,201),(6,27,204),(13,410,128),(16,285,184),(11,353,395),(3,154,187),(4,518,2),(7,125,330),(8,102,301),(17,276,171),(18,163,77),(9,67,258),(10,94,288),(14,80,204),(19,535,356),(20,139,355),(21,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,114,139),(15,79,103),(6,340,29),(13,282,12),(16,255,152),(11,10,47),(3,252,317),(4,397,462),(7,345,91),(8,385,142),(17,63,493),(18,473,373),(9,324,524),(10,448,106),(14,163,287),(19,370,203),(20,407,87),(21,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,134,36),(15,190,278),(6,72,313),(13,406,143),(16,370,277),(11,173,240),(3,516,213),(4,416,125),(7,22,242),(8,39,266),(17,40,471),(18,87,6),(9,393,110),(10,131,386),(14,228,354),(19,434,309),(20,22,248),(21,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,66,75),(15,240,329),(6,280,35),(13,22,267),(16,464,369),(12,18,37),(3,133,414),(4,390,122),(7,167,405),(8,468,234),(17,234,136),(18,391,307),(9,313,41),(10,505,233),(14,436,28),(19,324,178),(20,26,253),(21,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,85,36),(15,224,330),(6,377,148),(13,268,24),(16,422,329),(11,193,271),(3,37,359),(4,294,60),(7,270,52),(8,144,371),(17,79,519),(18,478,383),(9,385,130),(10,430,167),(14,381,514),(19,86,515),(20,413,100),(21,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,159,14),(15,40,220),(6,390,213),(13,489,252),(16,483,397),(11,115,220),(3,194,148),(4,105,48),(7,274,66),(8,21,271),(17,503,415),(18,387,305),(9,399,202),(10,56,396),(14,40,194),(19,357,265),(20,472,152),(21,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(5,97,52),(15,328,124),(6,211,41),(13,364,135),(16,449,367),(11,177,279),(3,301,272),(4,530,505),(7,41,282),(8,305,108),(17,301,228),(18,150,86),(9,102,456),(10,405,216),(14,131,283),(19,201,94),(20,199,436),(21,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,38,133),(15,361,171),(6,320,152),(13,4,281),(16,87,5),(12,78,110),(3,468,454),(4,286,267),(7,100,359),(8,215,7),(17,245,159),(18,397,322),(9,373,191),(10,477,286),(14,119,277),(19,23,490),(20,29,264),(21,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,102,30),(15,5,287),(6,432,348),(13,300,446),(16,100,142),(11,241,17),(3,432,129),(4,226,473),(7,225,351),(8,245,365),(17,168,222),(18,457,512),(9,169,64),(10,267,169),(14,449,261),(19,279,225),(20,544,284),(21,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,62,133),(15,34,335),(6,436,370),(13,188,327),(16,197,246),(11,140,337),(3,510,253),(4,256,11),(7,206,336),(8,90,219),(17,341,383),(18,274,328),(9,51,526),(10,140,65),(14,502,314),(19,451,408),(20,294,47),(21,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(5,19,5),(15,37,29),(6,197,184),(13,192,357),(16,322,385),(11,266,76),(3,300,264),(4,310,289),(7,277,440),(8,228,375),(17,262,313),(18,148,209),(9,285,272),(10,296,285),(14,526,352),(19,348,343),(20,106,401),(21,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,34,30),(15,170,175),(6,477,481),(13,172,344),(16,364,424),(11,332,143),(3,277,291),(4,147,166),(7,133,287),(8,295,463),(17,354,411),(18,279,338),(9,127,131),(10,117,123),(14,190,538),(19,174,177),(20,300,56),(21,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(5,152,67),(15,172,254),(6,230,301),(13,178,372),(16,499,19),(11,38,297),(3,83,308),(4,207,430),(7,213,390),(8,450,154),(17,280,335),(18,156,220),(9,344,422),(10,272,343),(14,223,45),(19,58,99),(20,109,410),(21,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,9,30),(15,302,11),(6,222,306),(13,171,367),(16,33,104),(11,404,262),(3,55,320),(4,202,464),(7,253,439),(8,256,434),(17,517,56),(18,247,316),(9,83,177),(10,218,305),(14,301,133),(19,418,467),(20,218,537),(21,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(5,20,45),(15,27,196),(6,59,202),(13,258,482),(16,54,133),(11,381,273),(3,319,235),(4,439,357),(7,20,211),(8,426,157),(17,213,285),(18,474,25),(9,348,507),(10,195,353),(14,33,425),(19,533,51),(20,8,318),(21,0,153),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [624150, 625044, 625590, 633150, 633600, 634020, 634494, 635040, 635250, 642894, 643470, 644490, 645360, 652500, 652920, 653394, 654810, 661950, 662370, 662844, 794094, 794250, 803250, 803700, 806010, 813150, 813570, 822150, 822444, 823020, 823494, 824040, 831894, 832050, 832944, 841500, 841920, 850500, 850794, 851844]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(5,127,124),(15,306,87),(6,272,412),(13,166,386),(16,119,194),(11,222,104),(3,421,349),(4,99,33),(7,137,340),(8,189,390),(17,286,355),(18,160,232),(9,404,18),(10,249,408),(14,434,288),(19,334,407),(20,111,420),(21,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,60,160),(15,346,143),(6,470,140),(13,287,1),(16,208,283),(12,33,132),(3,36,547),(4,73,30),(7,296,44),(8,156,355),(17,467,13),(18,487,37),(9,328,495),(10,70,241),(14,113,500),(19,211,301),(20,114,427),(21,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,143,87),(15,54,242),(6,263,416),(13,155,382),(16,201,276),(11,175,71),(3,390,363),(4,93,64),(7,181,389),(8,2,208),(17,531,81),(18,254,331),(9,151,321),(10,189,361),(14,511,367),(19,140,236),(20,221,547),(21,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,153,103),(15,158,30),(6,99,316),(13,242,498),(16,224,310),(11,149,80),(3,103,274),(4,325,509),(7,408,156),(8,171,397),(17,232,306),(18,479,34),(9,409,107),(10,172,412),(14,267,123),(19,255,368),(20,11,328),(21,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,99,21),(15,58,314),(6,311,38),(13,149,400),(16,282,372),(11,406,321),(3,197,389),(4,532,185),(7,69,291),(8,404,166),(17,299,374),(18,164,251),(9,469,168),(10,231,469),(14,118,515),(19,45,176),(20,115,435),(21,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,90,139),(15,61,326),(6,408,146),(13,124,377),(16,193,281),(11,223,134),(3,210,420),(4,217,415),(7,153,388),(8,3,231),(17,9,102),(18,231,324),(9,120,365),(10,538,236),(14,348,211),(19,84,216),(20,280,54),(21,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,32,61),(15,98,363),(6,25,252),(13,272,17),(16,376,465),(12,95,69),(3,372,31),(4,506,181),(7,230,463),(8,366,140),(17,481,45),(18,492,52),(9,389,94),(10,49,301),(14,339,203),(19,476,47),(20,119,440),(21,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,117,146),(15,191,71),(6,302,44),(13,141,397),(16,366,457),(11,356,289),(3,171,402),(4,526,212),(7,106,338),(8,221,455),(17,3,100),(18,259,344),(9,208,465),(10,168,433),(14,202,53),(19,406,542),(20,226,6),(21,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(5,113,45),(15,195,76),(6,109,342),(13,132,385),(16,318,410),(11,67,401),(3,180,417),(4,365,50),(7,393,147),(8,19,248),(17,388,486),(18,293,382),(9,305,15),(10,46,308),(14,315,181),(19,424,8),(20,314,85),(21,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,25,146),(15,228,188),(6,58,355),(13,319,79),(16,220,314),(12,100,81),(3,114,3),(4,109,542),(7,159,420),(8,201,457),(17,143,246),(18,311,403),(9,502,286),(10,86,417),(14,528,408),(19,101,274),(20,236,20),(21,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,65,36),(15,206,167),(6,438,259),(13,110,391),(16,361,461),(11,408,357),(3,542,458),(4,106,10),(7,87,337),(8,222,4),(17,32,129),(18,236,335),(9,185,511),(10,513,290),(14,20,439),(19,360,528),(20,285,66),(21,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(5,89,45),(15,322,299),(6,341,160),(13,131,409),(16,536,91),(11,128,95),(3,506,440),(4,421,350),(7,49,290),(8,437,223),(17,26,125),(18,264,361),(9,262,59),(10,145,492),(14,420,304),(19,130,315),(20,229,13),(21,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(5,26,80),(15,229,216),(6,163,469),(13,9,286),(16,510,57),(11,195,148),(3,58,17),(4,298,264),(7,261,57),(8,263,53),(17,343,438),(18,42,128),(9,521,327),(10,506,303),(14,501,380),(19,523,148),(20,514,281),(21,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,46,139),(15,327,374),(6,386,268),(13,122,422),(16,75,175),(11,358,348),(3,303,470),(4,311,476),(7,399,200),(8,369,178),(17,325,422),(18,174,278),(9,44,457),(10,177,44),(14,14,446),(19,32,256),(20,123,455),(21,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(5,37,94),(15,333,7),(6,479,371),(13,94,404),(16,531,95),(11,181,165),(3,322,497),(4,538,165),(7,27,288),(8,438,244),(17,48,147),(18,244,352),(9,242,113),(10,484,351),(14,255,139),(19,70,297),(20,289,72),(21,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,138,14),(15,367,52),(6,102,476),(13,246,39),(16,159,267),(12,79,74),(3,488,111),(4,293,470),(7,85,361),(8,329,151),(17,516,90),(18,505,74),(9,509,390),(10,6,429),(14,246,134),(19,461,126),(20,127,457),(21,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,158,139),(15,351,53),(6,201,101),(13,507,302),(16,126,234),(11,374,373),(3,392,57),(4,196,407),(7,188,13),(8,14,287),(17,359,465),(18,50,139),(9,38,473),(10,479,360),(14,189,79),(19,247,456),(20,522,292),(21,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,17,36),(15,73,227),(6,422,380),(13,108,442),(16,239,354),(11,129,152),(3,89,509),(4,209,75),(7,313,150),(8,129,420),(17,336,446),(18,180,292),(9,104,52),(10,153,110),(14,252,156),(19,320,7),(20,130,462),(21,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(5,8,151),(15,78,237),(6,31,482),(13,84,415),(16,147,265),(11,361,390),(3,105,529),(4,433,304),(7,419,245),(8,181,20),(17,61,172),(18,249,369),(9,303,254),(10,454,411),(14,475,376),(19,350,42),(20,298,82),(21,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,111,75),(15,120,277),(6,142,107),(13,234,54),(16,326,447),(12,139,11),(3,255,153),(4,188,70),(7,24,310),(8,92,383),(17,528,111),(18,510,88),(9,25,533),(10,535,489),(14,464,368),(19,185,433),(20,135,467),(21,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,74,118),(15,68,319),(6,179,223),(13,103,295),(16,166,420),(12,131,31),(3,465,66),(4,549,167),(7,438,136),(8,391,104),(17,358,80),(18,384,102),(9,396,445),(10,259,310),(14,312,406),(19,2,321),(20,319,168),(21,0,198),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(5,120,52),(15,43,292),(6,461,26),(13,441,109),(16,405,113),(11,267,371),(3,321,493),(4,320,486),(7,265,447),(8,344,57),(17,534,251),(18,241,495),(9,423,477),(10,367,423),(14,111,218),(19,230,532),(20,192,44),(21,0,199),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,147,30),(15,281,236),(6,297,414),(13,11,225),(16,517,228),(11,201,344),(3,8,422),(4,5,417),(7,65,260),(8,323,63),(17,463,193),(18,30,272),(9,432,10),(10,292,435),(14,480,47),(19,139,485),(20,97,504),(21,0,200),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(5,92,109),(15,177,131),(6,17,143),(13,421,123),(16,31,286),(11,39,189),(3,104,526),(4,219,88),(7,195,395),(8,105,290),(17,7,274),(18,248,515),(9,485,71),(10,342,487),(14,338,444),(19,496,300),(20,200,52),(21,0,201),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(5,48,109),(15,214,189),(6,322,455),(13,292,3),(16,85,337),(11,52,210),(3,186,116),(4,95,25),(7,467,192),(8,205,401),(17,57,307),(18,115,365),(9,475,84),(10,96,258),(14,498,76),(19,144,506),(20,40,449),(21,0,202),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(5,68,5),(15,310,349),(6,56,256),(13,411,136),(16,195,468),(11,224,409),(3,438,10),(4,107,239),(7,124,343),(8,308,70),(17,31,291),(18,256,533),(9,537,226),(10,321,4),(14,6,151),(19,217,44),(20,201,65),(21,0,203),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(5,59,124),(15,317,359),(6,156,362),(13,387,113),(16,109,377),(11,41,228),(3,456,33),(4,326,474),(7,219,443),(8,372,137),(17,282,538),(18,326,61),(9,196,425),(10,77,306),(14,251,373),(19,258,85),(20,370,231),(21,0,204),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,93,146),(15,165,295),(6,369,157),(13,497,243),(16,303,37),(11,151,376),(3,120,499),(4,329,169),(7,396,163),(8,291,78),(17,495,242),(18,43,299),(9,541,310),(10,247,8),(14,383,518),(19,127,3),(20,108,527),(21,0,205),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,150,133),(15,89,230),(6,295,79),(13,68,331),(16,130,407),(12,38,112),(3,353,185),(4,234,51),(7,223,7),(8,114,348),(17,392,144),(18,394,135),(9,35,336),(10,182,497),(14,432,29),(19,273,143),(20,333,197),(21,0,206),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,31,21),(15,64,212),(6,193,467),(13,373,130),(16,272,10),(11,226,36),(3,227,73),(4,231,72),(7,141,392),(8,133,363),(17,294,33),(18,329,76),(9,250,22),(10,58,363),(14,468,65),(19,522,397),(20,375,239),(21,0,207),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,132,103),(15,105,253),(6,300,93),(13,13,274),(16,453,183),(12,96,32),(3,391,241),(4,516,376),(7,216,468),(8,34,272),(17,238,500),(18,55,313),(9,525,299),(10,121,441),(14,453,51),(19,358,248),(20,207,75),(21,0,208),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,58,30),(15,198,338),(6,85,374),(13,392,146),(16,446,173),(11,360,179),(3,189,60),(4,533,409),(7,98,342),(8,335,128),(17,289,28),(18,350,95),(9,343,124),(10,243,21),(14,323,465),(19,303,181),(20,324,189),(21,0,209),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,126,30),(15,233,62),(6,332,196),(13,55,349),(16,299,44),(12,101,51),(3,134,216),(4,119,205),(7,145,425),(8,316,131),(17,409,169),(18,400,146),(9,92,488),(10,163,12),(14,115,278),(19,537,453),(20,337,204),(21,0,210),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(5,10,124),(15,203,36),(6,135,478),(13,384,167),(16,533,269),(11,182,21),(3,548,85),(4,434,523),(7,461,249),(8,277,85),(17,59,332),(18,265,26),(9,126,512),(10,277,120),(14,462,81),(19,207,122),(20,208,81),(21,0,211),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,104,160),(15,249,86),(6,338,208),(13,509,291),(16,81,363),(12,19,104),(3,175,279),(4,405,521),(7,139,416),(8,247,51),(17,252,524),(18,59,330),(9,40,442),(10,100,510),(14,143,303),(19,68,551),(20,213,88),(21,0,212),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,144,21),(15,331,264),(6,173,112),(13,371,180),(16,149,450),(11,362,245),(3,326,124),(4,321,129),(7,381,204),(8,35,314),(17,73,353),(18,268,36),(9,187,114),(10,250,181),(14,149,316),(19,470,431),(20,216,95),(21,0,213),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,137,139),(15,336,275),(6,269,214),(13,346,154),(16,68,357),(11,183,65),(3,344,155),(4,548,359),(7,14,295),(8,97,381),(17,322,82),(18,337,103),(9,381,317),(10,9,494),(14,371,534),(19,513,478),(20,388,263),(21,0,214),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,11,160),(15,187,208),(6,480,11),(13,457,284),(16,260,22),(11,306,225),(3,14,56),(4,8,53),(7,176,37),(8,17,319),(17,539,303),(18,53,339),(9,192,204),(10,174,185),(14,508,159),(19,385,391),(20,120,1),(21,0,215),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,72,146),(15,111,130),(6,407,421),(13,27,376),(16,94,395),(12,84,63),(3,238,289),(4,441,493),(7,19,318),(8,284,145),(17,437,220),(18,414,177),(9,221,237),(10,113,134),(14,10,207),(19,524,534),(20,344,224),(21,0,216),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,51,118),(15,126,152),(6,411,434),(13,483,317),(16,412,164),(12,1,113),(3,275,364),(4,194,271),(7,11,311),(8,211,65),(17,281,44),(18,65,360),(9,163,193),(10,53,76),(14,39,235),(19,56,71),(20,223,110),(21,0,217),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [852600, 860244, 862050, 1002150, 1011444, 1012020, 1012494, 1013040, 1021050, 1022490, 1022700, 1030344, 1032150, 1039794, 1040370, 1040844, 1041390, 1041600, 1042260, 1049244, 1049820, 1050294, 1051050, 1051710, 1058400, 1058850, 1059270, 1059744, 1060290, 1060500, 1190700, 1191150, 1200150, 1202910, 1209894, 1210050, 1210470, 1219920, 1220394, 1220940]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,132,103),(15,219,253),(6,8,33),(13,336,179),(16,356,122),(11,208,126),(3,86,191),(4,39,149),(7,158,26),(8,313,170),(17,190,482),(18,396,165),(9,78,112),(10,50,82),(14,9,210),(19,13,27),(20,421,302),(21,0,218),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(5,44,45),(15,251,348),(6,437,49),(13,18,390),(16,256,27),(12,10,134),(3,20,334),(4,327,98),(7,406,276),(8,45,376),(17,453,243),(18,420,186),(9,278,382),(10,88,190),(14,249,437),(19,249,302),(20,350,233),(21,0,219),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,104,160),(15,343,86),(6,43,151),(13,323,193),(16,528,297),(11,394,347),(3,423,224),(4,487,296),(7,92,446),(8,73,414),(17,207,511),(18,401,181),(9,144,253),(10,27,144),(14,248,438),(19,298,351),(20,432,312),(21,0,220),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(5,3,52),(15,315,243),(6,329,97),(13,142,407),(16,275,186),(11,227,301),(3,460,221),(4,118,432),(7,105,349),(8,443,210),(17,304,226),(18,345,261),(9,138,426),(10,390,137),(14,141,539),(19,89,244),(20,299,251),(21,0,250),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,91,14),(15,94,102),(6,75,409),(13,312,87),(16,213,131),(12,40,75),(3,373,396),(4,242,257),(7,207,12),(8,233,31),(17,152,76),(18,499,415),(9,174,535),(10,262,83),(14,1,435),(19,146,335),(20,431,385),(21,0,251),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(5,131,67),(15,69,82),(6,459,317),(13,101,399),(16,349,273),(11,229,334),(3,244,281),(4,240,274),(7,131,398),(8,252,48),(17,42,487),(18,424,343),(9,395,227),(10,130,514),(14,46,473),(19,395,31),(20,476,439),(21,0,252),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,72,146),(15,111,130),(6,83,421),(13,254,31),(16,537,456),(12,97,133),(3,408,464),(4,524,32),(7,199,3),(8,153,416),(17,507,421),(18,136,68),(9,115,496),(10,193,32),(14,32,463),(19,242,423),(20,306,267),(21,0,253),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,155,75),(15,204,226),(6,360,217),(13,121,414),(16,527,448),(11,363,74),(3,205,262),(4,540,67),(7,83,348),(8,469,265),(17,36,483),(18,446,370),(9,483,323),(10,317,156),(14,440,328),(19,175,366),(20,419,376),(21,0,254),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(5,112,5),(15,209,300),(6,402,325),(13,114,431),(16,69,540),(11,184,326),(3,15,294),(4,440,187),(7,444,256),(8,400,225),(17,329,273),(18,357,286),(9,251,172),(10,346,263),(14,38,479),(19,79,325),(20,309,274),(21,0,255),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,130,133),(15,332,59),(6,396,330),(13,107,426),(16,143,84),(11,131,294),(3,536,306),(4,436,214),(7,23,299),(8,216,43),(17,52,512),(18,451,381),(9,536,468),(10,291,220),(14,125,13),(19,439,128),(20,422,389),(21,0,256),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,126,30),(15,334,62),(6,203,139),(13,93,416),(16,107,38),(11,256,407),(3,544,323),(4,282,54),(7,286,109),(8,15,296),(17,426,364),(18,489,417),(9,93,21),(10,170,97),(14,242,137),(19,458,151),(20,513,477),(21,0,257),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,38,133),(15,361,171),(6,155,152),(13,283,112),(16,6,493),(12,27,82),(3,489,477),(4,14,545),(7,64,377),(8,197,46),(17,180,122),(18,514,443),(9,293,289),(10,213,207),(14,456,369),(19,132,403),(20,441,405),(21,0,258),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,98,87),(15,80,291),(6,237,251),(13,83,430),(16,268,214),(11,24,216),(3,325,366),(4,175,206),(7,222,68),(8,230,79),(17,443,379),(18,496,429),(9,157,171),(10,147,161),(14,455,372),(19,182,459),(20,521,487),(21,0,259),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,9,30),(15,115,11),(6,192,266),(13,269,129),(16,162,120),(12,86,23),(3,256,515),(4,450,151),(7,1,321),(8,410,278),(17,196,141),(18,519,461),(9,350,435),(10,183,269),(14,145,59),(19,399,170),(20,444,415),(21,0,260),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(5,50,80),(15,90,371),(6,90,171),(13,66,439),(16,311,259),(11,365,172),(3,144,405),(4,446,170),(7,387,254),(8,433,293),(17,86,29),(18,435,386),(9,34,116),(10,62,141),(14,180,100),(19,106,421),(20,493,466),(21,0,261),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,149,160),(15,133,35),(6,200,276),(13,221,75),(16,498,444),(12,2,77),(3,296,18),(4,204,475),(7,462,315),(8,324,206),(17,10,498),(18,147,110),(9,301,392),(10,127,215),(14,173,93),(19,495,272),(20,320,293),(21,0,262),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,76,87),(15,223,123),(6,466,65),(13,80,458),(16,490,436),(11,98,319),(3,99,387),(4,228,503),(7,335,210),(8,176,54),(17,78,24),(18,464,405),(9,121,217),(10,245,332),(14,23,495),(19,426,210),(20,437,406),(21,0,263),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,72,146),(15,225,130),(6,278,366),(13,74,451),(16,442,388),(11,213,19),(3,106,403),(4,58,337),(7,144,29),(8,453,309),(17,459,406),(18,501,447),(9,222,316),(10,122,225),(14,144,64),(19,447,226),(20,530,500),(21,0,264),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(5,10,124),(15,117,36),(6,296,387),(13,471,332),(16,454,403),(11,147,378),(3,207,524),(4,103,412),(7,90,436),(8,9,342),(17,384,344),(18,217,175),(9,371,476),(10,54,154),(14,107,30),(19,277,40),(20,155,141),(21,0,265),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,143,87),(15,255,242),(6,226,378),(13,257,138),(16,333,294),(12,12,98),(3,42,546),(4,332,297),(7,394,278),(8,160,60),(17,209,167),(18,526,477),(9,416,37),(10,164,327),(14,365,306),(19,117,481),(20,450,426),(21,0,266),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,22,139),(15,234,221),(6,132,282),(13,53,454),(16,484,439),(11,135,396),(3,481,448),(4,330,306),(7,309,209),(8,177,76),(17,92,55),(18,441,395),(9,90,256),(10,35,202),(14,397,335),(19,377,193),(20,498,473),(21,0,267),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,123,61),(15,270,263),(6,232,393),(13,208,85),(16,118,74),(12,68,13),(3,80,61),(4,96,74),(7,384,272),(8,88,452),(17,34,521),(18,153,121),(9,356,534),(10,102,278),(14,388,329),(19,215,20),(20,325,304),(21,0,268),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(5,44,45),(15,347,348),(6,319,474),(13,60,460),(16,64,24),(11,397,244),(3,444,445),(4,494,495),(7,78,450),(8,193,95),(17,470,428),(18,509,466),(9,279,458),(10,101,282),(14,364,308),(19,169,538),(20,532,509),(21,0,269),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,144,21),(15,256,264),(6,333,14),(13,462,350),(16,82,40),(11,339,192),(3,540,4),(4,537,6),(7,28,386),(8,226,126),(17,403,366),(18,223,184),(9,434,70),(10,31,217),(14,333,280),(19,541,363),(20,162,149),(21,0,270),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,60,160),(15,70,143),(6,347,78),(13,160,70),(16,129,101),(11,270,137),(3,147,346),(4,341,547),(7,32,409),(8,109,22),(17,310,284),(18,143,118),(9,448,153),(10,200,449),(14,531,486),(19,264,104),(20,219,203),(21,0,271),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(5,1,80),(15,350,48),(6,64,294),(13,64,486),(16,190,154),(11,100,382),(3,234,459),(4,3,225),(7,148,71),(8,325,254),(17,376,351),(18,377,341),(9,503,212),(10,253,516),(14,393,347),(19,52,457),(20,329,311),(21,0,272),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,154,36),(15,356,57),(6,168,397),(13,38,464),(16,105,71),(11,325,204),(3,249,486),(4,241,453),(7,243,154),(8,396,307),(17,108,77),(18,449,416),(9,155,407),(10,14,266),(14,82,26),(19,91,503),(20,505,486),(21,0,273),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,96,118),(15,20,96),(6,273,16),(13,191,95),(16,280,248),(12,128,83),(3,418,97),(4,527,221),(7,307,233),(8,292,220),(17,50,5),(18,159,131),(9,427,141),(10,75,330),(14,71,15),(19,482,342),(20,331,313),(21,0,274),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(5,20,45),(15,97,196),(6,59,299),(13,58,482),(16,271,240),(11,58,345),(3,211,469),(4,543,252),(7,196,111),(8,148,68),(17,103,74),(18,474,434),(9,243,507),(10,195,459),(14,476,425),(19,411,285),(20,445,430),(21,0,275),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,16,103),(15,101,201),(6,357,106),(13,44,470),(16,229,200),(11,163,53),(3,215,484),(4,388,100),(7,18,401),(8,407,320),(17,489,454),(18,516,481),(9,337,55),(10,73,336),(14,42,533),(19,432,307),(20,536,518),(21,0,276),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,159,14),(15,40,220),(6,390,213),(13,489,252),(16,295,397),(11,387,350),(3,380,329),(4,472,420),(7,441,226),(8,318,123),(17,503,71),(18,207,305),(9,219,14),(10,415,223),(14,404,544),(19,173,66),(20,283,339),(21,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(5,105,94),(15,321,114),(6,115,425),(13,393,157),(16,353,458),(11,230,191),(3,480,439),(4,127,91),(7,97,357),(8,101,345),(17,53,146),(18,438,18),(9,269,73),(10,468,273),(14,265,409),(19,529,422),(20,392,447),(21,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,135,75),(15,174,56),(6,426,328),(13,472,262),(16,469,30),(11,156,153),(3,164,369),(4,354,16),(7,364,170),(8,82,351),(17,518,95),(18,210,320),(9,277,166),(10,384,281),(14,90,254),(19,437,384),(20,288,346),(21,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(5,33,151),(15,100,12),(6,444,375),(13,241,47),(16,34,137),(11,14,20),(3,335,67),(4,438,180),(7,283,103),(8,415,236),(17,104,216),(18,301,410),(9,326,238),(10,194,108),(14,104,279),(19,442,396),(20,235,296),(21,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,2,118),(15,245,215),(6,388,367),(13,32,368),(16,462,36),(12,103,114),(3,176,92),(4,140,55),(7,118,434),(8,112,405),(17,430,22),(18,62,168),(9,367,339),(10,309,283),(14,359,530),(19,306,291),(20,535,34),(21,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(5,53,52),(15,213,182),(6,189,167),(13,361,187),(16,141,263),(11,185,221),(3,32,517),(4,449,380),(7,430,259),(8,64,360),(17,85,198),(18,452,46),(9,397,370),(10,421,392),(14,172,345),(19,517,508),(20,400,465),(21,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(5,43,5),(15,218,197),(6,289,270),(13,337,163),(16,55,169),(11,2,40),(3,48,534),(4,138,78),(7,53,354),(8,127,428),(17,326,432),(18,1,111),(9,46,24),(10,176,157),(14,391,22),(19,549,540),(20,25,86),(21,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(5,15,67),(15,342,31),(6,326,384),(13,324,176),(16,226,347),(11,188,263),(3,381,21),(4,26,223),(7,451,302),(8,330,200),(17,338,460),(18,7,122),(9,106,176),(10,152,221),(14,75,271),(19,275,313),(20,28,99),(21,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,117,146),(15,3,71),(6,429,6),(13,476,325),(16,402,535),(12,80,107),(3,539,195),(4,314,522),(7,50,373),(8,242,113),(17,283,391),(18,233,368),(9,378,444),(10,227,289),(14,61,260),(19,105,138),(20,408,479),(21,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,42,75),(15,83,166),(6,219,284),(13,342,196),(16,398,526),(11,324,405),(3,339,9),(4,328,7),(7,400,258),(8,93,418),(17,333,456),(18,27,137),(9,197,264),(10,335,413),(14,471,120),(19,36,75),(20,533,39),(21,0,33),(0,0,0)]
] = true := by decide +kernel

private def list22_4 : List ℕ := [1221150, 1221810, 1228500, 1228794, 1228950, 1229844, 1238400, 1238820, 1240710, 1247694, 1248270, 1248744, 1256850, 1257300, 1257720, 1258194, 1258740, 1389150, 1389444, 1389600, 1417794, 1418370, 1418844, 1420260, 1427244, 1427400, 1427820, 1428840, 1429050, 1436850, 1438290, 1438500, 1446720, 1456644, 1457190, 1587600, 1587894, 1588050, 1589700, 1597050]
private lemma col22_ok_4 : checkRows22 orbitTable list22_4 [
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,38,133),(15,85,171),(6,23,91),(13,328,186),(16,346,486),(11,29,109),(3,345,19),(4,186,401),(7,206,74),(8,347,219),(17,200,324),(18,57,171),(9,295,369),(10,224,295),(14,34,237),(19,54,96),(20,61,126),(21,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(5,140,109),(15,368,72),(6,39,116),(13,223,77),(16,368,502),(11,380,54),(3,451,145),(4,229,467),(7,143,25),(8,377,251),(17,131,263),(18,309,439),(9,446,529),(10,149,237),(14,541,208),(19,428,475),(20,247,316),(21,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,54,87),(15,200,341),(6,53,181),(13,436,307),(16,419,14),(11,310,5),(3,53,487),(4,34,455),(7,146,45),(8,262,147),(17,30,164),(18,224,364),(9,459,50),(10,322,464),(14,220,416),(19,149,222),(20,308,373),(21,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,111,75),(15,120,277),(6,458,107),(13,10,398),(16,249,387),(12,87,124),(3,276,173),(4,465,339),(7,456,327),(8,72,422),(17,462,72),(18,73,196),(9,492,86),(10,264,403),(14,268,469),(19,292,359),(20,543,58),(21,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(5,156,5),(15,88,250),(6,267,395),(13,334,216),(16,487,77),(11,136,249),(3,152,34),(4,243,132),(7,277,162),(8,30,375),(17,107,247),(18,465,64),(9,518,117),(10,371,530),(14,69,282),(19,509,18),(20,409,485),(21,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(5,89,45),(15,136,299),(6,464,121),(13,465,338),(16,28,160),(12,3,41),(3,318,229),(4,211,128),(7,448,320),(8,462,340),(17,295,417),(18,239,379),(9,438,45),(10,196,350),(14,292,494),(19,373,450),(20,414,488),(21,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(5,131,67),(15,232,82),(6,305,20),(13,321,227),(16,106,251),(11,327,59),(3,485,74),(4,130,277),(7,213,116),(8,243,154),(17,123,268),(18,470,81),(9,36,257),(10,348,38),(14,297,507),(19,223,340),(20,417,495),(21,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,122,21),(15,241,93),(6,399,128),(13,299,207),(16,17,156),(11,138,290),(3,498,101),(4,343,513),(7,298,215),(8,298,217),(17,363,513),(18,14,142),(9,234,462),(10,107,333),(14,512,199),(19,267,375),(20,38,116),(21,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(5,83,67),(15,261,140),(6,118,344),(13,195,97),(16,151,306),(11,341,82),(3,6,217),(4,544,216),(7,17,391),(8,341,264),(17,158,302),(18,318,475),(9,23,274),(10,103,352),(14,448,138),(19,414,547),(20,258,336),(21,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,58,30),(15,9,338),(6,51,335),(13,496,418),(16,43,196),(12,73,135),(3,398,240),(4,248,101),(7,303,241),(8,40,441),(17,492,119),(18,84,221),(9,65,383),(10,214,541),(14,174,399),(19,278,425),(20,4,74),(21,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(5,95,80),(15,362,320),(6,435,235),(13,280,220),(16,178,334),(11,329,96),(3,265,143),(4,247,113),(7,232,160),(8,56,460),(17,371,536),(18,19,158),(9,292,57),(10,81,398),(14,205,430),(19,530,136),(20,42,124),(21,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,35,160),(15,26,358),(6,57,350),(13,440,365),(16,362,521),(12,130,55),(3,435,307),(4,535,419),(7,296,234),(8,423,355),(17,323,468),(18,252,402),(9,6,335),(10,150,478),(14,193,424),(19,365,531),(20,425,510),(21,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,132,103),(15,219,253),(6,169,33),(13,396,348),(16,381,2),(11,42,259),(3,501,43),(4,253,342),(7,408,365),(8,448,397),(17,70,239),(18,237,399),(9,99,498),(10,251,105),(14,342,41),(19,401,48),(20,321,404),(21,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,77,21),(15,109,149),(6,379,248),(13,297,249),(16,441,62),(11,286,85),(3,38,156),(4,452,19),(7,69,36),(8,209,166),(17,145,309),(18,480,107),(9,156,1),(10,302,159),(14,198,441),(19,213,404),(20,429,515),(21,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,69,139),(15,116,160),(6,473,354),(13,266,231),(16,344,518),(11,103,316),(3,54,182),(4,139,259),(7,153,113),(8,268,231),(17,382,25),(18,24,169),(9,349,213),(10,64,461),(14,422,132),(19,253,446),(20,49,137),(21,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,7,61),(15,156,211),(6,96,453),(13,420,380),(16,532,144),(12,58,125),(3,212,348),(4,429,15),(7,230,187),(8,168,140),(17,331,494),(18,258,422),(9,72,486),(10,129,543),(14,415,122),(19,78,299),(20,434,520),(21,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,93,146),(15,248,295),(6,369,253),(13,288,243),(16,524,139),(11,243,51),(3,11,168),(4,444,46),(7,106,75),(8,24,455),(17,378,21),(18,43,188),(9,440,310),(10,247,114),(14,284,518),(19,14,233),(20,550,77),(21,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,74,118),(15,180,319),(6,212,170),(13,214,23),(16,1,296),(11,158,56),(3,183,26),(4,367,227),(7,350,177),(8,202,36),(17,269,18),(18,304,70),(9,415,363),(10,466,416),(14,214,109),(19,328,16),(20,386,545),(21,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,132,103),(15,105,253),(6,137,93),(13,293,106),(16,374,124),(12,43,4),(3,410,259),(4,254,114),(7,173,21),(8,13,304),(17,173,455),(18,141,433),(9,443,398),(10,402,357),(14,262,167),(19,455,160),(20,69,217),(21,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,17,36),(15,73,227),(6,422,380),(13,108,442),(16,61,354),(11,3,305),(3,263,139),(4,27,435),(7,22,306),(8,436,266),(17,336,99),(18,16,292),(9,471,430),(10,528,473),(14,58,504),(19,124,378),(20,499,98),(21,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,51,118),(15,126,152),(6,249,434),(13,251,147),(16,325,114),(12,89,85),(3,297,382),(4,480,550),(7,438,333),(8,191,104),(17,219,532),(18,157,484),(9,80,290),(10,329,1),(14,384,331),(19,166,545),(20,83,243),(21,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(5,88,5),(15,99,134),(6,149,343),(13,45,459),(16,476,253),(11,369,367),(3,184,268),(4,478,17),(7,358,262),(8,212,121),(17,98,408),(18,92,404),(9,306,519),(10,201,414),(14,417,362),(19,410,261),(20,134,291),(21,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,29,87),(15,141,181),(6,255,441),(13,199,90),(16,110,435),(12,6,5),(3,342,450),(4,224,322),(7,433,324),(8,119,25),(17,43,350),(18,334,125),(9,28,244),(10,271,493),(14,410,356),(19,266,87),(20,516,128),(21,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(5,53,52),(15,128,182),(6,353,66),(13,456,355),(16,72,399),(11,150,157),(3,242,397),(4,124,269),(7,63,449),(8,257,162),(17,410,214),(18,406,192),(9,98,330),(10,197,434),(14,355,307),(19,25,417),(20,348,523),(21,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,23,14),(15,266,373),(6,288,60),(13,236,162),(16,504,287),(12,14,24),(3,81,425),(4,362,154),(7,362,285),(8,406,328),(17,235,19),(18,161,498),(9,147,437),(10,312,63),(14,63,17),(19,429,318),(20,90,255),(21,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(5,71,109),(15,238,345),(6,87,352),(13,59,494),(16,181,522),(11,330,355),(3,502,282),(4,141,481),(7,195,123),(8,361,290),(17,380,194),(18,31,348),(9,175,463),(10,427,171),(14,414,374),(19,100,527),(20,517,136),(21,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(5,63,67),(15,246,354),(6,185,446),(13,30,469),(16,98,430),(11,139,180),(3,518,312),(4,360,171),(7,280,220),(8,427,350),(17,114,429),(18,97,423),(9,364,122),(10,178,482),(14,102,50),(19,137,9),(20,140,303),(21,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,86,75),(15,355,107),(6,77,358),(13,49,490),(16,264,59),(11,288,323),(3,475,292),(4,136,507),(7,238,166),(8,173,115),(17,109,427),(18,117,445),(9,454,220),(10,364,132),(14,493,450),(19,460,347),(20,78,245),(21,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,82,133),(15,357,113),(6,373,165),(13,37,479),(16,222,16),(11,400,26),(3,483,310),(4,515,344),(7,58,460),(8,446,367),(17,497,298),(18,145,485),(9,543,320),(10,246,15),(14,62,21),(19,480,364),(20,161,334),(21,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(5,43,5),(15,360,197),(6,129,457),(13,42,504),(16,345,148),(11,105,162),(3,271,324),(4,29,82),(7,124,77),(8,120,70),(17,397,221),(18,38,366),(9,236,58),(10,395,239),(14,96,66),(19,369,296),(20,528,145),(21,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,62,133),(15,110,335),(6,119,463),(13,34,502),(16,437,235),(11,62,127),(3,245,338),(4,21,110),(7,165,122),(8,388,343),(17,126,450),(18,123,462),(9,517,359),(10,337,186),(14,183,157),(19,184,102),(20,84,257),(21,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,58,30),(15,112,338),(6,410,275),(13,26,493),(16,390,189),(11,171,247),(3,250,352),(4,404,496),(7,454,404),(8,188,149),(17,514,320),(18,149,500),(9,66,461),(10,228,68),(14,293,269),(19,205,120),(20,169,341),(21,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,6,21),(15,121,42),(6,262,195),(13,7,499),(16,429,236),(11,107,207),(3,71,393),(4,144,457),(7,141,120),(8,389,363),(17,139,480),(18,109,454),(9,490,408),(10,135,60),(14,536,522),(19,125,82),(20,147,323),(21,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,81,160),(15,298,309),(6,405,415),(13,140,144),(16,232,52),(12,115,25),(3,13,47),(4,324,364),(7,139,142),(8,47,51),(17,94,439),(18,354,176),(9,273,287),(10,175,184),(14,227,229),(19,240,243),(20,538,160),(21,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,4,87),(15,376,16),(6,194,209),(13,14,20),(16,225,47),(11,18,154),(3,365,419),(4,336,398),(7,34,40),(8,353,358),(17,151,506),(18,126,490),(9,91,108),(10,297,313),(14,84,86),(19,171,179),(20,96,276),(21,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,145,61),(15,318,41),(6,32,127),(13,445,301),(16,244,199),(11,349,159),(3,530,273),(4,272,20),(7,264,135),(8,77,412),(17,17,504),(18,398,356),(9,63,170),(10,524,67),(14,543,215),(19,473,525),(20,492,188),(21,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(5,44,45),(15,251,348),(6,437,49),(13,18,390),(16,79,27),(12,106,45),(3,209,521),(4,156,459),(7,93,442),(8,346,227),(17,453,404),(18,234,186),(9,96,199),(10,453,17),(14,55,263),(19,50,109),(20,167,418),(21,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,90,139),(15,222,326),(6,245,339),(13,343,212),(16,308,258),(11,190,4),(3,70,386),(4,479,244),(7,399,267),(8,303,178),(17,97,54),(18,106,60),(9,129,230),(10,23,126),(14,407,60),(19,284,330),(20,43,290),(21,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,104,160),(15,343,86),(6,43,151),(13,323,193),(16,340,297),(11,265,81),(3,52,411),(4,301,117),(7,248,126),(8,378,261),(17,207,157),(18,222,181),(9,505,76),(10,380,517),(14,54,264),(19,103,165),(20,241,502),(21,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,119,118),(15,65,268),(6,70,234),(13,425,314),(16,415,378),(11,123,383),(3,305,315),(4,163,173),(7,193,89),(8,285,185),(17,39,529),(18,407,372),(9,132,315),(10,496,133),(14,240,443),(19,198,293),(20,497,198),(21,0,123),(0,0,0)]
] = true := by decide +kernel

private def list22_5 : List ℕ := [1599150, 1599810, 1607844, 1608390, 1615950, 1616244, 1616400, 1617294, 1618710, 1625400, 1625850, 1627500, 1628160, 1635720, 1636194, 1637610, 1644300, 1644750, 1653750, 1654200, 1654620, 1655094, 1655850, 1786050, 1795950, 1798260, 1805244, 1806294, 1806840, 1814400, 1814694, 1816500, 1823850, 1824300, 1825950, 1826610, 1833750, 1834170, 1834644, 1843200]
private lemma col22_ok_5 : checkRows22 orbitTable list22_5 [
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,78,61),(15,95,313),(6,81,264),(13,310,211),(16,516,479),(11,35,304),(3,384,453),(4,199,262),(7,172,79),(8,138,37),(17,224,182),(18,227,190),(9,20,229),(10,362,26),(14,289,497),(19,371,479),(20,246,511),(21,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,17,36),(15,377,227),(6,98,285),(13,205,92),(16,529,495),(11,385,248),(3,492,16),(4,246,319),(7,114,31),(8,158,66),(17,153,116),(18,506,467),(9,181,386),(10,293,515),(14,257,470),(19,200,311),(20,443,150),(21,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,130,133),(15,146,59),(6,37,291),(13,448,358),(16,185,153),(12,7,108),(3,360,109),(4,236,525),(7,414,329),(8,238,159),(17,311,287),(18,428,392),(9,167,447),(10,338,79),(14,523,226),(19,134,286),(20,57,317),(21,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,56,61),(15,239,148),(6,315,82),(13,309,229),(16,174,145),(11,106,411),(3,159,478),(4,249,12),(7,294,224),(8,89,10),(17,365,339),(18,199,170),(9,530,268),(10,463,204),(14,395,85),(19,67,220),(20,170,433),(21,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,66,75),(15,337,329),(6,150,460),(13,403,340),(16,206,179),(11,83,9),(3,428,395),(4,490,461),(7,59,6),(8,258,203),(17,65,46),(18,418,389),(9,246,53),(10,444,255),(14,140,377),(19,180,362),(20,507,215),(21,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(5,123,61),(15,270,263),(6,69,393),(13,488,427),(16,35,13),(12,15,126),(3,100,79),(4,374,345),(7,347,293),(8,67,16),(17,501,476),(18,257,229),(9,283,87),(10,376,192),(14,191,426),(19,326,497),(20,181,451),(21,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(5,8,151),(15,244,237),(6,363,191),(13,303,239),(16,262,241),(11,331,254),(3,520,504),(4,146,135),(7,180,128),(8,27,439),(17,138,124),(18,119,100),(9,308,123),(10,503,311),(14,529,238),(19,536,163),(20,60,322),(21,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,102,30),(15,284,287),(6,74,401),(13,428,374),(16,350,330),(12,70,46),(3,142,150),(4,121,131),(7,339,284),(8,459,399),(17,327,308),(18,431,412),(9,232,47),(10,320,139),(14,219,447),(19,402,34),(20,63,327),(21,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(5,125,151),(15,272,288),(6,175,24),(13,173,119),(16,316,298),(11,342,277),(3,45,93),(4,22,71),(7,453,402),(8,134,83),(17,181,161),(18,517,494),(9,300,134),(10,248,80),(14,162,400),(19,187,372),(20,454,163),(21,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,38,133),(15,85,171),(6,186,91),(13,389,354),(16,373,359),(11,275,232),(3,202,434),(4,381,59),(7,458,424),(8,6,449),(17,83,67),(18,425,409),(9,314,209),(10,422,318),(14,361,74),(19,445,115),(20,512,225),(21,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(5,142,52),(15,365,67),(6,398,308),(13,289,256),(16,433,418),(11,108,64),(3,290,535),(4,35,281),(7,105,80),(8,239,210),(17,156,142),(18,124,114),(9,368,259),(10,475,368),(14,225,474),(19,262,477),(20,64,332),(21,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,155,75),(15,118,226),(6,198,120),(13,265,238),(16,474,463),(11,174,132),(3,270,12),(4,418,157),(7,437,411),(8,306,282),(17,264,256),(18,243,230),(9,207,119),(10,294,210),(14,411,127),(19,76,323),(20,265,541),(21,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(5,97,52),(15,21,124),(6,211,141),(13,159,135),(16,491,480),(11,118,84),(3,377,132),(4,458,220),(7,372,353),(8,336,312),(17,197,185),(18,522,513),(9,352,276),(10,229,142),(14,379,97),(19,449,133),(20,458,176),(21,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(5,107,67),(15,127,305),(6,47,34),(13,250,245),(16,515,512),(11,110,101),(3,90,50),(4,155,116),(7,131,127),(8,52,48),(17,407,405),(18,189,187),(9,79,61),(10,205,188),(14,126,394),(19,1,283),(20,234,519),(21,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,49,146),(15,169,344),(6,154,147),(13,405,401),(16,140,138),(12,60,57),(3,246,219),(4,443,422),(7,199,197),(8,417,416),(17,348,347),(18,444,442),(9,347,338),(10,274,265),(14,116,385),(19,392,113),(20,70,342),(21,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(5,71,109),(15,151,345),(6,250,254),(13,145,148),(16,111,112),(11,307,308),(3,163,174),(4,338,358),(7,300,301),(8,98,99),(17,210,211),(18,530,532),(9,424,429),(10,199,203),(14,52,332),(19,172,444),(20,461,185),(21,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,143,87),(15,352,242),(6,263,323),(13,359,382),(16,157,161),(11,236,264),(3,314,514),(4,168,347),(7,304,317),(8,442,461),(17,106,112),(18,430,437),(9,436,500),(10,372,439),(14,274,537),(19,430,199),(20,526,242),(21,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(5,88,5),(15,260,134),(6,468,45),(13,259,279),(16,221,230),(11,66,90),(3,409,63),(4,363,24),(7,444,464),(8,207,225),(17,183,191),(18,127,134),(9,493,5),(10,431,498),(14,121,403),(19,246,548),(20,71,349),(21,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(5,117,146),(15,106,71),(6,302,433),(13,347,397),(16,324,341),(11,7,73),(3,94,545),(4,47,497),(7,235,275),(8,184,232),(17,121,134),(18,436,458),(9,497,100),(10,349,508),(14,485,247),(19,155,512),(20,531,254),(21,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(5,63,67),(15,8,354),(6,22,161),(13,247,298),(16,389,406),(11,250,312),(3,192,102),(4,258,176),(7,367,413),(8,419,467),(17,199,218),(18,133,144),(9,542,159),(10,397,13),(14,346,101),(19,514,322),(20,76,357),(21,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,55,21),(15,14,364),(6,125,265),(13,228,271),(16,300,315),(11,68,125),(3,204,127),(4,484,403),(7,465,42),(8,18,62),(17,435,451),(18,202,216),(9,205,354),(10,160,315),(14,25,327),(19,546,353),(20,244,540),(21,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,153,103),(15,55,30),(6,225,372),(13,378,423),(16,485,503),(12,39,64),(3,367,293),(4,238,172),(7,62,101),(8,379,432),(17,372,385),(18,456,476),(9,474,85),(10,232,378),(14,12,320),(19,382,194),(20,80,362),(21,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,76,87),(15,138,123),(6,312,452),(13,233,278),(16,426,445),(11,318,386),(3,172,125),(4,94,38),(7,222,266),(8,33,79),(17,300,318),(18,262,277),(9,391,4),(10,230,383),(14,532,300),(19,341,147),(20,278,16),(21,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,60,160),(15,70,143),(6,347,78),(13,160,70),(16,501,101),(11,124,278),(3,328,531),(4,177,368),(7,176,95),(8,411,319),(17,310,448),(18,511,118),(9,260,514),(10,22,268),(14,357,311),(19,65,474),(20,36,387),(21,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,137,139),(15,104,275),(6,108,406),(13,50,501),(16,172,332),(11,141,333),(3,203,122),(4,265,189),(7,237,175),(8,395,326),(17,387,23),(18,200,358),(9,384,179),(10,47,377),(14,433,401),(19,142,30),(20,151,508),(21,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,90,139),(15,137,326),(6,408,238),(13,435,377),(16,231,391),(11,155,354),(3,280,260),(4,142,126),(7,43,457),(8,38,454),(17,431,68),(18,66,212),(9,374,190),(10,339,158),(14,49,18),(19,349,259),(20,548,343),(21,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,64,103),(15,276,139),(6,346,229),(13,224,184),(16,117,279),(12,17,88),(3,119,287),(4,383,1),(7,328,297),(8,187,155),(17,254,401),(18,346,527),(9,419,294),(10,456,328),(14,313,294),(19,202,131),(20,277,91),(21,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,42,75),(15,290,166),(6,351,244),(13,164,125),(16,438,58),(12,71,8),(3,162,361),(4,134,323),(7,319,289),(8,116,80),(17,75,244),(18,9,155),(9,360,245),(10,387,280),(14,336,318),(19,295,234),(20,153,525),(21,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,128,160),(15,366,258),(6,138,36),(13,29,508),(16,425,53),(11,293,111),(3,513,178),(4,148,361),(7,214,174),(8,424,387),(17,130,296),(18,296,472),(9,188,69),(10,521,399),(14,200,186),(19,227,168),(20,272,79),(21,0,179),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,138,14),(15,91,52),(6,451,420),(13,117,105),(16,451,88),(11,276,116),(3,218,91),(4,391,263),(7,441,429),(8,135,123),(17,345,525),(18,531,151),(9,449,406),(10,501,451),(14,481,478),(19,331,319),(20,51,416),(21,0,180),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,35,160),(15,26,358),(6,381,350),(13,213,197),(16,278,459),(12,76,26),(3,457,332),(4,278,158),(7,263,251),(8,402,393),(17,267,425),(18,351,8),(9,480,439),(10,437,385),(14,525,519),(19,465,441),(20,279,103),(21,0,181),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,96,118),(15,122,96),(6,462,439),(13,6,511),(16,9,180),(11,178,32),(3,288,222),(4,428,349),(7,426,415),(8,440,430),(17,535,179),(18,336,529),(9,340,322),(10,366,341),(14,524,520),(19,516,504),(20,356,175),(21,0,182),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,111,75),(15,235,277),(6,10,48),(13,104,118),(16,78,261),(11,49,336),(3,1,131),(4,287,406),(7,364,376),(8,339,351),(17,361,11),(18,2,166),(9,510,544),(10,472,522),(14,170,179),(19,41,63),(20,59,428),(21,0,183),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(5,57,151),(15,125,176),(6,221,261),(13,15,25),(16,134,319),(11,295,169),(3,96,231),(4,485,85),(7,33,48),(8,118,130),(17,434,96),(18,211,390),(9,19,62),(10,533,25),(14,11,24),(19,398,420),(20,157,539),(21,0,184),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,70,14),(15,262,325),(6,18,71),(13,505,16),(16,165,360),(11,359,252),(3,75,254),(4,313,499),(7,346,366),(8,182,204),(17,8,204),(18,342,11),(9,403,466),(10,340,406),(14,221,231),(19,237,270),(20,363,183),(21,0,185),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(5,8,151),(15,157,237),(6,31,95),(13,395,415),(16,187,379),(11,309,199),(3,181,383),(4,356,13),(7,283,305),(8,218,236),(17,475,135),(18,82,260),(9,3,77),(10,275,334),(14,187,196),(19,46,80),(20,9,371),(21,0,186),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(5,28,52),(15,265,17),(6,260,376),(13,510,36),(16,302,506),(11,70,393),(3,431,269),(4,375,233),(7,430,469),(8,317,360),(17,449,120),(18,215,411),(9,82,215),(10,507,84),(14,250,272),(19,116,192),(20,165,549),(21,0,187),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(5,19,5),(15,271,29),(6,359,475),(13,487,21),(16,215,408),(11,296,214),(3,449,298),(4,49,463),(7,53,84),(8,384,428),(17,178,360),(18,290,488),(9,280,413),(10,256,381),(14,472,491),(19,158,229),(20,340,159),(21,0,188),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,121,87),(15,307,66),(6,456,100),(13,120,169),(16,394,46),(12,116,90),(3,49,479),(4,335,230),(7,108,149),(8,286,321),(17,115,305),(18,22,195),(9,540,145),(10,323,460),(14,459,483),(19,544,59),(20,171,551),(21,0,189),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(5,161,109),(15,13,247),(6,298,1),(13,500,52),(16,473,128),(11,251,203),(3,208,313),(4,266,372),(7,355,418),(8,81,143),(17,464,140),(18,219,426),(9,148,355),(10,480,146),(14,466,499),(19,387,502),(20,172,7),(21,0,190),(0,0,0)]
] = true := by decide +kernel

private def list22_6 : List ℕ := [1844850, 1845510, 1852494, 1852650, 1853070, 1854090, 1854300, 1984500, 1984794, 1984950, 1993950, 1996050, 1996710, 2003850, 2004270, 2013144, 2013300, 2014194, 2015610, 2022594, 2022750, 2023644, 2031750, 2032200, 2033094, 2033640, 2033850, 2034510, 2041200, 2041494, 2043300, 2043960, 2051100, 2051520, 2052540, 2052750]
private lemma col22_ok_6 : checkRows22 orbitTable list22_6 [
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,13,133),(15,142,6),(6,94,303),(13,480,35),(16,511,163),(11,320,280),(3,190,341),(4,102,250),(7,206,269),(8,152,219),(17,47,253),(18,353,33),(9,528,214),(10,299,542),(14,117,161),(19,221,337),(20,369,202),(21,0,191),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(5,116,109),(15,45,296),(6,113,324),(13,366,447),(16,525,182),(11,272,234),(3,285,462),(4,143,305),(7,143,218),(8,179,251),(17,510,184),(18,91,285),(9,139,372),(10,234,462),(14,89,128),(19,33,161),(20,18,394),(21,0,192),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,86,75),(15,179,107),(6,46,318),(13,152,244),(16,404,80),(12,52,49),(3,123,491),(4,386,197),(7,456,67),(8,327,422),(17,316,526),(18,374,56),(9,183,481),(10,331,92),(14,344,390),(19,436,35),(20,301,142),(21,0,193),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(5,136,5),(15,144,77),(6,336,117),(13,485,65),(16,96,309),(11,22,13),(3,541,354),(4,160,517),(7,277,368),(8,289,375),(17,478,166),(18,225,440),(9,206,506),(10,450,208),(14,154,201),(19,108,269),(20,178,14),(21,0,194),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(5,127,124),(15,150,87),(6,431,220),(13,461,41),(16,7,219),(11,253,242),(3,2,379),(4,382,210),(7,370,466),(8,349,447),(17,208,402),(18,298,528),(9,401,162),(10,209,519),(14,375,423),(19,145,310),(20,347,180),(21,0,195),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,150,133),(15,279,230),(6,327,122),(13,477,61),(16,167,393),(11,391,384),(3,519,368),(4,152,546),(7,314,417),(8,111,192),(17,202,399),(18,319,13),(9,491,252),(10,391,165),(14,234,285),(19,468,72),(20,287,131),(21,0,196),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,147,30),(15,281,236),(6,136,414),(13,467,51),(16,127,342),(11,94,88),(3,523,376),(4,534,394),(7,133,229),(8,362,463),(17,60,278),(18,359,51),(9,42,353),(10,276,41),(14,343,392),(19,488,92),(20,374,209),(21,0,197),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,132,103),(15,219,253),(6,169,33),(13,396,348),(16,198,2),(11,314,388),(3,128,226),(4,76,178),(7,94,60),(8,279,246),(17,70,395),(18,69,399),(9,464,318),(10,66,467),(14,164,405),(19,224,415),(20,143,37),(21,0,221),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(5,29,87),(15,141,181),(6,89,441),(13,481,438),(16,26,375),(12,94,118),(3,362,473),(4,498,63),(7,394,352),(8,103,60),(17,509,319),(18,432,235),(9,494,346),(10,11,407),(14,216,451),(19,361,5),(20,367,271),(21,0,222),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(5,77,21),(15,109,149),(6,379,248),(13,297,249),(16,257,62),(11,142,231),(3,220,337),(4,276,385),(7,227,183),(8,55,12),(17,145,479),(18,291,107),(9,520,377),(10,119,532),(14,3,266),(19,19,232),(20,237,148),(21,0,223),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,104,160),(15,343,86),(6,207,151),(13,381,360),(16,365,171),(11,87,200),(3,466,258),(4,508,312),(7,32,16),(8,41,22),(17,88,423),(18,78,419),(9,527,460),(10,42,540),(14,382,103),(19,493,188),(20,146,48),(21,0,224),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,64,103),(15,372,139),(6,216,176),(13,260,248),(16,467,274),(11,410,113),(3,532,401),(4,539,408),(7,18,2),(8,338,320),(17,272,87),(18,427,238),(9,421,375),(10,465,420),(14,429,160),(19,119,376),(20,453,353),(21,0,225),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(5,1,80),(15,280,48),(6,227,199),(13,151,139),(16,482,289),(11,346,63),(3,82,522),(4,36,477),(7,422,407),(8,368,356),(17,203,12),(18,154,521),(9,26,532),(10,388,355),(14,402,124),(19,498,206),(20,94,3),(21,0,226),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(5,22,139),(15,375,221),(6,448,471),(13,264,273),(16,50,414),(11,112,261),(3,336,415),(4,52,137),(7,82,88),(8,23,29),(17,177,533),(18,302,130),(9,97,128),(10,71,99),(14,457,197),(19,10,312),(20,250,158),(21,0,227),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(5,12,94),(15,4,231),(6,62,92),(13,240,253),(16,509,321),(11,335,77),(3,350,441),(4,288,369),(7,169,179),(8,84,94),(17,413,257),(18,375,197),(9,296,325),(10,374,401),(14,152,419),(19,43,344),(20,423,335),(21,0,228),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(5,108,103),(15,162,81),(6,205,304),(13,444,474),(16,530,355),(12,138,65),(3,247,28),(4,183,500),(7,173,212),(8,275,304),(17,15,375),(18,453,281),(9,135,240),(10,486,43),(14,337,87),(19,60,393),(20,380,297),(21,0,229),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,154,36),(15,132,57),(6,7,103),(13,255,290),(16,218,49),(11,298,69),(3,115,455),(4,492,285),(7,22,51),(8,235,266),(17,189,20),(18,306,140),(9,158,263),(10,51,162),(14,146,427),(19,290,57),(20,256,173),(21,0,230),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,86,75),(15,179,107),(6,210,318),(13,383,417),(16,304,135),(12,62,119),(3,284,95),(4,469,280),(7,167,203),(8,198,234),(17,367,217),(18,101,469),(9,75,198),(10,419,544),(14,360,106),(19,156,492),(20,259,177),(21,0,231),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(5,110,36),(15,164,108),(6,309,424),(13,126,170),(16,266,102),(11,311,89),(3,196,41),(4,370,222),(7,270,308),(8,331,371),(17,236,66),(18,162,17),(9,152,282),(10,344,483),(14,309,48),(19,484,281),(20,107,19),(21,0,232),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(5,81,160),(15,298,309),(6,240,415),(13,424,491),(16,146,538),(12,66,136),(3,30,68),(4,69,104),(7,102,157),(8,32,87),(17,37,396),(18,459,294),(9,195,388),(10,457,109),(14,4,321),(19,336,157),(20,384,307),(21,0,233),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(5,129,94),(15,269,283),(6,42,218),(13,237,305),(16,384,223),(11,72,285),(3,452,495),(4,384,427),(7,412,5),(8,456,44),(17,206,51),(18,310,152),(9,225,414),(10,28,226),(14,366,130),(19,550,374),(20,261,179),(21,0,234),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,62,133),(15,311,335),(6,247,428),(13,370,434),(16,477,312),(12,117,59),(3,69,137),(4,353,424),(7,100,152),(8,413,7),(17,377,241),(18,105,483),(9,143,341),(10,393,57),(14,36,349),(19,419,263),(20,266,187),(21,0,235),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,155,75),(15,118,226),(6,360,120),(13,326,414),(16,494,335),(11,11,268),(3,135,424),(4,80,351),(7,208,281),(8,435,49),(17,137,523),(18,93,482),(9,231,501),(10,504,235),(14,192,503),(19,466,333),(20,156,89),(21,0,236),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(5,101,151),(15,18,119),(6,80,331),(13,232,316),(16,8,400),(11,255,93),(3,225,528),(4,279,28),(7,334,423),(8,199,276),(17,223,69),(18,314,167),(9,284,8),(10,7,284),(14,43,363),(19,276,135),(20,270,191),(21,0,237),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(5,34,30),(15,60,175),(6,286,55),(13,356,452),(16,99,496),(12,42,127),(3,404,179),(4,251,23),(7,39,107),(8,161,250),(17,389,266),(18,112,497),(9,203,489),(10,370,115),(14,273,35),(19,141,12),(20,273,193),(21,0,238),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,119,118),(15,145,268),(6,70,337),(13,226,314),(16,92,489),(11,209,60),(3,199,533),(4,273,56),(7,382,4),(8,11,100),(17,452,314),(18,407,263),(9,16,315),(10,496,240),(14,129,443),(19,77,511),(20,381,310),(21,0,239),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(5,115,14),(15,147,274),(6,368,145),(13,217,304),(16,45,440),(11,322,167),(3,206,549),(4,111,445),(7,190,271),(8,273,354),(17,321,176),(18,448,297),(9,118,412),(10,369,118),(14,245,5),(19,95,526),(20,470,393),(21,0,240),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(5,57,151),(15,50,176),(6,382,166),(13,96,198),(16,56,455),(11,274,117),(3,302,118),(4,153,512),(7,132,221),(8,299,386),(17,260,110),(18,172,44),(9,270,27),(10,300,61),(14,213,521),(19,471,352),(20,113,33),(21,0,241),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,130,133),(15,257,59),(6,396,228),(13,313,426),(16,116,519),(11,194,75),(3,471,461),(4,511,502),(7,134,240),(8,180,280),(17,155,6),(18,98,493),(9,288,101),(10,476,287),(14,413,206),(19,190,88),(20,164,102),(21,0,242),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(5,27,118),(15,185,370),(6,321,158),(13,402,2),(16,492,339),(12,53,9),(3,146,149),(4,393,395),(7,438,72),(8,464,104),(17,62,447),(18,471,323),(9,319,137),(10,410,238),(14,461,256),(19,327,238),(20,398,326),(21,0,243),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,86,75),(15,286,107),(6,403,258),(13,202,315),(16,211,73),(11,97,392),(3,537,35),(4,541,40),(7,117,231),(8,28,139),(17,330,201),(18,455,312),(9,184,7),(10,345,179),(14,460,258),(19,367,294),(20,474,402),(21,0,244),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(5,28,52),(15,186,17),(6,418,279),(13,86,215),(16,227,90),(11,44,338),(3,88,161),(4,37,112),(7,63,168),(8,58,162),(17,277,132),(18,179,54),(9,331,178),(10,279,116),(14,428,232),(19,196,110),(20,118,45),(21,0,245),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(5,48,109),(15,289,189),(6,159,68),(13,210,345),(16,336,210),(11,212,120),(3,343,51),(4,57,316),(7,195,316),(8,165,290),(17,250,118),(18,327,193),(9,402,309),(10,511,404),(14,490,302),(19,268,214),(20,275,206),(21,0,246),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(5,39,67),(15,293,202),(6,257,177),(13,182,320),(16,250,121),(11,27,351),(3,356,77),(4,290,4),(7,280,421),(8,229,350),(17,490,357),(18,388,269),(9,49,508),(10,261,166),(14,184,517),(19,305,257),(20,452,379),(21,0,247),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(5,66,75),(15,32,329),(6,150,73),(13,200,340),(16,421,291),(11,161,86),(3,309,62),(4,43,340),(7,238,369),(8,451,115),(17,484,356),(18,418,289),(9,146,53),(10,444,358),(14,27,377),(19,62,21),(20,391,330),(21,0,248),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(5,62,133),(15,34,335),(6,436,370),(13,188,327),(16,380,246),(11,281,202),(3,316,76),(4,437,200),(7,58,182),(8,241,367),(17,341,229),(18,460,328),(9,241,161),(10,324,244),(14,148,489),(19,83,39),(20,483,411),(21,0,249),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3 ++ (list22_4 ++ (list22_5 ++ (list22_6))))))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (forall_append (checkRows22_sound orbitTable_ok col22_ok_3) (forall_append (checkRows22_sound orbitTable_ok col22_ok_4) (forall_append (checkRows22_sound orbitTable_ok col22_ok_5) (checkRows22_sound orbitTable_ok col22_ok_6))))))

set_option maxRecDepth 4096 in
private def list23 : List ℕ := [0, 9450, 19770, 28644, 28800, 31110, 37800, 39690, 39900, 49350, 57150, 57570, 58044, 198744, 208350, 210000, 217800, 227670, 236544, 237594, 238140, 417690, 426120, 427140, 427350, 436044, 437460, 444150, 444444, 444600, 445020, 453600, 454470, 455490, 455700, 464940, 465150, 595644, 595800, 615594, 624570, 625800, 643050, 644700, 652050, 653940, 654150, 661500, 661794, 812994, 824250, 832470, 833490, 833700, 841050, 841344, 843150, 850950, 851370, 852390, 853260, 859950, 861294, 861840, 992250, 992700, 994350, 1001700, 1003800, 1004460, 1011600, 1020600, 1020894, 1021470, 1021944, 1030920, 1031940, 1039500, 1050840, 1058694, 1190994, 1192800, 1219344, 1230600, 1237950, 1238244, 1239840, 1247850, 1249290, 1249500, 1250160, 1257144, 1258950, 1398600, 1400700, 1408500, 1417950, 1419390, 1419600, 1426950, 1437270, 1437744, 1439160, 1445850, 1446144, 1446300, 1447194, 1448610, 1455300, 1457400, 1606950, 1607370, 1616820, 1625694, 1626270, 1627290, 1634850, 1635300, 1636740, 1645170, 1645644, 1647060, 1654044, 1788150, 1795500, 1805820, 1814850, 1817160, 1824720, 1825194, 1833300, 1833594, 1835190, 1842750, 1843620, 1844094, 1844640, 1986600, 1994400, 2003694, 2004744, 2012850, 2013720, 2014740, 2014950, 2022300, 2023170, 2024190, 2025060, 2042544, 2051994]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [294, 450, 9900, 11550, 20244, 20790, 29220, 30450, 38094, 38670, 40560, 49140, 66150, 66600, 68040, 68250, 198450, 198900, 207900, 217644, 219240, 227094, 227250, 229560, 237120, 245994, 248460, 255444, 255600, 256020, 264600, 266490, 397194, 397350, 406800, 408450, 409110, 416250, 426594, 434994, 436590, 445494, 446250, 453894, 463344, 463500, 604800, 607560, 614544, 615120, 623994, 626460, 633444, 635910, 642600, 643944, 652344, 663390, 663600, 793800, 795900, 805350, 814044, 814590, 822600, 824910, 831600, 834360, 842394, 842940, 843810, 860400, 860820, 992544, 1023360, 1030050, 1030500, 1031394, 1032810, 1039950, 1048950, 1049400, 1200600, 1202250, 1210944, 1211490, 1219050, 1219500, 1229370, 1230390, 1231260, 1239294, 1240050, 1247400, 1391250, 1399050, 1401360, 1408344, 1408920, 1409394, 1409940, 1417500, 1428294, 1429710, 1436400, 1436694, 1447740, 1447950, 1455594, 1455750, 1456170, 1597500, 1606794, 1617840, 1618050, 1626744, 1635144, 1636950, 1644594, 1646190, 1646400, 1655640, 1786344, 1786500, 1797600, 1805400, 1815270, 1815744, 1816290, 1824144, 1825740, 1835400, 1836060, 1843044, 1852200, 1853544, 2005290, 2024400, 2032044, 2032620, 2041650, 2042070, 2043090, 2050650, 2050944]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([0, 294, 450, 2100, 9450, 9900, 11550, 12210, 19194, 19350, 19770, 20244, 20790, 28350, 28644, 28800, 29220, 29694, 30240, 30450, 31110, 37800, 38094, 38250, 38670, 39144, 39690, 39900, 40560, 47250, 47544, 47700, 48120, 48594, 49140, 49350, 50010, 56700, 56994, 57150, 57570, 58044, 58590, 58800, 59460, 66150, 66444, 66600, 67020, 67494, 68040, 68250] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([0, 294, 450, 2100, 9450, 9900, 11550, 12210, 19194, 19350, 19770, 20244, 20790, 28350, 28644, 28800, 29220, 29694, 30240, 30450, 31110, 37800, 38094, 38250, 38670, 39144, 39690, 39900, 40560, 47250, 47544, 47700, 48120, 48594, 49140, 49350, 50010, 56700, 56994, 57150, 57570, 58044, 58590, 58800, 59460, 66150, 66444, 66600, 67020, 67494, 68040, 68250] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([0, 9450, 19770, 28644, 28800, 31110, 37800, 39690, 39900, 49350, 57150, 57570, 58044, 198744, 208350, 210000, 217800, 227670, 236544, 237594, 238140, 417690, 426120, 427140, 427350, 436044, 437460, 444150, 444444, 444600, 445020, 453600, 454470, 455490, 455700, 464940, 465150, 595644, 595800, 615594, 624570, 625800, 643050, 644700, 652050, 653940, 654150, 661500, 661794, 812994, 824250, 832470, 833490, 833700, 841050, 841344, 843150, 850950, 851370, 852390, 853260, 859950, 861294, 861840, 992250, 992700, 994350, 1001700, 1003800, 1004460, 1011600, 1020600, 1020894, 1021470, 1021944, 1030920, 1031940, 1039500, 1050840, 1058694, 1190994, 1192800, 1219344, 1230600, 1237950, 1238244, 1239840, 1247850, 1249290, 1249500, 1250160, 1257144, 1258950, 1398600, 1400700, 1408500, 1417950, 1419390, 1419600, 1426950, 1437270, 1437744, 1439160, 1445850, 1446144, 1446300, 1447194, 1448610, 1455300, 1457400, 1606950, 1607370, 1616820, 1625694, 1626270, 1627290, 1634850, 1635300, 1636740, 1645170, 1645644, 1647060, 1654044, 1788150, 1795500, 1805820, 1814850, 1817160, 1824720, 1825194, 1833300, 1833594, 1835190, 1842750, 1843620, 1844094, 1844640, 1986600, 1994400, 2003694, 2004744, 2012850, 2013720, 2014740, 2014950, 2022300, 2023170, 2024190, 2025060, 2042544, 2051994] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([294, 450, 9900, 11550, 20244, 20790, 29220, 30450, 38094, 38670, 40560, 49140, 66150, 66600, 68040, 68250, 198450, 198900, 207900, 217644, 219240, 227094, 227250, 229560, 237120, 245994, 248460, 255444, 255600, 256020, 264600, 266490, 397194, 397350, 406800, 408450, 409110, 416250, 426594, 434994, 436590, 445494, 446250, 453894, 463344, 463500, 604800, 607560, 614544, 615120, 623994, 626460, 633444, 635910, 642600, 643944, 652344, 663390, 663600, 793800, 795900, 805350, 814044, 814590, 822600, 824910, 831600, 834360, 842394, 842940, 843810, 860400, 860820, 992544, 1023360, 1030050, 1030500, 1031394, 1032810, 1039950, 1048950, 1049400, 1200600, 1202250, 1210944, 1211490, 1219050, 1219500, 1229370, 1230390, 1231260, 1239294, 1240050, 1247400, 1391250, 1399050, 1401360, 1408344, 1408920, 1409394, 1409940, 1417500, 1428294, 1429710, 1436400, 1436694, 1447740, 1447950, 1455594, 1455750, 1456170, 1597500, 1606794, 1617840, 1618050, 1626744, 1635144, 1636950, 1644594, 1646190, 1646400, 1655640, 1786344, 1786500, 1797600, 1805400, 1815270, 1815744, 1816290, 1824144, 1825740, 1835400, 1836060, 1843044, 1852200, 1853544, 2005290, 2024400, 2032044, 2032620, 2041650, 2042070, 2043090, 2050650, 2050944] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h23 hrem q hq
  have hq' : q % 198450 ∈ ([0, 294, 450, 2100, 9450, 9900, 11550, 12210, 19194, 19350, 19770, 20244, 20790, 28350, 28644, 28800, 29220, 29694, 30240, 30450, 31110, 37800, 38094, 38250, 38670, 39144, 39690, 39900, 40560, 47250, 47544, 47700, 48120, 48594, 49140, 49350, 50010, 56700, 56994, 57150, 57570, 58044, 58590, 58800, 59460, 66150, 66444, 66600, 67020, 67494, 68040, 68250] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
