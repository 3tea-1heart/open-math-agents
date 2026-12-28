import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 545 on 63 classes mod 198450.
   Unconditionally proves 130/693 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (213 col-22 checks), H2 (180 col-23 checks), and H3 (170 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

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

private def checkRows22 (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow22 orbs (3240 * r + 545 - 90) ws && checkRows22 orbs rs wss
  | _, _ => false

private theorem checkRows22_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows22 orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows22, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow22_sound horbs h.1
      rwa [show 3240 * r + 545 - 90 + 90 = 3240 * r + 545 by omega] at h1
    · exact checkRows22_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (11, 8, [
  (5,3,0), (10,8,1)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (3556553, 3552090, [
  (360,318860,0), (720,642183,0), (1080,965506,0), (1440,1288829,0), (1800,1612152,1), (2160,1935475,0), 
  (2520,2258798,0), (2615,35670,0), (2880,2582121,0), (3240,2905444,1), (3600,3228767,0), (3960,3552090,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 6542322851, [
  (6935,4224295198,1), (7560,7458943556,1), (14495,3307674493,0), (15120,8375564261,0), (22055,2391053788,0), (22680,9292184966,0), 
  (29615,1474433083,1), (30240,125977916,1), (37175,557812378,1), (37800,1042598621,0), (44735,9724019428,0), (45360,1959219326,1), 
  (52295,8807398723,0), (52920,2875840031,1), (59855,7890778018,0), (60480,3792460736,1), (67415,6974157313,1), (68040,4709081441,1), 
  (74975,6057536608,0), (75600,5625702146,1), (82535,5140915903,0), (83160,6542322851,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 318947921909, [
  (22680,181454816159,0), (45360,43961710409,1), (68040,965165518934,1), (74975,790905714862,0), (90720,827672413184,0), (113400,690179307434,0), 
  (136080,552686201684,0), (181440,277699990184,0), (204120,140206884434,0), (226800,2713778684,1), (233735,694660540837,0), (249480,923917587209,0), 
  (272160,786424481459,0), (294840,648931375709,0), (317520,511438269959,0), (340200,373945164209,1), (385560,98958952709,0), (392495,598415366812,0), 
  (408240,1020162761234,0), (430920,882669655484,1), (498960,470190338234,1), (544320,195204126734,0), (551255,502170192787,1), (567000,57711020984,1), 
  (612360,841421723759,1), (635040,703928618009,1), (657720,566435512259,1), (703080,291449300759,0), (710015,405925018762,1), (725760,153956195009,1), 
  (771120,937666897784,1), (793800,800173792034,0), (816480,662680686284,0), (839160,525187580534,0), (861840,387694474784,1), (868775,309679844737,0), 
  (907200,112708263284,1), (929880,1033912071809,1), (952560,896418966059,1), (975240,758925860309,0), (997920,621432754559,1), (1020600,483939648809,0), 
  (1027535,213434670712,1), (1043280,346446543059,1), (1065960,208953437309,0), (1088640,71460331559,0), (1134000,855171034334,1), (1156680,717677928584,0), 
  (1179360,580184822834,0), (1186295,117189496687,0), (1202040,442691717084,0), (1224720,305198611334,1), (1292760,951416208359,1), (1315440,813923102609,0), 
  (1345055,20944322662,0), (1360800,538936891109,1), (1383480,401443785359,0), (1406160,263950679609,1), (1428840,126457573859,0), (1451520,1047661382384,0), 
  (1496880,772675170884,1), (1503815,983396062912,1), (1519560,635182065134,0), (1542240,497688959384,1), (1564920,360195853634,1), (1610280,85209642134,0), 
  (1632960,1006413450659,0), (1655640,868920344909,0), (1662575,887150888887,1), (1678320,731427239159,1), (1701000,593934133409,0), (1723680,456441027659,0), 
  (1746360,318947921909,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 1029949240699, [
  (539915,154028186582,0), (1560515,78438085457,0), (1701000,26747281324,1), (3091415,503982358457,0), (3601715,1005116732582,0), (4252500,138732616324,0), 
  (4622315,929526631457,0), (5103000,176061061324,0), (5642915,853936530332,0), (6804000,250717951324,0), (8194415,126031852832,0), (9355500,362703286324,0), 
  (10745915,475986024707,1), (12757500,512017066324,1), (15309000,624002401324,0), (16359215,599169893207,0), (17010000,698659291324,0), (18400415,447989690957,0), 
  (18910715,949124065082,0), (19421015,372399589832,1), (20412000,847973071324,0), (21462215,221219387582,1), (22113000,922629961324,0), (22963500,959958406324,0), 
  (23503415,70039185332,1), (24664500,1034615296324,0), (26565215,921127731332,0), (27216000,68741781949,1), (28066500,106070226949,0), (28606415,769947529082,0), 
  (30618000,218055561949,0), (31157915,42042851582,1), (32319000,292712451949,0), (33709415,391997023457,0), (36260915,741951195332,1), (36771215,165226720082,0), 
  (37422000,516683121949,0), (38272500,554011566949,0), (39322715,515180891957,0), (39973500,628668456949,1), (40343315,439590790832,0), (40824000,665996901949,0), 
  (41363915,364000689707,0), (42384515,288410588582,1), (42525000,740653791949,1), (43375500,777982236949,1), (44425715,137230386332,1), (45076500,852639126949,1), 
  (45927000,889967571949,0), (46466915,1063909033457,1), (46977215,487184558207,1), (47487515,988318932332,1), (47628000,964624461949,1), (49018415,336004355957,0), 
  (50179500,1076609796949,1), (54631715,459188224457,0), (55282500,222721617574,1), (57183215,809142396332,0), (57834000,334706952574,0), (58684500,372035397574,1), 
  (60245015,582372092957,0), (60755315,5647617707,0), (61236000,484020732574,0), (62286215,431191890707,1), (62937000,558677622574,1), (64327415,280011688457,0), 
  (65348015,204421587332,1), (65488500,670662957574,0), (68040000,782648292574,0), (68890500,819976737574,1), (69430415,979920032207,0), (70591500,894633627574,0), 
  (71981915,252015354707,1), (72492215,753149728832,0), (73143000,1006618962574,0), (74533415,601969526582,0), (75043715,25245051332,0), (75694500,40745448199,0), 
  (76545000,78073893199,0), (78246000,152730783199,1), (78615815,299609122082,1), (80146715,725153395082,1), (82187915,573973192832,0), (84199500,414029898199,1), 
  (85900500,488686788199,0), (87290915,196022687207,0), (88452000,600672123199,0), (91003500,712657458199,0), (91373315,971521132082,1), (91854000,749985903199,0), 
  (93555000,824642793199,1), (95455715,669160727582,1), (96106500,936628128199,1), (98658000,1048613463199,0), (99027815,943524798332,1), (99508500,8083058824,1), 
  (100048415,867934697207,1), (100558715,291210221957,0), (103620515,64439918582,1), (103761000,194725283824,0), (104611500,232053728824,1), (106172015,414394090457,1), 
  (106312500,306710618824,1), (106682315,915528464582,0), (107163000,344039063824,1), (108213215,263213888207,1), (108864000,418695953824,0), (109714500,456024398824,0), 
  (111275015,36443584832,1), (111415500,530681288824,1), (114336815,887532130832,1), (116378015,736351928582,0), (116518500,754651958824,1), (117369000,791980403824,1), 
  (118419215,585171726332,1), (120460415,433991524082,1), (122472000,1015951073824,0), (124032515,708355594832,0), (124173000,12749114449,1), (126724500,124734449449,0), 
  (128114915,405995190332,0), (129135515,330405089207,0), (129276000,236719784449,1), (130126500,274048229449,1), (131176715,179224886957,0), (131827500,348705119449,0), 
  (133217915,28044684707,0), (134238515,1030313432957,0), (136930500,572675789449,0), (138320915,727953028457,1), (139341515,652362927332,1), (139482000,684661124449,1), 
  (140332500,721989569449,1), (141382715,501182725082,0), (141893015,1002317099207,0), (142033500,796646459449,0), (142403315,425592623957,1), (144444515,274412421707,1), 
  (144585000,908631794449,0), (145435500,945960239449,1), (145975415,699956694707,0), (146485715,123232219457,1), (147987000,1057945574449,0), (149037215,473186391332,0), 
  (149688000,54743615074,0), (151078415,322006189082,0), (152239500,166728950074,1), (153090000,204057395074,0), (154140215,95235885707,0), (154791000,278714285074,1), 
  (155160815,19645784582,1), (155641500,316042730074,1), (156181415,1021914532832,1), (157342500,390699620074,0), (159243215,795144229457,1), (159894000,502684955074,1), 
  (160263815,719554128332,1), (161284415,643964027207,0), (162305015,568373926082,1), (162445500,614670290074,0), (163296000,651998735074,1), (164856515,918328097957,1), 
  (164997000,726655625074,1), (168938915,615967693457,0), (170950500,987954740074,1), (172000715,389197390082,0), (172651500,1062611630074,0), (173021315,313607288957,0), 
  (174041915,238017187832,1), (176053500,134066560699,0), (177103715,11246884457,1), (178605000,246051895699,1), (179144915,937925531582,1), (180165515,862335430457,0), 
  (180306000,320708785699,1), (181156500,358037230699,1), (182206715,711155228207,1), (182857500,432694120699,1), (183708000,470022565699,1), (185778815,985519298957,0), 
  (186799415,909929197832,1), (187960500,656664790699,1), (189861215,683158894457,1), (190512000,768650125699,0), (191902415,531978692207,1), (194964215,305208388832,1), 
  (195615000,992620795699,0), (196465500,1029949240699,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 925238620883, [
  (29615,43710384394,1), (680400,257059455383,1), (1352615,384850895644,1), (1862915,85290124519,0), (3091415,402063456394,0), (3431615,920928841894,1), 
  (3874500,114381843383,0), (5264915,962508582019,0), (6115415,103954347019,0), (6255900,1009331312258,1), (6285515,363387039769,0), (6795815,63826268644,0), 
  (8666915,761868190144,1), (9317700,158242766258,0), (10508400,66788076008,1), (10678500,977602134008,0), (11596415,439391901394,0), (13599815,740404334269,0), 
  (13740300,126513588008,1), (14110115,440843563144,0), (14420700,536193271883,0), (14450315,959708948644,1), (14458500,738596395883,0), (14960615,660148177519,1), 
  (16461900,687373474133,1), (17690400,798321907883,0), (18362615,459507785644,1), (19591115,776281117519,0), (20412000,281322944633,1), (20714400,822689087258,0), 
  (23295515,438043929769,0), (23436000,305690124008,0), (24494400,583683349133,1), (24826415,617220465769,1), (25676915,836525080144,1), (26497800,532460427383,0), 
  (27688500,441005737133,1), (27755915,294744177019,1), (28368900,850685421008,1), (28746900,718998962258,0), (29049300,182506255508,0), (30240000,91051565258,1), 
  (30447900,126409897883,1), (30647615,393664556269,0), (33709415,752017628269,0), (34322400,393411969758,1), (34522115,314860061269,0), (35550900,504360403508,0), 
  (35721000,337315612133,1), (36023400,878681754758,1), (37073615,972773904394,0), (37251900,989630188508,0), (37422000,822585397133,0), (37583915,673213133269,0), 
  (37924115,114219669394,1), (38745000,361682791508,1), (39803400,639676016633,1), (41296500,11728619633,0), (42525000,122677053383,0), (42827400,664043196008,1), 
  (42997500,496998404633,1), (44358300,238498923008,0), (44387915,271932349519,1), (45549000,147044232758,1), (46777500,257992666508,1), (46909800,966403600508,1), 
  (48100500,874948910258,1), (48308400,910307242883,1), (49329000,985897344008,0), (49358615,906930675019,1), (50171315,469773108019,0), (51162300,23860364258,0), 
  (52760615,706290283144,0), (53573315,269132716144,1), (54394200,83585876258,1), (55112400,695668684133,1), (55755000,902945244008,0), (56672915,206089120144,1), 
  (56945700,811490553758,1), (57485615,846790402519,1), (57663900,345714512258,0), (57834000,178669720883,1), (59497200,461536381883,1), (60687900,370081691633,0), 
  (61368300,779761375508,1), (62086500,313985334008,1), (62559000,688306685258,1), (65820515,624686154769,1), (66028415,462722179519,0), (66471300,79853031758,1), 
  (68882315,983039226769,0), (69430415,262081787644,0), (69703200,139578543758,0), (70243115,902783070019,0), (70280915,481386402019,1), (70893900,48123853508,1), 
  (72122400,159072287258,0), (72794615,482838063769,1), (73445400,776028531008,0), (73475015,442709985394,0), (73615500,608983739633,1), (74673900,886976964758,1), 
  (75826800,593119150508,1), (76706915,1060495750144,0), (77557415,201941515144,0), (77697900,911344144133,0), (79058700,652844662508,0), (79126115,1037580232519,1), 
  (80108915,859855358269,0), (80419500,394345180883,0), (80449115,300861894394,0), (80959415,1301123269,1), (81299615,520166508769,0), (82971000,44391009008,1), 
  (83481300,621115484258,1), (84161700,1030795168133,0), (84361415,878519580769,1), (85041815,838391502394,0), (85079615,416994834394,0), (85862700,438206103758,1), 
  (86202900,104116521008,1), (87763415,677879188894,0), (88481615,216354442519,1), (88584300,999065989883,0), (89294315,857055724894,0), (89332115,435659056894,1), 
  (89804615,557494953769,0), (91854000,183335776508,0), (92393915,794012128894,0), (93244415,1013316743269,1), (93546815,875719947394,0), (94235400,426396008,0), 
  (95558400,617382639758,1), (99500315,255134549269,1), (99810900,752698252883,1), (99981000,585653461508,1), (100520915,733871856394,0), (100691015,993304549144,0), 
  (102089615,491651724394,1), (103761000,346647723383,0), (104603315,493103386144,1), (104943515,1011968771644,1), (106001915,1069309410769,0), (108345515,811328379769,1), 
  (108893615,90370940644,0), (109714500,967233121508,1), (110187000,263695623383,0), (112257815,311127216769,1), (112598015,829992602269,0), (112738500,991600300883,1), 
  (113278415,789864523894,1), (115119900,808690920383,0), (115290000,641646129008,0), (115659815,110486824894,1), (115829915,369919517644,0), (116170115,888784903144,0), 
  (116518500,752594562758,0), (116680415,589224132019,0), (117020615,30230668144,0), (117671400,458736748508,1), (118049400,327050289758,0), (118249115,347004000019,0), 
  (119542500,776961742133,1), (120082415,388583740144,0), (120800615,1004917843144,0), (121651115,146363608144,0), (122974115,487504119394,0), (123654515,447376041019,0), 
  (124712915,504716680144,0), (124853400,112411731008,0), (125023500,1023225789008,0), (125053115,1023582065644,0), (126724500,430636724633,1), (126886415,1065161805769,1), 
  (127575000,673271617133,0), (128455115,822941673769,1), (128965415,523380902644,0), (129105900,247727344133,1), (129276000,80682552758,0), (130428900,864683587883,0), 
  (131989415,225271793269,1), (132367415,322740510769,1), (132980400,514729416008,1), (136212300,574454928008,1), (137610900,518358570383,0), (137810615,1715883769,1), 
  (139643915,43295623894,1), (139984115,562161009394,0), (140664515,522032931019,0), (140872415,360068955769,1), (144414900,303720011633,0), (144917015,540697153519,0), 
  (145057500,510996571508,1), (145124915,378733178269,0), (147136500,864579897758,1), (147978815,899050225519,1), (148319015,340056761644,0), (149990400,1055991868508,0), 
  (151380815,698409833644,1), (151389000,999895510883,0), (151521300,630447595508,0), (151550915,957842526394,1), (151891115,398849062519,0), (152401415,99288291394,1), 
  (152741615,618153676894,1), (153940500,649941339008,0), (155330915,854670852019,0), (155603700,932808000008,1), (155773800,765763208633,1), (155803415,976506748894,1), 
  (156492000,299987167133,0), (158325300,415809036758,0), (160433915,14780839519,0), (160774115,533646225019,0), (162275400,9758507258,1), (162747900,384079858508,1), 
  (162918000,217035067133,1), (164138315,754402501144,1), (164176115,333005833144,0), (164686415,33445062019,0), (165299400,34125686633,1), (167540315,553762109269,1), 
  (168021000,594985572758,0), (168050615,254201338144,0), (168361200,260895990008,1), (168531300,93851198633,1), (169249500,705934006508,1), (169722000,2396508383,0), 
  (171962915,831859024519,1), (172340915,929327742019,0), (173464200,638846495633,0), (174344315,152481325519,1), (175194815,371785939894,1), (175505400,790026697883,1), 
  (177886800,607117317383,0), (179107115,949443626269,0), (180608400,90118354133,0), (180638015,50761312894,1), (180778500,1000932412133,1), (182479500,408343347758,1), 
  (187101815,208473993019,1), (187582500,786293853383,0), (188462615,128217836269,0), (188500415,784680017644,0), (188943300,527794371758,1), (189283500,193704789008,0), 
  (189491400,229063121633,0), (190644300,1013064156758,0), (191014115,786131679394,0), (191051915,364735011394,0), (191524415,486570908269,0), (193025700,830154776258,1), 
  (193365900,496065193508,1), (194416115,585491287519,1), (194453915,164094619519,1), (194926415,285930516394,0), (195266615,804795901894,0), (195644615,902264619394,0), 
  (195747300,313155813008,0), (196465500,925238620883,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 966366573409, [
  (1549800,626885104159,1), (3080700,344122133284,0), (3091415,272910596612,1), (3771815,35874970862,1), (4130915,689226448487,0), (6682415,339272276612,1), 
  (7824600,119944083034,1), (9063815,587506435862,0), (9233915,1067176954112,0), (10206000,518425233409,0), (11615315,237552263987,1), (12266100,803262006784,0), 
  (13486415,124633717862,1), (14987700,180810186409,0), (16518600,975906064909,0), (17549915,86268371612,1), (17860500,182469228409,0), (19750500,977772487159,0), 
  (19920600,467306001784,0), (20781815,577137423362,1), (21621600,751935394909,1), (22642200,922713030784,1), (23503415,706853769737,1), (24003000,72557695909,1), 
  (24372815,643499103362,1), (26924315,293544931487,1), (27585815,362498864612,0), (29276100,415979389909,0), (30156215,784413983237,0), (30788100,189934917409,1), 
  (30807000,133216419034,0), (31838315,497814477737,0), (32508000,417845812159,0), (33539315,983084262737,1), (34209000,702475205284,0), (35040600,362578975534,0), 
  (36080100,476638113034,1), (38642315,283175918987,1), (38812415,762846437237,0), (39001415,936527396612,1), (39973500,649074790909,1), (40343315,768445703987,1), 
  (40513415,170257372862,1), (41844600,423237698659,0), (42894815,418491532112,0), (43224300,594222714784,0), (43934315,834807383987,1), (44226000,821718849034,1), 
  (45465215,840406650737,0), (45616415,548207878487,0), (45775800,482237379784,0), (45927000,28489392784,0), (46116000,539163258409,1), (49547615,496051745612,1), 
  (49717715,975722263862,0), (49868915,683523491612,1), (50349600,768525814909,0), (50368500,711807316534,0), (51399815,689122758362,0), (51880500,485762844034,1), 
  (52269215,625768091987,0), (52420415,333569319737,0), (54110700,260133132034,1), (56662200,148147797034,0), (56691815,162895373987,0), (56861915,642565892237,0), 
  (57512700,829391918284,0), (58203815,474484199612,1), (58363200,432777190159,0), (59243315,890800051487,0), (60755315,124530027737,0), (60925415,604200545987,1), 
  (61964915,1020516397862,0), (62305115,901998584987,0), (62475215,303810253862,0), (63665915,427927333487,0), (63787500,322450897159,0), (65177915,739516159112,1), 
  (65847600,607287670534,0), (66698100,210672942409,1), (67408115,202090241237,1), (67548600,891917063659,1), (68569200,1062694699534,0), (69449315,568842213362,1), 
  (71830715,817076372612,1), (73313100,838516649284,1), (73332000,781798150909,1), (74552315,946792718987,0), (74722415,348604387862,1), (75213815,1015746652112,0), 
  (76423415,833874172862,0), (77565600,1011160707409,1), (77584500,954442209034,0), (77765315,665792480237,1), (80986500,445842145909,1), (81496800,1070160388534,0), 
  (81526415,133965829112,0), (81837000,49227417784,0), (82857600,220005053659,1), (82887215,737753426987,1), (83227415,619235614112,0), (84588215,145164362612,1), 
  (86089500,221871475909,1), (86969615,393398521862,1), (87309815,274880708987,0), (87771600,563219367409,0), (88622100,166604639284,1), (89691215,523114868237,0), 
  (90001800,337589655409,0), (90153000,961700517784,1), (91003500,565085789659,1), (92024100,735863425534,1), (92553300,225604320409,1), (92893500,282530199034,0), 
  (94283915,539912668487,0), (94945415,608866601612,1), (96106500,341115119659,0), (96665315,788146827737,0), (97326815,857100760862,0), (98506800,682877771659,1), 
  (99727115,799345361237,0), (100917815,923462440862,0), (101058300,570892436659,1), (101087915,325274109737,1), (101568600,117351829909,1), (103439700,969373587034,0), 
  (104149715,336472643237,1), (104830115,99437017487,0), (105821100,289995888034,0), (106161300,346921766659,1), (106312500,971032629034,0), (106852415,772178548487,0), 
  (106871315,466188989612,0), (107692200,64158795784,0), (108542700,745402917034,1), (109223100,859254674284,0), (110243700,1030032310159,1), (111094200,633417582034,1), 
  (111123815,601504602737,0), (112805915,314905097237,1), (113845415,731220949112,0), (116877600,523298669284,0), (116907215,742419482612,0), (118097915,866536562237,0), 
  (118778315,629500936487,0), (119458715,392465310737,0), (119609915,100266538487,1), (120109500,525165091534,1), (120279600,14698606159,0), (120649415,516582390362,1), 
  (121130100,695942727409,1), (121140815,105865805237,0), (123492600,73283526784,1), (124731815,172227485237,1), (125382600,868586785534,0), (126432815,657497270237,1), 
  (127745100,245927584909,1), (127944815,969086095862,0), (128114915,370897764737,0), (129154415,787213616612,1), (129815915,856167549737,1), (130666415,20943592862,1), 
  (131147100,815186371159,0), (131166000,758467872784,0), (131705915,437259444737,1), (132197315,26542859612,0), (132367415,506213377862,0), (133236815,442858711487,0), 
  (133406915,922529229737,0), (134767715,448457978237,0), (135078300,874186052284,0), (135418500,931111930909,1), (135958415,572575057862,1), (137319215,98503806362,1), 
  (138509915,222620885987,1), (139652100,82615638034,0), (139671000,25897139659,1), (140702315,297174085862,0), (141183000,877711516534,1), (141571715,233819419487,1), 
  (142203600,1048489152409,1), (142222500,991770654034,0), (143073000,595155925909,1), (143583300,141615319159,1), (143734500,765726181534,1), (144803615,724688471237,0), 
  (146134800,29629984159,1), (146164415,250617219737,0), (147355115,374734299362,0), (147506315,82535527112,1), (148516200,428111134534,0), (149688000,145140783409,0), 
  (149906615,24780127487,0), (150217200,712740527659,1), (150227915,212251873487,1), (150708600,315918419284,1), (151097315,148897207112,0), (151777715,989720430737,1), 
  (152239500,33155448409,0), (152968415,35978660987,1), (153090000,714399569659,1), (154480415,347567486612,1), (155150100,999236343034,0), (156000600,602621614909,0), 
  (156880715,289812086987,1), (157021200,773399250784,0), (157031915,1075472164112,1), (157871700,376784522659,0), (159402600,94021551784,0), (159583415,725517992237,1), 
  (159894000,775058292784,0), (160112615,780681138737,1), (160253100,775265673034,0), (160744500,378443564659,0), (161303315,904798218362,1), (162124200,549428580784,0), 
  (163854815,554844046487,1), (164024915,1034514564737,1), (165366815,866432872112,1), (165526200,40828517659,0), (166236215,803078205737,0), (167057100,835924396159,1), 
  (167907600,439309668034,1), (168107315,690159659612,1), (169419600,213265195534,0), (169468115,216088408112,0), (170289000,837790818409,0), (170828915,819876005987,0), 
  (172160100,611953726159,1), (172330200,101487240784,1), (172340915,53605982237,0), (173380415,469921834112,1), (173691000,329190755284,0), (173890715,831074539487,1), 
  (174571115,594038913737,0), (174711600,499968391159,0), (176272115,1449849362,0), (176612315,960790885862,1), (177074100,955168039909,0), (177943500,501834813409,1), 
  (178794000,105220085284,1), (178993715,131166195737,1), (180495000,389849478409,1), (181345500,1071093599659,1), (181855800,617552992909,0), (182196000,674478871534,0), 
  (182857500,845049127159,1), (184728600,619212034909,0), (184747500,562493536534,0), (185967815,396198155237,0), (186429600,903841428034,1), (187110000,1017693185284,1), 
  (190220315,531513768362,1), (190390415,1011184286612,1), (192582815,7878637112,1), (193233600,964500151159,1), (193252500,907781652784,0), (194764500,681737180284,1), 
  (195615000,285122452159,0), (196465500,966366573409,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 51093788236, [
  (3091415,883048179248,0), (4112015,1140614449748,1), (6096515,922865187248,0), (9215015,2428445802248,0), (9668615,1824347133998,1), (10716300,2520370424986,0), 
  (13891500,1216052342611,0), (14318015,482700606623,1), (14771615,3112178486498,1), (15281915,7385073623,1), (15848915,869050012373,0), (16302515,264951344123,0), 
  (17860500,2010837150736,0), (20384915,1295216426123,1), (24607800,451752431236,0), (28179900,196985794111,1), (31752000,3175795705111,1), (35324100,2921029067986,0), 
  (35721000,737003965111,1), (39266015,2826615882248,1), (42468300,2411495793736,1), (49018415,2772800707373,0), (49612500,1901962519486,1), (51002915,2555051444873,0), 
  (60328800,1137662608111,0), (62796515,3016368810998,1), (63250115,2412270142748,1), (63900900,882895970986,0), (67473000,628129333861,0), (67899515,1070623615373,0), 
  (68353115,466524947123,0), (69373715,724091217623,0), (69884015,852874352873,1), (73966415,1883139434873,1), (74987015,2140705705373,0), (82158300,658614230611,1), 
  (89302500,149080956361,0), (96049800,1823572784986,0), (97496915,2072892363623,0), (99621900,1568806147861,0), (100018800,2618357593111,0), (102599915,127147167998,1), 
  (103194000,1314039510736,1), (104074115,3014191318373,0), (109687415,1197229257998,0), (110197715,1326012393248,1), (113910300,549739599361,0), (116378015,370715271623,1), 
  (117482400,294972962236,1), (117879300,1344524407486,0), (121054500,40206325111,1), (121481015,1658546624123,1), (121934615,1054447955873,1), (123465515,1440797361623,0), 
  (127547915,2471062443623,1), (128058215,2599845578873,0), (131770800,2509482961861,0), (138320915,2674813539248,0), (138774515,2070714870998,1), (138915000,1999949687611,1), 
  (142487100,1745183050486,1), (142884000,2794734495736,1), (149631300,1235649776236,0), (156775500,726116501986,0), (157655615,368537778998,0), (158165915,497320914248,1), 
  (160347600,471349864861,0), (160744500,1520901310111,0), (162305015,2260467799748,0), (171063900,2940626501611,1), (174636000,2685859864486,0), (176536715,1899937235123,1), 
  (178208100,2431093227361,0), (181639715,3187768587623,0), (188924400,1666793315986,0), (190371515,2876387142248,1), (191902415,29159999873,0), (192356015,2658637879748,1), 
  (192496500,1412026678861,1), (195474515,930641946623,1), (196465500,2206811486986,0), (197005415,1316991352373,1), (202562015,2000724036623,1), (203212800,647726767486,1), 
  (204092915,2387073442373,1), (206784900,392960130361,1), (207181800,1442511575611,1), (209762915,1302993185498,1), (211237115,956460787748,1), (213929100,3117003404236,1), 
  (216340115,2244292140248,1), (221073300,2607470129986,1), (225042300,168678389986,0), (228077015,1972727702873,1), (230118215,2487860243873,0), (231789600,1843170218611,1), 
  (232159415,3002992784873,0), (232186500,2892721663861,1), (238933800,1333636944361,1), (239303615,1572380130248,1), (243953015,230733602873,0), (245483915,617083008623,0), 
  (245937515,12984340373,0), (246078000,824103670111,0), (249056015,1518564955373,1), (249650100,569337032986,1), (250047000,1618888478236,0), (263287715,1158034390748,0), 
  (263938500,2783847032611,0), (267907500,345055292611,0), (269468015,202737269123,1), (269921615,2832215148998,1), (274654800,2019547121236,0), (278623800,2814331929361,0), 
  (279674015,2778399974123,0), (281204915,3164749379873,1), (281799000,1510013846986,0), (285230615,228556110248,0), (285371100,1255247209861,0), (285768000,2304798655111,1), 
  (286761515,614905515998,1), (288802715,1130038056998,0), (292885115,2160303138998,1), (296087400,490947298486,0), (296484300,1540498743736,0), (297534515,818656611623,0), 
  (299659500,236180661361,0), (304622015,1888738701623,1), (309725015,3176570054123,0), (310375800,2705457298111,0), (311255915,329342911748,0), (314344800,266665558111,0), 
  (314828015,1230824858498,0), (316358915,1617174264248,1), (317520000,2195924023861,1), (321092100,1941157386736,1), (321461915,2905005616748,0), (321489000,2990708831986,1), 
  (323049515,790660277873,0), (326564915,959260421123,1), (328236300,1431624112486,0), (332205300,2226408920611,1), (334786415,519095840498,0), (335240015,3148573720373,1), 
  (335380500,922090838236,1), (338952600,667324201111,1), (339349500,1716875646361,0), (340343015,1202828524748,0), (350065800,952575734986,0), (352590215,1060047222623,0), 
  (353241000,2881834200736,1), (356813100,2627067563611,1), (363957300,2117534289361,0), (364837415,917265920498,0), (367926300,2912319097486,1), (368409515,1818747867248,0), 
  (369940415,2205097272998,1), (371101500,1608001015111,0), (375043415,259352077373,1), (378161915,1764932692373,1), (381817800,843701103736,0), (382187615,2062315970873,0), 
  (385249415,2835014782373,0), (385389900,588934466611,1), (385786800,1638485911861,0), (387290615,116570775248,0), (388962000,334167829486,0), (392903915,1533185262998,0), 
  (392931000,1128952637611,0), (397496615,2692233480248,0), (398573915,449105006123,1), (399027515,3078582885998,1), (403250400,2548677829111,1), (403647300,364652726236,0), 
  (409800515,48757433498,0), (410791500,3088696000111,0), (411274715,2935801583873,1), (416377715,990056388248,0), (417538800,1529611280611,0), (421110900,1274844643486,0), 
  (421507800,2324396088736,1), (421991015,2406670875998,0), (423521915,2793020281748,0), (424683000,1020078006361,0), (428255100,765311369236,1), (428624915,847275086123,1), 
  (428652000,1814862814486,1), (431743415,2352855701123,0), (434748515,2392672709123,1), (435399300,255778094986,0), (439341215,318144378248,1), (439368300,1050562903111,1), 
  (440418515,1308592452248,0), (440872115,704493783998,1), (442543500,2979821368861,1), (446115600,2725054731736,1), (447506015,2378674542248,0), (451078115,46579940873,0), 
  (452155415,1037028014873,0), (463976100,1451221546111,0), (464856215,290148044498,1), (478264500,432154997611,1), (480221915,1652947357373,1), (482206415,1435198094873,1), 
  (487309415,2723029447373,1), (488330015,2980595717873,0), (488980800,2901431634361,0), (492412415,777284251748,0), (496125000,2391898360111,0), (497515415,2065115604248,0), 
  (499697100,2137131722986,0), (500094000,3186683168236,0), (502618415,119370408623,1), (506841300,1627598448736,1), (510839915,2912782376123,0), (513985500,1118065174486,0), 
  (517557600,863298537361,1), (517954500,1912849982611,0), (526148915,309123337373,0), (528133415,91374074873,0), (528273900,98998625986,1), (528670800,1148550071236,0), 
  (529721015,1210605284123,1), (533803415,2240870366123,0), (535418100,2823041899861,0), (535815000,639016796986,1), (541911515,334942178498,1), (542562300,2313508625611,1), 
  (545030015,1840522793498,0), (545993915,1365207260498,1), (546531300,3108293433736,0), (551663915,281127003623,0), (553278600,1549208714236,0), (553675500,2598760159486,0), 
  (556199915,707293417373,1), (558241115,1222425958373,0), (564391800,1834460248111,1), (564875015,2896606716623,0), (570998615,1208427791498,0), (571139100,275375528611,0), 
  (578283300,2999418802486,1), (579730415,897046346123,0), (582252300,560627062486,0), (584833415,2184877698623,0), (588405515,3086359645373,1), (589396500,51093788236,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1353436026364, [
  (1106915,3133560953552,1), (3091415,2752499744177,0), (3798900,2257406536114,0), (6663515,773158948052,0), (7371000,356455474489,0), (18967415,2937586617302,1), 
  (20412000,1577406696364,0), (20951915,2556525407927,0), (22539515,958245821177,0), (24210900,2481377206114,0), (25515000,1633399363864,0), (26025300,2285713940239,1), 
  (26111615,2212481573177,0), (30334500,608422478239,1), (31128300,2341706607739,1), (33679800,2369702941489,0), (36827915,2741612281052,0), (38812415,2360551071677,0), 
  (40400015,762271484927,0), (42384515,381210275552,0), (43972115,2016507236927,1), (44622900,2705347876114,1), (50746500,832393148239,1), (53298000,860389481989,0), 
  (55849500,888385815739,0), (58260515,566297148677,1), (58911300,1568696725864,0), (61236000,2025348036364,0), (64014300,1624689393364,1), (64524600,2277003969739,0), 
  (65404715,3074768652677,1), (72548915,2349663608552,0), (74503800,2817644281489,0), (76121015,370322812427,1), (77055300,2845640615239,1), (78105515,3222838151177,0), 
  (79693115,1624558564427,1), (90409415,2153689272302,1), (90549900,3209281883614,0), (92393915,1772628062927,0), (94405500,2389300375114,1), (95966015,3026863814927,1), 
  (96957000,2417296708864,0), (97553615,1428584228177,1), (99225000,1364323489489,1), (101125715,2682819980177,1), (104838300,2072630733364,0), (107163000,2529282043864,1), 
  (107389800,2100627067114,1), (112266000,2585274711364,0), (112776300,4012739614,1), (114817500,2613271045114,1), (115414115,1232609891927,1), (116064900,255668672989,1), 
  (128114915,1380679390427,0), (129702515,3015976351802,1), (130353300,2352594070864,1), (131687015,2634915142427,1), (133274615,1036635555677,1), (136846715,2290871307677,0), 
  (137497500,1784268495739,0), (140332500,2893234382614,0), (140842800,311972410864,1), (142600500,1840261163239,0), (143110800,2492575739614,1), (145975415,1184705054177,1), 
  (147563015,2820002015552,0), (148497300,395961412114,0), (149547515,2438940806177,1), (153827100,23299102864,1), (156378600,51295436614,1), (161851415,1369791927302,0), 
  (163835915,988730717927,0), (165423515,2624027679302,1), (165564000,2092228166989,0), (168995615,644686883177,1), (171177300,2800535410864,0), (172567715,1898922635177,0), 
  (173728800,2828531744614,1), (176280300,2856528078364,1), (183284015,2428053343052,0), (184218300,787910084614,1), (186769800,815906418364,0), (186856115,448712546927,0), 
  (190428215,1702948298927,0), (197202600,499236776614,0), (197572415,977843254802,1), (199556915,596782045427,1), (199754100,527233110364,0), (201144515,2232079006802,1), 
  (204716615,252738210677,1), (206388000,2540169506989,0), (208288715,1506973962677,0), (211491000,2596162174489,0), (215432915,781868918552,0), (216594000,2652154841989,0), 
  (220989515,1655043461177,0), (221980500,555540514489,1), (225269100,807196447864,1), (227083500,611533181989,1), (233293415,585894582302,1), (233433900,1543500025489,0), 
  (235277915,204833372927,1), (238850015,1459069124927,1), (244009715,1115025290177,1), (251153915,389920246052,0), (254726015,1644155998052,0), (254866500,3072099848239,1), 
  (255376800,490837876489,1), (256710515,1263094788677,0), (258298115,2898391750052,1), (266093100,1255137787864,0), (268417800,1711789098364,0), (269014415,193945909802,0), 
  (270998915,3046461248552,0), (272586515,1448181661802,0), (273010500,1115467189489,0), (273520800,1767781765864,1), (274571015,1067120452427,0), (276158615,2702417413802,1), 
  (279730715,723076617677,1), (288859415,2850486912302,1), (290447015,1252207325552,1), (291097800,882786548989,1), (293422500,1339437859489,1), (294019115,2506443077552,0), 
  (294159600,1563097459114,1), (298242000,314460973864,0), (303855300,1022768217739,0), (304735415,3035573785427,1), (306719915,2654512576052,0), (306917100,1703079127864,0), 
  (310292015,675171779927,1), (311879615,2310468741302,1), (321999300,2299712107114,1), (324580415,2458538239802,1), (328152515,479197443677,0), (328860000,650416978864,0), 
  (331921800,1330727888989,0), (334246500,1787379199489,0), (334473300,1358724222739,0), (340456415,2643625112927,0), (340596900,2719346042989,1), (342411300,2523682777114,1), 
  (342440915,2262563903552,1), (344028515,664284316802,1), (345699900,2775338710489,1), (346013015,283223107427,0), (347514300,2579675444614,1), (357947100,2263005802864,0), 
  (358316915,2447650776677,1), (360301415,2066589567302,1), (369033215,2976781484552,0), (369684000,1098358318864,1), (372235500,1126354652614,1), (372745800,1778669228989,0), 
  (374787000,1154350986364,0), (376177415,2251676440427,0), (380910600,2514972806614,1), (382725000,2319309540739,1), (383321615,1526571396302,0), (396022415,1674640894802,0), 
  (399594515,2928876646802,1), (401182115,1330597060052,1), (404384400,185677838614,1), (410508000,1546299658864,1), (411898415,1859727767927,0), (413882915,1478666558552,0), 
  (415470515,3113963519927,1), (415611000,1602292326364,1), (417455015,2732902310552,0), (419183100,2934917812864,1), (421224300,2310599570239,1), (421734600,2962914146614,1), 
  (426837600,3018906814114,1), (429162300,241981576489,1), (429389100,3046903147864,1), (429758915,1663753431677,0), (431743415,1282692222302,1), (432450900,493637509864,1), 
  (434265300,297974243989,0), (444187800,2562566573989,1), (447619415,1467779095427,0), (449603915,1086717886052,0), (451191515,2722014847427,0), (451842300,2646555575239,1), 
  (453176015,2340953638052,0), (454167000,3103206885739,1), (456718500,3131203219489,1), (458335715,1996909803302,0), (458986500,2078230000114,1), (461538000,2106226333864,0), 
  (462331800,605933915239,1), (464599800,2786537243989,0), (464883300,633930248989,1), (467661600,233271605989,0), (469052015,2526040511177,1), (476196215,1800935467052,1), 
  (483340415,1075830422927,1), (484501500,2358193337614,0), (488897015,1949004965552,1), (489604500,2414186005114,0), (490114800,3066500581489,0), (490484615,350725378802,0), 
  (493176600,513234943489,1), (494056715,1604961130802,0), (494991000,317571677614,0), (495217800,3122493248989,0), (501200915,879856086677,1), (501341400,1249538521114,0), 
  (503155800,1053875255239,1), (504773015,2134091838677,0), (506444400,1305531188614,0), (506757515,1753030629302,0), (508258800,1109867922739,1), (508345115,154751042552,1), 
  (519061415,683881750427,1), (522633515,1938117502427,1), (522774000,2778138343864,0), (523057500,625531348864,0), (524618015,1557056293052,0), (525609000,653527682614,1), 
  (526205615,3192353254427,1), (532980000,2890123678864,1), (533490300,308861707114,1), (535815000,765513017614,0), (536921915,487907414177,1), (538906415,106846204802,1), 
  (540494015,1742143166177,1), (541655100,1045165284739,0), (554782415,291933077927,0), (558354515,1546168829927,1), (559005300,588825044614,1), (560339015,1165107620552,1), 
  (566149500,20499469489,0), (568701000,48495803239,0), (568984500,1129465356364,0), (572642915,95958741677,0), (576215015,1350194493677,1), (576865800,784799380864,1), 
  (579417300,812795714614,0), (579787115,2604430245677,1), (582479100,1493106624739,0), (585030600,1521102958489,0), (588092400,2201413868614,0), (589396500,1353436026364,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 11593465871384, [
  (1341900,10294021224884,1), (2902415,6506875759537,0), (3091415,9728527943287,0), (3402000,11654124594509,1), (3742200,1851674937509,1), (4603415,7477415329537,1), 
  (4743900,10354679948009,1), (5453915,7962685114537,1), (6304415,8447954899537,1), (6955200,2687417345009,0), (7465500,1995907901384,0), (9846900,3439585511759,0), 
  (9895415,13610686223287,1), (10556915,10874303824537,1), (10867500,2056566624509,0), (11718000,5574772565759,1), (12446915,1054330536412,0), (12568500,9092978507009,1), 
  (13108415,12330113179537,0), (13248900,3500244234884,1), (13608000,11836100763884,1), (13958915,12815382964537,0), (14099400,7018450176134,1), (15970500,9153637230134,0), 
  (16140600,4252412401634,1), (16699415,3480679461412,1), (16821000,12671843171384,0), (17860500,1402800386384,0), (18400415,4451219031412,0), (18862200,9905805396884,0), 
  (19901700,12648927653759,1), (20101415,5421758601412,0), (20762915,2685376202662,1), (21613415,3170645987662,1), (22463915,3655915772662,1), (23114700,13484670061259,0), 
  (24664500,1524117832634,1), (28406700,5794491940634,1), (28417415,7052804267662,0), (28728000,5878066181384,0), (29267915,7538074052662,0), (29748600,4495047294134,1), 
  (30118415,8023343837662,1), (30769200,3112028406884,0), (33169500,8681847161384,1), (34370915,10449692762662,0), (34559915,13671344946412,1), (36061200,9434015328134,0), 
  (36071915,11420232332662,1), (36260915,629719474537,1), (39473915,13361311472662,1), (42025415,804955785787,0), (42506100,1219476245384,0), (43064915,4511877754537,1), 
  (43915415,4997147539537,1), (44377200,3354663299384,0), (44576915,2260765140787,1), (44887500,2663153855759,0), (45427415,2746034925787,0), (46267200,9615991497509,0), 
  (47268900,4106831466134,0), (49868915,8394036034537,1), (51030000,12503346718259,0), (51521400,7685696130509,1), (52031700,6994186686884,1), (52220700,6219103002509,0), 
  (52420415,9849845389537,0), (53392500,9820883184509,1), (53562600,4919658356009,1), (57134700,79092250634,1), (57323700,13316173608134,1), (57523415,12761464099537,1), 
  (57834000,12624664164509,1), (58373915,13246733884537,0), (58665600,12016728961634,0), (59035415,10510351485787,0), (59885915,10995621270787,0), (60736415,11480891055787,0), 
  (61047000,13460406572009,1), (61586915,11966160840787,0), (61897500,2966447471384,1), (62086500,2191363787009,0), (62426700,6401079171884,1), (62937000,5709569728259,1), 
  (63428400,891919140509,0), (64327415,2631457337662,0), (65177915,3116727122662,0), (66689915,865614508912,0), (68021100,8680499189759,0), (68390915,1836154078912,0), 
  (69041700,7297480302509,1), (71253000,13642382741384,1), (71423100,8741157912884,0), (72783900,11567854410509,1), (73483200,10101261282509,0), (75383915,8939964542662,0), 
  (76045415,6203582143912,0), (76234415,9425234327662,0), (77546700,443044589384,0), (81337415,12336853037662,0), (82187915,12822122822662,1), (82309500,3330399810134,0), 
  (83038415,13307392607662,0), (83699915,10571010208912,1), (84350700,564362035634,0), (84550415,11056279993912,1), (87601500,9652386731384,1), (89302500,2676633572009,0), 
  (89793900,11871148026134,0), (89842415,3177385845787,0), (90692915,3662655630787,1), (91343700,13922760839384,0), (91354415,926273232037,0), (96646415,7059544125787,0), 
  (97496915,7544813910787,0), (98469000,115487484509,1), (99319500,3633693425759,1), (99859415,5778971082037,1), (100709915,6264240867037,1), (101560415,6749510652037,0), 
  (102211200,4385861592509,1), (103572000,7212558090134,0), (105613200,4446520315634,1), (106463700,7964726256884,0), (106652700,7189642572509,1), (106663415,9661129362037,0), 
  (107513915,10146399147037,1), (108364415,10631668932037,0), (110254415,811695643912,0), (110716200,11543590921259,0), (111104915,1296965428912,1), (113467415,13543287642037,1), 
  (115168415,501662170162,1), (115357415,3723314353912,1), (115819200,4628496485009,1), (116518500,3161903357009,1), (117709200,10889824683134,0), (117719915,1957471525162,1), 
  (121310915,7120202848912,0), (121432500,11034057647009,1), (121972415,4383820450162,1), (122112900,5441323374884,1), (122472000,13777179903884,0), (122623200,4749813931259,1), 
  (122963400,8959529316134,0), (123813900,12477735257384,0), (124513200,11011142129384,0), (124834500,11094716370134,0), (127915200,11071800852509,1), (128425500,10380291408884,1), 
  (128765700,577841751884,1), (128776415,8265978730162,0), (128965415,11487630913912,1), (129276000,13898497350134,1), (129815915,11972900698912,0), (131327915,9721788085162,0), 
  (132178415,10207057870162,1), (133028915,10692327655162,1), (133868700,7674912357509,0), (134360100,2857261769759,1), (134870400,2165752326134,0), (134918915,872354367037,1), 
  (135769415,1357624152037,1), (137470415,2328163722037,1), (138131915,13603946365162,1), (138631500,10562267578259,0), (138982415,77051108287,1), (139122900,5744616990509,0), 
  (139822200,4278023862509,1), (139832915,562320893287,1), (141164100,2978579216009,0), (141722915,4754512647037,1), (142695000,904050885134,1), (143375400,9323481654884,0), 
  (144925200,11375094468134,1), (145124915,6695591787037,1), (145775700,881135367509,0), (146267100,10075649821634,0), (146636915,4444479173287,0), (149688000,250284647009,1), 
  (149839200,5235083716259,0), (152901000,1086027054509,1), (153440915,8326637453287,0), (153751500,4604232995759,1), (154291415,8811907238287,1), (155141915,9297177023287,0), 
  (155792700,1838195221259,0), (155992415,9782446808287,0), (158854500,11701303601384,1), (159024600,6800078772884,0), (159043500,10926219917009,1), (160045200,5417059885634,1), 
  (160244915,12208795733287,1), (160895700,8935265826884,1), (161235900,13144981211759,1), (161284415,1903552660162,0), (161945915,13179335303287,1), (163646915,137709831412,1), 
  (164497415,622979616412,1), (167048915,2078788971412,1), (168088415,5785710940162,1), (169600415,3534598326412,0), (169911000,1389320670134,0), (170450915,4019868111412,0), 
  (171301415,4505137896412,1), (171801000,7650648868259,0), (172151915,4990407681412,0), (172292400,2832998280509,0), (173002415,5475677466412,1), (175014000,8486391275759,0), 
  (176053500,11229513532634,1), (177055200,5720353501259,1), (177443915,11123678575162,0), (177905700,9238559442509,1), (178094700,8463475758134,0), (178105415,8387296176412,0), 
  (179806415,9357835746412,1), (181307700,9299218165634,0), (181696415,13550027500162,0), (182158200,12817424106884,1), (182546915,23132243287,1), (183397415,508402028287,0), 
  (183689100,10742895776009,0), (184058915,11784184671412,0), (184909415,12269454456412,0), (185759915,12754724241412,0), (186070500,12186573386384,0), (186610415,13239994026412,1), 
  (187261200,5902329670634,1), (187450200,5127245986259,0), (187960500,4435736542634,0), (189350915,3905290523287,1), (191173500,5271478950134,0), (191713415,2139447694537,1), 
  (192213000,8014601207009,0), (193414415,3109987264537,0), (193554900,6715156560509,0), (194405400,10233362501759,1), (194453915,6816909233287,1), (195426000,8850343614509,1), 
  (196276500,12368549555759,0), (196446600,7467324727259,0), (196465500,11593465871384,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 13363181815378, [
  (1711715,6153775063679,0), (2051915,10363490448554,1), (2902415,13881696389804,1), (3091415,13106612705429,1), (3213000,11637778135378,0), (5764500,11091849627253,1), 
  (5964215,9732639728054,0), (6493415,13167271428554,0), (6814715,13250845669304,1), (7325015,12559336225679,1), (8175515,2065377125054,0), (9026015,5583583066304,1), 
  (10206000,11179467782878,1), (10556915,3509054735429,0), (10867500,9999992611003,1), (11056500,1656048252253,1), (11718000,476573080378,1), (13958915,3569713458554,1), 
  (14269500,13942809614128,0), (14809415,7087919399804,1), (15659915,10606125341054,1), (16699415,13349247597929,1), (16821000,13396881106003,0), (19061915,10666784064179,1), 
  (19372500,12850952597878,1), (19912415,172824963554,0), (20082515,9283765176929,0), (20951915,2915947220429,1), (22963500,8449825242253,0), (22974215,10035933343679,0), 
  (23625000,7270350070378,0), (23824715,13554139284929,1), (24013715,12779055600554,0), (24335015,12862629841304,1), (24475500,11759095581628,0), (26365500,12392642245378,1), 
  (27226715,13614798008054,0), (27755915,3037264666679,0), (28077215,3120838907429,0), (28587515,2429329463804,0), (28728000,6178493054128,0), (28917000,11846713737253,1), 
  (29578500,10667238565378,0), (31468500,11300785229128,0), (31819415,7391213015429,0), (32130000,10121310057253,0), (33180215,10217909513054,0), (33369215,9442825828679,0), 
  (33831000,5086636037878,1), (36260915,10194993995429,1), (36571500,10208928212878,0), (37233000,9029453041003,1), (38083500,13518198552253,0), (38934000,3994779021628,0), 
  (39784500,8483524532878,0), (40824000,4628325685378,0), (42336000,7937596024753,0), (46126715,6167254779929,1), (46448015,6250829020679,1), (47439000,6845739008503,1), 
  (47978915,4176300689804,1), (49339715,7002997187429,1), (49990500,6299810500378,0), (52542000,5753881992253,1), (53581500,1898683144753,0), (54121415,4328510429,1), 
  (55944000,9696698995378,1), (56483915,11334030018554,0), (56983500,5841500147878,0), (57504515,9951011131304,1), (57645000,4662024976003,1), (58684500,806826128503,0), 
  (58865315,12777707628929,1), (60925415,125645956679,1), (61246715,209220197429,1), (62086500,4749643131628,1), (62286215,2952342454304,1), (64138415,961388364179,0), 
  (64638000,4203714623503,0), (64988915,4479594305429,0), (65177915,3704510621054,1), (65499215,3788084861804,0), (65669315,12899025075179,1), (66028415,7222716562304,1), 
  (67851000,2478310943503,1), (68701500,6967056454753,0), (70591500,7600603118503,0), (70772315,5983930638929,1), (70791215,10110071783054,0), (71442000,12089348629753,0), 
  (73153715,7427608249304,1), (73804500,5875199438503,0), (74344415,1143364533554,1), (74844000,2020000591003,0), (76356000,5329270930378,1), (78445715,13749595170554,1), 
  (78767015,13833169411304,0), (79617515,3339210310679,1), (79947000,928143574753,1), (81459000,4237413914128,1), (83019515,3399869033804,1), (83529815,2708359590179,1), 
  (84010500,3691485406003,0), (85050000,13848451600378,1), (85400915,4843546644179,1), (85711500,12668976428503,0), (86421515,3460527756929,0), (86761715,7670243141804,1), 
  (88651715,13931571339929,1), (90692915,11165533565429,1), (91524515,10557598362554,1), (91665000,2053699881628,1), (92393915,4189780406054,1), (93555000,2687246545378,0), 
  (94216500,1507771373503,1), (94416215,11309766529304,1), (94605215,10534682844929,1), (94926515,10618257085679,0), (95777015,124297985054,1), (95917500,10485262396003,1), 
  (97807500,11118809059753,0), (98469000,9939333887878,1), (98658000,1595389529128,1), (99319500,415914357253,1), (99519215,4394672093054,1), (99708215,3619588408679,1), 
  (101560415,1628634318554,1), (101871000,13882150891003,0), (102410915,5146840259804,0), (103572000,8847476871628,0), (104422500,13336222382878,0), (104811215,10716659014304,1), 
  (106312500,13969769046628,1), (106663415,8725704924179,1), (106974000,12790293874753,1), (108194315,6651176593304,1), (109525500,12244365366628,1), (110376000,2720945836003,0), 
  (111415500,12877912030378,1), (111426215,11613060144929,1), (112077000,11698436858503,1), (113967000,12331983522253,1), (114628500,11152508350378,0), (115668000,7297309502878,1), 
  (115867715,404676083054,1), (116518500,11786055014128,1), (117180000,10606579842253,0), (118219500,6751380994753,0), (119609915,4675050191054,1), (119931215,4758624431804,1), 
  (120582000,537231803503,1), (120951815,3375605544554,1), (121432500,5025977314753,1), (122283000,9514722826003,1), (124173000,10148269489753,1), (124523915,12547204481054,0), 
  (124834500,8968794317878,1), (125563415,1278161696054,1), (126735215,4879941878054,0), (127575000,78921451003,1), (127925915,12607863204179,1), (128946515,11224844316929,0), 
  (131516915,11893438242929,0), (131827500,8510483965378,0), (132367415,1399479142304,1), (133199015,791543939429,1), (133728215,4226175639929,1), (135040500,6785080285378,1), 
  (135891000,11273825796628,0), (136080000,2929881437878,0), (137111315,160693218929,0), (138442500,10727897288503,1), (139482000,6872698441003,0), (140332500,11361443952253,1), 
  (140994000,10181968780378,1), (141722915,12075414412304,1), (142033500,6326769932878,1), (144595715,8701441434929,1), (145106015,8009931991304,1), (145786415,2417197719179,0), 
  (146097000,9090111764128,0), (147997715,8762100158054,0), (148848215,12280306099304,1), (149037215,11505222414929,0), (149688000,4688984408503,1), (150719315,403328111429,0), 
  (152779415,1763431481054,1), (153090000,8631801411628,1), (153100715,1847005721804,1), (153751500,7452326239753,1), (154461515,4673702219429,0), (155992415,2599173888554,0), 
  (156303000,6906397731628,1), (156842915,6117379829804,1), (157342500,3051198884128,1), (158193000,7539944395378,0), (158203715,8944076327429,1), (160093715,1193239483679,0), 
  (160555500,1325795204128,0), (161945915,13214450435429,0), (162134915,12439366751054,1), (163476815,11139922104554,1), (163957500,5268612207253,1), (165007715,9065393773679,1), 
  (166509000,4722683699128,1), (166897715,1314556929929,0), (167359500,9211429210378,0), (169060500,4176755191003,0), (170299715,1375215653054,0), (170950500,4810301854753,1), 
  (171150215,4893421594304,0), (171471515,4976995835054,0), (171612000,3630826682878,1), (173002415,2902467504179,1), (174163500,3084898174753,1), (174533315,827939173304,1), 
  (174892415,9163795702304,1), (175203000,13241864369128,0), (176253215,11990492199929,1), (176715000,2538969666628,0), (178105415,9999538109804,0), (179144915,12742660366679,0), 
  (179636315,7925009778929,1), (181818000,1447112650378,0), (182206715,8593603704929,1), (183708000,2080659314128,0), (185220000,5389929653503,0), (186921000,355255634128,1), 
  (187309715,1678509268679,1), (188160215,5196715209929,0), (188811000,988802297878,1), (188991815,4588780007054,0), (189161915,13699720220429,1), (189472500,13821492167878,0), 
  (190323000,4298072637253,1), (191051915,5948883376679,0), (192223715,9550663558679,1), (192393815,4649438730179,0), (193914000,13909110323503,1), (194264915,6784625784179,0), 
  (195304415,9527748041054,1), (195426000,3206215621003,1), (196465500,13363181815378,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 16933541695393, [
  (2445035,3681350692499,0), (2993760,7752237363193,1), (3091415,779437378199,1), (6765575,13488653047349,0), (7343915,12219672559574,0), (8811180,15133190793043,0), 
  (9827375,15672367079849,1), (10342080,10438205623168,0), (12179160,4804223419318,0), (13710060,109238249443,1), (13778100,25122469317268,1), (15338615,9514293508199,1), 
  (15921360,18549490079443,0), (16223135,13508063838749,1), (17384220,14063170917118,0), (19897295,995382432524,1), (20446020,4673200577368,1), (22074575,24407223209849,0), 
  (24796175,9533704299599,0), (25106760,15601476135568,1), (26327075,10625561315849,1), (29937600,786189599518,1), (30307415,3375630727949,1), (31468500,21313101505018,0), 
  (32999400,16618116335143,1), (33369215,5559344760449,0), (34836480,10984134131293,0), (35206295,11913952595024,1), (35240315,23708434719449,1), (36061200,7228145995393,0), 
  (36431015,7743058792949,0), (37043375,18268560429599,0), (41363915,2853965709074,1), (42490980,12731105357293,0), (42894815,3945822725324,1), (46841135,10123307088374,0), 
  (48920760,18234064719193,1), (51161675,19930609443224,1), (51982560,8844094379443,0), (52352375,3965233516724,1), (52594920,6966100311493,0), (54223475,22114323475724,1), 
  (54495635,15582592169624,0), (56643300,19772369937643,0), (58174200,15077384767768,0), (59637060,10591065605443,1), (59734715,15956249904074,0), (60925415,25212771052949,1), 
  (62762495,6345481812149,1), (64842120,19850013103243,1), (65148300,18911016069268,0), (66373020,15155027933368,0), (66679200,14216030899393,1), (68210100,9521045729518,0), 
  (69502860,5556391586068,0), (69741000,4826060559643,0), (71033760,861406416193,0), (71271900,131075389768,0), (71335535,2371122272999,0), (72564660,21388318321693,0), 
  (74095560,16693333151818,0), (74703515,9817587123824,1), (75009695,15080337942149,1), (75315875,20343088760474,1), (77765315,12001301156324,0), (78377675,22526802792974,1), 
  (78926400,1878046615768,0), (79232580,939049581793,1), (80763480,21465961487293,1), (82600560,15831979283443,0), (82698215,7112208072449,0), (84131460,11136994113568,0), 
  (84229115,8204065088699,1), (85662360,6442008943693,1), (87256895,23815194072149,1), (90318695,777011029274,0), (91785960,12883965339568,0), (93316860,8188980169693,0), 
  (93686675,8223475880099,1), (95829935,19840834532999,1), (98521920,17447927667493,0), (99508500,14422270558018,1), (100728815,3157259324699,0), (101341175,13682760961349,1), 
  (101889900,7118960293768,0), (103212275,6609953844974,0), (103420800,2423975123893,1), (104713560,23681218055818,1), (104743175,7701810861224,0), (105933875,16958332010099,0), 
  (106244460,18986232885943,1), (109238220,9804928553743,0), (111138935,5537507620124,1), (112606200,24697858255393,0), (112669835,6629364636374,0), (117811260,8734908677818,0), 
  (118491660,6648248602318,0), (119711975,1563148080974,1), (125465760,10481879903818,0), (126175775,22987809088724,0), (126754115,21718828600949,0), (127094315,13554164468324,1), 
  (128285015,22810685617199,1), (128595600,883243556518,1), (129815915,23902542633449,1), (130768475,1041483062099,1), (133732620,10350857061868,0), (134719200,7325199952393,1), 
  (135569700,4716874858018,1), (137164235,24099076896374,0), (137712960,23365792695568,0), (138695135,25190933912624,1), (139307495,10494538473899,1), (142063115,7415501688074,1), 
  (142369295,12678252506399,1), (142918020,7402843117993,0), (142986060,7194177110443,1), (144516960,2499191940568,1), (144755100,1768860914143,1), (147510720,18539784683743,1), 
  (147608375,13051910240849,1), (148799075,22308431389724,1), (150640560,8941148336443,1), (153702360,24773075072068,1), (155841215,17242214834324,1), (156181415,9077550701699,0), 
  (158533200,9957788536018,1), (159213600,7871128460518,0), (160676460,3384809298193,0), (169040975,3116011392974,0), (169861860,436795354318,1), (170571875,4207868409224,1), 
  (171086580,21902704293793,0), (171762575,13464389558099,1), (172681115,4030744937699,0), (172923660,16268722089943,1), (172991700,16060056082393,0), (173293475,14556246574349,1), 
  (174212015,5122601953949,0), (174522600,11365070912518,0), (176597820,5000757682243,1), (178128720,305772512368,0), (180646200,17807027308393,0), (180675815,1325365886324,0), 
  (181190520,16137699247993,0), (183703595,16936494869774,1), (190133375,1344776677724,1), (190682100,12250688270143,1), (192213000,7555703100268,0), (192276635,12962135330624,0), 
  (192923015,10060222016324,1), (193743900,2860717930393,0), (194113715,19316743165199,0), (195066275,21677580669224,1), (195274800,23387629835893,1), (196597175,22769437685474,1), 
  (197787875,6804061758974,1), (199658975,24953151717974,1), (200237315,23684171230199,0), (200543495,3725024973149,1), (201704580,3668692122418,1), (205072560,18561621824068,0), 
  (205140600,18352955816518,1), (206671500,13657970646643,0), (209665260,4476666314443,1), (215176500,12796616778268,0), (217387800,6014971532893,1), (219220475,22090059986474,0), 
  (220139015,12656415366074,1), (220479215,4491751233449,0), (223200815,14840129398574,1), (223541015,6675465265949,1), (224361900,9848602834393,1), (225892800,5153617664518,1), 
  (228716460,21715875426568,0), (233241120,7839585924493,0), (233309160,7630919916943,0), (233610935,17220377693999,1), (235141835,18312234710249,0), (235754195,3615839271524,0), 
  (236978915,24666842544824,0), (238446180,17098533422293,0), (238509815,536802485699,1), (238815995,5799553304024,0), (238820400,15950870380768,0), (241814160,6769566048568,0), 
  (249536700,8307871267018,1), (254061360,19653478840318,0), (257735520,8385514432618,0), (259266420,3690529262743,0), (259636235,10560049894874,0), (260253000,664872153268,1), 
  (261103500,23278444134268,0), (263956775,20367352249724,0), (264165300,13888473794518,1), (264471480,12949476760543,0), (264535115,19098371761949,0), (265458060,9923819651068,0), 
  (266678375,5493833339474,0), (266988960,5228834481193,1), (267018575,22551066282224,0), (267596915,21282085794449,1), (268209275,6585690355724,0), (269740175,7677547371974,0), 
  (269982720,21269427224368,1), (272125980,14696447986543,0), (272529815,16392992710574,1), (278555760,20199407348443,1), (286580075,19687974550724,1), (287741160,17251393404568,1), 
  (287838815,2089665797699,1), (288723335,6083436128249,0), (289029515,11346186946574,1), (289340100,12347742227143,0), (289369715,3181522813949,1), (289982075,13707024450599,1), 
  (290560415,12438043962824,0), (291512975,14798881466849,0), (292091315,13529900979074,1), (292431515,5365236846449,1), (294234575,25147259631974,0), (295463700,18789698623018,1), 
  (296314200,16181373528643,1), (298457460,9608394290818,1), (298555115,9732664911449,1), (300086015,10824521927699,1), (302131620,23562326958493,0), (303113795,1213753835774,1), 
  (303662520,18867341788618,1), (303730560,18658675781068,1), (304032335,17002006290749,1), (305261460,13963690611193,0), (307030500,8538374414893,0), (308012675,9752075702849,0), 
  (308352875,1587411570224,0), (309543575,10843932719099,1), (311414675,3771125602724,0), (316585715,5777716163699,1), (319958100,19335627131143,0), (319987715,25018663138949,0), 
  (326626020,24108255466618,0), (326995835,8157964459124,1), (328526735,9249821475374,0), (329143500,16387613187268,0), (330300180,12840291058918,0), (330606360,11901294024943,0), 
  (331588535,11433535507874,0), (333119435,12525392524124,1), (333736200,2302657677643,1), (334037975,3091747903724,1), (334956515,18880000358699,1), (335879460,20951575515193,1), 
  (337099775,5275461936224,1), (341390700,4049628903643,0), (341420315,15082764291074,0), (342547380,502306775293,0), (343533960,22698546741193,0), (343772100,21968215714768,0), 
  (344482115,17266478323574,0), (353637900,16933541695393,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 5075533464653, [
  (539915,4366310888629,1), (3091415,22745903995504,0), (3231900,41446503850403,0), (6293700,20592034840028,1), (8194415,17468595083629,1), (13948200,31510605002528,1), 
  (15848915,30570879278629,1), (18400415,6913977259879,1), (18540900,21247149049778,0), (21602700,392680039403,0), (23503415,1636668348004,1), (26054915,20016261454879,1), 
  (26195400,32165719212278,1), (29257200,11311250201903,0), (30788100,21902263259528,1), (31157915,14738952543004,0), (33709415,33118545649879,1), (33849900,1047794249153,0), 
  (41363915,4184334719254,0), (46466915,40943520933004,1), (49018415,17286618914254,1), (52220700,2030465563778,1), (54121415,12009310002379,1), (55282500,23212491679028,0), 
  (59875200,12949035726278,1), (61775915,25111594197379,1), (62937000,34131061841528,1), (64327415,1454692178629,1), (64467900,2685579773528,0), (67529700,23867605888778,1), 
  (69430415,38213878392379,1), (71981915,14556976373629,1), (77084915,9279667461754,0), (79636415,27659260568629,0), (82838700,3668251088153,0), (85900500,24850277203403,1), 
  (87290915,40761544763629,0), (91854000,9988890037778,1), (92393915,35484235851754,0), (94945415,11827333833004,1), (98147700,25505391413153,1), (100048415,6550024921129,0), 
  (102599915,24929618028004,0), (104101200,10644004247528,0), (108864000,15569492565278,0), (110254415,38031902223004,1), (111755700,21562574410028,1), (119410200,32481144572528,0), 
  (122642100,26815619832653,0), (124173000,37406632890278,0), (125563415,22199975487379,1), (127064700,1363219609403,0), (131827500,6288707927153,0), (133217915,35302259682379,1), 
  (134719200,12281789771903,1), (137781000,33463815887153,0), (137951100,6616265032028,0), (138320915,30024950770504,1), (139482000,17207278089653,0), (147136500,28125848252153,0), 
  (148526915,19470332946754,1), (153090000,13264461086528,1), (154791000,39044418414653,0), (156181415,32572617141754,1), (157682700,3001005133778,1), (161284415,27295308229879,0), 
  (165337200,13919575296278,0), (168399000,35101601411528,0), (170100000,18845063614028,1), (176053500,3983676448403,0), (176223600,19172620718903,1), (176593415,11463381494254,0), 
  (179144915,29842974601129,1), (183708000,14902246610903,1), (184247915,24565665689254,0), (185409000,40682203939028,0), (186799415,908763670504,0), (191362500,25820816773403,1), 
  (191902415,37667949884254,0), (199556915,8733738953629,0), (200718000,20482849138403,1), (202248900,31073862196028,0), (207211415,21836023148629,0), (214326000,16540032135278,0), 
  (222150600,611051442653,0), (222520415,6004096413004,0), (229635000,38377172460278,0), (230174915,19106380608004,1), (234227700,28113716507528,1), (237459600,22448191767653,0), 
  (237829415,32208664803004,0), (240380915,8551762784254,1), (243583200,22775748872528,1), (245483915,3274453872379,0), (248175900,12512292919778,1), (252598500,29096387822153,0), 
  (255830400,23430863082278,1), (260792915,29479022262379,1), (263484900,34349433244778,0), (266546700,13494964234403,0), (275732100,35004547454528,0), (276101915,13647095526754,1), 
  (281855700,35332104559403,0), (283756415,26749379721754,0), (286448400,25068648606653,0), (291410915,39851663916754,1), (297164700,15132749758778,0), (299065415,10917452986129,0), 
  (301757400,4869293806028,1), (306719915,24019737181129,1), (309271415,362835162379,1), (314374415,37122021376129,1), (316925915,13465119357379,0), (320128200,5851965120653,1), 
  (321659100,16442978178278,1), (322028915,8187810445504,1), (324720900,37625004293528,1), (327782700,16770535283153,0), (329683415,21290094640504,1), (332375400,6507079330403,0), 
  (337337915,34392378835504,0), (339889415,10735476816754,0), (347543915,23837761011754,0), (347684400,28344219655403,0), (349045200,23746288442528,0), (352646915,18560452099879,1), 
  (355198415,36940045206754,1), (362852915,8005834276129,0), (366055200,29326890970028,1), (367955915,2728525364254,1), (369117000,8472421959653,1), (370507415,21108118471129,0), 
  (372008700,14465503804403,0), (373709700,40245461132528,1), (375610415,15830809559254,1), (378161915,34210402666129,1), (378302400,29982005179778,0), (379663200,25384073966903,1), 
  (384426000,30309562284653,1), (385956900,40900575342278,1), (387317700,36302644129403,0), (389018700,20046106331903,0), (392080500,41228132447153,0), (396673200,30964676494403,1), 
  (398573915,13101167018629,1), (399735000,10110207484028,0), (401125415,31480760125504,1), (402626700,16103289328778,1), (405688500,37285315444028,1), (406228415,26203451213629,0), 
  (407389500,21028777646528,1), (408779915,2546549194879,0), (410281200,27021859491278,1), (413343000,6167390480903,0), (415044000,31947347809028,0), (416434415,15648833389879,1), 
  (419636700,21683891856278,1), (421537415,10371524478004,1), (424088915,28751117584879,0), (425590200,6822504690653,1), (429191915,23473808673004,0), (430353000,11747993008403,0), 
  (433244700,17741074853153,1), (436306500,38923100968403,0), (436846415,36576092868004,0), (438007500,22666563170903,0), (439397915,12919190849254,0), (440899200,28659645015653,1), 
  (443961000,7805176005278,1), (445662000,33585133333403,0), (448553700,39578215178153,1), (453316500,2467208370278,1), (454706915,39123759239254,0), (459270000,29642316330278,1), 
  (459440100,2794765475153,0), (459809915,33846450327379,0), (460971000,13385778532778,1), (467464415,4912239396754,0), (468625500,24304348695278,0), (475118915,18014523591754,0), 
  (482233500,20361531692153,0), (482773415,31116807786754,0), (486826200,10098075739403,1), (490427915,2182596856129,1), (497712600,15351121162028,1), (500633915,33664474158004,1), 
  (512851500,21999317216528,1), (513021600,37188261487028,0), (513391415,41489449441129,0), (514552500,5742779419028,0), (516083400,16333792476653,1), (520676100,6070336523903,1), 
  (521045915,12555238510504,1), (522207000,16661349581528,0), (528700415,25657522705504,1), (536354915,38759806900504,1), (544009415,9825595969879,1), (551663915,22927880164879,1), 
  (558948600,18626692210778,0), (559318415,36030164359879,1), (565072200,18954249315653,0), (566433000,14356318102778,0), (566972915,7095953429254,1), (569664900,8690793362903,0), 
  (574087500,25274888265278,0), (574627415,20198237624254,0), (577178915,38577830731129,0), (582281915,33300521819254,1), (584973900,30527933687903,0), (589396500,5075533464653,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 10449347630731, [
  (3091415,25436100858533,0), (8194415,2829061355408,1), (18484200,27244659317731,1), (27556200,35150512898356,0), (30618000,44002953630106,1), (31752000,10634434503856,1), 
  (42978600,43093383853606,1), (43348415,48651282944783,1), (48451415,26044243441658,1), (53071200,53950051011481,0), (54121415,19248911099783,0), (56133000,7831690425106,0), 
  (69430415,6398593908533,1), (76658400,30528629266606,0), (77679000,33479442843856,0), (79069415,343609059158,1), (84823200,54135137884606,1), (86751000,41385296424481,1), 
  (86864400,5065963720981,1), (87885000,8016777298231,0), (94378415,42464093186033,1), (99111600,40475726647981,1), (102173400,49328167379731,0), (104584415,52220815497908,1), 
  (105151415,13061721341033,0), (109687415,29613775994783,1), (124996415,16763458803533,1), (130099415,49127220618533,1), (132791400,27910972060981,0), (134719200,15161130600856,1), 
  (137781000,24013571332606,0), (142997400,2448306515356,1), (156181415,6874531582283,0), (156265200,40808883019606,0), (160717415,23426586236033,1), (166387415,16631253894158,1), 
  (170553600,27149471782981,0), (170923415,33183308547908,1), (171574200,30100285360231,1), (183821400,10539246969106,1), (184842000,13490060546356,0), (186799415,36144698517908,1), 
  (191335415,52696753171658,1), (193914000,21395914126981,1), (196438415,30089713668533,1), (211377600,35240412236731,0), (211747415,17239396477283,1), (212398200,38191225813981,1), 
  (214439400,44092852968481,1), (227707200,27482628154606,0), (234738000,29486854580731,1), (236779200,35388481735231,1), (237262415,14145801597908,1), (240975000,10872403340731,1), 
  (242365415,46509563412908,0), (251181000,40380539113231,0), (257674415,33659246221658,0), (262294200,54188019848356,1), (262777415,11052206718533,1), (272500200,28725354302731,0), 
  (283756415,46377358503533,1), (294046200,54373106721481,0), (297108000,8254746135106,1), (307314000,37762881907606,0), (308221200,22062226870231,1), (308704415,27472056462908,0), 
  (309355200,43664509062106,1), (316386000,45668735488231,0), (318427200,51570362642731,1), (318540600,15251029939231,0), (319561200,18201843516481,0), (324013415,14621739271658,1), 
  (339889415,17583129241658,0), (343942200,15399099437731,1), (350095415,27339851553533,0), (370507415,46853296177283,0), (374673600,12633372733606,0), (375043415,8434549512908,1), 
  (375694200,15584186310856,1), (377735400,21485813465356,0), (380713415,1639217171033,0), (387828000,32342480623231,0), (390352415,50555033639783,1), (405661415,37704716448533,1), 
  (410764415,15097676945408,1), (426073415,2247359754158,0), (434889000,21818969836981,1), (436279415,12004082066033,1), (436846415,27815789227283,0), (441382415,44367843881033,1), 
  (447136200,2257931445856,1), (459270000,19016225758231,1), (459383400,37667694372856,0), (461424600,43569321527356,1), (469476000,48524361530731,1), (472000415,18667209498533,1), 
  (472567415,34478916659783,0), (477103415,51030971313533,1), (484785000,37815763871356,1), (487876415,21628599468533,1), (493063200,25102939785856,1), (502618415,47937376434158,1), 
  (505310400,5541901394731,0), (506331000,8492714971981,1), (507721415,25330336931033,0), (513475200,29148410012731,1), (515403000,16398568552606,0), (515516400,35050037167231,1), 
  (516537000,38000850744481,1), (518494415,50898766404158,0), (523597415,28291726901033,1), (525609000,45906704325106,0), (528133415,44843781554783,0), (528784200,18439812353356,0), 
  (530825400,24341439507856,0), (538339415,54600503866658,1), (549196200,22485282580231,1), (554215415,2591092518533,1), (558751415,19143147172283,0), (562464000,5875057766356,0), 
  (571649400,32432379961606,0), (572670000,35383193538856,1), (573577200,19682538501481,0), (574060415,6292829981033,1), (579163415,38656591796033,1), (579730415,54468298957283,1), 
  (583783200,49190674273981,0), (584833415,31861259454158,0), (598185000,54182731651981,1), (609781415,12955957413533,1), (615451415,6160625071658,0), (618597000,3257400560731,0), 
  (619987415,22712679725408,0), (620554415,38524386886658,0), (625090415,105640222283,1), (628803000,32765536333231,1), (640029600,10253684364856,1), (640399415,42226124349158,1), 
  (641050200,13204497942106,1), (642978000,454656481981,0), (643091400,19106125096606,0), (646069415,35430792007283,1), (651172415,12823752504158,1), (653184000,29962792254481,0), 
  (655708415,29375807157908,1), (663390000,4500126708856,0), (666481415,54944236631033,0), (671017415,16525489966658,1), (676120415,48889251781658,0), (686893415,19486879936658,0), 
  (691429415,36038934590408,1), (696162600,7636027159231,0), (697183200,10586840736481,0), (706738415,23188617399158,1), (722047415,10338300207908,1), (722698200,29386378849606,0), 
  (724739400,35288006004106,1), (725760000,38238819581356,1), (732820415,35906729681033,1), (735966000,12776154035731,1), (736873200,52046300316481,0), (742459415,29851744831658,1), 
  (745038000,20682007616356,0), (747079200,26583634770856,1), (768625200,52231387189606,1), (773077415,4151110449158,0), (780759000,14018880183856,1), (788386415,46271594576033,0), 
  (793119600,13109310407356,1), (794056415,39476262234158,0), (799159415,16869222731033,1), (803325600,42617446179856,0), (816480000,7355752751356,1), (827820000,3495369397606,0), 
  (829777415,46139389666658,0), (834313415,7720643002283,1), (834880415,23532350163533,1), (834964200,24151064438356,1), (838026000,33003505170106,0), (839416415,40084404817283,0), 
  (847211400,4590026047231,0), (854725415,27234087626033,1), (860395415,20438755284158,0), (865498415,52802517099158,0), (880807415,39952199907908,1), (884860200,40147858472731,1), 
  (885343415,1533453243533,1), (885910415,17345160404783,0), (890446415,33897215058533,0), (900652415,43653937370408,0), (905755415,21046897867283,1), (909468000,19677250305106,1), 
  (916528415,46615327340408,0), (919674000,49185386077606,0), (921064415,8196580676033,1), (921715200,116211913981,0), (926167415,40560342491033,1), (934983000,38476788418231,0), 
  (941476415,27710025299783,1), (942127200,4161682140856,0), (945189000,13014122872606,0), (954261000,20919976453231,1), (956785415,14859708108533,0), (966508200,1358938062106,1), 
  (975807000,46567728871981,1), (982867415,27577820390408,1), (988054200,27006690480856,1), (1000301400,7445652089731,1), (1001322000,10396465666981,1), (1002229200,49666611947731,1), 
  (1007815415,8672518349783,1), (1012435200,24203946402106,0), (1016631000,54658669325731,1), (1018588415,34240947822908,0), (1033897415,21390630631658,0), (1038433415,37942685285408,1), 
  (1044103415,31147352943533,1), (1048639415,47699407597283,1), (1058475600,10729622038606,0), (1068568200,21586289196481,1), (1069051415,12242050902908,0), (1071630000,30438729928231,0), 
  (1071743400,49090198542856,0), (1073784600,21024379231,0), (1074154415,44605812717908,0), (1094566415,9148456023533,1), (1095133415,24960163184783,0), (1103382000,30623816801356,1), 
  (1104772415,18905178335408,1), (1109392200,29677229650231,1), (1115545415,44473607808533,1), (1127876400,46472541337231,1), (1130854415,31623290617283,1), (1137969000,2358407176981,1), 
  (1140493415,25568305767908,1), (1141144200,29862316523356,0), (1151350200,4399650977731,0), (1153391400,10301278132231,0), (1155802415,12717988576658,0), (1165525200,27059572444606,1), 
  (1171111415,54838472703533,1), (1175731200,1596906898981,1), (1178793000,10449347630731,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 47284421381914, [
  (340200,45428264454289,0), (1390415,67065385822202,0), (2041200,36147479816164,0), (3091415,8287083114077,1), (3402000,28722852105664,0), (3742200,26866695178039,0), 
  (4792415,28911048976577,1), (5103000,19442067467539,0), (6493415,49535014839077,1), (8194415,70158980701577,1), (8845200,78426609834289,1), (9895415,11380677993452,1), 
  (10546200,69145825196164,1), (11596415,32004643855952,0), (11907000,61721197485664,1), (12247200,59865040558039,1), (13608000,52440412847539,1), (14628600,46871942064664,1), 
  (14998415,73252575580952,1), (15309000,43159628209414,0), (16699415,14474272872827,0), (17010000,33878843571289,0), (17690400,30166529716039,1), (18711000,24598058933164,1), 
  (20101415,55722204597827,1), (20412000,15317274295039,0), (21432600,9748803512164,1), (22113000,6036489656914,0), (23133600,468018874039,0), (23503415,17567867752202,1), 
  (24494400,72445659734164,1), (25204415,38191833614702,1), (25515000,66877188951289,0), (26195400,63164875096039,1), (27216000,57596404313164,1), (28606415,37496769077,1), 
  (29597400,44603305819789,1), (30307415,20661462631577,0), (30618000,39034835036914,0), (31298400,35322521181664,1), (32008415,41285428494077,1), (32659200,27897893471164,1), 
  (32999400,26041736543539,1), (33709415,61909394356577,0), (34700400,16760951905414,0), (37111415,23755057510952,1), (37762200,55539556789,0), (38812415,44379023373452,0), 
  (39463200,70177023489289,0), (41164200,60896238851164,0), (42214415,6224686527827,1), (43545600,47903140357789,0), (43915415,26848652390327,0), (44566200,42334669574914,1), 
  (45616415,47472618252827,1), (45927000,34910041864414,0), (46267200,33053884936789,1), (47317415,68096584115327,1), (49669200,14492315660539,0), (50349600,10780001805289,0), 
  (51370200,5211531022414,1), (52050600,1499217167164,1), (52420415,50566213132202,1), (52731000,77189171882539,0), (53071200,75333014954914,1), (54121415,71190178994702,0), 
  (55822415,12411876286577,0), (57523415,33035842149077,1), (57834000,49346817968164,1), (58174200,47490661040539,0), (58854600,43778347185289,0), (59224415,53659808011577,1), 
  (59535000,40066033330039,1), (59875200,38209876402414,1), (60215400,36353719474789,1), (60925415,74283773874077,1), (61236000,30785248691914,1), (62937000,21504464053789,1), 
  (64327415,36129437028452,1), (64638000,12223679415664,1), (66028415,56753402890952,0), (66339000,2942894777539,1), (67729415,77377368753452,1), (68040000,73064378710039,0), 
  (68720400,69352064854789,0), (69430415,18599066045327,1), (69741000,63783594071914,0), (70081200,61927437144289,1), (70761600,58215123289039,1), (71131415,39223031907827,1), 
  (71442000,54502809433789,1), (72832415,59846997770327,0), (73143000,45222024795664,1), (76234415,21692660924702,1), (77935415,42316626787202,1), (79636415,62940592649702,0), 
  (80287200,6242729315539,0), (80627400,4386572387914,1), (81337415,4162289941577,1), (81988200,76364213248039,0), (83038415,24786255804077,0), (84739415,45410221666577,0), 
  (85390200,57802643971789,0), (87091200,48521859333664,0), (87431400,46665702406039,0), (88141415,7255884820952,1), (88792200,39241074695539,0), (89842415,27879850683452,1), 
  (91543415,48503816545952,1), (92194200,20679505419289,1), (93244415,69127782408452,1), (93555000,13254877708789,0), (94945415,10349479700327,0), (95596200,2117936143039,1), 
  (96646415,30973445562827,1), (96957000,74095577003164,0), (98347415,51597411425327,1), (98658000,64814792365039,0), (98998200,62958635437414,1), (99678600,59246321582164,0), 
  (100048415,72221377287827,1), (100359000,55534007726914,1), (101379600,49965536944039,0), (101749415,13443074579702,0), (103450415,34067040442202,1), (103761000,36972438450664,0), 
  (104101200,35116281523039,1), (104781600,31403967667789,0), (105151415,54691006304702,0), (105462000,27691653812539,1), (106852415,75314972167202,0), (107503200,16554712246789,1), 
  (107843400,14698555319164,0), (108864000,9130084536289,0), (109544400,5417770681039,1), (110254415,37160635321577,1), (110565000,79251568468789,1), (112946400,66258469975414,0), 
  (113656415,78408567046577,0), (114647400,56977685337289,1), (115357415,19630264338452,0), (116348400,47696900699164,1), (116688600,45840743771539,1), (117369000,42128429916289,1), 
  (118049400,38416116061039,1), (118759415,60878196063452,1), (122161415,22723859217827,1), (123152400,10573762146664,0), (123862415,43347825080327,1), (125563415,63971790942827,1), 
  (127264415,5193488234702,0), (127915200,63989833730539,0), (128255400,62133676802914,0), (128965415,25817454097202,1), (129616200,54709049092414,1), (130296600,50996735237164,1), 
  (130666415,46441419959702,0), (130977000,47284421381914,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 16048386730066, [
  (29615,32634230380688,1), (1134000,29797697305066,0), (1226615,29464250442563,1), (1310400,33700973807191,0), (1764000,55081151751316,1), (2360615,72430845989438,0), 
  (3091415,13660181787188,0), (3154415,46925874872813,1), (3691800,46694072300566,0), (4288415,10490201849063,1), (5422415,53456797395938,0), (5535815,49813230093563,1), 
  (5926415,1973267798438,0), (6556415,17021124372188,1), (6833615,52226997950063,0), (6867000,37550780768191,0), (6896615,6090422465063,0), (6917400,4636458952816,1), 
  (7371000,26016636896941,0), (7660800,15414390742441,1), (8568000,58174746630691,0), (8618400,25260424815316,1), (9101615,58757920473188,1), (9731615,73805777046938,0), 
  (9895415,33252949356563,1), (9928800,42913011892441,0), (10382400,64293189836566,0), (11092415,30082969418438,1), (11369615,65288842996313,1), (12113015,76693132267688,0), 
  (12339815,69405997662938,0), (12503615,28853169972563,1), (13104000,33769720360066,1), (13637615,71819765519438,0), (13721400,7730053832191,0), (13864415,64532630914688,1), 
  (14175000,29110231776316,1), (14855400,21479364407191,1), (14918400,39888163565941,1), (15565415,9879121379063,0), (16165800,39131951484316,1), (16443000,56608852926316,1), 
  (16535615,13996276045688,1), (16619400,60512129428441,0), (16732800,46006606771816,1), (17577000,70358163501316,1), (17669615,56962871592563,1), (17896415,49675736987813,1), 
  (19341000,29988659951941,1), (19534415,41158802937188,1), (20134800,7852269926191,0), (20412000,25329171368191,1), (20815200,221402557066,1), (21008615,73194696576938,0), 
  (21978815,77311851243563,1), (22205615,70024716638813,0), (22369415,29471888948438,1), (22969800,42225546363691,0), (23339615,33589043615063,1), (23453015,29945476312688,0), 
  (23843615,61507782588188,0), (24494400,58946235724066,0), (24587015,72912071859563,0), (24813815,65624937254813,0), (24948000,924145097566,1), (25237800,69724167513691,1), 
  (25721015,36476398835813,1), (26905415,42533733994688,0), (27052200,75842610719566,0), (27505800,17820520093066,0), (27648815,53938023266063,0), (28463400,27666554165941,0), 
  (30227400,66699319187191,0), (30370415,45894676579688,1), (30647615,1698281586938,1), (31298400,62039830603441,1), (31474800,65943107105566,1), (32382000,29301194423191,0), 
  (33482615,69413636168813,1), (33709415,62126501564063,1), (34196400,35419637629066,0), (34990200,13283247603316,1), (35586815,37095117811688,1), (35721000,52140326989441,1), 
  (35977415,68657424087188,0), (36288000,59014982276941,1), (36464400,62918258779066,0), (36918000,4896168152566,1), (36947615,72774578753813,0), (37535400,58258770195316,1), 
  (37989000,236679568816,0), (38081615,36338905730063,1), (38195015,32695338427688,1), (38762015,14477501915813,1), (38875415,10833934613438,0), (39803400,6355122774691,1), 
  (40009415,53800530160313,0), (40093200,75155145190816,0), (40257000,27735300718816,1), (41143415,17364857136563,1), (41256815,13721289834188,1), (41420615,52570730714438,1), 
  (41647415,45283596109688,0), (42617615,49400750776313,1), (43155000,1115107744441,1), (43722000,7989763031941,0), (44226000,75857887731316,1), (44629200,50750118920191,0), 
  (44822615,22665980213813,0), (45536400,14108206237816,0), (45792815,26783134880438,0), (46183415,58345441155938,0), (46783800,13351994156191,0), (47090615,29196902736938,0), 
  (47124000,49237694756941,1), (48060815,33314057403563,1), (48451415,64876363679063,0), (49051800,40850615306191,0), (49535015,65349951043313,0), (49585415,28440690655313,0), 
  (49959000,4208702623816,1), (50299200,40094403224566,0), (50576400,57571304666566,1), (51286415,53189449690313,1), (51349415,7052874205313,0), (52227000,31707323773816,1), 
  (52370015,53663037054563,1), (52596815,46375902449813,0), (53617415,13583796728438,1), (54495000,59205944923816,1), (55091615,45619690368188,0), (55112400,33166278395941,0), 
  (55255415,5066862677813,1), (56196000,427642215691,1), (56422800,50818865473066,1), (58266815,23002074472313,0), (58577400,13420740709066,0), (59287415,69612237321563,1), 
  (59535000,23266774781941,1), (59564615,25415842328813,1), (60102000,30141430069441,1), (60534815,29532996995438,0), (60732000,55424884515691,1), (61299000,62299539803191,1), 
  (61349400,29385217987816,1), (61895615,65212457937563,1), (63113400,68417983009066,0), (63369815,17846083006688,0), (63567000,10395892382566,1), (63617400,56883839137816,1), 
  (63823415,3271813797188,0), (64071000,78264017081941,1), (64814400,9639680300941,1), (64957415,46238409344063,1), (65234615,2042014351313,1), (68926415,77518090902188,1), 
  (69174000,60733646098816,0), (69266615,66587388995063,1), (69430415,26034561304688,1), (69804000,6614831974441,0), (71761415,65831176913438,0), (72668615,36682638494438,1), 
  (73319400,33357241042816,0), (73916015,76005666738938,0), (74142815,68718532134188,0), (74390400,28697752459066,0), (74453400,47106551617816,0), (74596415,54144262924688,1), 
  (77368415,9191655850313,1), (78309000,30332392716316,1), (78926400,4292726188441,0), (80010000,50956358578816,0), (81287015,77380597796438,0), (81484200,21189101183941,1), 
  (81513815,70093463191688,1), (81740615,62806328586938,0), (81904415,22253500896563,1), (82647815,33657790167938,0), (82874615,26370655563188,1), (84008615,69337251110063,0), 
  (84172415,28784423419688,0), (85256015,29258010783938,1), (85617000,21891843724441,1), (86587200,3658730200816,0), (86927400,39544430801566,1), (87998400,34884942217816,0), 
  (88204415,13927529492813,0), (88317815,10283962190438,1), (88628400,60168396664066,1), (88708415,41846268465938,1), (89338415,56894125039688,1), (91350000,29644927187566,0), 
  (91854000,18110783316316,1), (91967400,3605260659691,1), (92740415,26989374539063,0), (92988000,31860093891316,0), (93017615,62195248116938,1), (94411800,35007158311816,1), 
  (95285615,68726170640063,0), (95999400,70136646830941,0), (96255815,72843325306688,0), (96419615,32290497616313,0), (96503400,58602502959691,0), (97587000,25863866779441,0), 
  (97616615,29120517678188,0), (97730015,25476950375813,0), (98267400,18232999410316,1), (98410415,3615546561563,1), (99061200,75498877955191,0), (100678415,10146469084688,1), 
  (101812415,53113064631563,0), (102089615,8916669638813,0), (102236400,66355586422816,0), (102690000,8333495796316,0), (102740400,54821442551566,0), (103030200,44219196397066,0), 
  (103824000,22082806371316,0), (104164200,57968506972066,0), (104987615,30495448735688,1), (105298200,71717817547066,0), (105751800,13695726920566,1), (106121615,73462044282563,1), 
  (106205400,35075904864691,0), (106625615,21978514685063,0), (106659000,56456082808816,1), (107369015,33382803956438,1), (110317415,18052322665313,1), (110401200,54187446563941,1), 
  (110741400,10670878594066,0), (110854800,75567624508066,1), (112018415,42801081700313,1), (112442400,31294844456566,1), (113576400,45044155031566,0), (114059615,56619138828188,1), 
  (114823800,44287942949941,1), (115164000,771374980066,1), (115781400,54133977022816,0), (117091800,71786564099941,1), (117432000,28269996130066,0), (117545400,13764473473441,0), 
  (118368815,76968118479188,1), (118595615,69680983874438,0), (119813400,41263094623441,0), (122081400,68761715773441,0), (122161415,78625674254063,1), (122791415,14271262257188,0), 
  (123152400,64102227189691,1), (124038815,53594290501688,1), (124740000,19829447138191,0), (125399615,9871482873188,1), (126504000,58862212159441,1), (126533615,52838078420063,1), 
  (127297800,36725822133691,0), (127575000,54202723575691,1), (128738615,26103307857563,1), (128965415,18816173252813,0), (129565800,64224443283691,1), (129843000,2299076155066,1), 
  (130729415,76830625373438,1), (130977000,16048386730066,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 101613022111537, [
  (2070815,107494439341166,1), (3091415,38998609188416,1), (20441615,9554864983541,0), (24494400,12408303883912,0), (38272500,111985663765912,0), (39973500,90027205994662,1), 
  (55112400,121594005508912,0), (61775915,9882422088416,1), (62937000,45806996836537,0), (75554015,94064598041291,1), (78246000,100399847649037,1), (84739415,108149553550916,0), 
  (94945415,53738678907791,0), (107702915,80307199636541,0), (122501615,95993545436666,0), (131827500,39255854739037,1), (139851815,66549801231791,1), (140872415,124163456455916,0), 
  (146966400,70822654253287,1), (153090000,16994103352162,0), (168428615,40308837607916,1), (171630900,4643987323912,0), (181186115,66877358336666,1), (185778815,10865093403041,1), 
  (186799415,68478748627166,1), (197656200,122673730780537,1), (200718000,32704712641537,0), (204149615,39035004422291,1), (212965200,51157096216162,0), (213335015,53119959931916,0), 
  (215856900,64271512155787,1), (223681500,114593988860287,0), (225212400,69609479790787,1), (231165900,118864362968287,1), (232726415,12794040798416,0), (237319115,82891261241666,1), 
  (242052300,79217821533787,1), (254299500,97670205108412,1), (255689915,111061172260916,0), (259262015,123544737480041,0), (271139400,107278546851412,0), (280324800,89590463188162,1), 
  (310942800,72666679436287,1), (318597300,99963104842537,0), (323190000,91119063010912,0), (323559815,96029940670541,1), (337337915,54102631246541,1), (352136615,69788977046666,1), 
  (358400700,65351237427412,0), (375100115,41946623132291,0), (383264915,124527408794666,0), (385956900,12286986437662,0), (397043015,82600099370666,0), (402796800,21895328180662,0), 
  (406228415,96685054880291,1), (416434415,42274180237166,1), (430353000,94940562567787,1), (431883900,49956053498287,0), (439397915,14431826322791,1), (443990615,84529046766041,0), 
  (452155415,41000347051541,0), (456378300,86860820647537,0), (460971000,78016778815912,1), (462361415,112698957785291,1), (476109900,109583578330162,0), (483934500,33796569657787,1), 
  (485324915,84856603870916,1), (489917615,28844338937291,1), (496181700,52248953232412,1), (499073400,65363369172037,1), (502675115,55412859666041,1), (507267815,125510080109291,0), 
  (511490700,106841804044912,0), (530231315,97667726194916,1), (543469500,21907459925287,1), (548602115,125837637214166,0), (553194815,69825372280541,1), (554355900,108370403867662,0), 
  (557787515,13813107346916,0), (574087500,4983676173412,0), (577178915,99596673590291,1), (577319400,64150194709537,0), (583443000,10321643808412,0), (589936415,55708942166,0), 
  (594529115,70152929385416,1), (612899915,98322840404666,0), (613890900,96481294135162,0), (618653700,110663303601787,0), (621715500,20694285462787,0), (635863415,70480486490291,1), 
  (642978000,124542019452787,0), (649641515,28553177066291,0), (650632500,25728959482162,0), (658826915,42638132575916,0), (667472400,35337301225162,1), (675297000,85659777929662,1), 
  (681790415,14795778661541,1), (692136900,95268119672662,0), (696589115,30482124461666,1), (699791400,122564545078912,0), (715100400,51047910514537,0), (719523000,19177817384662,0), 
  (719552615,2639770547291,1), (721224000,123328844990287,1), (727717415,85220556209666,0), (754903800,16436043099412,0), (759326400,110675435346412,0), (760886915,2967327652166,0), 
  (764459015,15450892871291,0), (767151000,34888426674037,1), (779398200,53340810248662,1), (782829815,43620803890541,1), (783850415,101234459114666,0), (783990900,44496768417037,1), 
  (788413500,12626675287162,1), (806813915,73392105200291,0), (824164115,43948360995416,1), (828756815,114045581438666,0), (836041500,28337284576537,0), (837572400,109462260883912,1), 
  (847127615,16106007081041,1), (851720315,86203227524291,0), (852881400,37945626319537,0), (860535900,65242051725787,1), (874143900,15683874932662,0), (874683815,58360873609916,0), 
  (877375800,74850393468787,0), (881968500,66006351637162,0), (893054615,86530784629166,1), (911425415,114700695648416,0), (916018115,58688430714791,1), (917179200,40238526053662,0), 
  (934388915,86858341734041,0), (946266300,68299251371287,1), (957352415,59015987819666,1), (972151115,74702333619791,0), (980315915,31173633905291,1), (995114615,46859979705416,1), 
  (1002739500,20269674400912,1), (1018078115,19017625791041,1), (1019579400,29878016143912,1), (1027404000,80200492848412,0), (1028934900,35215983778912,0), (1036448915,47187536810291,1), 
  (1040021015,59671102029416,1), (1041041615,117284757253541,1), (1042542900,111767292362662,0), (1042713000,8683858284037,1), (1048666500,57938741461537,0), (1049206415,73756057539041,0), 
  (1067207400,45588625433287,0), (1073331000,117869559909037,0), (1084047300,55196967176287,0), (1085948015,3986394200666,0), (1105339415,89769960444041,1), (1111433400,105216150265162,1), 
  (1117557000,51387599364037,1), (1122689615,60326216239166,0), (1140520500,7167390205912,1), (1145653115,32483862324791,0), (1150245815,102581082768041,1), (1165185000,67098208653412,0), 
  (1168616615,4641508410416,1), (1180323900,98665008167662,1), (1206519300,113611317545662,1), (1214543615,75066285958541,1), (1246322700,78999450130537,1), (1255877915,75393843063416,0), 
  (1260100800,52467324635662,1), (1275409800,107060175448162,1), (1278301500,120174591387787,0), (1279832400,75190082318287,1), (1287657000,125512559022787,0), (1292619515,5624179725041,0), 
  (1293640115,63237834949166,0), (1298373300,62839966290037,1), (1301804915,19709135234666,0), (1316603615,35395481034791,1), (1322867700,99744733439287,1), (1334974415,63565392054041,1), 
  (1338546515,76048957273166,1), (1339567115,7553127120416,1), (1347192000,113623449290287,0), (1357937915,35723038139666,1), (1377810000,96699665538412,0), (1379880815,76376514378041,1), 
  (1381041900,29756698697662,0), (1384103700,65897165935537,0), (1398251615,104546425397291,1), (1402844315,48534160463666,1), (1410129000,57817424015287,0), (1417613400,62087798123287,1), 
  (1420845300,121254316659412,1), (1422376200,76269807589912,1), (1436154300,49737682095037,1), (1440576900,17867588965162,1), (1444178615,48861717568541,1), (1446700500,90148523440912,1), 
  (1448401500,68190065669662,1), (1448771315,118958938011791,1), (1449932400,23205556600162,0), (1454355000,117444948847162,1), (1485512915,49189274673416,1), (1490105615,119286495116666,0), 
  (1494698315,63274230183041,0), (1503513900,88171049067037,1), (1508476415,21346920759041,1), (1513069115,91444141202291,0), (1518822900,16654414502662,1), (1531439915,119614052221541,1), 
  (1536032615,63601787287916,0), (1538554500,39377172185287,0), (1541786400,98543690721412,0), (1554403415,91771698307166,1), (1558626300,108152032464412,1), (1569202115,107458044107291,1), 
  (1570873500,494930662162,0), (1572404400,81619906969537,0), (1577366915,63929344392791,1), (1578357900,4765304770162,1), (1587572915,9518469749666,0), (1592136000,104342664652162,1), 
  (1592165615,79615690192916,1), (1614108515,120269166431291,0), (1615129115,51773336278541,1), (1632479315,22329592073666,0), (1637072015,92426812516916,0), (1656603900,3552130307662,1), 
  (1658134800,84677106615037,0), (1664258400,30848555713912,0), (1677866400,107399864297662,0), (1681098300,40456897456912,0), (1683990000,53571313396537,0), (1685691000,31612855625287,0), 
  (1699299000,108164164209037,1), (1701369815,64912015707416,0), (1708654500,113502131844037,1), (1719740615,93081926726666,1), (1720901700,5845030041787,0), (1724333315,37069661793041,0), 
  (1733148900,24297413616412,0), (1748317415,66840963102791,1), (1749988800,33905755359412,1), (1752880500,47020171299037,0), (1754411400,2035662229537,1), (1761074915,93409483831541,1), 
  (1765667615,37397218897916,1), (1768189500,101613022111537,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 121664767896604, [
  (510300,46181052839854,1), (1560515,87798716445497,1), (3091415,54824634554747,0), (3941915,64530030254747,0), (5103000,123484529590354,0), (10065515,58743188068622,0), 
  (11596415,25769106177872,1), (18370800,52550218767979,1), (28066500,5563971835354,1), (33029015,68569901214872,0), (33709415,25890423624122,0), (34559915,35595819324122,1), 
  (37251900,34061439959479,1), (39833015,20103581437997,0), (40683515,29808977137997,0), (41334300,60739146389854,1), (45927000,11933137763479,1), (49868915,84183456547247,1), 
  (64327415,123065698070372,0), (68890500,20122065385354,1), (69400800,70747835705479,0), (72832415,94010169693497,0), (78956015,88223327507372,0), (79636415,45543849916622,0), 
  (80486915,55249245616622,0), (92364300,78936763327354,0), (115327800,87125690949229,0), (117908915,103958200285997,1), (133217915,26436352132247,1), (138291300,95314618571104,0), 
  (152069400,75006078068854,1), (154650515,69237147169247,0), (157031915,45968460978497,0), (163155515,40181618792372,1), (165847500,54697537566604,0), (179144915,46089778424747,0), 
  (188811000,62886465188479,1), (192923015,1542012161747,1), (193773515,11247407861747,0), (197996400,91383933312604,1), (201428015,98595969161747,0), (211774500,71075392810354,0), 
  (225071915,65743204717247,0), (229635000,77444558738479,0), (230145300,1960843681729,1), (233576915,36687676340372,0), (234738000,79264320432229,0), (257701500,87453248054104,1), 
  (263344415,124157555086622,0), (269468015,118370712900497,0), (280665000,95642175675979,1), (293962415,95223344155997,0), (310121915,27406891702247,0), (317406600,83522562795604,1), 
  (317776415,114755453002247,1), (321489000,110200269225979,1), (326592000,112020030919729,0), (332234915,27528209148497,0), (335777400,14408013666979,1), (339889415,114876770448497,1), 
  (349555500,120208958541604,1), (354518015,80034399885497,0), (356048915,47060317994747,0), (372519000,2288400786604,0), (390379500,8657566714729,1), (394321415,105474668364122,1), 
  (395482500,10477328408479,0), (409260600,116278273283104,0), (418446000,18666256030354,0), (432224100,124467200904979,0), (436306500,25035421958479,1), (450594900,55352651776354,1), 
  (455187600,6546643149979,1), (459270000,33224349580354,1), (464373000,35044111274104,0), (470866415,96193883725997,1), (492979415,96315201172247,1), (496521900,71730507020104,1), 
  (501114600,22924498393729,1), (524078100,31113426015604,1), (528160500,57791132445979,1), (542818715,59725859383247,1), (551124000,65980060067854,0), (570005100,47491281259354,1), 
  (636203615,66058630077497,1), (661348800,29621221426729,1), (666451800,31440983120479,1), (720403115,18016921362497,1), (726526715,12230079176372,1), (730749600,104813774612479,1), 
  (735342300,56007765986104,1), (758305800,64196693607979,0), (772083900,43888153105729,0), (772453715,31883505468872,0), (776166300,70565859536104,1), (782319515,43578507287372,1), 
  (799129800,78754787157979,0), (804232800,80574548851729,1), (818380715,51536931761372,0), (822093300,86943714779854,0), (827196300,88763476473604,1), (835220615,67150487093747,0), 
  (845056800,95132642401729,1), (871962215,32429433976997,1), (881147615,86803913386247,0), (890983800,111510497645479,1), (913947300,119699425267354,0), (942013800,3598629206104,0), 
  (943064015,112365499311122,1), (943914515,122070895011122,1), (948507215,23148649338872,1), (955791900,109399574080729,0), (959874300,9967795134229,1), (963816215,71736286561997,0), 
  (964977300,11787556827979,0), (969570000,89091033578479,0), (982837800,18156722756104,1), (995965115,9827993740622,1), (1003619615,97176555040622,1), (1005801300,26345650377979,0), 
  (1010394000,103649127128479,1), (1015497000,105468888822229,1), (1019609015,103084714672997,0), (1028114015,74029186296122,1), (1032706715,101216426000747,0), (1033867800,36354339693604,0), 
  (1040361215,62455501923872,0), (1061424000,121846744065979,1), (1070609400,24234726813229,0), (1072510115,547209102497,0), (1074691800,50912433243604,0), (1079284500,2106424617229,1), 
  (1079794800,52732194937354,1), (1093572900,32423654435104,1), (1103128115,97722483548747,1), (1107351000,12115113932854,0), (1121129100,117916058807479,1), (1124560715,14413793208872,0), 
  (1125211500,18484279860979,1), (1125721800,69110050181104,0), (1128302915,31895637213497,1), (1130314500,20304041554729,1), (1136807915,2840108836622,0), (1139499900,48801509678854,1), 
  (1144092600,126104986429354,1), (1153278000,28492969176604,1), (1156709615,78614985764372,0), (1164364115,39854061687497,1), (1176241500,36681896798479,0), (1180353515,45762221319872,1), 
  (1187327615,49680774833747,1), (1188858515,16706692942997,1), (1194102000,43051062726604,1), (1194612300,93676833046729,0), (1194982115,10919850756872,1), (1199205000,44870824420354,1), 
  (1202636615,98268412056872,1), (1217065500,51239990348479,1), (1233254615,69334201126247,1), (1235946600,32751211539979,1), (1240029000,59428917970354,1), (1243120415,81029202944747,0), 
  (1245132000,61248679664104,1), (1249244015,75242360758622,0), (1254317400,89746147788229,0), (1257749015,46186832381747,1), (1262992500,67617845592229,1), (1263872615,40399990195622,0), 
  (1265403515,7425908304872,1), (1269996215,34613148009497,1), (1281873600,49129066783729,0), (1287516515,7547225751122,0), (1289047415,100682629237247,1), (1289897915,110388024937247,0), 
  (1297552415,71627100860372,1), (1304837100,57317994405604,0), (1308919500,83995700835979,1), (1314022500,85815462529729,0), (1319665415,71748418306622,1), (1325789015,65961576120497,1), 
  (1335824915,3931965852872,0), (1341098015,114549213343622,0), (1348072115,118467766857497,0), (1349603015,85493684966747,1), (1354195715,112680924671372,0), (1354846500,100373556079729,0), 
  (1355726615,79706842780622,0), (1366442915,101107240299122,0), (1373727600,81884777271229,0), (1374097415,62346316222247,0), (1382913000,110382245395354,1), (1403864915,23706709591622,1), 
  (1405876500,118571173017229,1), (1409988515,17919867405497,1), (1418493515,114973824405497,0), (1419144300,47636862194854,1), (1419654600,98262632514979,1), (1424617115,109186982219372,0), 
  (1425297515,66507504628622,0), (1430740715,103400140033247,1), (1432271615,70426058142497,0), (1440606515,115095141851747,1), (1449111515,86039613474872,0), (1458296915,14304607507247,1), 
  (1464420515,8517765321122,0), (1480409915,14425924953497,0), (1486533515,8639082767372,0), (1488545100,122829415380604,0), (1492627500,23397636434104,1), (1493507615,12557636281247,1), 
  (1502693015,66932115690497,0), (1511508600,4908857625604,1), (1525656515,76758828836747,0), (1533311015,37997904759872,1), (1534472100,13097785247479,1), (1564609415,92493701615372,1), 
  (1570733015,86706859429247,0), (1571583515,96412255129247,0), (1579238015,57651331052372,1), (1595227415,63559490684747,1), (1603732415,34503962307872,0), (1609856015,28717120121747,1), 
  (1611386915,121852523607872,0), (1619041415,83091599530997,0), (1625815800,121337210791729,0), (1630918800,123156972485479,0), (1640474015,125892394567997,1), (1647278015,77426074791122,0), 
  (1648128515,87131470491122,0), (1648779300,3416653036729,1), (1667660400,111037359605104,1), (1671772415,54278706046622,0), (1672253100,62231350978729,1), (1676845800,13425342352354,1), 
  (1687081415,102866343269747,0), (1695586415,73810814892872,0), (1717669800,27983435902354,1), (1718549915,83637528039122,1), (1722772800,29803197596104,1), (1723823015,68145290152997,1), 
  (1726204415,44876603962247,1), (1740633300,36172363524229,0), (1745736300,37992125217979,0), (1756822415,15942393031622,1), (1762095515,450155145497,0), (1763596800,44361291146104,1), 
  (1764476915,103290954331622,1), (1768189500,121664767896604,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 65942545043267, [
  (3091415,65743158056431,0), (15309000,42467619193892,1), (21462215,21850506003181,0), (22963500,93784898957642,0), (30618000,18992693344517,1), (32319000,72433028417642,1), 
  (39973500,123750308181392,1), (44425715,30039433625056,0), (45927000,121627252872017,0), (49018415,82121013300181,1), (55282500,100275382332017,0), (61236000,98152327022642,0), 
  (68890500,23360121409517,0), (71981915,90309940922056,0), (80146715,741270355681,1), (85900500,53325530633267,0), (108864000,81167884547642,1), (116518500,6375678934517,0), 
  (124173000,57692958698267,1), (131827500,109010238462017,1), (139482000,34218032848892,1), (144444515,99335958923056,1), (149037215,25308053221306,1), (162445500,62060386763267,1), 
  (172000715,33496980843181,1), (185778815,63632234491681,0), (200718000,66427814828267,1), (217927715,49874836086931,1), (232726415,21522948898306,0), (240891215,58063763708806,0), 
  (246645000,122112522657017,0), (261954000,98637596807642,0), (306180000,100881969563267,0), (324580415,54278659385806,1), (336798000,53932117864517,0), (352107000,30457192015142,1), 
  (355708715,99008401818181,0), (359761500,81774471778892,0), (367416000,6982266165767,0), (369486815,3034170089806,0), (376771500,111739881002642,0), (378672215,107197329440056,1), 
  (383264915,33169423738306,0), (384426000,36947675389517,0), (392080500,88264955153267,0), (393470915,78845442251431,1), (398034000,86141899843892,1), (405688500,11349694230767,0), 
  (420997500,113984253758267,0), (429191915,49547278982056,0), (438007500,17840177605142,1), (439397915,95223297495181,0), (447562715,5654626928806,1), (451615500,67034402059517,1), 
  (460971000,45682531519517,1), (462361415,103412225117056,1), (468625500,96999811283267,1), (475118915,65925134225806,1), (483934500,73524885433892,0), (484304315,43978808199181,0), 
  (491589000,124842165197642,0), (493489715,22032482172556,0), (499243500,50049959584517,1), (507267815,52167735821056,0), (521045915,82302989469556,0), (522207000,77892313498892,0), 
  (529861500,3100107885767,0), (531251915,1869522605806,1), (534824015,112438243118056,0), (537516000,54417387649517,1), (539416715,38410337416306,0), (544009415,90491917091431,1), 
  (545170500,105734667413267,1), (553194815,68545591064806,0), (554215415,10058450227681,0), (557787515,120627170739931,1), (566972915,98680844713306,0), (583443000,110102095478267,0), 
  (589936415,106869772335181,0), (608307215,62977120281931,1), (612360000,9711908706392,0), (612899915,115058699957056,0), (627669000,112346468233892,0), (649641515,27273395850556,0), 
  (658826915,5327069823931,0), (664440215,125030994038806,0), (665941500,116713896298892,1), (668012315,109490229174181,0), (673596000,41921690685767,0), (681250500,93238970449517,0), 
  (688905000,18446764836392,1), (695568515,43651251094306,0), (698260500,123204379673267,1), (711868500,46289118750767,1), (718532015,51840178716181,1), (719523000,97606398514517,1), 
  (727717415,29893852689556,1), (728878500,76254527974517,0), (742486500,125448752428892,1), (744187500,52779602125142,0), (765450000,27181620966392,1), (773104500,78498900730142,1), 
  (779257715,39866146771306,1), (787422515,76406961581806,1), (796607915,54460635555181,1), (802221215,48055074393181,1), (813078000,10197178491392,1), (819571415,62649563177056,0), 
  (825184715,56244002015056,0), (828387000,112831738018892,1), (833349515,92784816825556,1), (843696000,89356812169517,1), (848148215,64432929636931,0), (851350500,14564606556392,1), 
  (859005000,65881886320142,1), (881968500,93724240234517,1), (889623000,18932034621392,0), (894075215,80810784880681,0), (897277500,70249314385142,1), (902240015,117351599691181,1), 
  (917038715,88999712502556,1), (925203515,125540527313056,0), (927895500,23299462686392,0), (933849000,21176407377017,1), (935550000,74616742450142,0), (948167015,7619969558056,0), 
  (962965715,105377567746306,0), (964467000,100336041055142,1), (966168000,27666890751392,1), (985929215,113566495368181,0), (987430500,2068909592642,1), (1002739500,104703469120142,0), 
  (1008892715,121755422990056,1), (1013485415,47727517288306,0), (1025703000,6436337657642,0), (1041012000,109070897185142,0), (1044613715,92457259720681,1), (1077783215,20212720478806,1), 
  (1081355315,4671955614181,1), (1082375915,72294300153931,0), (1085948015,56753535289306,1), (1086939000,38646119637017,1), (1090540715,108835114964431,0), (1128302915,88672155397681,0), 
  (1136467715,125212970208181,1), (1142221500,72978956925767,0), (1159431215,7292412453181,1), (1165185000,100821310840142,0), (1180494000,77346384990767,0), (1182394715,15481340075056,1), 
  (1186987415,67562919750181,1), (1188148500,2554179377642,1), (1195803000,53871459141392,0), (1197193415,113238938263306,1), (1203457500,105188738905142,1), (1209950915,75751847372056,1), 
  (1211112000,30396533292017,0), (1218766500,81713813055767,0), (1219136315,53805521345431,1), (1220156915,121427865885181,1), (1226421000,6921607442642,1), (1241730000,109556166970142,0), 
  (1243120415,3507308130181,1), (1249384500,34763961357017,0), (1251285215,40048122940681,1), (1257039000,86081241120767,1), (1264693500,11289035507642,0), (1266083915,11696235752056,1), 
  (1272348000,62606315271392,0), (1274248715,48237050562556,0), (1285956000,111800539725767,1), (1287657000,39131389422017,0), (1297212215,56425978184431,1), (1308919500,13533408263267,1), 
  (1312010915,28074090995806,0), (1320175715,64614905806306,1), (1324228500,116167967790767,0), (1333953815,94750159454806,1), (1347731915,124885413103306,0), (1357937915,44451946239556,1), 
  (1370695415,6964855348306,1), (1379880815,111128014698556,1), (1393658915,15153782970181,1), (1412029715,97370616293806,1), (1416082500,101427898071392,0), (1416622415,23342710592056,1), 
  (1422235715,16937149430056,1), (1439585915,31531638213931,0), (1462549415,39720565835806,0), (1463710500,84443455596392,0), (1484973000,58845474437642,0), (1486674000,112285809510767,1), 
  (1492627500,110162754201392,0), (1495718915,93585511970806,1), (1499291015,78044747106181,1), (1501983000,88810883661392,0), (1508476415,56098421079556,0), (1515591000,11895622738892,1), 
  (1517292000,65335957812017,0), (1517661815,34152095052931,1), (1523245500,63212902502642,0), (1531439915,64287348701431,0), (1532601000,41861031962642,1), (1538554500,39737976653267,1), 
  (1540255500,93178311726392,0), (1547910000,18386106113267,1), (1554403415,72476276323306,0), (1555564500,69703385877017,1), (1563219000,121020665640767,0), (1570873500,46228460027642,0), 
  (1577366915,80665203945181,0), (1578528000,97545739791392,0), (1591145015,110800457593681,0), (1593837000,74070813942017,0), (1600330415,88854131567056,0), (1609146000,50595888092642,1), 
  (1614108515,118989385215556,1), (1628907215,90637498026931,1), (1632479315,75096733162306,0), (1637072015,1068827460556,0), (1646257415,105231986810806,0), (1651870715,98826425648806,0), 
  (1678406315,91474588406056,1), (1682999015,17446682704306,0), (1705962515,25635610326181,1), (1720761215,123393208514431,0), (1743724715,5472650759431,1), (1751889515,42013465569931,0), 
  (1752880500,89417470892642,1), (1766688215,13661578381306,0), (1768189500,65942545043267,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 696059810696051, [
  (3091415,1528753305301168,1), (13608000,1391087460262301,0), (16669800,368344993140926,1), (23163215,461050592599543,0), (30618000,1187941396516676,0), (44226000,1882969046082926,0), 
  (45927000,361951563723551,0), (58203815,704619629435668,1), (64327415,851256026718043,0), (65658600,1155355530453926,1), (84399215,1927414565423293,1), (94945415,1584438013129918,1), 
  (126894600,2139118702095176,1), (142203600,1313128869302051,1), (203439600,153030789536426,0), (212994815,719056405539418,0), (268107215,2038783981080793,0), (320157815,69401480870668,1), 
  (324580415,1723649782701793,1), (335466815,1507923099780043,0), (366084815,97243834785043,0), (416434415,1779334490530543,0), (477670415,1101837211947418,1), (488556815,886110529025668,0), 
  (503496000,685747827764801,1), (503865815,180770896528168,1), (509989415,327407293810543,0), (564732000,1669510999406051,0), (569524415,1157521919776168,0), (571225415,1793771266634293,1), 
  (601473600,115907650983926,1), (610659000,1335402752433551,1), (625968000,509412919640426,1), (630760415,480024641193043,0), (632461415,1116273988051168,1), (641277000,1827284338254176,0), 
  (644708615,1409546782615918,0), (647400600,1925660655418301,1), (656586000,1001294505461051,1), (656955815,1702819577180668,0), (662709600,1099670822625176,1), (668833200,1198047139789301,1), 
  (673596000,798148441715426,1), (684142200,372057306996176,1), (693327600,1591552408445801,0), (693697415,438776709468043,0), (710337600,1388406344700176,1), (712068215,878685901315168,1), 
  (716490815,389072951739418,1), (718191815,1025322298597543,1), (719523000,464040194742926,1), (742686215,1611867887727043,0), (745378200,1355820478637426,1), (754933415,1905140682291793,1), 
  (775996200,1847702064458051,0), (785181600,923335914500801,1), (796068000,621813533591051,0), (800490600,97346081707676,1), (810045815,1081007006426293,0), (811377000,1939684952204801,1), 
  (814468415,591394056850543,0), (816169415,1227643403708668,0), (831478415,522303771211168,1), (841995000,287705286618551,1), (846417600,1907099086142051,1), (848118600,386081603782676,0), 
  (863427600,1703953022396426,1), (865158215,256873330560793,1), (877405415,550146125125543,0), (889652615,843418919690293,0), (903231000,1271468458259801,1), (909354600,1369844775423926,0), 
  (924663600,543854942630801,1), (926394215,1723237303384543,1), (953950415,1311170465451793,0), (955281600,1035736528451426,1), (992052815,556127075225668,0), (1015186415,633673186868668,0), 
  (1022670815,1289309061637543,0), (1037979815,583969429140043,0), (1064175215,1806764365127668,1), (1099215815,2050333401963793,1), (1114524815,1344993769466293,0), (1145142815,2078175755878168,0), 
  (1146474000,295954872963551,0), (1156029215,1862449072956418,0), (1161783000,1613826291577301,1), (1177092000,787836458784176,1), (1206378815,1400678477295043,1), (1244451600,1869975947589551,1), 
  (1268946000,119619964839176,1), (1275069600,217996282003301,0), (1282923815,17841566214418,0), (1284624815,654090913072543,1), (1311811200,808254184988051,0), (1313541815,751023552626293,0), 
  (1314873000,1929372969273551,0), (1330182000,1103383136480426,0), (1331883000,1726226905527926,1), (1336305600,1201759453644551,1), (1344159815,1484205539038168,0), (1350283415,1630841936320543,0), 
  (1370355215,563139223618918,1), (1373047200,1792017356629301,1), (1376478815,709775620901293,0), (1379170800,1890393673793426,0), (1382232600,867651206672051,1), (1383933600,1490494975719551,0), 
  (1388356200,966027523836176,0), (1397541600,41661373878926,1), (1403665200,140037691043051,0), (1407096815,1442957607313168,1), (1412850600,1359532792492676,1), (1425467615,1882866799160293,0), 
  (1428159600,533542959699551,1), (1436013815,1539890246866918,0), (1439046000,232020578789801,1), (1442137415,1686526644149293,1), (1449592200,1949790695477426,0), (1468332815,765460328730043,0), 
  (1475787600,822278481774551,0), (1480210200,297811029891176,1), (1484973000,2041773583224176,0), (1489395600,1517306131340801,0), (1501642800,1714058765669051,0), (1506405600,1314160067595176,0), 
  (1530900000,1707665336251676,1), (1537023600,1806041653415801,1), (1546209000,881675503458551,1), (1552332600,980051820622676,1), (1593496800,1045842271724051,0), (1595227415,1064714073394918,1), 
  (1610536415,359374440897418,0), (1624114800,1537723857544676,1), (1625845415,1797896059806793,0), (1652040815,876829744387543,0), (1667349815,171490111890043,1), (1670411615,1316738936234668,0), 
  (1682658815,1610011730799418,1), (1687081415,1120398781223668,1), (1702390415,415059148726168,1), (1763626415,1881423121549918,0), (1774512815,1665696438628168,0), (1789452000,2050023169569176,0), 
  (1795945415,1106993203413043,0), (1809553415,1909265475464293,1), (1850688000,889925089803551,0), (1854119615,1428108351892168,1), (1881306000,1381806675624176,0), (1887429600,1480182992788301,0), 
  (1915355615,750611073309043,0), (1918417415,1895859897653668,1), (1928934000,1670542197699176,0), (1970098200,1736332648800551,0), (1974861000,1336433950726676,0), (1976221800,1834708965964676,1), 
  (1979283600,811966498843301,0), (1998024215,1658271810917668,0), (2005479000,1828315536547301,0), (2010271415,1951544605482418,1), (2016025200,1402224401828051,0), (2026911600,1100702020918301,1), 
  (2040889415,540865340487418,0), (2046643200,1894105987648676,1), (2051406000,1494207289574801,0), (2055828600,969739837691426,0), (2063682815,491161582758793,1), (2068075800,1166492472019676,0), 
  (2071507415,1274047326899293,1), (2082024000,1986088875395426,0), (2086446600,1461621423512051,0), (2092570200,1559997740676176,0), (2102125415,2007229313311168,0), (2118765600,432485526973301,0), 
  (2120496215,303277253751418,1), (2123188200,2051879326496801,0), (2132373600,1127513176539551,0), (2144620800,1324265810867801,0), (2149383600,924367112793926,0), (2151114215,1036459240163293,0), 
  (2173878000,1317872381450426,0), (2175238800,1816147396688426,0), (2175608615,1623004829292793,0), (2181732215,1769641226575168,0), (2215042200,1383662832551801,0), (2236844615,945507550709668,1), 
  (2247390815,602530998416293,1), (2267092800,1147930902743426,0), (2273586215,1825325934403918,0), (2308626815,2068894971240043,0), (2323935815,1363555338742543,0), (2334822215,1147828655820793,0), 
  (2369862815,1391397692656918,1), (2400480815,2124579679068793,1), (2411367215,1908852996147043,0), (2561025600,1582271623807676,0), (2570580815,1433676822675043,1), (2571912000,1280749242897926,1), 
  (2613076200,1346539693999301,0), (2617839000,946640995925426,1), (2619569615,462906749527168,1), (2631816815,756179544091918,0), (2639271600,219027480296426,0), (2648457000,1438522581746051,1), 
  (2659003200,1012431447026801,0), (2666857415,999748580928043,0), (2669889600,710909066117051,0), (2753919000,1465333737367301,0), (2754288815,1545046238332543,0), (2756980800,442591270245926,0), 
  (2760412415,1691682635614918,1), (2761743600,42692572172051,0), (2766166200,1662086371695551,0), (2769228000,639343904574176,1), (2777052600,1360563990785801,1), (2791030415,281003370619918,1), 
  (2792361600,534574157992676,1), (2803277615,574276165184668,1), (2838288600,200465911020176,0), (2846142815,1600730946161293,1), (2876391000,1288998829242926,0), (2876760815,190051681166293,1), 
  (2879452800,266256362121551,0), (2881183415,1844299982997418,1), (2891700000,463008996449801,0), (2907009000,1780880415063551,1), (2907378815,923233667578168,1), (2937627000,128900749477301,0), 
  (2937996815,1656415653990043,0), (2956367615,2096324845837168,1), (2973037415,1899984690826168,1), (3005356415,1125554772689293,1), (3017603615,1418827567254043,1), (3035974415,1858736759101168,0), 
  (3060468815,301421096823793,1), (3064891415,1955669398654918,0), (3066592415,448057494106168,0), (3081901415,1886579113015543,0), (3095509415,544990133659918,1), (3112519415,475899848020543,0), 
  (3127828415,1914421466929918,0), (3143137415,1209081834432418,0), (3201311615,1530196982911543,0), (3282249600,1973095776902051,1), (3286672200,1448628325018676,0), (3314598215,1027178455525168,0), 
  (3326845415,1320451250089918,1), (3349638815,1270747492361293,0), (3396897000,1075540782566051,1), (3406452215,1082863163353918,1), (3418699415,1376135957918668,0), (3427515000,1567422368386676,1), 
  (3449317415,2109317944330543,1), (3458133000,2059303954207301,0), (3467688215,405365884770793,0), (3488751000,407324288621051,0), (3519369000,899205874441676,1), (3522430800,2020324658727176,0), 
  (3533346815,1382116908018793,1), (3536379000,696059810696051,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (3091415,497643852894143,1), (6153215,761218136616893,0), (6493415,1266917779565393,0), (21802415,440927946772268,1), (33709415,989525438714768,0), (43235015,142086681424643,1), 
  (46296815,405660965147393,0), (49018415,163535605921643,0), (58544015,1459958100038393,0), (119780015,299860020272768,1), (128965415,1090582871441018,0), (143934215,1902754647106268,1), 
  (144274415,264593038647893,1), (147336215,528167322370643,0), (150398015,791741606093393,0), (159243215,1076764814313143,0), (159583415,1582464457261643,1), (168768815,229326057023018,1), 
  (190201415,2074346043082268,1), (205170215,742656567340643,1), (208572215,1511930494011893,0), (220479215,2060527985954393,0), (223881215,685940661218768,1), (251097215,408548320368143,0), 
  (260622815,1704970814484893,0), (285117215,1669703832860018,0), (291240815,52991148898643,1), (643347815,349976257318643,1), (649471415,877124824764143,0), (676687415,599732483913518,1), 
  (679749215,863306767636268,1), (680089415,1369006410584768,0), (683151215,1632580694307518,0), (686213015,1896154978030268,1), (710707415,1860887996405393,0), (722614415,265624236941018,1), 
  (729078215,1298472447335018,1), (735201815,1825621014780518,0), (741325415,208908330819143,0), (744387215,472482614541893,1), (747449015,736056898264643,0), (762758015,2053928316878393,1), 
  (771603215,195090273691268,0), (771943415,700789916639768,0), (775005215,964364200362518,0), (778067015,1227938484085268,1), (799159415,423397575789143,0), (802221215,686971859511893,0), 
  (802561415,1192671502460393,0), (811746815,1983394353628643,1), (814468415,1741268994402893,1), (823994015,893830237112768,1), (832839215,1178853445332518,0), (833179415,1684553088281018,0), 
  (842364815,331414688042393,0), (845086415,89289328816643,0), (848148215,352863612539393,0), (854612015,1385711822933393,0), (866859215,296147706417518,0), (882168215,1614019125031268,1), 
  (906322415,1073052500457893,1), (928095215,1279910878058768,0), (934218815,1807059445504268,1), (1292449415,487331869962893,0), (1322727215,473513812835018,1), (1326129215,1242787739506268,1), 
  (1334974415,1527810947726018,1), (1344500015,680372190435893,0), (1353685415,1471095041604143,0), (1356747215,1734669325326893,1), (1390427015,346263943463393,1), (1399612415,1136986794631643,1), 
  (1414581215,1949158570296893,1), (1414921415,310996961838518,0), (1417983215,574571245561268,1), (1421045015,838145529284018,0), (1424106815,1101719813006768,0), (1430230415,1628868380452268,1), 
  (1442137415,33604620987893,1), (1445199215,297178904710643,0), (1445539415,802878547659143,0), (1463910215,240462998588768,0), (1466972015,504037282311518,0), (1479219215,1558334417202518,0), 
  (1488064415,1843357625422268,0), (1494528215,732344584409393,1), (1497590015,995918868132143,1), (1509837215,2050216003023143,0), (1533991415,1509249378449768,1), (1546578815,925384904882393,0), 
  (1549300415,683259545656643,0), (1571073215,890117923257518,1), (1589444015,327702374187143,0), (1932025415,1472126239897268,0), (1935087215,1735700523620018,1), (1935427415,97538915161643,0), 
  (1950736415,1415410333775393,0), (1965705215,83720858033768,0), (1966045415,589420500982268,0), (1969107215,852994784705018,1), (1977952415,1138017992924768,1), (1987478015,290579235634643,1), 
  (2008570415,1629899578745393,1), (2033405015,2100332240069018,0), (2054497415,1295791331772893,1), (2057559215,1559365615495643,1), (2057899415,2065065258444143,1), (2060961215,184778290760018,1), 
  (2072868215,733375782702518,1), (2085115415,1787672917593518,1), (2088177215,2051247201316268,0), (2103826415,1730957011471643,1), (2119135415,904967178678518,0), (2134104215,1717138954343768,0), 
  (2137506215,342551629608143,0), (2140568015,606125913330893,0), (2168124215,834433215428768,1), (2176969415,1119456423648518,0), (2189556815,535591950081143,1), (2214051215,500324968456268,1), 
  (2220174815,1027473535901768,1), (2575003415,1082333285096018,0), (2578065215,1345907568818768,0), (2578405415,1851607211767268,0), (2620930415,748225038123518,0), (2639641415,691509132001643,0), 
  (2642703215,955083415724393,1), (2651548415,1240106623944143,0), (2661074015,392667866654018,0), (2670259415,1183390717822268,1), (3536379000,1,1)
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

private def list22_0 : List ℕ := [954, 1899, 2004, 6729, 10404, 13344, 14289, 15129, 18069, 36969, 39804, 44424, 44529, 45474, 46419, 49149, 49254, 52089, 58704, 63324, 64374, 68049, 69099, 77499, 80439, 87999, 89889, 198564, 200454, 208854, 209799, 209904, 210849, 211794, 219354, 223029, 225024, 226914, 228804, 229749]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,0,55),(14,0,4),(4,0,4),(12,0,2),(16,0,2),(11,0,3),(5,0,5),(6,0,3),(7,0,1),(8,0,2),(17,0,3),(18,0,1),(9,0,3),(10,0,4),(13,0,1),(15,0,7),(19,0,1),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,64,29),(14,88,94),(4,42,51),(12,89,92),(16,34,36),(11,13,18),(5,247,258),(6,251,255),(7,174,175),(8,135,137),(17,196,199),(18,185,187),(9,38,47),(10,79,89),(13,230,231),(15,38,54),(19,47,49),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,63,43),(14,8,14),(4,3,11),(12,194,195),(16,148,150),(11,109,114),(5,193,202),(6,33,40),(7,51,55),(8,14,17),(17,5,7),(18,149,151),(9,68,77),(10,63,68),(13,41,43),(15,217,227),(19,208,211),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,21,55),(14,112,141),(4,12,32),(12,190,196),(16,57,61),(11,166,181),(5,147,181),(6,241,5),(7,158,168),(8,192,199),(17,9,18),(18,152,156),(9,240,33),(10,220,2),(13,213,216),(15,115,156),(19,214,216),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,21),(3,60,11),(14,56,96),(4,15,54),(12,205,8),(16,75,81),(11,128,151),(5,173,213),(6,117,161),(7,212,224),(8,117,131),(17,17,24),(18,2,10),(9,107,139),(10,69,110),(13,99,110),(15,46,124),(19,5,9),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,33,18),(14,75,125),(4,94,135),(12,140,161),(16,42,46),(11,241,14),(5,85,141),(6,135,198),(7,106,123),(8,150,164),(17,137,148),(18,61,69),(9,1,57),(10,55,101),(13,115,124),(15,51,148),(19,42,48),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,25,62),(14,156,55),(4,132,180),(12,15,33),(16,73,79),(11,256,28),(5,75,138),(6,120,186),(7,28,46),(8,39,60),(17,93,99),(18,21,26),(9,42,97),(10,131,186),(13,94,105),(15,82,173),(19,106,114),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,20,23),(14,5,63),(4,24,73),(12,202,12),(16,235,242),(11,185,211),(5,128,190),(6,52,116),(7,68,88),(8,52,73),(17,20,28),(18,4,14),(9,45,101),(10,226,50),(13,31,42),(15,193,25),(19,7,12),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,64,29),(14,23,94),(4,103,162),(12,137,165),(16,195,205),(11,41,93),(5,36,118),(6,69,143),(7,211,236),(8,89,111),(17,145,157),(18,63,76),(9,174,8),(10,205,40),(13,40,55),(15,198,55),(19,44,52),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,21),(3,39,11),(14,135,117),(4,129,61),(12,124,178),(16,106,126),(11,15,110),(5,115,12),(6,63,234),(7,136,194),(8,71,120),(17,160,187),(18,67,84),(9,142,59),(10,103,10),(13,238,21),(15,257,241),(19,53,68),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,11),(3,16,4),(14,69,67),(4,65,185),(12,177,1),(16,199,219),(11,51,153),(5,87,251),(6,24,200),(7,151,204),(8,224,32),(17,37,55),(18,162,181),(9,15,170),(10,100,18),(13,201,225),(15,105,100),(19,221,232),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,11),(3,46,4),(14,97,111),(4,108,58),(12,67,111),(16,4,21),(11,20,130),(5,97,28),(6,157,90),(7,125,193),(8,35,97),(17,225,2),(18,191,218),(9,149,96),(10,36,209),(13,74,100),(15,72,102),(19,66,77),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,45,18),(14,20,36),(4,72,18),(12,172,5),(16,119,137),(11,119,213),(5,37,229),(6,227,144),(7,7,66),(8,157,217),(17,42,63),(18,164,183),(9,182,119),(10,17,192),(13,129,162),(15,239,259),(19,225,234),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,35,62),(14,103,124),(4,110,64),(12,41,94),(16,151,166),(11,129,234),(5,30,224),(6,213,139),(7,179,238),(8,49,107),(17,226,6),(18,119,137),(9,218,157),(10,95,37),(13,114,149),(15,4,47),(19,10,16),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,27,36),(14,31,53),(4,147,102),(12,120,182),(16,176,200),(11,141,242),(5,19,218),(6,194,127),(7,96,162),(8,177,242),(17,171,201),(18,73,92),(9,20,198),(10,175,118),(13,93,130),(15,41,83),(19,55,74),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,3,18),(14,47,81),(4,114,82),(12,65,113),(16,164,182),(11,88,194),(5,52,1),(6,92,42),(7,231,48),(8,215,36),(17,230,14),(18,193,222),(9,95,50),(10,188,145),(13,242,33),(15,215,1),(19,67,79),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,2,29),(14,126,2),(4,80,43),(12,170,7),(16,32,51),(11,173,23),(5,246,204),(6,148,101),(7,109,183),(8,96,158),(17,47,66),(18,166,186),(9,116,80),(10,172,127),(13,56,85),(15,143,191),(19,226,237),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,49,23),(14,62,108),(4,6,168),(12,199,58),(16,132,154),(11,206,75),(5,225,189),(6,109,74),(7,124,201),(8,3,78),(17,112,138),(18,27,40),(9,223,188),(10,169,136),(13,7,47),(15,220,30),(19,125,138),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,61,55),(14,24,95),(4,91,86),(12,162,16),(16,110,135),(11,22,169),(5,163,151),(6,18,13),(7,71,154),(8,202,38),(17,51,76),(18,169,189),(9,227,217),(10,242,233),(13,160,197),(15,170,14),(19,228,241),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,21,55),(14,50,141),(4,133,144),(12,55,122),(16,156,178),(11,257,154),(5,178,186),(6,153,166),(7,50,139),(8,16,104),(17,237,32),(18,198,226),(9,125,134),(10,174,184),(13,30,73),(15,150,15),(19,72,83),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,13,43),(14,57,149),(4,136,149),(12,30,102),(16,52,85),(11,99,250),(5,106,127),(6,204,224),(7,99,197),(8,29,116),(17,239,34),(18,123,145),(9,192,207),(10,235,7),(13,71,113),(15,87,234),(19,13,20),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,1),(3,52,69),(14,155,106),(4,143,166),(12,52,123),(16,70,103),(11,55,216),(5,132,162),(6,86,119),(7,155,245),(8,195,42),(17,242,38),(18,201,227),(9,66,98),(10,87,117),(13,204,2),(15,18,202),(19,73,84),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,41,55),(14,6,115),(4,145,171),(12,25,104),(16,213,247),(11,162,64),(5,60,94),(6,129,168),(7,207,54),(8,208,56),(17,243,41),(18,125,147),(9,123,158),(10,151,182),(13,237,45),(15,229,162),(19,14,21),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,38,23),(14,54,44),(4,161,22),(12,47,128),(16,147,175),(11,175,100),(5,33,108),(6,225,27),(7,114,223),(8,68,163),(17,8,50),(18,204,3),(9,169,239),(10,160,225),(13,60,111),(15,62,34),(19,76,89),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,14,29),(14,71,68),(4,55,111),(12,188,75),(16,111,145),(11,34,228),(5,208,31),(6,245,54),(7,16,122),(8,102,206),(17,134,185),(18,31,64),(9,69,138),(10,138,216),(13,70,125),(15,69,67),(19,131,148),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,19,36),(14,114,146),(4,175,74),(12,14,112),(16,124,160),(11,131,84),(5,135,243),(6,125,253),(7,130,3),(8,186,67),(17,21,62),(18,129,165),(9,105,209),(10,53,159),(13,200,9),(15,39,92),(19,15,24),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,0,55),(14,128,4),(4,68,157),(12,185,80),(16,179,224),(11,161,113),(5,120,238),(6,96,237),(7,221,95),(8,213,93),(17,144,200),(18,32,74),(9,171,51),(10,207,83),(13,172,226),(15,108,164),(19,134,151),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,1),(3,40,69),(14,52,41),(4,48,95),(12,115,135),(16,188,40),(11,196,160),(5,93,168),(6,130,212),(7,164,191),(8,165,190),(17,231,82),(18,51,139),(9,89,141),(10,168,232),(13,224,116),(15,122,94),(19,156,201),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,24,18),(14,64,58),(4,120,181),(12,81,98),(16,11,105),(11,223,183),(5,77,155),(6,103,188),(7,7,34),(8,191,217),(17,116,224),(18,196,43),(9,148,225),(10,85,161),(13,198,84),(15,172,168),(19,249,27),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,21,55),(14,112,141),(4,133,32),(12,96,122),(16,183,39),(11,239,215),(5,53,169),(6,192,43),(7,169,203),(8,50,88),(17,121,235),(18,35,134),(9,191,62),(10,94,201),(13,12,159),(15,249,40),(19,43,102),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,14,29),(14,42,68),(4,176,77),(12,183,207),(16,220,68),(11,252,235),(5,43,165),(6,176,34),(7,87,126),(8,181,221),(17,86,182),(18,229,86),(9,230,100),(10,173,48),(13,240,147),(15,22,79),(19,108,167),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,13,43),(14,118,149),(4,136,35),(12,76,102),(16,89,177),(11,85,62),(5,240,104),(6,246,91),(7,216,10),(8,64,101),(17,122,236),(18,199,50),(9,24,126),(10,157,24),(13,54,195),(15,204,246),(19,252,30),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,3,18),(14,47,81),(4,178,82),(12,157,189),(16,123,211),(11,96,79),(5,234,98),(6,229,84),(7,141,182),(8,194,232),(17,87,184),(18,148,15),(9,56,165),(10,234,108),(13,39,182),(15,232,24),(19,31,94),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,66,62),(14,133,10),(4,28,118),(12,29,66),(16,153,1),(11,107,95),(5,226,91),(6,216,75),(7,61,100),(8,86,126),(17,54,119),(18,107,195),(9,94,202),(10,71,191),(13,23,168),(15,253,71),(19,95,158),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,1),(3,72,69),(14,17,86),(4,154,83),(12,69,106),(16,162,14),(11,193,197),(5,150,54),(6,98,6),(7,184,230),(8,170,227),(17,128,4),(18,203,58),(9,122,39),(10,224,134),(13,158,57),(15,236,97),(19,254,35),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,38,23),(14,116,44),(4,161,97),(12,87,128),(16,171,35),(11,163,170),(5,179,89),(6,259,167),(7,234,39),(8,100,152),(17,132,11),(18,38,140),(9,235,153),(10,76,241),(13,44,193),(15,183,57),(19,51,118),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,21,55),(14,50,141),(4,12,144),(12,144,196),(16,114,208),(11,2,19),(5,96,20),(6,21,215),(7,207,20),(8,241,56),(17,91,205),(18,152,23),(9,99,33),(10,220,150),(13,67,216),(15,163,43),(19,38,105),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,11),(3,5,4),(14,60,157),(4,88,41),(12,101,158),(16,167,30),(11,27,49),(5,79,11),(6,1,189),(7,49,108),(8,22,85),(17,13,94),(18,59,159),(9,160,104),(10,137,73),(13,37,191),(15,216,127),(19,168,218),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,59,23),(14,73,19),(4,167,121),(12,63,110),(16,237,97),(11,53,83),(5,61,256),(6,240,169),(7,145,205),(8,45,106),(17,136,25),(18,206,65),(9,233,179),(10,57,240),(13,6,166),(15,5,187),(19,256,46),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,1),(3,52,69),(14,155,106),(4,17,166),(12,142,197),(16,22,131),(11,70,98),(5,50,249),(6,223,156),(7,63,128),(8,173,239),(17,92,211),(18,153,25),(9,36,216),(10,135,82),(13,236,154),(15,44,222),(19,41,112),(20,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [230694, 235419, 238149, 238254, 239199, 240144, 246654, 247599, 247704, 250539, 251379, 254319, 257049, 257154, 259989, 260829, 261774, 263769, 267549, 272274, 279729, 286449, 288339, 398904, 408249, 409299, 412029, 414969, 417804, 418749, 429144, 431979, 436599, 436704, 437649, 438594, 439539, 441429, 445104, 446049]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,42,43),(14,85,38),(4,59,20),(12,18,79),(16,54,161),(11,81,112),(5,41,241),(6,208,146),(7,233,53),(8,70,134),(17,68,147),(18,112,213),(9,64,19),(10,213,166),(13,223,138),(15,77,248),(19,104,175),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,0,55),(14,34,4),(4,68,44),(12,13,80),(16,215,77),(11,142,178),(5,248,222),(6,134,102),(7,90,166),(8,244,76),(17,70,155),(18,114,217),(9,237,204),(10,128,97),(13,157,66),(15,221,178),(19,109,180),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,48,36),(14,49,32),(4,31,16),(12,168,17),(16,196,60),(11,91,132),(5,26,6),(6,36,20),(7,222,52),(8,33,110),(17,97,217),(18,5,106),(9,71,54),(10,142,126),(13,58,215),(15,145,114),(19,121,187),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,15),(3,47,50),(14,130,109),(4,182,169),(12,59,116),(16,66,168),(11,174,217),(5,228,210),(6,93,76),(7,104,186),(8,155,231),(17,146,33),(18,209,77),(9,102,90),(10,124,105),(13,109,26),(15,49,11),(19,257,54),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,38,23),(14,54,44),(4,33,22),(12,134,200),(16,101,204),(11,186,236),(5,216,203),(6,82,65),(7,25,103),(8,47,123),(17,98,219),(18,157,28),(9,130,118),(10,203,189),(13,91,8),(15,81,59),(19,45,120),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,1),(3,30,69),(14,140,131),(4,75,67),(12,9,83),(16,134,240),(11,189,243),(5,209,196),(6,67,55),(7,200,27),(8,175,13),(17,73,159),(18,115,220),(9,168,156),(10,46,34),(13,80,239),(15,118,101),(19,111,184),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,45,18),(14,20,36),(4,8,18),(12,78,147),(16,244,113),(11,187,255),(5,200,220),(6,179,202),(7,19,102),(8,11,103),(17,153,43),(18,47,154),(9,136,155),(10,133,149),(13,173,89),(15,152,169),(19,57,132),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,35,62),(14,103,124),(4,49,64),(12,160,21),(16,31,140),(11,198,4),(5,191,214),(6,163,190),(7,192,26),(8,149,234),(17,103,228),(18,9,113),(9,175,196),(10,210,229),(13,164,76),(15,171,199),(19,126,190),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,11),(3,34,4),(14,26,46),(4,10,25),(12,50,121),(16,142,8),(11,24,101),(5,136,158),(6,233,254),(7,64,157),(8,25,114),(17,156,46),(18,212,82),(9,203,228),(10,193,214),(13,209,135),(15,88,129),(19,2,62),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,1),(3,10,69),(14,120,150),(4,123,151),(12,90,176),(16,239,109),(11,68,146),(5,107,142),(6,184,226),(7,75,177),(8,180,31),(17,31,114),(18,66,178),(9,75,106),(10,190,223),(13,169,86),(15,174,226),(19,178,230),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,2,29),(14,126,2),(4,14,43),(12,74,152),(16,159,25),(11,244,71),(5,157,194),(6,111,147),(7,120,215),(8,189,40),(17,158,49),(18,48,160),(9,82,111),(10,51,81),(13,95,25),(15,19,85),(19,60,135),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,48,36),(14,145,32),(4,93,128),(12,209,88),(16,127,236),(11,116,191),(5,72,125),(6,126,180),(7,18,112),(8,230,84),(17,80,183),(18,116,225),(9,208,22),(10,25,70),(13,108,35),(15,26,116),(19,119,189),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,24,18),(14,1,58),(4,63,106),(12,153,28),(16,107,223),(11,57,156),(5,102,166),(6,30,94),(7,149,2),(8,15,119),(17,106,240),(18,12,118),(9,48,103),(10,44,96),(13,10,188),(15,203,32),(19,128,193),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,22,29),(14,82,139),(4,23,71),(12,45,126),(16,217,90),(11,148,238),(5,42,105),(6,87,150),(7,29,131),(8,138,238),(17,163,53),(18,214,85),(9,79,128),(10,23,78),(13,64,235),(15,130,211),(19,6,69),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,70,23),(14,18,90),(4,139,7),(12,85,180),(16,69,181),(11,182,16),(5,14,88),(6,46,121),(7,40,150),(8,54,153),(17,40,127),(18,70,182),(9,178,9),(10,19,88),(13,22,199),(15,209,63),(19,182,233),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,61,55),(14,24,95),(4,29,86),(12,68,159),(16,233,108),(11,108,207),(5,65,143),(6,252,56),(7,81,199),(8,62,162),(17,167,60),(18,49,168),(9,180,17),(10,114,187),(13,202,134),(15,65,181),(19,64,140),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,53,29),(14,107,25),(4,70,125),(12,148,32),(16,19,138),(11,123,218),(5,57,139),(6,239,45),(7,6,111),(8,193,58),(17,107,245),(18,13,121),(9,215,55),(10,196,33),(13,186,118),(15,96,212),(19,130,194),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,35,62),(14,43,124),(4,110,174),(12,204,94),(16,193,72),(11,227,80),(5,235,71),(6,2,85),(7,225,89),(8,99,204),(17,84,198),(18,119,228),(9,85,157),(10,95,179),(13,208,149),(15,70,201),(19,122,192),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,2,29),(14,61,2),(4,80,155),(12,118,7),(16,82,197),(11,9,134),(5,198,47),(6,209,47),(7,161,33),(8,141,9),(17,108,15),(18,166,37),(9,212,80),(10,172,30),(13,156,85),(15,185,89),(19,56,136),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,31,43),(14,11,129),(4,85,177),(12,114,11),(16,241,121),(11,77,199),(5,152,24),(6,136,8),(7,21,144),(8,80,197),(17,115,23),(18,167,42),(9,144,35),(10,86,204),(13,79,16),(15,73,252),(19,58,139),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,37,36),(14,137,121),(4,60,173),(12,56,173),(16,139,18),(11,82,225),(5,140,38),(6,247,132),(7,13,143),(8,43,168),(17,186,77),(18,54,180),(9,150,67),(10,16,163),(13,163,97),(15,141,120),(19,71,146),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,21),(3,51,11),(14,16,30),(4,107,56),(12,107,20),(16,230,117),(11,246,157),(5,15,205),(6,203,122),(7,84,227),(8,124,19),(17,126,39),(18,172,53),(9,187,120),(10,67,1),(13,106,59),(15,244,6),(19,65,143),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,32,29),(14,27,48),(4,184,137),(12,71,193),(16,49,174),(11,6,180),(5,252,192),(6,171,104),(7,180,72),(8,147,46),(17,59,170),(18,78,200),(9,25,199),(10,227,171),(13,77,28),(15,53,93),(19,188,243),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,56,62),(14,122,101),(4,57,164),(12,179,208),(16,128,55),(11,87,251),(5,217,109),(6,177,66),(7,209,14),(8,128,167),(17,35,204),(18,11,179),(9,241,132),(10,106,3),(13,104,133),(15,134,95),(19,25,145),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,11),(3,46,4),(14,97,111),(4,108,58),(12,67,111),(16,87,21),(11,117,38),(5,185,119),(6,256,178),(7,41,101),(8,118,171),(17,225,150),(18,33,218),(9,83,13),(10,195,132),(13,161,185),(15,237,255),(19,162,248),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,35,62),(14,103,124),(4,110,64),(12,41,94),(16,228,166),(11,208,147),(5,121,51),(6,28,238),(7,92,156),(8,129,185),(17,226,152),(18,192,137),(9,135,88),(10,15,197),(13,196,221),(15,189,219),(19,90,197),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,13,43),(14,118,149),(4,79,35),(12,187,34),(16,212,155),(11,164,102),(5,146,92),(6,201,140),(7,226,42),(8,160,228),(17,44,216),(18,87,29),(9,211,163),(10,29,222),(13,92,131),(15,107,159),(19,99,206),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,15),(3,57,50),(14,138,21),(4,156,122),(12,117,184),(16,170,122),(11,17,231),(5,62,18),(6,220,170),(7,119,198),(8,196,21),(17,176,105),(18,146,95),(9,109,76),(10,6,212),(13,103,148),(15,113,175),(19,154,246),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,31,43),(14,77,129),(4,85,66),(12,166,11),(16,27,214),(11,54,5),(5,32,4),(6,172,141),(7,135,208),(8,108,178),(17,48,223),(18,16,188),(9,210,183),(10,5,221),(13,63,96),(15,192,10),(19,28,152),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,24,18),(14,1,58),(4,120,106),(12,35,98),(16,58,3),(11,72,21),(5,25,254),(6,155,133),(7,57,129),(8,240,74),(17,234,169),(18,196,143),(9,10,225),(10,85,62),(13,50,84),(15,223,56),(19,92,202),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,3,18),(14,142,81),(4,178,2),(12,109,189),(16,165,118),(11,190,179),(5,184,199),(6,14,29),(7,196,31),(8,243,91),(17,189,118),(18,148,104),(9,145,165),(10,234,11),(13,141,182),(15,20,188),(19,161,250),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,21),(3,51,11),(14,80,30),(4,107,127),(12,155,20),(16,16,210),(11,233,219),(5,153,187),(6,244,9),(7,202,45),(8,154,1),(17,57,241),(18,17,197),(9,16,49),(10,228,20),(13,87,145),(15,126,28),(19,32,160),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,21),(3,9,11),(14,104,76),(4,152,186),(12,48,127),(16,65,15),(11,200,201),(5,170,219),(6,107,158),(7,181,30),(8,211,69),(17,246,194),(18,36,230),(9,151,201),(10,164,211),(13,212,13),(15,90,29),(19,174,259),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,8,23),(14,28,151),(4,113,153),(12,151,23),(16,173,133),(11,25,26),(5,110,164),(6,164,228),(7,60,159),(8,94,183),(17,61,247),(18,18,202),(9,184,236),(10,147,194),(13,20,72),(15,251,210),(19,33,163),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,1),(3,72,69),(14,110,86),(4,154,5),(12,22,106),(16,209,163),(11,37,40),(5,99,156),(6,151,217),(7,228,78),(8,225,81),(17,1,195),(18,203,150),(9,220,39),(10,224,39),(13,3,57),(15,27,242),(19,100,209),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,63,43),(14,40,14),(4,3,52),(12,105,195),(16,243,190),(11,50,59),(5,90,148),(6,138,205),(7,152,5),(8,112,216),(17,197,130),(18,149,111),(9,23,77),(10,63,119),(13,232,43),(15,66,12),(19,164,255),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,54,18),(14,123,102),(4,45,89),(12,192,72),(16,29,227),(11,69,76),(5,83,144),(6,123,193),(7,70,178),(8,245,105),(17,129,89),(18,110,60),(9,53,113),(10,143,202),(13,219,27),(15,98,60),(19,210,37),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,37,36),(14,137,121),(4,119,173),(12,146,26),(16,96,47),(11,94,103),(5,64,137),(6,95,173),(7,167,24),(8,24,130),(17,64,12),(18,19,207),(9,117,185),(10,60,129),(13,194,241),(15,160,138),(19,36,169),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,6,62),(14,78,79),(4,124,1),(12,174,54),(16,115,64),(11,44,73),(5,86,177),(6,258,78),(7,218,77),(8,188,55),(17,65,19),(18,96,46),(9,231,74),(10,155,236),(13,82,143),(15,99,103),(19,117,224),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,68,36),(14,3,9),(4,165,47),(12,44,132),(16,141,99),(11,60,86),(5,76,172),(6,248,68),(7,142,4),(8,83,187),(17,16,207),(18,39,8),(9,31,110),(10,231,77),(13,69,128),(15,132,140),(19,179,8),(20,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [446154, 451824, 452769, 456549, 459279, 461274, 462219, 465999, 473454, 477339, 478179, 484899, 490569, 596304, 597249, 597354, 602079, 606699, 606804, 607749, 610479, 613419, 619929, 627594, 634104, 635049, 635154, 636099, 639774, 643554, 644499, 649329, 654054, 658674, 659724, 660669, 669174, 671904, 675789, 683349]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,5,8),(2,2,15),(3,67,50),(14,84,92),(4,126,9),(12,143,31),(16,9,207),(11,149,171),(5,16,112),(6,31,124),(7,23,134),(8,200,72),(17,67,22),(18,20,211),(9,58,133),(10,215,61),(13,122,180),(15,33,48),(19,39,173),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,19,36),(14,114,146),(4,175,74),(12,14,112),(16,201,160),(11,210,253),(5,221,80),(6,222,70),(7,47,172),(8,27,146),(17,21,214),(18,208,165),(9,30,127),(10,208,75),(13,34,90),(15,213,250),(19,107,220),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,21),(3,9,11),(14,45,76),(4,26,112),(12,99,198),(16,232,186),(11,229,1),(5,212,74),(6,206,61),(7,217,91),(8,159,37),(17,208,151),(18,155,120),(9,61,167),(10,52,162),(13,19,78),(15,238,31),(19,172,4),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,15),(3,47,50),(14,65,109),(4,182,92),(12,10,116),(16,120,76),(11,10,66),(5,180,55),(6,142,25),(7,153,35),(8,203,90),(17,26,218),(18,209,170),(9,194,90),(10,124,9),(13,207,26),(15,110,180),(19,110,222),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,22,29),(14,82,139),(4,148,71),(12,164,64),(16,102,59),(11,222,12),(5,206,95),(6,48,207),(7,37,171),(8,237,122),(17,74,36),(18,99,56),(9,37,164),(10,139,38),(13,112,177),(15,2,117),(19,123,231),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,6,62),(14,13,79),(4,187,115),(12,6,119),(16,33,238),(11,78,138),(5,133,27),(6,80,250),(7,15,148),(8,139,26),(17,27,222),(18,210,173),(9,124,41),(10,43,183),(13,139,203),(15,243,104),(19,113,227),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,68,36),(14,98,9),(4,40,159),(12,95,203),(16,62,24),(11,92,150),(5,124,22),(6,64,242),(7,185,65),(8,30,161),(17,215,168),(18,158,126),(9,161,78),(10,115,27),(13,121,189),(15,9,142),(19,176,11),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,16,11),(3,34,4),(14,119,46),(4,10,134),(12,4,121),(16,187,158),(11,136,203),(5,84,257),(6,15,197),(7,113,12),(8,79,212),(17,30,229),(18,212,176),(9,65,228),(10,193,116),(13,62,135),(15,147,3),(19,115,229),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,1),(3,40,69),(14,87,41),(4,170,130),(12,154,73),(16,93,56),(11,143,226),(5,69,17),(6,110,62),(7,107,11),(8,41,184),(17,81,52),(18,101,68),(9,73,32),(10,123,74),(13,146,214),(15,196,133),(19,127,236),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,15),(3,7,50),(14,29,154),(4,100,81),(12,175,91),(16,88,53),(11,8,115),(5,231,197),(6,113,81),(7,173,74),(8,210,121),(17,165,125),(18,117,88),(9,242,205),(10,181,152),(13,137,211),(15,228,182),(19,223,70),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,21),(3,71,11),(14,35,7),(4,179,158),(12,149,77),(16,5,221),(11,192,33),(5,23,244),(6,41,16),(7,212,116),(8,222,131),(17,83,58),(18,102,75),(9,4,213),(10,42,8),(13,68,150),(15,86,36),(19,129,239),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,12,55),(14,74,72),(4,37,36),(12,201,130),(16,100,71),(11,111,221),(5,160,159),(6,12,11),(7,38,206),(8,57,218),(17,45,10),(18,216,184),(9,44,43),(10,92,91),(13,17,98),(15,207,205),(19,124,235),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,31,43),(14,105,129),(4,85,99),(12,82,11),(16,44,17),(11,176,43),(5,103,131),(6,191,221),(7,67,239),(8,127,53),(17,233,210),(18,167,141),(9,7,35),(10,86,107),(13,181,16),(15,135,165),(19,185,17),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,15),(3,26,50),(14,15,136),(4,172,141),(12,84,136),(16,91,116),(11,104,220),(5,171,129),(6,214,159),(7,110,188),(8,48,115),(17,139,173),(18,128,144),(9,28,219),(10,65,28),(13,222,142),(15,139,68),(19,153,19),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,20,23),(14,100,63),(4,24,183),(12,171,12),(16,125,146),(11,118,237),(5,161,123),(6,196,152),(7,36,105),(8,176,4),(17,95,109),(18,81,103),(9,60,26),(10,148,109),(13,210,126),(15,166,109),(19,203,80),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,19,36),(14,22,146),(4,175,146),(12,60,112),(16,234,12),(11,195,65),(5,101,63),(6,257,218),(7,167,235),(8,61,130),(17,142,175),(18,41,72),(9,92,52),(10,130,93),(13,15,176),(15,78,8),(19,85,238),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,15),(3,47,50),(14,130,109),(4,182,169),(12,59,116),(16,152,168),(11,258,135),(5,56,34),(6,183,160),(7,23,97),(8,236,72),(17,146,181),(18,44,77),(9,27,2),(10,49,26),(13,192,102),(15,225,195),(19,87,240),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,15),(3,7,50),(14,152,154),(4,38,39),(12,163,19),(16,192,225),(11,230,121),(5,68,70),(6,57,59),(7,243,76),(8,51,133),(17,100,123),(18,83,109),(9,159,162),(10,218,219),(13,65,227),(15,194,197),(19,207,82),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,6,62),(14,78,79),(4,187,1),(12,53,119),(16,63,94),(11,56,202),(5,7,8),(6,114,115),(7,127,210),(8,166,6),(17,149,190),(18,45,79),(9,189,193),(10,199,200),(13,120,38),(15,121,125),(19,88,242),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,68,36),(14,3,9),(4,40,47),(12,129,203),(16,98,129),(11,74,209),(5,253,3),(6,99,105),(7,47,133),(8,65,146),(17,101,124),(18,7,30),(9,229,234),(10,41,47),(13,101,24),(15,153,158),(19,150,18),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,45,18),(14,20,36),(4,8,18),(12,78,147),(16,80,113),(11,11,172),(5,29,45),(6,10,23),(7,187,22),(8,98,179),(17,153,192),(18,131,154),(9,63,86),(10,56,66),(13,5,175),(15,52,80),(19,155,22),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,20,23),(14,37,63),(4,87,109),(12,3,86),(16,43,74),(11,145,36),(5,201,232),(6,22,49),(7,73,170),(8,132,223),(17,79,88),(18,190,224),(9,195,224),(10,31,59),(13,14,187),(15,58,111),(19,199,81),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,31,43),(14,77,129),(4,21,66),(12,70,156),(16,157,184),(11,137,47),(5,195,250),(6,131,195),(7,147,242),(8,207,66),(17,161,206),(18,132,163),(9,166,221),(10,121,176),(13,107,36),(15,91,177),(19,159,23),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,35,62),(14,43,124),(4,110,174),(12,204,94),(16,37,72),(11,52,247),(5,66,154),(6,83,174),(7,146,9),(8,174,44),(17,84,102),(18,192,228),(9,238,88),(10,15,98),(13,49,221),(15,235,128),(19,205,86),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,21),(3,51,11),(14,80,30),(4,46,127),(12,62,167),(16,149,180),(11,45,259),(5,59,182),(6,199,50),(7,212,82),(8,7,131),(17,177,220),(18,135,175),(9,206,87),(10,104,217),(13,144,75),(15,258,190),(19,165,29),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,3),(3,41,55),(14,6,115),(4,84,171),(12,141,37),(16,172,216),(11,61,7),(5,48,176),(6,181,38),(7,132,8),(8,144,20),(17,113,164),(18,89,127),(9,5,114),(10,185,58),(13,127,61),(15,35,224),(19,212,93),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,1),(3,40,69),(14,87,41),(4,48,130),(12,36,135),(16,45,86),(11,152,105),(5,242,117),(6,249,97),(7,17,137),(8,23,142),(17,178,221),(18,51,97),(9,40,141),(10,168,45),(13,179,116),(15,214,154),(19,91,247),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,31,43),(14,11,129),(4,85,177),(12,114,11),(16,78,121),(11,165,122),(5,237,111),(6,236,88),(7,190,59),(8,156,34),(17,115,166),(18,16,42),(9,70,183),(10,5,125),(13,165,96),(15,240,179),(19,157,26),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,1),(3,72,69),(14,110,86),(4,90,5),(12,138,40),(16,95,136),(11,124,89),(5,2,145),(6,112,4),(7,237,115),(8,82,201),(17,117,172),(18,90,130),(9,177,72),(10,99,230),(13,52,233),(15,186,155),(19,215,96),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,37,36),(14,137,121),(4,60,173),(12,56,173),(16,222,18),(11,167,144),(5,227,130),(6,60,231),(7,176,58),(8,125,8),(17,186,232),(18,136,180),(9,84,222),(10,177,84),(13,234,184),(15,42,13),(19,170,34),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,21),(3,28,11),(14,59,51),(4,96,27),(12,133,43),(16,7,50),(11,177,158),(5,215,126),(6,44,219),(7,93,229),(8,12,148),(17,120,180),(18,91,133),(9,112,29),(10,13,167),(13,220,171),(15,76,61),(19,217,101),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,58,36),(14,93,99),(4,69,13),(12,27,145),(16,38,84),(11,67,48),(5,114,35),(6,35,232),(7,79,220),(8,75,209),(17,191,238),(18,55,105),(9,81,6),(10,154,80),(13,205,155),(15,149,161),(19,97,251),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,15),(3,17,50),(14,39,66),(4,78,34),(12,24,150),(16,191,246),(11,127,125),(5,67,9),(6,243,175),(7,195,85),(8,5,151),(17,193,244),(18,57,108),(9,11,197),(10,64,14),(13,136,83),(15,16,74),(19,98,253),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,2,15),(3,47,50),(14,65,109),(4,117,92),(12,125,51),(16,245,48),(11,97,106),(5,81,44),(6,106,71),(7,165,69),(8,63,214),(17,131,202),(18,94,138),(9,147,115),(10,239,206),(13,4,206),(15,247,75),(19,219,116),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,37,36),(14,70,121),(4,119,98),(12,103,26),(16,143,189),(11,188,204),(5,10,236),(6,149,118),(7,214,121),(8,77,229),(17,133,203),(18,19,62),(9,214,185),(10,60,32),(13,48,241),(15,200,17),(19,166,40),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,21),(3,28,11),(14,153,51),(4,163,138),(12,191,108),(16,169,226),(11,205,212),(5,259,233),(6,137,108),(7,136,44),(8,205,120),(17,90,135),(18,205,22),(9,12,226),(10,141,111),(13,32,229),(15,230,64),(19,213,103),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,25,62),(14,127,55),(4,132,142),(12,100,33),(16,218,28),(11,46,90),(5,183,188),(6,19,26),(7,179,94),(8,182,107),(17,140,213),(18,21,71),(9,91,97),(10,131,140),(13,153,105),(15,233,131),(19,171,50),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,4,5),(3,1,43),(14,144,83),(4,101,116),(12,38,186),(16,202,13),(11,254,35),(5,211,230),(6,185,210),(7,62,232),(8,220,145),(17,209,29),(18,142,194),(9,154,176),(10,146,165),(13,51,11),(15,157,50),(19,181,61),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,38,23),(14,89,44),(4,33,62),(12,57,200),(16,194,10),(11,133,184),(5,116,149),(6,187,235),(7,124,56),(8,143,78),(17,72,104),(18,157,219),(9,93,118),(10,203,238),(13,46,8),(15,184,119),(19,258,183),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,8,7),(3,44,29),(14,132,113),(4,160,19),(12,93,42),(16,206,23),(11,224,32),(5,39,113),(6,79,145),(7,241,189),(8,233,169),(17,154,227),(18,24,80),(9,121,186),(10,112,178),(13,178,151),(15,167,146),(19,177,59),(20,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [685239, 794754, 795699, 795804, 808929, 814704, 815649, 818379, 821319, 824154]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,5,8),(2,2,15),(3,26,50),(14,143,136),(4,53,104),(12,49,206),(16,26,92),(11,245,63),(5,21,100),(6,51,128),(7,86,32),(8,10,198),(17,78,111),(18,161,223),(9,190,34),(10,35,102),(13,152,119),(15,218,206),(19,3,186),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,59,23),(14,73,19),(4,105,121),(12,181,46),(16,198,67),(11,214,29),(5,49,78),(6,17,39),(7,68,160),(8,226,73),(17,56,141),(18,171,34),(9,108,129),(10,90,113),(13,140,183),(15,84,245),(19,198,133),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,18,1),(3,52,69),(14,155,106),(4,143,166),(12,52,123),(16,231,103),(11,232,42),(5,40,73),(6,7,32),(7,237,80),(8,113,201),(17,242,96),(18,124,227),(9,137,172),(10,170,198),(13,123,170),(15,123,23),(19,244,191),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,14,21),(3,51,11),(14,80,30),(4,107,127),(12,155,20),(16,104,210),(11,58,139),(5,239,13),(6,58,89),(7,117,213),(8,235,87),(17,57,143),(18,93,197),(9,173,200),(10,153,180),(13,174,218),(15,21,208),(19,144,63),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,6,62),(14,78,79),(4,124,1),(12,174,54),(16,185,64),(11,140,240),(5,175,255),(6,77,162),(7,138,244),(8,28,136),(17,65,162),(18,174,46),(9,143,232),(10,72,158),(13,167,217),(15,254,256),(19,200,141),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,20,13),(3,25,62),(14,33,55),(4,132,30),(12,139,33),(16,6,130),(11,30,159),(5,58,174),(6,53,165),(7,43,163),(8,219,95),(17,69,174),(18,98,215),(9,140,14),(10,54,156),(13,132,190),(15,106,151),(19,147,75),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,6,17),(3,19,36),(14,114,146),(4,175,74),(12,14,112),(16,41,160),(11,39,168),(5,46,167),(6,37,154),(7,214,83),(8,109,229),(17,21,110),(18,41,165),(9,181,52),(10,130,237),(13,117,176),(15,137,176),(19,196,137),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,65,18),(14,134,12),(4,140,50),(12,169,61),(16,20,144),(11,249,126),(5,82,207),(6,211,72),(7,98,219),(8,140,18),(17,71,179),(18,177,52),(9,21,131),(10,144,22),(13,18,81),(15,37,112),(19,204,142),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,10,19),(3,38,23),(14,148,44),(4,33,131),(12,97,200),(16,229,112),(11,120,248),(5,245,134),(6,230,100),(7,240,118),(8,172,59),(17,212,85),(18,6,122),(9,146,46),(10,122,12),(13,29,88),(15,45,136),(19,245,195),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,12,9),(3,15,18),(14,91,147),(4,150,76),(12,131,39),(16,83,203),(11,155,31),(5,223,122),(6,182,73),(7,7,140),(8,92,217),(17,75,188),(18,100,221),(9,18,152),(10,120,21),(13,228,53),(15,144,231),(19,149,78),(20,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [825099, 828879, 830769, 833499, 834549, 836439, 838329, 840219, 847779, 848724, 852504, 853449, 855339, 856179, 871299, 874239, 875079, 887469, 1006539, 1007379, 1013154, 1018824, 1020714, 1024494, 1027329, 1029219, 1031004, 1033944, 1036674, 1036779, 1038669, 1041399, 1041504, 1044339, 1050849, 1051899, 1053789, 1056624, 1057569, 1059354, 1060299, 1068804, 1085919, 1190814, 1192599, 1202049, 1202154, 1203099, 1204989, 1205829, 1211604, 1217274, 1218219, 1222944, 1225674, 1225779, 1229454, 1230399, 1232394, 1235124, 1236174, 1237119, 1238904, 1239849, 1239954, 1242789, 1243629, 1244679, 1249299, 1249404, 1250349, 1264524, 1271979, 1278699, 1280589, 1284369, 1390104, 1391154, 1395879, 1400604, 1403439, 1404279, 1407219, 1410054, 1415724, 1416669, 1417614, 1420449, 1421394, 1424124, 1428954, 1429899, 1430844, 1433574, 1433679, 1434624, 1435569, 1437354, 1438299, 1438404, 1443129, 1445019, 1448799, 1450689, 1453524, 1454469]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1457199, 1458249, 1469589, 1477149, 1479039, 1587714, 1588554, 1589604, 1594329, 1598004, 1599054, 1600944, 1601889, 1605669, 1608504, 1609449, 1612179, 1616064, 1622574, 1622679, 1624569, 1627299, 1628349, 1630239, 1632129, 1633074, 1634019, 1640529, 1641579, 1643469, 1646199, 1646304, 1649139, 1649979, 1651974, 1654704, 1656699, 1662369, 1668879, 1675599, 1786164, 1787004, 1788054, 1792779, 1797504, 1798449, 1799394, 1800339, 1806954, 1810629, 1812624, 1813569, 1817349, 1824804, 1825749, 1825854, 1826799, 1827744, 1828689, 1830474, 1830579, 1835304, 1838979, 1840974, 1844649, 1847589, 1848429, 1850424, 1851369, 1853154, 1859874, 1862604, 1863549, 1875939, 1879719, 1984614, 1986399, 1996899, 1998789, 1999629, 2002569, 2005404, 2012964, 2016744, 2019474, 2023254, 2024199, 2024304, 2026194, 2029974, 2030919, 2032704, 2033649, 2038479, 2040369, 2043099, 2044149, 2046879, 2047824, 2048874, 2049819, 2051604, 2052549, 2059269, 2065779, 2072499, 2074389]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [12399, 20904, 24579, 31299, 32244, 34974, 35079, 42639, 48204, 54924, 61539, 65319, 74769, 93669, 199404, 212739, 216519, 233424, 233529, 241089, 242874, 252429, 253374, 265554, 273219, 275004, 275949, 278889, 292119, 398799, 403629, 408354, 410244, 411189, 421479, 424419, 428199, 431874, 433869, 441324, 464004, 470724, 474399, 486789, 595464, 609639, 617199, 621924, 623814, 626649, 630324, 630429, 632319, 639879, 640824, 641769, 644604, 648279, 650274, 654999, 656889, 657729, 662454, 663399, 670119, 672849, 676629, 689019, 800529, 805149, 805254, 806199, 807144, 811869, 822264, 826044, 828774, 835494, 838224, 839274, 842949, 843054, 846729, 858174, 859119, 862899, 868569, 881799, 992364, 993204, 994149, 1002654, 1003599, 1003704, 1004649, 1010319, 1014099, 1016829, 1022604, 1023549, 1027224, 1032999, 1034889, 1037724, 1045179, 1046229, 1047174, 1054629, 1072689, 1082139, 1191654, 1197429, 1201104, 1204044, 1208769, 1215279, 1227669, 1230504, 1231449, 1233339, 1235229, 1245624, 1246569, 1252239, 1256019, 1259799, 1268199, 1271139, 1389264, 1401549, 1419504, 1424229, 1427904, 1431789, 1441239, 1447749, 1447854, 1451529, 1466649, 1482819, 1589499, 1598949, 1602729, 1617954, 1627404, 1629294, 1632024, 1652919, 1655649, 1661424, 1664154, 1665099, 1787949, 1797399, 1814514, 1816404, 1821024, 1832469, 1840029, 1849374, 1855149, 1860819, 1986504, 1995849, 1995954, 2011074, 2012019, 2015799, 2019579, 2021469, 2025249, 2027139, 2029029, 2036589, 2037429, 2039424, 2053599, 2061054, 2061999, 2078169]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [114, 11349, 11454, 21849, 26574, 27519, 28464, 30354, 38754, 39699, 40749, 41694, 52929, 53979, 55869, 58599, 59649, 62379, 67104, 73824, 76554, 81279, 200349, 205179, 213579, 220299, 225969, 237204, 242979, 243924, 244869, 258099, 262824, 266499, 397014, 397854, 407304, 423474, 425364, 427254, 435654, 442374, 443319, 448989, 449829, 450879, 455499, 455604, 458439, 460224, 464949, 471669, 605754, 608694, 616254, 622869, 625704, 637044, 637989, 647439, 651219, 653949, 664449, 793914, 804204, 808089, 820374, 832554, 833604, 842004, 845889, 849669, 852399, 857124, 860904, 861849, 867624, 870354, 883689, 994254, 998979, 1005594, 1019769, 1031949, 1032054, 1040454, 1048119, 1050954, 1055574, 1061349, 1066074, 1067019, 1069749, 1073529, 1080249, 1192704, 1212549, 1219164, 1221054, 1221999, 1253079, 1254024, 1255074, 1257804, 1258749, 1265469, 1267254, 1391049, 1399554, 1400499, 1402494, 1410999, 1413729, 1426119, 1428849, 1442079, 1444074, 1452474, 1456254, 1462974, 1463919, 1465704, 1470429, 1599999, 1614174, 1615119, 1618899, 1619844, 1626354, 1635804, 1636749, 1636854, 1639689, 1642524, 1647249, 1650924, 1668039, 1677489, 1681269, 1796454, 1801179, 1804119, 1807899, 1818294, 1821129, 1823019, 1831524, 1834254, 1835199, 1838139, 1841919, 1844754, 1845699, 1854099, 1866489, 1867329, 1874049, 1985454, 1991229, 1994904, 1997844, 2006349, 2009079, 2014854, 2028924, 2033754, 2043204, 2046039, 2058324, 2064939]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([114, 954, 1899, 2004, 6729, 10404, 11349, 11454, 12399, 13344, 14289, 15129, 18069, 20904, 21849, 24579, 26574, 27519, 28464, 30354, 31299, 32244, 34974, 35079, 36969, 38754, 39699, 39804, 40749, 41694, 42639, 44424, 44529, 45474, 46419, 48204, 49149, 49254, 52089, 52929, 53979, 54924, 55869, 58599, 58704, 59649, 61539, 62379, 63324, 64374, 65319, 67104, 68049, 69099, 73824, 74769, 76554, 77499, 80439, 81279, 87999, 89889, 93669] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([114, 954, 1899, 2004, 6729, 10404, 11349, 11454, 12399, 13344, 14289, 15129, 18069, 20904, 21849, 24579, 26574, 27519, 28464, 30354, 31299, 32244, 34974, 35079, 36969, 38754, 39699, 39804, 40749, 41694, 42639, 44424, 44529, 45474, 46419, 48204, 49149, 49254, 52089, 52929, 53979, 54924, 55869, 58599, 58704, 59649, 61539, 62379, 63324, 64374, 65319, 67104, 68049, 69099, 73824, 74769, 76554, 77499, 80439, 81279, 87999, 89889, 93669] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([825099, 828879, 830769, 833499, 834549, 836439, 838329, 840219, 847779, 848724, 852504, 853449, 855339, 856179, 871299, 874239, 875079, 887469, 1006539, 1007379, 1013154, 1018824, 1020714, 1024494, 1027329, 1029219, 1031004, 1033944, 1036674, 1036779, 1038669, 1041399, 1041504, 1044339, 1050849, 1051899, 1053789, 1056624, 1057569, 1059354, 1060299, 1068804, 1085919, 1190814, 1192599, 1202049, 1202154, 1203099, 1204989, 1205829, 1211604, 1217274, 1218219, 1222944, 1225674, 1225779, 1229454, 1230399, 1232394, 1235124, 1236174, 1237119, 1238904, 1239849, 1239954, 1242789, 1243629, 1244679, 1249299, 1249404, 1250349, 1264524, 1271979, 1278699, 1280589, 1284369, 1390104, 1391154, 1395879, 1400604, 1403439, 1404279, 1407219, 1410054, 1415724, 1416669, 1417614, 1420449, 1421394, 1424124, 1428954, 1429899, 1430844, 1433574, 1433679, 1434624, 1435569, 1437354, 1438299, 1438404, 1443129, 1445019, 1448799, 1450689, 1453524, 1454469] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1457199, 1458249, 1469589, 1477149, 1479039, 1587714, 1588554, 1589604, 1594329, 1598004, 1599054, 1600944, 1601889, 1605669, 1608504, 1609449, 1612179, 1616064, 1622574, 1622679, 1624569, 1627299, 1628349, 1630239, 1632129, 1633074, 1634019, 1640529, 1641579, 1643469, 1646199, 1646304, 1649139, 1649979, 1651974, 1654704, 1656699, 1662369, 1668879, 1675599, 1786164, 1787004, 1788054, 1792779, 1797504, 1798449, 1799394, 1800339, 1806954, 1810629, 1812624, 1813569, 1817349, 1824804, 1825749, 1825854, 1826799, 1827744, 1828689, 1830474, 1830579, 1835304, 1838979, 1840974, 1844649, 1847589, 1848429, 1850424, 1851369, 1853154, 1859874, 1862604, 1863549, 1875939, 1879719, 1984614, 1986399, 1996899, 1998789, 1999629, 2002569, 2005404, 2012964, 2016744, 2019474, 2023254, 2024199, 2024304, 2026194, 2029974, 2030919, 2032704, 2033649, 2038479, 2040369, 2043099, 2044149, 2046879, 2047824, 2048874, 2049819, 2051604, 2052549, 2059269, 2065779, 2072499, 2074389] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([12399, 20904, 24579, 31299, 32244, 34974, 35079, 42639, 48204, 54924, 61539, 65319, 74769, 93669, 199404, 212739, 216519, 233424, 233529, 241089, 242874, 252429, 253374, 265554, 273219, 275004, 275949, 278889, 292119, 398799, 403629, 408354, 410244, 411189, 421479, 424419, 428199, 431874, 433869, 441324, 464004, 470724, 474399, 486789, 595464, 609639, 617199, 621924, 623814, 626649, 630324, 630429, 632319, 639879, 640824, 641769, 644604, 648279, 650274, 654999, 656889, 657729, 662454, 663399, 670119, 672849, 676629, 689019, 800529, 805149, 805254, 806199, 807144, 811869, 822264, 826044, 828774, 835494, 838224, 839274, 842949, 843054, 846729, 858174, 859119, 862899, 868569, 881799, 992364, 993204, 994149, 1002654, 1003599, 1003704, 1004649, 1010319, 1014099, 1016829, 1022604, 1023549, 1027224, 1032999, 1034889, 1037724, 1045179, 1046229, 1047174, 1054629, 1072689, 1082139, 1191654, 1197429, 1201104, 1204044, 1208769, 1215279, 1227669, 1230504, 1231449, 1233339, 1235229, 1245624, 1246569, 1252239, 1256019, 1259799, 1268199, 1271139, 1389264, 1401549, 1419504, 1424229, 1427904, 1431789, 1441239, 1447749, 1447854, 1451529, 1466649, 1482819, 1589499, 1598949, 1602729, 1617954, 1627404, 1629294, 1632024, 1652919, 1655649, 1661424, 1664154, 1665099, 1787949, 1797399, 1814514, 1816404, 1821024, 1832469, 1840029, 1849374, 1855149, 1860819, 1986504, 1995849, 1995954, 2011074, 2012019, 2015799, 2019579, 2021469, 2025249, 2027139, 2029029, 2036589, 2037429, 2039424, 2053599, 2061054, 2061999, 2078169] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([114, 11349, 11454, 21849, 26574, 27519, 28464, 30354, 38754, 39699, 40749, 41694, 52929, 53979, 55869, 58599, 59649, 62379, 67104, 73824, 76554, 81279, 200349, 205179, 213579, 220299, 225969, 237204, 242979, 243924, 244869, 258099, 262824, 266499, 397014, 397854, 407304, 423474, 425364, 427254, 435654, 442374, 443319, 448989, 449829, 450879, 455499, 455604, 458439, 460224, 464949, 471669, 605754, 608694, 616254, 622869, 625704, 637044, 637989, 647439, 651219, 653949, 664449, 793914, 804204, 808089, 820374, 832554, 833604, 842004, 845889, 849669, 852399, 857124, 860904, 861849, 867624, 870354, 883689, 994254, 998979, 1005594, 1019769, 1031949, 1032054, 1040454, 1048119, 1050954, 1055574, 1061349, 1066074, 1067019, 1069749, 1073529, 1080249, 1192704, 1212549, 1219164, 1221054, 1221999, 1253079, 1254024, 1255074, 1257804, 1258749, 1265469, 1267254, 1391049, 1399554, 1400499, 1402494, 1410999, 1413729, 1426119, 1428849, 1442079, 1444074, 1452474, 1456254, 1462974, 1463919, 1465704, 1470429, 1599999, 1614174, 1615119, 1618899, 1619844, 1626354, 1635804, 1636749, 1636854, 1639689, 1642524, 1647249, 1650924, 1668039, 1677489, 1681269, 1796454, 1801179, 1804119, 1807899, 1818294, 1821129, 1823019, 1831524, 1834254, 1835199, 1838139, 1841919, 1844754, 1845699, 1854099, 1866489, 1867329, 1874049, 1985454, 1991229, 1994904, 1997844, 2006349, 2009079, 2014854, 2028924, 2033754, 2043204, 2046039, 2058324, 2064939] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([114, 954, 1899, 2004, 6729, 10404, 11349, 11454, 12399, 13344, 14289, 15129, 18069, 20904, 21849, 24579, 26574, 27519, 28464, 30354, 31299, 32244, 34974, 35079, 36969, 38754, 39699, 39804, 40749, 41694, 42639, 44424, 44529, 45474, 46419, 48204, 49149, 49254, 52089, 52929, 53979, 54924, 55869, 58599, 58704, 59649, 61539, 62379, 63324, 64374, 65319, 67104, 68049, 69099, 73824, 74769, 76554, 77499, 80439, 81279, 87999, 89889, 93669] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 545) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
