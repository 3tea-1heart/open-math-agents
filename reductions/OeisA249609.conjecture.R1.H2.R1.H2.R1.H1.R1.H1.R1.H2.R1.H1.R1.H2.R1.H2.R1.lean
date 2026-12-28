import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 56 classes mod 198450.
   Unconditionally proves 130/616 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (178 col-22 checks), H2 (155 col-23 checks), and H3 (153 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
private def orb1 : Orbit := (3556553, 513782, [
  (360,3423689,1), (479,2945577,1), (720,2777043,1), (1080,2130397,1), (1440,1483751,1), (1800,837105,0), 
  (2160,190459,1), (2520,3100366,1), (2880,2453720,0), (3240,1807074,1), (3600,1160428,0), (3960,513782,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 7962538466, [
  (1199,9360002593,1), (7560,1546193531,0), (8759,1110416248,0), (15120,5212676351,0), (16319,2943657658,1), (22680,8879159171,1), 
  (23879,4776899068,1), (30240,2462814236,1), (31439,6610140478,0), (37800,6129297056,1), (38999,8443381888,1), (45360,9795779876,0), 
  (46559,193795543,1), (52920,3379434941,1), (54119,2027036953,0), (60480,7045917761,1), (61679,3860278363,0), (68040,629572826,0), 
  (69239,5693519773,1), (75600,4296055646,0), (76799,7526761183,0), (83160,7962538466,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 282037845706, [
  (54119,273618720953,0), (56700,82019594581,0), (85619,38414954078,1), (243119,299541252203,0), (299819,19888985078,0), (1156619,305071392203,1), 
  (1370819,286545423203,0), (1660619,134673953453,1), (1852200,215261405206,1), (2116800,415466206,0), (2240219,190217297078,0), (2637119,29082842828,0), 
  (2683800,155950653706,1), (3418319,88324467578,1), (3657719,25349998328,1), (3666600,281830465456,1), (3708119,295739280953,1), (3922319,277213311953,1), 
  (5058900,160754962831,1), (5308319,347549780078,1), (5443200,122458743331,0), (5506200,139740430831,1), (5777100,142194430456,0), (6196619,38242137203,1), 
  (6543119,325290966578,1), (7040819,345648794453,0), (7326900,64323146581,1), (7478100,249513709831,1), (7711200,26026927081,1), (8011019,71526667328,0), 
  (8108100,63044301706,1), (8297100,114889364206,1), (8590619,127070010953,0), (8637300,351924989956,1), (8748119,28910025953,0), (9712019,304829448578,1), 
  (9875819,15914196953,0), (10073700,314803925206,0), (10105200,323444768956,0), (10206000,207380955706,1), (10313100,308617081081,0), (10376100,325898768581,0), 
  (10546200,85130298331,0), (10565100,18457547956,0), (10640700,111052829581,1), (10943100,122147672956,1), (11176200,257947173331,0), (11709119,195505493453,1), 
  (12266100,125776827331,1), (12282419,82517820578,0), (12679319,280669649453,1), (12729719,191772648953,1), (12868319,306592180703,0), (12877200,5980169581,0), 
  (13740300,314596544956,1), (13891500,140500825081,1), (14701619,126897194078,0), (15441300,62629541206,0), (15548400,163865666581,1), (15615119,132427334078,1), 
  (15665519,43530333578,0), (16112819,152785161953,0), (16266600,145305134206,1), (16518600,214431884206,0), (16818419,345372287453,1), (17215319,184237833203,0), 
  (17404319,210160364453,0), (17662619,293492661578,1), (17952419,141621191828,0), (18784019,111965816078,0), (18786600,118000067956,1), (18821819,45293065703,0), 
  (18830700,201954505831,0), (18916319,58254331328,0), (19259100,247612724206,1), (19936919,54521486828,1), (20333819,252673315703,1), (20487600,225319347331,0), 
  (20865600,329009472331,1), (21161700,122804377081,1), (21285119,191530705328,0), (21527100,151180907956,1), (22734119,150745922828,0), (22885319,243341204453,1), 
  (23429700,26372560831,1), (23530500,269595030706,1), (23870700,147344373331,1), (23905919,239608359953,0), (24472919,317375953703,1), (24687119,298849984703,0), 
  (25184819,319207812578,1), (25317119,265496327828,1), (25571700,254663652706,0), (25666200,280586183956,1), (25968600,291681027331,1), (26098319,324737952578,1), 
  (26155019,45085685453,1), (26264700,85475932081,0), (26287319,350660483828,1), (27024419,308043842453,0), (27902700,175513523956,0), (27934200,184154367706,1), 
  (27965700,192795211456,1), (28019819,348759498203,0), (28406700,313767023956,1), (28532700,348330398956,0), (28687619,248733090953,0), (28872900,226079741581,1), 
  (29276100,121110771706,1), (29405819,59809683203,1), (29821619,44981995328,1), (30067319,150538542578,0), (30426419,56076838703,1), (30691019,307940152328,0), 
  (30823319,254228667578,0), (31033800,28411799956,1), (31525200,91351705831,1), (31825019,104189056703,1), (31859100,111087392956,0), (32051819,63438837578,0), 
  (32111100,180214142956,1), (32155200,264168580831,0), (32218200,281450268331,0), (32291219,464368328,0), (32977919,46744727453,1), (33408900,33216109081,1), 
  (33425219,155999555828,0), (33689819,48576586328,1), (34190100,31937264206,0), (34357619,307836462203,1), (34454700,176377608331,0), (34719300,320817952456,1), 
  (35964119,168891694703,0), (36310619,96654240953,0), (36647100,346636793581,0), (36877619,174421834703,0), (37119600,116963166706,0), (37224119,102184380953,0), 
  (37721819,122542208828,0), (38348100,94669789831,0), (38358119,257719568453,1), (38663100,181078227331,0), (39022200,351441102706,0), (39139319,316961193203,0), 
  (39255300,127954319956,1), (39362400,229190445331,0), (39378719,253986723953,1), (39429119,165089723453,1), (39463200,113126632081,0), (39822300,283489507456,0), 
  (40500119,72459878453,0), (40632419,18748393703,0), (41227200,237727598956,1), (41290200,255009286456,0), (41731200,16694815831,0), (41760119,5752564703,0), 
  (42497219,322422206453,0), (42600600,183324846706,1), (42635819,77955455078,1), (42761819,214999236953,0), (42831119,272409002828,0), (43675319,220529376953,1), 
  (43791300,294376970581,1), (44469119,257546751578,0), (44679600,35047967956,0), (45341100,216505686706,1), (46777500,179384621956,0), (47171819,340809921953,1), 
  (47180700,74415652081,0), (47243700,91697339581,0), (47344500,334919809456,1), (47430119,64855935953,0), (47719919,272270749328,1), (48589319,175942623203,1), 
  (49152600,184188931081,0), (49385700,319988431456,1), (49719600,339724118581,1), (49744800,131065023706,0), (49952700,116237335831,0), (49971600,49564585456,0), 
  (50101319,24036590078,1), (50422619,355533919703,1), (51052619,322180262828,1), (51716700,240838302706,0), (51748200,249479146456,1), (51779700,258119990206,0), 
  (51833819,22135604453,0), (51966119,327710402828,0), (51987600,243292302331,0), (52239600,312419052331,0), (52315200,45728050831,0), (52346700,54368894581,1), 
  (52501619,281395480328,0), (52558319,1743213203,0), (52652819,14704478828,0), (52731000,16072675081,1), (52850700,192622394581,1), (53125319,79510806953,0), 
  (53298000,171607862581,1), (53383619,162843104078,0), (54240419,88739228078,1), (54505019,340602541703,0), (54551700,299941673956,1), (54637319,286891056953,0), 
  (54958619,259102103453,1), (55106100,20876984206,0), (55263600,64081202956,0), (55358100,90003734206,1), (55414800,249271766206,0), (55657919,283158212453,0), 
  (56054819,122023758203,0), (56105219,33126757703,1), (56369819,284990071328,0), (56659619,133118601578,0), (56791919,79407116828,1), (57115800,356591045581,1), 
  (57188819,277558945703,0), (57222900,98540887831,1), (57670200,77526355831,0), (57789900,254076075331,0), (57834000,338030513206,1), (57919619,66411287828,1), 
  (58193100,149107105456,0), (58209419,273826101203,1), (58268700,241702387081,0), (58300200,250343230831,1), (58455119,20096365328,1), (58571100,252797230456,1), 
  (58606319,112691646953,0), (58804200,29310447706,0), (59173319,190459240703,0), (59589119,175631552828,0), (59891519,1535832953,0), (59894100,256426384831,0), 
  (60124619,129316630328,0), (60461100,52675289206,1), (60590819,25591941953,1), (60933600,182287945456,0), (61038119,134846770328,0), (61327919,342261583703,0), 
  (61368300,85959819331,1), (62162100,159994568581,1), (62323319,23690956328,1), (62477100,246403006081,0), (62613119,231105769703,0), (62745419,177394284953,0), 
  (62959619,158868315953,0), (63069300,193279098706,1), (63142319,16259830703,1), (63192719,286649113328,1), (63201600,85856129206,1), (63636300,348814286206,1), 
  (63743400,90764128456,0), (64125119,79199736578,1), (64997100,219097939831,1), (65104200,320334065206,0), (65126819,288446408828,1), (65312100,305506377331,1), 
  (65337300,96847282456,0), (65488500,282037845706,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 330086409193, [
  (129719,219569510084,1), (233100,127959792193,1), (249419,135304001834,0), (516600,163732885318,0), (648900,204379414318,0), (728219,157528251959,1), 
  (1436400,104145626818,0), (2416619,160258758584,0), (2419200,252111435193,0), (2429219,264847531334,1), (3563219,336393717584,1), (3796319,115568314709,1), 
  (4042019,358617967709,1), (4050900,274370248693,0), (4271400,102590274943,1), (4609019,35104777709,0), (4779119,9908077334,0), (4785419,62202463709,0), 
  (4949219,343997660084,0), (5046300,32703130693,0), (5103000,255429519193,0), (5329800,68476223818,0), (5405400,245682647443,1), (5862719,22385455709,0), 
  (6146219,219915143834,0), (7377300,167154659443,0), (7582619,286587894209,0), (7992119,92860177334,1), (8382719,101535584459,1), (8653619,194476499834,1), 
  (8949719,137308677584,0), (9126119,164406363584,0), (9315119,296092822334,1), (9487800,114099878818,1), (10602900,302712216193,1), (10697400,75112391818,1), 
  (10779300,237145493818,0), (10808219,114842483834,1), (10965719,344343293834,0), (11589419,132193298084,0), (11598300,61045098193,0), (11736900,86518305568,0), 
  (11774700,354764658943,0), (11831400,218204764318,0), (11913300,20951583193,1), (12020400,122291398693,0), (12140100,193284570943,0), (12272400,233931099943,0), 
  (12666719,92376290084,0), (12681900,325524043693,0), (13435319,5138331584,0), (14023800,327183085693,1), (14569319,76684517834,0), (14609700,353209307068,1), 
  (14903219,333283013834,0), (15136319,112457610959,1), (15460200,101242303318,0), (15819300,314221820068,0), (15957900,339695027443,0), (16134300,274128305068,0), 
  (16178400,167915053693,1), (16289219,340886956334,1), (16919219,181031346959,1), (16953300,98027909443,1), (17045219,149060225084,1), (17253119,78343559834,0), 
  (17312400,311007426193,0), (17375400,159274209943,0), (18109919,4654444334,0), (18370800,276893375068,0), (19388819,201112667834,0), (19672319,39356072834,0), 
  (20418300,16285527568,0), (20466119,161295659834,1), (21089819,308431947209,0), (21186900,320857988068,1), (21581219,75958686959,0), (22167119,268614939209,0), 
  (22526219,15818414459,1), (22604400,140437170568,1), (22809719,213348102584,0), (23643900,151843084318,0), (23723219,251022181334,1), (23820300,86276361943,1), 
  (23943719,284894288834,0), (23965200,96576247693,0), (24047100,258609349693,0), (24063419,200628780584,0), (24872400,67335632443,0), (25596900,118835061193,0), 
  (25722900,174654911818,1), (25773300,53268338818,0), (25930800,33221581318,1), (26192819,271103502209,0), (26230619,225583537334,1), (26365500,64121238568,0), 
  (26516700,59247802693,1), (26577119,227484522959,1), (26649000,99894331693,1), (27064800,176313953818,0), (27175619,165443264834,0), (27367200,166567082068,1), 
  (28041300,339453083818,0), (28593119,75232856084,1), (28608300,51712986943,0), (28860300,163352688193,1), (28917000,26792793568,1), (29219400,17045921818,1), 
  (29458800,159032266318,1), (29960219,285239922584,0), (31113119,154382984834,0), (31396619,351912672959,1), (31806119,158184956084,1), (32089619,355714644209,1), 
  (32146319,107791555334,1), (32467619,259801278584,1), (32530619,64172576084,0), (32713319,143564648459,1), (32829300,304889708818,0), (33866219,12707710709,0), 
  (33963300,88695798193,0), (34227900,169988856193,0), (34593300,8508768193,0), (34622219,180167262584,1), (35063219,247911477584,1), (35403419,197518076834,0), 
  (35645400,348854321818,1), (35686919,35761481834,0), (35727300,151601140693,1), (35834400,252940956193,1), (36237600,420938443,1), (36480719,157701068834,0), 
  (36495900,96887318068,1), (36779400,132660411193,1), (37006200,304993398943,0), (37144800,330466606318,0), (37249319,70463110334,0), (37350119,188600726084,1), 
  (37629900,239979690568,1), (37680300,118593117568,1), (37917119,224373819209,1), (37995300,78499602568,0), (38043119,192402697334,0), (38278800,114272695693,0), 
  (38326619,30646102334,0), (38717219,39321509459,0), (38950319,177782389709,1), (38971800,241638732568,0), (39047400,59558873068,1), (39255300,277411825693,0), 
  (39274200,231891860818,1), (39284219,75094602584,1), (39441719,304595412584,0), (39557700,267664953943,1), (39639600,70411772818,0), (39690000,308311482943,0), 
  (39744119,299721976709,0), (39763019,97318852709,0), (40027619,137965381709,1), (40103219,46925451959,0), (40515300,117037765693,0), (40773600,213504145318,1), 
  (40859219,214385003834,0), (41126400,82370700568,0), (41180519,7108443959,1), (41365800,224357045068,1), (41542200,158790322693,0), (41804219,154244731334,1), 
  (41923919,69979223084,1), (42039900,37956763693,1), (42323400,73729856818,0), (42402719,92203473209,0), (42736619,348801969209,1), (43457400,216822229318,1), 
  (43486319,104680851584,0), (43536719,163749659459,1), (44103719,199522752584,0), (44280119,226620438584,0), (44509500,197881499818,0), (44847119,262393531709,0), 
  (45187319,212000130959,0), (45395219,141283465709,0), (45470819,50243535959,0), (45870300,154020576943,0), (46170119,106339893584,1), (47134019,203082780209,0), 
  (47552400,54892817443,1), (47634300,216925919443,0), (47757719,350219067584,0), (47820719,154590365084,1), (48356219,288177809459,0), (48686400,197985189943,1), 
  (48690119,185490022334,1), (48973619,23733427334,0), (49536900,305304469318,1), (49725900,209391103693,0), (49902300,143824381318,0), (50044619,290908316084,0), 
  (50185800,179597474443,1), (50328119,129151721084,0), (50330700,189897360193,1), (50391119,292809301709,0), (50878800,306963511318,0), (51004800,3497078818,0), 
  (51162300,342736604443,0), (51181200,297216639568,0), (51424319,246217872209,1), (51464700,332989732693,0), (51546600,135736551568,0), (51953519,327510930209,1), 
  (52237019,165754335209,0), (52277400,172062658693,0), (52315200,81022728943,1), (53096400,355248546193,0), (53449200,224115101443,1), (53732700,259888194568,1), 
  (53774219,350564701334,0), (53814600,62635013443,0), (53946900,103281542443,0), (55364400,282147008068,1), (55540800,216580285693,1), (55620119,223509734834,1), 
  (55903619,61753139834,1), (56133000,227433185443,0), (56281619,325126057334,1), (56416500,263206278568,1), (57037619,133299326084,0), (57604619,169072419209,1), 
  (57777300,219345355693,1), (57852900,37265496193,1), (57963719,275562177584,0), (58627800,326664635068,0), (58719719,83735446334,0), (58877219,313236256334,0), 
  (58927619,13018781084,1), (59891519,109761667709,0), (60045300,146243817568,0), (60294719,223025847584,0), (60593400,263309968693,0), (61632900,274715882443,1), 
  (61731119,289698597959,0), (61809300,209149160068,0), (61857119,257727476084,1), (62140619,95970881084,0), (62764319,243107168459,1), (63069300,48775100068,1), 
  (63098219,140419381334,0), (63255719,10633908209,1), (63577019,162643631459,1), (63762300,176141136943,1), (63841619,203290160459,1), (64030619,334976619209,1), 
  (64219619,107376794834,1), (64278900,9787613068,1), (64320419,225514410584,1), (64329300,247687323193,0), (64830719,149924309459,0), (65334719,22039821959,0), 
  (65412900,152879985568,1), (65488500,330086409193,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1058696914275, 138542459399, [
  (22680,482275223774,1), (38999,73821788212,1), (45360,826007988149,0), (68040,111043838249,0), (90720,454776602624,1), (113400,798509366999,1), 
  (136080,83545217099,1), (158760,427277981474,1), (181440,771010745849,1), (197759,747538006387,1), (204120,56046595949,1), (226800,399779360324,1), 
  (249480,743512124699,1), (272160,28547974799,0), (294840,372280739174,0), (317520,716013503549,1), (340200,1049353649,1), (356519,362557310287,1), 
  (362880,344782118024,0), (430920,317283496874,0), (453600,661016261249,1), (476280,1004749025624,1), (498960,289784875724,1), (515279,1036273528462,0), 
  (521640,633517640099,0), (567000,262286254574,0), (589680,606019018949,0), (612360,949751783324,1), (635040,234787633424,0), (657720,578520397799,1), 
  (674039,651292832362,1), (680400,922253162174,1), (703080,207289012274,1), (725760,551021776649,0), (748440,894754541024,0), (793800,523523155499,0), 
  (816480,867255919874,1), (832799,266312136262,1), (839160,152291769974,0), (861840,496024534349,0), (884520,839757298724,1), (907200,124793148824,0), 
  (929880,468525913199,1), (952560,812258677574,0), (975240,97294527674,1), (991559,940028354437,0), (997920,441027292049,0), (1020600,784760056424,1), 
  (1043280,69795906524,1), (1088640,757261435274,0), (1111320,42297285374,0), (1134000,386030049749,0), (1150319,555047658337,1), (1156680,729762814124,0), 
  (1224720,702264192974,1), (1270080,331032807449,1), (1292760,674765571824,0), (1309079,170066962237,0), (1315440,1018498336199,0), (1360800,647266950674,0), 
  (1383480,990999715049,1), (1406160,276035565149,0), (1428840,619768329524,0), (1451520,963501093899,0), (1467839,843783180412,0), (1474200,248536943999,1), 
  (1496880,592269708374,1), (1519560,936002472749,0), (1542240,221038322849,1), (1564920,564771087224,1), (1587600,908503851599,0), (1610280,193539701699,0), 
  (1626599,458802484312,1), (1632960,537272466074,0), (1655640,881005230449,1), (1678320,166041080549,1), (1701000,509773844924,0), (1723680,853506609299,1), 
  (1746360,138542459399,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 657351917524, [
  (2551500,769337252524,1), (3928619,754803662,0), (4438919,11953337162,1), (4949219,23151870662,0), (6804000,955979477524,0), (7654500,993307922524,0), 
  (9355500,1067964812524,1), (9541919,123938672162,0), (10052219,135137205662,0), (11907000,102091298149,1), (12093419,179931339662,0), (12757500,139419743149,1), 
  (13114019,202328406662,0), (14134619,224725473662,1), (15309000,251405078149,1), (17010000,326061968149,1), (17196419,291916674662,1), (17706719,303115208162,0), 
  (17860500,363390413149,1), (18711000,400718858149,1), (19561500,438047303149,1), (21278819,381504942662,1), (21789119,392703476162,1), (22299419,403902009662,1), 
  (22963500,587361083149,1), (25515000,699346418149,1), (27216000,774003308149,1), (27912719,527085878162,1), (28066500,811331753149,0), (28423019,538284411662,0), 
  (29953919,571880012162,1), (30464219,583078545662,1), (30618000,923317088149,0), (31995119,616674146162,0), (32319000,997973978149,0), (33169500,1035302423149,1), 
  (34020000,1072630868149,1), (34870500,32100463774,0), (35056919,683865347162,0), (35567219,695063880662,1), (35721000,69428908774,0), (38272500,181414243774,1), 
  (39139319,773453615162,0), (39649619,784652148662,1), (40159919,795850682162,0), (40670219,807049215662,0), (42525000,368056468774,1), (45773219,919034550662,0), 
  (45927000,517370248774,0), (46283519,930233084162,1), (47814419,963828684662,0), (48478500,629355583774,0), (50365919,1019821352162,0), (51030000,741340918774,0), 
  (52917419,1075814019662,0), (53427719,9153703787,1), (53581500,853326253774,0), (53938019,20352237287,0), (55468919,53947837787,0), (56999819,87543438287,0), 
  (58530719,121139038787,0), (58684500,1077296923774,0), (61236000,111423409399,1), (62086500,148751854399,0), (62937000,186080299399,1), (63123419,221925840287,0), 
  (63633719,233124373787,0), (63787500,223408744399,0), (64638000,260737189399,1), (65674919,277918507787,1), (66339000,335394079399,0), (66695519,300315574787,1), 
  (67205819,311514108287,1), (67716119,322712641787,1), (68226419,333911175287,0), (68890500,447379414399,0), (71288219,401102376287,0), (71442000,559364749399,0), 
  (72308819,423499443287,1), (72819119,434697976787,1), (73143000,634021639399,0), (73329419,445896510287,0), (74860319,479492110787,0), (75370619,490690644287,1), 
  (75880919,501889177787,1), (76391219,513087711287,1), (79096500,895320754399,1), (79947000,932649199399,0), (80473619,602675979287,1), (80983919,613874512787,1), 
  (81494219,625073046287,1), (82498500,1044634534399,1), (83535419,669867180287,0), (84045719,681065713787,0), (84199500,41432575024,1), (86751000,153417910024,1), 
  (89148719,793051048787,0), (89302500,265403245024,0), (91003500,340060135024,1), (91189919,837845182787,1), (93555000,452045470024,1), (93741419,893837850287,1), 
  (95256000,526702360024,0), (96957000,601359250024,0), (99354719,1017021718787,1), (99508500,713344585024,1), (99865019,1028220252287,1), (101906219,1073014386287,1), 
  (102060000,825329920024,0), (103437119,28751137412,0), (104457719,51148204412,0), (104611500,937315255024,1), (105462000,974643700024,0), (106312500,1011972145024,1), 
  (107163000,1049300590024,1), (109050419,151935005912,0), (109560719,163133539412,0), (109714500,83427075649,1), (111415500,158083965649,0), (112112219,219126206912,1), 
  (112266000,195412410649,1), (113643119,252721807412,0), (113967000,270069300649,0), (114153419,263920340912,0), (114663719,275118874412,0), (117215219,331111541912,0), 
  (119070000,494039970649,0), (119920500,531368415649,0), (121807919,431898343412,0), (122472000,643353750649,0), (123322500,680682195649,1), (124869719,499089544412,0), 
  (125023500,755339085649,0), (125380019,510288077912,1), (125890319,521486611412,1), (126400619,532685144912,0), (126910919,543883678412,1), (127421219,555082211912,0), 
  (129462419,599876345912,0), (130126500,979309755649,1), (130993319,633471946412,1), (131503619,644670479912,0), (132524219,667067546912,1), (132678000,13436241274,1), 
  (133034519,678266080412,1), (133528500,50764686274,1), (134379000,88093131274,0), (137116919,767854348412,0), (137781000,237406911274,1), (139482000,312063801274,0), 
  (140178719,835045549412,1), (140332500,349392246274,0), (142033500,424049136274,1), (142219919,879839683412,0), (142730219,891038216912,1), (142884000,461377581274,1), 
  (144585000,536034471274,0), (144771419,935832350912,0), (145281719,947030884412,1), (145435500,573362916274,0), (147833219,1003023551912,1), (148853819,1025420618912,1), 
  (149364119,1036619152412,0), (150384719,1059016219412,0), (152239500,871990476274,1), (152936219,37150037537,0), (153940500,946647366274,0), (154977419,81944171537,1), 
  (155641500,1021304256274,0), (157342500,18102296899,0), (159570119,182730973037,1), (159894000,130087631899,1), (160590719,205128040037,0), (162631919,249922174037,0), 
  (163142219,261120707537,1), (164997000,354058301899,1), (165847500,391386746899,1), (166698000,428715191899,1), (167224619,350708975537,1), (167734919,361907509037,0), 
  (168245219,373106042537,0), (168399000,503372081899,0), (168755519,384304576037,0), (170100000,578028971899,1), (170950500,615357416899,1), (172651500,690014306899,0), 
  (172837919,473892844037,0), (175203000,801999641899,1), (175389419,529885511537,1), (176053500,839328086899,1), (178605000,951313421899,1), (181156500,1063298756899,1), 
  (182533619,686664980537,0), (182857500,60096797524,0), (183708000,97425242524,0), (184558500,134753687524,0), (185409000,172082132524,0), (186105719,765054715037,1), 
  (186259500,209410577524,0), (187960500,284067467524,1), (188146919,809848849037,0), (188657219,821047382537,0), (190512000,396052802524,0), (191362500,433381247524,1), 
  (193249919,921834184037,0), (193914000,545366582524,1), (195801419,977826851537,1), (196311719,989025385037,0), (196465500,657351917524,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 1520216667901, [
  (396900,642687140026,0), (1190700,2121204632401,0), (2511119,2139389967488,1), (4365900,1568121505651,1), (7614119,193644771863,1), (14288400,2264919145651,0), 
  (18257400,3190353511276,0), (18654300,2312823983401,1), (19051200,1435294455526,0), (21035700,281223364276,1), (22299419,666160671488,1), (24000419,1095437788988,1), 
  (25004700,1206657729901,1), (34206419,437523945863,1), (35721000,148396314151,1), (36117900,2504443334401,0), (36514800,1626913806526,0), (36911700,749384278651,1), 
  (38102400,1350372243151,1), (38896200,2828889735526,1), (39139319,1682427586613,1), (39309419,1725355298363,1), (47247419,495071965238,1), (50195819,1239152302238,1), 
  (51200100,1494086756401,0), (56092619,2727312976238,0), (56999819,2956260772238,1), (57680219,3127971619238,0), (57947400,2743967523151,1), (60725700,3068413924276,1), 
  (62102819,1010515576613,0), (65221319,1797523625363,0), (66298619,2069399133113,0), (67772819,2441439301613,1), (67869900,207188615026,0), (70607819,3156901164113,0), 
  (72235800,255093452776,0), (73823400,3212128437526,0), (74617200,1457069381776,1), (85730400,2754854986276,0), (92890919,2313278307113,0), (93668400,1372147169401,0), 
  (108353700,1239320119276,1), (109163819,3186452849738,0), (114266819,1240707654113,1), (115684319,1598438585363,1), (116364719,1770149432363,0), (119880119,2657322141863,1), 
  (120260700,782046668026,1), (121451400,1383034632526,0), (124189319,511247624738,1), (125420400,2308468998151,0), (126214200,553409942401,0), (129292319,1799078977238,1), 
  (129462419,1842006688988,1), (142884000,2500088349151,0), (143280900,1622558821276,0), (143677800,745029293401,0), (144074700,3101076313651,1), (145265400,468487730026,1), 
  (145792019,2729490468863,1), (154410419,1670917982738,0), (154637219,1728154931738,0), (158363100,612202243276,0), (159229919,2887203148988,1), (161935200,2415166136776,0), 
  (163125900,3016154101276,0), (164332919,941457953363,1), (167848319,1828630662863,0), (169265819,2186361594113,0), (169946219,2358072441113,1), (173461619,11668602488,1), 
  (175032900,2558880650026,1), (177373919,999005972738,0), (179471819,1528447750988,1), (180986400,2330243924401,1), (181780200,575184868651,0), (182873819,2387001985988,1), 
  (192893400,1872970473151,1), (197656200,1043345783026,0), (199640700,3122851239901,0), (203455919,1114102011488,1), (205553819,1643543789738,1), (209563200,586072331776,0), 
  (210753900,1187060296276,1), (211944600,1788048260776,0), (212811419,241549609613,1), (213321719,370332744863,0), (214326000,2990024189776,0), (217501200,2436941063026,1), 
  (217914419,1529380962113,0), (223527719,2945995449863,1), (227043119,599591611238,1), (227423700,3133738703026,0), (227440019,699756271988,0), (227950319,828539407238,0), 
  (229805100,1102138083901,1), (232583400,1426584485026,1), (233377200,2905101977401,1), (233733719,2288081606738,0), (236455319,2974924994738,0), (250840800,3096721328401,0), 
  (251237700,2219191800526,1), (254412900,1666108673776,0), (257191200,1990555074901,0), (259135319,2231466798488,0), (265526100,2963894278276,0), (266392919,829472618363,1), 
  (269098200,1533281623651,0), (269908319,1716645327863,0), (270288900,2134269588151,1), (272273400,980198496901,0), (275051700,1304644898026,1), (276598919,171558775238,0), 
  (277109219,300341910488,0), (281021519,1287679280738,0), (282195900,1676996136901,1), (282212219,1588173262988,0), (285217319,2346562837238,1), (286164900,2602430502526,1), 
  (286561800,1724900974651,1), (286634819,2704293768488,0), (287315219,2876004615488,1), (289639919,229106794613,1), (290320319,400817641613,0), (294742919,1516938147113,0), 
  (300056400,991085960026,0), (301247100,1592073924526,0), (302510819,243727102238,1), (304025400,1916520325651,1), (304819200,161461269901,0), (306803700,2240966726776,0), 
  (310618919,2289948028988,0), (315721919,344202833363,1), (316726200,2937764366776,1), (319107600,906163747651,1), (321489000,2108139676651,0), (321845519,1889600456363,1), 
  (321885900,1230610148776,1), (322679700,2709127641151,0), (322922819,2161475964113,0), (325077419,2705226979613,1), (325854900,2156044514401,1), (326778419,3134504097113,1), 
  (328592819,358823140988,1), (330180419,759481783988,1), (334586700,2251854189901,1), (336968100,220253570776,1), (338118419,2762774998988,0), (340386419,101567940863,1), 
  (342524700,869146373026,0), (343901819,988740650363,0), (344809019,1217688446363,0), (348324419,2104861155863,1), (354828600,2767919942026,1), (358003800,2214836815276,0), 
  (361575900,784224160651,1), (364354200,1108670561776,1), (367602419,502848724613,0), (369303419,932125842113,1), (372689100,2082009765151,1), (375467400,2406456166276,1), 
  (377451900,1252385075026,0), (378245700,2730902567401,0), (378658919,59573440238,1), (380359919,488850557738,0), (383761919,1347404792738,0), (385462919,1776681910238,0), 
  (392380319,288832306613,0), (393327900,1720545989401,1), (394478219,818274084863,0), (396106200,2044992390526,1), (396802919,1404952812113,1), (397483319,1576663659113,0), 
  (400075200,2970426756151,0), (407235719,804275917988,0), (407689319,918749815988,1), (408410100,710189411401,0), (411982200,2513153304901,0), (412111919,2034870321488,1), 
  (413172900,3114141269401,1), (415157400,1960070178151,0), (415854119,2979279979988,1), (419879819,761659276613,0), (423889200,2055879853651,1), (428652000,1226255163526,0), 
  (429842700,1827243128026,1), (431827200,673172036776,1), (433017900,1274160001276,0), (433941419,1076773566488,0), (437343419,1935327801488,0), (439044419,2364604918988,0), 
  (440291819,2679408138488,1), (441766019,3051448306988,1), (451064819,2164586667863,1), (451972019,2393534463863,1), (460817219,1392198926738,0), (461270819,1506672824738,0), 
  (464373000,3088011357901,0), (465693419,2622793330238,0), (467791319,3152235108488,0), (468738900,3135916195651,0), (478847819,2708959824113,0), (479852100,1200125252026,1), 
  (482630400,1524571653151,1), (483667319,691668442238,0), (485408700,1849018054276,0), (486599400,2450006018776,1), (486672419,1450058016488,0), (492625919,2952527927738,0), 
  (493873319,33754599113,1), (496424819,677670275363,1), (496521900,3146803658776,1), (500450519,1693626120113,1), (509068919,635053633988,0), (514382400,2460893481901,1), 
  (514852319,2094595833488,0), (515573100,3061881446401,1), (516439919,2495254476488,1), (519145200,1631268791776,1), (519501719,34376739863,1), (520335900,2232256756276,1), 
  (521372819,506581569113,0), (531052200,1173995340526,0), (532429319,63306284738,0), (533433600,2375971269526,1), (536608800,1822888142776,0), (537005700,945358614901,1), 
  (537248819,1279591450988,0), (540180900,392275488151,0), (540253919,2037981025238,1), (542959200,716721889276,1), (546207419,306874388363,1), (550006319,1265593284113,1), 
  (550103400,1089073128151,1), (551294100,1690061092651,1), (553675500,2892037021651,1), (554072400,2014507493776,1), (554469300,1136977965901,1), (554712419,2453259975863,1), 
  (566773200,3035751534901,1), (567980219,2568044944238,0), (569851319,3040249773488,1), (573083219,622299748613,1), (574444019,965721442613,0), (574954319,1094504577863,0), 
  (575124419,1137432289613,0), (575901900,2254031682526,0), (576598619,1509472458113,1), (583062419,3140725504613,1), (583289219,3197962453613,1), (586010819,651229293488,0), 
  (589396500,1520216667901,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1977318608974, [
  (56700,2082460395724,1), (753419,2171063302262,1), (2737919,1855326871637,0), (5159700,1844491558849,0), (11072819,3116095101512,0), (13454219,2090496075137,1), 
  (16499700,237813071974,0), (17180100,1499514512974,0), (17350200,1814939873224,1), (20598419,2247275544137,0), (20808900,1761435768724,0), (21092400,2287144702474,0), 
  (31581900,2336915962474,0), (34700400,1652561137474,1), (38855819,1929361620887,1), (41164200,704418634474,1), (42824819,1297888759637,0), (51370200,228480960724,1), 
  (51993900,1385040614974,0), (53938019,823195367387,1), (54334919,113332771637,1), (56716319,2321310293387,1), (57663900,2198489645599,1), (58700819,2005573862762,0), 
  (62272919,2083963597262,1), (64184400,1355488929349,0), (64978200,2827473943849,1), (68226419,1136754305387,0), (71782200,2510182161349,1), (71798519,1215144039887,1), 
  (72195419,505281444137,0), (74179919,189545013512,0), (76885200,2272213324474,0), (78075900,1246614298099,1), (78545819,2081786104637,0), (80133419,2475912269762,1), 
  (82611900,3190804141849,1), (83178900,1008645461224,0), (83575800,1744637968474,0), (89642700,60502958224,0), (89659019,1607092712387,1), (90055919,897230116637,0), 
  (92040419,581493686012,1), (92437319,3105207638387,0), (94421819,2789471207762,1), (94802400,3161252456224,1), (100188900,215416004974,1), (100375319,1842261915887,0), 
  (103153619,106800293762,1), (109034100,449651997349,0), (109900919,973442358512,1), (112322700,80722532599,0), (120260700,1866266485099,0), (120617219,1208611562012,0), 
  (121014119,498748966262,0), (126951300,1338691129099,1), (132127319,24055574012,0), (134549100,2493384361099,1), (137781000,2019313109599,0), (138477719,1600560234512,1), 
  (138744900,573146936224,0), (139652100,2255415524224,1), (142884000,1781344272724,0), (146018819,1047477107762,0), (152409600,43705157974,0), (155698200,2908352241349,1), 
  (161101019,3174887402387,1), (163879319,1439425780262,0), (165863819,1123689349637,1), (169435919,1202079084137,0), (171817319,176480057762,1), (172141200,1063704917599,1), 
  (174198719,2384457579512,0), (174595619,1674594983762,0), (177244200,825736080724,0), (178094700,2402862881974,0), (181342919,2541237048512,0), (181553400,2349358777474,0), 
  (181836900,2875067711224,0), (186656400,2111389940599,0), (189677819,568428730262,0), (192059219,2776406252012,0), (195444900,2240484146224,0), (199073700,2502405401974,1), 
  (199203419,2933185721012,0), (199600319,2223323125262,0), (201584819,1907586694637,0), (206047800,2500538979724,1), (209279700,2026467728224,0), (210316619,2458492328762,0), 
  (211110419,1038767137262,0), (216197100,1919459519224,1), (217460819,2615271797762,0), (218408400,2786412654349,0), (224928900,1943411938099,0), (226403100,1443521845474,0), 
  (228177119,2850441001262,0), (229635000,969450593974,1), (232939919,799242948512,1), (234924419,483506517887,0), (239217300,2570529814099,1), (239290319,2375747609012,0), 
  (243259319,1744274747762,0), (244320300,2332560977224,0), (245640719,718675721387,1), (246815100,491646497974,1), (246985200,807071858224,0), (250443900,753567753724,1), 
  (250800419,1191191621012,0), (253181819,165592594637,1), (259572600,1513512679849,0), (260933400,803339013724,0), (263501219,1110624393887,0), (264675600,1275543842974,0), 
  (268660919,1583140293512,0), (270799200,2930127167599,0), (271042319,557541267137,0), (275011319,3159644954012,1), (276598919,320194571012,0), (278980319,2528172092762,1), 
  (281005200,2454189493849,0), (281361719,1502573066387,1), (282552419,2606561827262,0), (286521419,1975088966012,0), (287695800,1926614137849,1), (290887319,633753509012,0), 
  (294102900,873329848099,1), (295293600,3081307369849,1), (296030700,1214574049474,0), (296840819,2920120765262,1), (299619119,1184659143137,0), (304025400,3105259788724,0), 
  (306366419,2051301207887,1), (312319919,1104091916012,0), (313210800,736769953474,0), (316442700,262698701974,0), (317479619,1576607815637,0), (320978700,2206888545724,0), 
  (321545700,24729865099,1), (321845519,235272358637,0), (322242419,2758986311012,1), (324380700,2048242654474,1), (325571400,1022643628099,1), (332885700,1651627926349,1), 
  (336798000,2439258115849,0), (340102919,3150934983512,0), (342087419,2835198552887,0), (342297900,2937281786224,1), (342581400,229414171849,0), (344792700,1096367306974,1), 
  (348040919,1887989261012,0), (350422319,862390234637,1), (352803719,3070367756387,0), (356189400,2828407154974,1), (357550200,2118233488849,0), (357963419,309307107887,1), 
  (359818200,3090328410724,1), (362313000,1249413931474,0), (362653200,1880264651974,1), (364313819,1885811768387,1), (368096400,2273146535599,0), (370664219,228739880762,1), 
  (376941600,2507382527974,0), (378205319,2909233302137,0), (382174319,2277760440887,1), (385673400,2531334946849,1), (386143319,1646287579637,0), (388168200,690420467599,1), 
  (388524719,620688553262,0), (393271200,452451630724,0), (393287519,1803067048637,1), (395668919,777468022262,1), (398050319,2985445544012,0), (399564900,2422460315599,1), 
  (400034819,2669709113387,1), (402626700,1632963703849,0), (403193700,2684381571349,0), (404003819,2038236252137,1), (404100900,1133073611224,1), (405688500,843467092099,1), 
  (407559600,1079569506724,1), (411188400,1341490762474,1), (413529419,1169416694762,1), (415894500,367529418349,0), (416858400,2154939793099,1), (417895319,3061657785887,1), 
  (420317100,2101435688599,1), (425436419,2508574659137,1), (429405419,1877101797887,1), (433771319,535766340887,0), (442106219,1796534570762,0), (442503119,1086671975012,0), 
  (445151700,2883466611349,1), (448440300,2514537146599,0), (453616319,611978582762,1), (454563900,935543923099,0), (454847400,1461252856849,0), (455203919,1006104747887,1), 
  (457585319,3214082269637,1), (461157419,58895456012,1), (467110919,2345262712262,1), (467507819,1635400116512,1), (468455400,826669291849,0), (480645900,797117606224,1), 
  (484971419,2737211384762,1), (485368319,2027348789012,1), (486315900,1610566636849,0), (489207600,505644664849,0), (490851900,321179932474,1), (491418900,1372597799974,0), 
  (493630200,2239550935099,1), (495687719,2972380588262,1), (499413600,29706991099,1), (500434200,1922259152599,0), (502831919,3129160057262,0), (503042400,291628246849,1), 
  (505537200,1684290315724,1), (511263900,2602881133099,1), (511490700,3023448280099,1), (514892700,2864802388849,1), (518294700,2706156497599,1), (520692419,287532181637,0), 
  (521089319,2811246134012,1), (523057500,1837336940224,1), (524021400,391170766849,1), (525058319,2179773272762,0), (528840900,2861069544349,1), (534227400,3148809641224,1), 
  (536171519,1705079880512,0), (537686100,3095305536724,1), (540934319,2887458375887,0), (542918819,2571721945262,0), (548912700,1278343476349,0), (549269219,914650057637,1), 
  (550459919,2018638818512,1), (554015700,1040374639474,0), (554032019,2097028553012,1), (555603300,750768120349,0), (560779319,2963670617762,1), (562366919,124220234762,1), 
  (563371200,2220886712599,0), (563938200,38728031974,1), (564748319,2332197756512,0), (567396900,3218800475599,1), (568320419,2410587491012,0), (574273919,1463378199137,1), 
  (576655319,437779172762,0), (577035900,1691444934349,1), (577602900,2742862801849,1), (584990219,1698547402637,1), (585387119,988684806887,1), (588886200,1031042528224,1), 
  (589396500,1977318608974,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 2375895249124, [
  (640019,10368495651212,1), (1965600,9053746679374,1), (4609019,7679292259337,1), (8011019,5374260780587,1), (8618400,4709234131999,1), (8864100,9047006821249,1), 
  (10279019,3837573128087,1), (11602019,7611893678087,1), (12644100,13266158007499,0), (13019519,13657546416212,0), (13116600,3284428124374,0), (13397519,8730710126837,0), 
  (13967100,2131912384999,1), (14248019,1148369736212,1), (15854519,11736686850587,0), (16688700,12456027060874,1), (18219600,10381498729999,1), (18824400,4891210301374,1), 
  (19351019,11702987559962,0), (19826100,12875246236249,1), (19918019,11318815646837,0), (20485019,10934643733712,1), (21205800,1664166231124,0), (21489300,1279994317999,1), 
  (21527100,10570214757499,0), (22564019,4855291704962,0), (23190300,12987127881124,0), (23322600,3466404293749,0), (24265019,3702775965587,1), (24737519,1047271864337,1), 
  (25304519,663099951212,1), (25515000,9836918193499,0), (26478900,8530733688874,1), (26722019,6708752689337,0), (28706519,12370233514337,0), (28990019,5172065036837,1), 
  (30407519,11217717774962,0), (30977100,7105927681249,0), (31541519,10449373948712,1), (31825019,3251205471212,0), (32734800,4724061819874,1), (33112800,13553275963624,1), 
  (33620519,4370021919962,0), (37022519,2064990441212,0), (38629019,12653307555587,0), (38723519,912474701837,0), (42468300,875602830499,1), (42598019,9964104163712,1), 
  (42695100,568265299999,1), (43165019,9579932250587,1), (44015519,1997591859962,0), (44963100,11507055036874,0), (46040400,10047201766999,0), (47039519,4619396670587,1), 
  (48268019,6122385032462,0), (49685519,12168037770587,1), (49874519,2698537104962,1), (50252519,11783865857462,1), (50349600,4207788687499,1), (51481019,13286854219337,1), 
  (51670019,3817353553712,0), (52237019,3433181640587,0), (52674300,1057578999874,0), (52957800,673407086749,1), (57947400,7924146457624,1), (59100300,11032569024874,0), 
  (60080519,9795607710587,1), (60328800,4697102387374,1), (60895800,3928758561124,0), (60914700,8573868780874,0), (63577019,9761908419962,1), (64333019,13920400883087,0), 
  (64581300,12946688732374,1), (64994519,1795396116212,1), (65753100,6688056477499,0), (66339000,10564822870999,0), (66603600,5535540738124,1), (67076100,9565975896874,0), 
  (67548600,13596411055624,1), (67735019,11615369404337,1), (69247019,5920189288712,1), (69741000,5954759913499,1), (70270200,9908360689624,1), (72462600,2266709547499,0), 
  (73653300,653187512374,1), (74787300,13128664901749,0), (75070800,12744492988624,1), (76051019,1310126331212,1), (76960800,841903539874,1), (77565600,9363780153124,0), 
  (77941019,4700274968087,1), (79096500,7289251822249,0), (80303519,5434919503712,1), (80306100,10320840006874,0), (81437519,4666575677462,1), (82441800,2756023247374,0), 
  (82571519,3898231851212,0), (83044019,1242727749962,0), (83138519,3514059938087,0), (83613600,10509556034374,0), (84086100,527826151249,0), (84199500,374157385999,1), 
  (85690019,8791368849962,0), (87107519,824856546212,0), (87296519,5367520922462,0), (87544800,9853093852999,0), (88130700,13729860246499,0), (90266400,6165043486999,1), 
  (90663300,5627202808624,1), (90793019,5333821631837,0), (92969100,11844047943124,1), (94764600,4740237479374,0), (95707019,11345775079337,0), (96179519,8690270978087,1), 
  (96276600,12032763970624,1), (96746519,8306099064962,1), (98353019,4882251137462,0), (99073800,12912989441749,0), (99621900,7499535395749,1), (100904519,10159560049337,0), 
  (101566019,12046720324337,1), (101849519,4848551846837,0), (102416519,4464379933712,0), (102983519,4080208020587,0), (103267019,10894204584962,1), (104023019,1040532006212,1), 
  (104176800,5997895005499,1), (104554800,814944107374,0), (105062519,12013021033712,0), (105121800,46600281124,0), (105818519,2159348454962,1), (109393200,12941296845874,1), 
  (109979100,2805898197499,1), (110071019,6284141627462,1), (110165519,8555473815587,0), (110243700,11788781106499,1), (110829600,1653382458124,1), (113532300,7332386914249,1), 
  (113567519,6250442336837,0), (113910300,2149436016124,0), (114137100,1842098485624,1), (115457519,9640590973712,0), (116405100,12780888222499,0), (116631900,12473550691999,0), 
  (117482400,11321034952624,1), (117631019,5832571133087,0), (117725519,8103903321212,1), (117914519,12646567697462,0), (118389600,10091684830624,1), (118481519,12262395784337,0), 
  (119710019,13765384146212,0), (120466019,3911711567462,0), (120560519,6183043755587,0), (121316519,10341536218712,1), (121411019,12612868406837,1), (121694519,5414699929337,1), 
  (121791600,5481621873124,0), (121883519,9957364305587,1), (124116300,2331412185499,0), (124399800,1947240272374,1), (125380019,9923665014962,1), (127234800,12117686182999,0), 
  (127253700,2750631360874,1), (128026019,3460141073087,1), (129389400,9197979643249,1), (129727019,2307625333712,1), (131147100,6816113781874,0), (135302519,10206739056212,1), 
  (135775019,7551234954962,0), (136023300,208356876124,0), (136342019,7167063041837,1), (136436519,9438395229962,0), (137667600,11992324821874,0), (138043019,6014547302462,1), 
  (138421019,1087711013087,0), (138518100,10839809082499,0), (138744900,10532471551999,0), (138990600,858079199374,0), (139271519,7517535664337,1), (140878019,4093687736837,1), 
  (141712200,11182193875249,0), (143524019,11642328836837,0), (143847900,3617377115749,0), (144244800,3079536437374,0), (144374519,4059988446212,0), (144849600,11601413050624,0), 
  (146512800,6161132374,1), (147587519,11224457633087,0), (148402800,2115736725499,1), (151502400,7256900503249,0), (151745519,13077918617462,0), (152501519,3224246038712,1), 
  (152655300,10365323070499,0), (153260100,4875034641874,0), (153635519,2455902212462,1), (153883800,4029856432999,1), (154013519,11541230964962,0), (154297019,4343062487462,0), 
  (154791000,2800506310999,0), (155055600,11783389219999,1), (155528100,1801659336874,1), (155998019,3190546748087,0), (156605400,341806066999,0), (157132019,2422202921837,1), 
  (158136300,12279442777999,1), (158833019,1269687182462,0), (161103600,12929165101249,0), (161708400,7438876672624,0), (162802019,12592648832462,1), (166206600,6014070664999,1), 
  (167113800,4784720542999,0), (167621519,2321105049962,1), (167718600,13306597156249,0), (169795019,12525250251212,1), (169986600,10233221851249,1), (170362019,12141078338087,1), 
  (170456519,400245484337,0), (170645519,4942909860587,1), (171212519,4558737947462,0), (171307019,6830070135587,0), (172594800,6698840250499,1), (173291519,12491550960587,1), 
  (173766600,440207995624,1), (174047519,2637878381837,0), (174425519,11723207134337,1), (174709019,4525038656837,1), (174768300,8424243930499,0), (175276019,4140866743712,0), 
  (175373100,2933955501874,0), (175465019,8683531119962,0), (176563800,1320433466749,1), (176904000,859427170999,1), (177981300,13411738942999,1), (183821400,5497797532624,0), 
  (184974300,8606220099874,1), (185352300,3423269201749,1), (185919300,2654925375499,0), (185938200,7300035595249,1), (187469100,5225507264374,1), (189356519,6277401769337,0), 
  (191152019,7396218218087,0), (191627100,4261707552499,0), (192002519,13826042869337,1), (192572100,12322577869999,1), (192628800,12245743487374,1), (192758519,3972370290587,0), 
  (192853019,6243702478712,1), (193136519,13057699043087,0), (193176900,6832289441374,1), (194707800,4757761110499,1), (194764500,4680926727874,1), (195404519,11521011390587,1), 
  (195558300,3605245371124,0), (195841800,3221073457999,0), (196465500,2375895249124,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 12805219094153, [
  (567000,11268531441653,1), (3153719,11722896006064,1), (3402000,3585093179153,0), (3531719,6539945107939,1), (3588419,6463110725314,0), (4212119,5617932516439,0), 
  (5383919,13371465303439,1), (5386500,12218851437278,0), (5856419,3389735420314,0), (6142500,10169934567278,0), (6804000,8377132306028,0), (6993000,7864903088528,0), 
  (7087500,7608788479778,1), (7654500,6072100827278,0), (7938000,5303757001028,1), (8011019,470028880564,1), (8694000,3254840131028,1), (11056500,10864139954153,1), 
  (11431919,505076142814,0), (13114019,7567099486189,1), (13608000,3949045517903,1), (13737719,6721921277314,1), (13891500,3180701691653,1), (14021219,6337749364189,0), 
  (14742000,875670212903,1), (15592500,12582803776028,1), (16119119,3494877207064,1), (16534919,7602146748439,0), (16856219,2496030232939,0), (17010000,8741084644778,1), 
  (17293500,7972740818528,0), (18046919,882508197814,1), (18049500,5923823948528,0), (20314919,11821297934689,0), (20412000,13533123771653,0), (23247000,5849685509153,1), 
  (24003000,3800768639153,1), (24094919,2028284079064,1), (24853500,1495737160403,1), (25644719,4598865967939,0), (25701419,4522031585314,1), (25798500,12946756114778,1), 
  (26325119,3676853376439,0), (26554500,10897839244778,0), (28066500,6800005504778,0), (28917000,4494974026028,1), (29122319,4557078847564,0), (30618000,13897076110403,1), 
  (30901500,13128732284153,0), (31752000,10823700805403,0), (32602500,8518669326653,0), (33264000,6725867065403,0), (33866219,7470045529189,0), (33979619,7316376763939,1), 
  (34965000,2115804107903,1), (35154000,1603574890403,0), (36134219,4396670224189,1), (37797419,6813583347814,0), (38024219,6506245817314,1), (38477819,5891570756314,0), 
  (39406500,4090582538528,1), (41863500,11443767752903,0), (41955419,5849783635939,0), (42276719,743667120439,0), (42900419,13910653953439,0), (43505219,8420365524814,1), 
  (46777500,12137973139778,0), (47757719,2657786827939,1), (48759419,10641822762814,1), (49612500,4454534877278,1), (50274000,2661732616028,0), (50463000,2149503398528,1), 
  (52447500,10783261656653,1), (52825500,9758803221653,0), (53541119,8832844842064,1), (55657919,10635082904689,0), (56338319,9713070313189,1), (56735219,9175229634814,1), 
  (58968000,7123518694778,1), (59437919,842069049064,0), (59910419,4872504207814,0), (60669000,2513455737278,1), (60760919,3719988468439,1), (61803000,13452245474153,0), 
  (62216219,11089349342314,1), (64389719,12814753022314,1), (65013419,11969574813439,0), (65448119,6709789532689,1), (66185219,5710942558564,0), (66619919,451157277814,1), 
  (67284000,12609763208528,1), (67473000,12097533991028,1), (67602719,3790082992939,0), (67945500,10816960947278,1), (68320919,12158290840939,1), (68323500,9792502512278,1), 
  (68796000,8511929468528,0), (70116419,5054480377189,1), (70308000,4414095728528,1), (74595719,12996729191689,1), (74973719,7813778293564,0), (75540719,7045434467314,0), 
  (76828500,754352766653,0), (77301000,13485944764778,1), (77600819,8924506912564,1), (77770919,8694003764689,0), (78451319,7771991173189,1), (79663500,7083079546028,0), 
  (82250219,2624087537314,1), (83065500,11875118672903,1), (83705519,9993448411189,0), (84294000,8545628759153,1), (84329219,9148270202314,1), (85144500,6240597280403,0), 
  (85179719,7995754462939,1), (85463219,7611582549814,0), (86184000,3423336584153,0), (88168500,12057094842278,0), (89488919,2156341383439,1), (91756919,13095131120314,1), 
  (92137500,1300281274778,0), (95461319,12746006469439,0), (95539500,6092320401653,1), (97143419,5795864770939,1), (97524000,713913617903,1), (97767119,4950686562064,0), 
  (100642500,6274296571028,0), (100926000,5505952744778,0), (101965500,2688692048528,1), (102343500,1664233613528,1), (103194000,13371367176653,1), (103855500,11578564915403,0), 
  (104044500,11066335697903,0), (105818519,8052369271189,1), (106029000,5687928914153,0), (107122619,6285178470814,0), (107292719,6054675322939,0), (107576219,5670503409814,0), 
  (109053000,11504426476028,1), (109277219,3365471931064,0), (109919819,7165403941939,1), (111982500,3564873604778,1), (112546919,8276132560939,0), (113022000,747612908528,1), 
  (113397419,7123616821564,1), (113869919,11154051980314,0), (114342419,1172322097189,1), (115857000,7076339687903,1), (118503000,13917295684778,1), (118786500,13148951858528,1), 
  (118821719,9114570911689,1), (119199719,3931620013564,0), (119256419,3854785630939,1), (121054500,7002201248528,1), (121527000,5721628204778,0), (121716000,5209398987278,1), 
  (122377500,3416596726028,0), (123679019,11873868828064,0), (124132619,11259193767064,0), (124359419,10951856236564,1), (124362000,12050354984153,1), (124983119,10106678027689,0), 
  (125380019,9568837349314,0), (125874000,7952521244153,0), (127099919,11908916090314,1), (127858500,2574114460403,1), (128425500,1037426807903,0), (128555219,5266111922314,0), 
  (130407419,12097632117814,0), (130879919,2115902234689,0), (136363500,7548129756653,1), (136647000,6779785930403,0), (136890119,7983622718314,0), (136930500,6011442104153,1), 
  (137686500,3962525234153,1), (137875500,3450296016653,1), (138537000,1657493755403,1), (138726000,1145264537903,1), (138761219,5448088091689,0), (139044719,5063916178564,0), 
  (139387500,13364627318528,1), (139762919,13432124026564,1), (141558419,6328313562814,0), (143070419,13620840054064,0), (145187219,1410913074814,1), (146245619,9318114627064,1), 
  (146415719,9087611479189,1), (146982719,8319267652939,0), (150668219,3325032782314,1), (150895019,3017695251814,1), (151348619,2403020190814,1), (154145819,3283245661939,0), 
  (155547000,11605524347903,0), (155736000,11093295130403,1), (156397500,9300492869153,1), (156772919,4393974280939,0), (157623419,3241458541564,1), (159003119,6042543578314,0), 
  (159232500,1617054606653,0), (159740219,5043696604189,0), (160874219,3507008951689,0), (160930919,3430174569064,0), (161157719,3122837038564,1), (161311500,9994698256028,0), 
  (161595000,9226354429778,0), (162634500,6409093733528,0), (163047719,5232412631689,1), (163198919,356799264064,0), (164106119,13139614183939,1), (165183419,11679760914064,0), 
  (167737500,6591069902903,0), (168528719,7146532339189,1), (168585419,7069697956564,1), (169209119,6224519747689,1), (169438500,1981006945403,1), (170289000,13688140508528,0), 
  (170667000,12663682073528,0), (170950500,11895338247278,0), (173631719,231437902939,0), (174352500,2675212332278,1), (176750219,10017711900439,1), (177754500,7467251459153,0), 
  (177940919,8404189865314,1), (177943500,6955022241653,1), (178038000,6698907632903,1), (179172000,3625532327903,0), (181156500,12259290586028,0), (181361819,8439237127564,0), 
  (182007000,9954259107278,1), (182857500,7649227628528,1), (183708000,5344196149778,1), (184461419,13580400905314,1), (185160719,3291333491689,0), (185311919,12427885165939,0), 
  (185409000,734133192278,0), (185598000,221903974778,1), (185784419,2446155282814,1), (186259500,12441266755403,0), (187299000,9624006059153,0), (188149500,7318974580403,0), 
  (188527500,6294516145403,0), (189661500,3221140840403,0), (190263719,10388404097314,0), (190641719,5205453199189,1), (191208719,4437109372939,0), (191322119,4283440607689,0), 
  (191362500,12623242924778,0), (191643419,13189489134064,1), (191719019,3745599929314,1), (192213000,10318211446028,0), (194953500,2890887792278,0), (195121019,13147702013689,1), 
  (195709500,841970922278,0), (195804000,585856313528,0), (196465500,12805219094153,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 24553685611687, [
  (1769040,14389709964862,1), (4745099,4483194631031,0), (5833739,62386889681,1), (6361740,11769253125862,0), (7602779,24405945654206,0), (7892640,2488468487737,0), 
  (8011019,16442668482356,1), (8879220,6035790616087,0), (11668860,6499223260762,0), (14594580,10061103482662,0), (14917079,12043697881331,1), (15853320,19805320765462,0), 
  (16023420,4761957430462,1), (16193520,14940491170837,1), (17656380,16721431281787,1), (20446020,17184863926462,1), (20718180,23381759080912,1), (21976920,7904079288337,1), 
  (28116839,15190672437056,0), (28525079,7227395265206,1), (34802460,3575472806137,1), (37982639,16112685028556,1), (39241379,12577494644831,0), (41572440,86383051987,0), 
  (42559020,3633705180337,0), (45280620,15158862574087,1), (45348660,4097137825012,0), (46079399,17913035930906,1), (46879560,20038250262262,1), (48172320,11640656632837,0), 
  (49601160,6341510580637,0), (51404220,3257621096962,1), (52594920,24063563128837,1), (53291639,20152555988681,0), (53581500,2388988181812,0), (53733899,7322022873281,1), 
  (54125820,14782778490712,0), (54295920,24961312231087,1), (54550379,16617365604956,0), (57187620,21443106289837,0), (59755439,3362221427681,1), (60639959,2923052272256,0), 
  (62817239,19303333864931,1), (63889560,3793844209387,0), (65708939,9136931869181,1), (66951360,10454172008512,0), (68482260,1173387370387,0), (72104699,2081109195281,0), 
  (72308819,23321367684731,0), (72512939,19339729098806,1), (72768780,10497846289162,1), (73721340,6965082254362,1), (74962379,22003860218456,0), (75064439,7402092387806,1), 
  (76255139,13601413891181,0), (77497560,10975837027387,0), (78432419,4759798408481,1), (79316939,4320629253056,1), (80491320,3475992500212,0), (82090260,8355380188387,1), 
  (83637479,16726551306581,0), (84658079,22040255452331,0), (84811860,19880537582137,0), (86614920,16796648098462,1), (87975720,22559226795337,1), (88842539,3471407129306,0), 
  (89336520,3099908416837,1), (99388739,7935889151306,0), (103028879,16799341774331,1), (103454820,15595605380587,1), (104457719,14149768748231,1), (106448580,8095760853412,0), 
  (110683379,6208328716706,0), (111177360,8573751591637,0), (111363779,9750798147206,1), (111857760,24065989477762,0), (113388660,14785204839637,1), (113745179,22149441153956,0), 
  (114511320,21430974545212,0), (115702020,17015019501712,0), (117759539,2694975473306,1), (119766719,18189639708356,0), (120532860,13511371654012,0), (121093499,4919937437531,1), 
  (122063760,4230587015887,0), (124002900,4245145109437,0), (124563539,12897772702931,0), (125992379,10248199676831,1), (130006739,16015631071556,0), (130364640,16682609698987,1), 
  (131367539,23100569932556,1), (132115979,16908527475956,1), (137389079,19140768486956,0), (139464299,24900920834906,1), (139872539,16937643663056,1), (141777659,21812178653381,0), 
  (142526099,15620136196781,1), (144448920,22098220499587,0), (144721080,3073218578662,0), (145129320,12368561310337,1), (145537560,21663904042012,1), (145979820,12817435861462,1), 
  (146660220,3087776672212,0), (148497300,7083973351687,1), (149449860,3551209316887,1), (149738339,17859656254556,0), (150180599,5029123139156,1), (150912720,5332149427837,1), 
  (150997079,14324465870831,1), (154212660,11109286218262,1), (155743560,1828501580137,1), (156032039,183704335931,1), (157086659,630152538131,0), (158805360,8488829379262,1), 
  (160352579,12589626389456,1), (162155639,6844032135056,1), (162427799,18349778737406,1), (163414379,3308841751331,1), (168092820,24488174190712,0), (168347279,3769848047081,1), 
  (168449339,14389977291806,0), (168551399,25010106536531,0), (168959639,17046829364681,0), (169623720,15207389552587,0), (171409079,19710960484331,1), (171511139,5109192653681,0), 
  (173808180,3291589981912,0), (175661579,16629497349581,1), (175763639,2027729518931,1), (176665860,17915194952887,0), (176767920,13933556366962,1), (178042979,3806243280956,0), 
  (178400880,671133142912,1), (181104779,19747355718206,1), (181598760,10429908519262,0), (182057339,9573674675681,1), (182227439,10459292033306,0), (183111959,10020122877881,1), 
  (183708000,20623000353187,0), (184064519,25068338910731,1), (186173759,739338239756,0), (187892460,8707200782512,0), (188180939,16234002474806,0), (188861339,19776471905306,0), 
  (195665339,4757372059556,1), (195835439,5642989417181,1), (199255140,2597654189362,0), (199475579,14506442040206,1), (199985879,17163294113081,1), (201772620,22086088754962,0), 
  (202316940,9257981988487,0), (204834420,3524519478712,0), (206075459,3468980780381,0), (206823899,22498835399156,0), (207130079,3915428982581,1), (208082639,18963645015431,0), 
  (208814760,24793894155262,1), (208916820,20812255569337,0), (209086920,5768892234337,1), (210191879,19856541419831,1), (210277620,1352937190837,1), (210345660,15513109517137,0), 
  (210549780,7549832345287,0), (212080680,23490944782537,1), (212795100,20841371756437,0), (213611580,14210160144412,1), (214206239,402075739181,1), (214478399,11907822341531,0), 
  (214870320,23954377427212,0), (215856900,2279802480187,0), (217540199,2627037703406,0), (223103160,22246227784012,0), (223561739,23889133333181,0), (227712179,10187540953706,0), 
  (229226760,10344986306887,1), (232849199,6666908663531,1), (233835779,16847868752831,1), (234465840,16136681190862,0), (235706879,1367762611331,0), (236115119,18626382514856,0), 
  (236319239,14644743928931,1), (236711160,4206323526637,0), (236983320,10403218681087,0), (239176919,9345597876731,1), (239772960,10866651325762,1), (240061439,8906428721306,0), 
  (244381979,21312350774831,1), (245760480,21088859346787,0), (247019220,5611179554212,0), (247189320,15789713294587,1), (248720220,6508928656462,1), (249587039,8057206597556,1), 
  (250081020,12271507353337,0), (252478739,23112701677181,1), (252598500,6538044843562,0), (253533359,23559149879381,1), (259861079,1015942017206,0), (260133239,12521688619556,0), 
  (261375660,17223685509262,1), (264793979,1476948312956,0), (265662180,1326247352662,0), (267957839,2816292919556,1), (269148539,9015614422931,0), (272602260,8015691338887,0), 
  (274489679,1513343546831,0), (274983660,24405678327262,0), (276446520,964721362837,1), (277551479,17454455984081,1), (277705260,10708938645637,0), (279508320,7625049161962,0), 
  (279558659,7727223143756,0), (280869120,13387627858837,1), (281277360,22682970590512,1), (282808260,13402185952387,1), (284849460,9435105460012,1), (285308039,17483572171181,0), 
  (285716279,9520294999331,0), (285886379,10405912356956,0), (287961599,16166064704906,0), (292860479,21494326944206,1), (295173839,18405584762681,0), (295922279,12213542306081,1), 
  (296348220,6424006444087,0), (297811080,8204946555037,0), (299137860,6887439088762,1), (299341980,24146058992287,0), (302403780,5584489716037,0), (303576779,1622529248456,0), 
  (304751160,14894390541262,0), (306282060,5613605903137,1), (307404720,12259375608712,1), (310194360,12722808253387,1), (310482839,22445455722806,1), (313426260,4339772717512,0), 
  (315823979,14943184846706,1), (316488060,11000100516637,1), (321437279,18946660572956,1), (321845519,10983383401106,0), (328497120,13302705646462,0), (329295899,4374008929406,1), 
  (331286760,13766138291137,0), (332153579,24296759952581,0), (332255639,9694992121931,1), (332765939,12351844194806,0), (336508139,6613528987181,1), (338430960,12492305105512,1), 
  (338873220,3645836924962,0), (339145380,9842732079412,0), (339553620,19138074811087,0), (341390700,23134271490562,1), (341849279,24333155186456,0), (346033739,5764306863431,0), 
  (347106060,1937687281762,0), (347972879,5771585910206,0), (348636960,17878799719012,1), (349980059,21266250145256,1), (350184179,17284611559331,1), (352259399,23044763907281,1), 
  (353245979,8003826921206,1), (353637900,24553685611687,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 12291969118808, [
  (356519,21821573163079,1), (5459519,16544264251204,1), (6293700,4879473152933,1), (8011019,34923857358079,0), (15665519,5989646427454,1), (15819300,30016448015933,0), 
  (17520300,40510407116558,0), (20768519,712337515579,0), (21602700,15252114807308,0), (22283100,11042399422433,1), (25174800,24678480380933,1), (28423019,13814621710579,0), 
  (30974519,32194214817454,1), (36077519,26916905905579,0), (38629019,3260003886829,1), (44566200,9792829726058,0), (49499100,10799764529933,1), (51386519,11084979169954,0), 
  (51540300,40207113500933,0), (52050600,5522455618058,0), (52220700,35997398116058,1), (53938019,29464572276829,1), (56489519,5807670258079,1), (61592519,530361346204,0), 
  (66695519,37289547559954,1), (66849300,8543260029683,1), (69247019,13632645541204,1), (75184200,30538113034808,0), (78756300,39964478608433,1), (82158300,18915901684058,0), 
  (84556019,39837213931204,0), (90323100,10435812191183,1), (91854000,32491323919433,1), (99865019,24005287195579,0), (103080600,26085762757433,1), (105121800,13456616602808,0), 
  (105632100,20808453845558,1), (107519519,37107571390579,0), (110735100,10253836021808,0), (115174019,8173360459954,0), (117725519,26552953566829,1), (120430800,23829258257183,1), 
  (122828519,21275644654954,1), (122982300,18551949345308,0), (126044100,20626477676183,0), (135739800,34201899911558,0), (138137519,5443717919329,0), (141863400,38350956573308,0), 
  (148343519,36925595221204,0), (148497300,7815355352183,0), (150895019,13268693202454,1), (153446519,31648286309329,1), (160914600,4551916048058,0), (161101019,2714075378704,1), 
  (166204019,39473261592454,0), (167718600,4491257324933,1), (168399000,281541940058,1), (173858519,10539050661829,1), (174012300,39115256484683,0), (176223600,14924557702433,1), 
  (176410019,28918643768704,0), (178961519,5261741749954,1), (184064519,42020927963704,1), (187790400,27432386410808,0), (191719019,13086717033079,1), (202078800,23101353579683,1), 
  (204476519,20911692316204,0), (205991100,9404613898058,1), (206841600,35669841011183,0), (209579519,15634383404329,0), (210753900,21973101329558,1), (212131019,34013976511204,1), 
  (212795100,9343955174933,0), (214682519,10357074492454,0), (214836300,38751304145933,0), (216537300,7208768120933,1), (217387800,33473995234058,0), (219785519,5079765580579,1), 
  (221300100,19777255552433,0), (222150600,4005987539933,0), (222337019,23459358687454,0), (224888519,41838951794329,1), (228104100,19716596829308,0), (229991519,36561642882454,0), 
  (230145300,7087450674683,1), (231846300,17581409775308,1), (233717400,16513816248308,1), (235094519,31284333970579,1), (236609100,30149897206808,1), (237646019,7627431951829,1), 
  (242749019,2350123039954,1), (245300519,20729716146829,1), (248005800,12182783417183,1), (250403519,15452407234954,0), (252768600,24751270848683,0), (254809800,12122124694058,0), 
  (255506519,10175098323079,1), (260423100,8919344113058,1), (262464300,38326693084058,0), (264335400,37259099557058,1), (265712519,41656975624954,1), (266546700,13068400774808,1), 
  (267227100,8858685389933,0), (268264019,18000073606204,0), (268417800,12000807247808,1), (270118800,22494766348433,1), (270815519,36379666713079,1), (273367019,12722764694329,0), 
  (275732100,19291985767433,0), (282536100,19231327044308,1), (283726800,22373448902183,0), (286124519,20547739977454,1), (287298900,31799814475808,1), (288676019,38927333084329,1), 
  (291227519,15270431065579,0), (293082300,17035481267183,1), (306536519,41474999455579,1), (312473700,2149830612308,1), (313154100,39976610353058,1), (317916900,10508602658933,0), 
  (319294019,7263479613079,0), (319958100,39915951629933,1), (321845519,25643072719954,0), (324397019,1986170701204,0), (329500019,38745356914954,0), (334756800,900260915933,0), 
  (337154519,9811145984329,0), (343091700,22895113921058,1), (343772100,18685398536183,0), (344809019,22913430179329,1), (349912019,17636121267454,1), (352463519,36015714374329,0), 
  (359761500,24848324805683,0), (360118019,7081503443704,0), (367772519,20183787638704,1), (370988100,18442763643683,0), (373029300,5813617489058,1), (373539600,13165454731808,0), 
  (374390100,39430681844933,0), (375427019,33286071833704,0), (378642600,2610836908058,1), (380683800,32018185879058,0), (383081519,4351860903079,0), (390379500,3557112988808,1), 
  (390736019,17454145098079,1), (393951600,12983478562433,0), (395839019,12176836186204,0), (396673200,38181112148558,0), (403647300,26558900797808,1), (406045019,1622218362454,1), 
  (408750300,16004282974058,0), (421354019,27826786752454,1), (424569600,33728761871183,1), (426457019,22549477840579,1), (426610800,21099615716558,0), (429008519,40929070947454,1), 
  (435626100,38884753336808,0), (441766019,6717551104954,0), (441919800,31472257370933,0), (443961000,18843111216308,1), (444131100,7281558588683,1), (444317519,25097144211829,1), 
  (447533100,28269476789933,1), (451972019,38199428406829,0), (457228800,41844899025308,1), (459626519,9265217476204,0), (462331800,31290281201558,0), (463352400,3957460561433,0), 
  (464729519,3987908564329,1), (466924500,13383826135058,1), (467281019,22367501671204,1), (469135800,31229622478433,1), (469832519,40747094778079,0), (472384019,17090192759329,1), 
  (478661400,14330102215808,0), (480038519,30192476954329,0), (480192300,36385613944058,1), (482233500,23756467789433,0), (485295300,25830996120308,1), (486315900,40534670605808,1), 
  (487693019,1258266023704,1), (487846800,20553687208433,0), (490058100,38399483551808,0), (490244519,19637859130579,1), (492796019,38017452237454,1), (495347519,14360550218704,1), 
  (495501300,4721760472808,0), (496011600,12073597715558,1), (497899019,32740143325579,1), (499753800,9938410661558,1), (501624900,8870817134558,0), (503155800,30926328862808,1), 
  (505553519,3805932394954,1), (513208019,16908216589954,1), (516933900,19243458788933,1), (520676100,17108271734933,0), (520862519,30010500784954,1), (525965519,24733191873079,1), 
  (526629600,32818881024308,0), (527480100,17047613011808,1), (530371800,30683693970308,0), (532242900,29616100443308,1), (535985100,27480913389308,1), (536171519,14178574049329,1), 
  (536325300,4357808134058,1), (543469500,23210539281308,1), (543639600,11648986653683,1), (543826019,27280858244329,0), (549593100,27359595943058,1), (551294100,37853555043683,1), 
  (551480519,40383142439329,1), (551634300,14730449788433,1), (554032019,16726240420579,0), (555206400,24156815362058,0), (562860900,8324888626433,0), (564238019,6171622596829,1), 
  (564902100,37732237597433,1), (566789519,24551215703704,0), (569494800,19825782530933,1), (570515400,34529457016433,0), (571892519,19273906791829,0), (574257600,32394269962433,0), 
  (578169900,18697530280808,0), (580211100,6068384126183,0), (582098519,8719288968079,1), (587201519,3441980056204,0), (588716100,16501684503683,0), (589396500,12291969118808,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 46143173496016, [
  (923519,4413435066608,1), (4762800,13271744829016,0), (5459519,43731175114733,1), (15309000,50426612559766,1), (19731600,19903143083266,0), (21772800,5815387940266,0), 
  (27005519,24349935400358,0), (31298400,50014133242516,1), (34376519,53884512154733,1), (39576600,29527660485766,1), (41180519,30404920249733,0), (47417519,8881961003483,1), 
  (49782600,14059686088891,0), (52520519,46243068392858,1), (55922519,34503272440358,1), (60328800,51214553819641,1), (60895800,10654087623391,0), (67829519,48384787924733,1), 
  (71215200,31050661041766,0), (78602519,11208767408483,1), (83705519,48569874797858,1), (88808519,30960180869108,1), (97637400,31928501640016,0), (110224800,24812909641,1), 
  (111925800,43255818275266,1), (113756519,54809946520358,1), (123395519,21547191321608,0), (129065519,1980864734108,0), (133358400,5275991910016,0), (141636600,39760320471391,0), 
  (150044519,39527058996608,1), (153446519,27787263044108,0), (153770400,29310844434391,1), (155147519,21917365067858,0), (162388800,6476412487141,1), (168058800,40638161069641,0), 
  (168399000,38290201879141,0), (170456519,24059084599733,1), (178378200,6063933169891,1), (194934600,20061788974516,0), (198903600,10992532191391,1), (200377800,37465243244641,0), 
  (203779800,13985651339641,1), (204476519,16602727710983,1), (205043519,14646095052233,0), (207975600,21674688868891,0), (219785519,18744447242858,1), (224191800,38020503864016,1), 
  (234738000,20204570276641,0), (240521400,35260065356266,1), (248702519,28897784282858,0), (250727400,19792090959391,1), (252104519,17157988330358,1), (256510800,34847586039016,0), 
  (259345800,51928460330266,1), (261743519,38866034449733,0), (271382519,5603279250983,1), (274217519,50790917275358,0), (274881600,17999392388266,0), (275562000,13303474007266,0), 
  (277052519,41007753981608,1), (285557519,11658264100358,1), (290644200,828618758641,0), (296654400,32642408150641,0), (296897519,27496412243483,0), (300963600,21225192177016,1), 
  (306536519,49204458362858,1), (313340519,25724866457858,0), (317406600,54329301484516,1), (319447800,40241546341516,1), (321148800,28501750389016,1), (321845519,51346177894733,1), 
  (328082519,29823218648483,0), (331014600,15381735182641,0), (341220600,54884562103891,1), (341901000,50188643722891,0), (343391519,31964938180358,0), (352463519,658815640358,0), 
  (352787400,30024750945016,0), (361065600,9538278188266,0), (364370519,14540331124733,1), (367075800,41352067580266,0), (369473519,51901438514108,0), (371611800,46693145919016,1), 
  (372875519,40161642561608,0), (373539600,51711644278891,0), (393287519,24693668164733,0), (408126600,51209265623266,1), (408920400,27407093739391,0), (411998519,15095591744108,1), 
  (419369519,44630168498483,0), (429575519,9410780640983,0), (430142519,7454147982233,0), (433414800,23266435977766,1), (433641600,40024730290141,0), (434111519,48728520689108,0), 
  (439214519,31118826760358,0), (444884519,11552500172858,1), (446018519,7639234855358,0), (456224519,27390648315983,0), (463028519,3911056410983,0), (469832519,35402265824108,1), 
  (476069519,13879306577858,0), (483440519,43413883332233,1), (488543519,25804189403483,1), (489547800,20648778772141,0), (491378519,16021026109733,0), (499867200,41045352190516,1), 
  (505553519,22076010959108,1), (512357519,53567220372233,1), (514058519,47697322395983,0), (516423600,72406677016,0), (524361600,36904694428891,1), (526629600,39575233598266,0), 
  (527666519,738138585983,0), (540804600,15038002418266,0), (556000200,38427694984891,1), (557717519,6978210308483,0), (562010400,15270683058766,1), (566206200,22959720588016,0), 
  (570288600,49755011620141,1), (578696519,44524404570983,0), (583232519,28871343300983,0), (587201519,15174914689733,0), (591040800,16471103635891,1), (592871519,50579389420358,1), 
  (595009800,7401846852766,0), (596370600,52980811408891,0), (596710800,50632852218391,1), (599108519,29056430174108,1), (605215800,46904673774016,1), (619520519,13588455777233,0), 
  (623586600,30056480123266,0), (628349400,52155852774391,1), (629029800,47459934393391,0), (632431800,23980342488391,1), (632561519,23556705944108,1), (632658600,40738636800766,1), 
  (636627600,31669380017641,0), (638231519,3990379356608,0), (638895600,34339919187016,1), (643901519,39394854087233,1), (652843800,48015195012766,1), (673369200,52943794034266,0), 
  (685162800,44842277187766,0), (685859519,4545639975983,1), (688564800,21362685282766,1), (689261519,47776645341608,0), (690395519,43863380024108,0), (695498519,26253686095358,1), 
  (697766519,18427155460358,0), (698203800,46455177082141,1), (698900519,14513890142858,0), (704570519,49918364873483,0), (705704519,46005099555983,1), (709673519,32308670944733,1), 
  (710807519,28395405627233,0), (714209519,16655609674733,1), (719296200,10823309907391,0), (719312519,54016717064108,1), (723281519,40320288452858,1), (726683519,28580492500358,1), 
  (728384519,22710594524108,0), (731786519,10970798571608,0), (735188519,54201803937233,1), (735512400,27169124902516,0), (740858519,34635477349733,1), (741992519,30722212032233,1), 
  (743790600,6682652145766,1), (748099800,50236237490266,1), (752198519,50473625492858,1), (754336800,43837519876516,0), (767507519,52615345024733,0), (769872600,9908451934516,1), 
  (780548519,7612793873483,0), (781439400,40019442093766,0), (789717600,19532969337016,0), (800263800,1717035749641,0), (807197519,25592661548483,1), (813434519,4069702302233,0), 
  (828743519,6211421834108,1), (833846519,43572529223483,1), (841881600,25984568914516,0), (845850600,16915312131391,0), (846887519,53540779390358,0), (847778400,21933810491266,0), 
  (848118600,19585851300766,0), (852557519,33974452802858,1), (858794519,12451493556608,0), (860365800,45000923079016,1), (862066800,33261127126516,0), (862293600,50019421438891,0), 
  (872613000,15445193539141,1), (884876519,32387993890358,1), (900185519,34529713422233,0), (903911400,19316153285641,0), (908690519,5180223540983,0), (912092519,48411228906608,1), 
  (916498800,42383265873391,0), (918896519,24931637001608,0), (925133519,3408677755358,0), (926704800,26915291476516,0), (928519200,51040043339266,1), (928535519,46639683120983,0), 
  (937607519,15333560580983,0), (942710519,52694667970358,0), (945075600,10067097825766,1), (949044600,997841042641,0), (950518800,27470552095891,1), (954617519,11605382136608,0), 
  (959250600,40500667963891,1), (964126800,43493787112141,1), (969926519,13747101668483,1), (974332800,28025812715266,0), (984879000,10209879127891,0), (994874519,37596867319733,0), 
  (998940600,4778901450766,0), (1009486800,41933769181516,0), (1011074400,49300226731891,1), (1011414600,46952267541391,0), (1015156800,21124716445891,1), (1025022600,8004701239516,0), 
  (1035909000,42811609779766,0), (1048172519,18585801351608,1), (1051104600,11230501028266,0), (1057681800,2483824224016,0), (1061083800,33975033637141,0), (1061310600,50733327949516,1), 
  (1067547600,44334610335766,1), (1075825800,23848137579016,1), (1081155600,5387044033891,1), (1087862519,46533919193483,0), (1091361600,44889870955141,1), (1093532519,26967592605983,0), 
  (1094099519,25010959947233,0), (1099202519,7401266018483,0), (1102604519,50632271384108,0), (1102928400,20030059796266,0), (1108371600,37433514066391,1), (1111206600,54514388357641,1), 
  (1113814800,54836968336516,1), (1114511519,9542985550358,1), (1116649800,16947041309641,1), (1121412600,39046413960766,1), (1126418519,23424501034733,0), (1131958800,21230480373391,1), 
  (1134923519,49045812471608,1), (1138325519,37306016519108,0), (1147964519,4043261320358,1), (1151933519,45317634027233,0), (1157036519,27707940098483,0), (1168376519,43546088241608,1), 
  (1168473600,25746600077641,1), (1168943519,41589455582858,0), (1178793000,46143173496016,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 60706293000979, [
  (356519,61372083161702,1), (1020600,62356210269979,1), (1360800,9971336979229,1), (2057519,9812168505452,1), (2381400,11621254248229,0), (3061800,65656044807979,1), 
  (3758519,37654522419827,0), (5443200,16571006055229,0), (5459519,65496876334202,1), (6123600,70605796614979,0), (6804000,45238318604104,1), (7160519,13936961677952,1), 
  (7484400,19870840593229,1), (8861519,41779315592327,1), (9525600,23170675131229,1), (9865800,50188070411104,0), (10562519,69621669506702,1), (10886400,51837987680104,0), 
  (11566800,26470509669229,1), (12263519,18061754850452,1), (13267800,2752948927354,1), (13964519,45904108764827,0), (14288400,4402866196354,1), (14628600,31420261476229,1), 
  (14968800,58437656756104,0), (16329600,7702700734354,1), (16669800,34720096014229,1), (17366519,22186548022952,0), (18030600,63387408563104,0), (18370800,11002535272354,1), 
  (18711000,38019930552229,0), (19067519,50028901937327,1), (20071800,66687243101104,1), (20768519,77871255851702,0), (21092400,68337160370104,0), (21432600,15952287079354,1), 
  (22469519,26311341195452,1), (23133600,71636994908104,1), (23473800,19252121617354,0), (24170519,54153695109827,1), (24494400,20902038886354,0), (24834600,47919434166229,0), 
  (25174800,74936829446104,1), (25871519,2593780453577,0), (26535600,24201873424354,1), (27572519,30436134367952,0), (28236600,484312682479,1), (28576800,27501707962354,0), 
  (29273519,58278488282327,1), (29937600,56169020511229,0), (32675519,34560927540452,0), (34020000,62768689587229,0), (34376519,62403281454827,0), (36077519,10843366798577,1), 
  (36741600,40701046114354,1), (37081800,67718441394229,1), (37778519,38685720712952,1), (38782800,44000880652354,1), (41164200,74318110470229,1), (41180519,14968159971077,1), 
  (42881519,42810513885452,0), (46283519,19092953143577,0), (46947600,57200218804354,1), (47984519,46935307057952,0), (48648600,33482658062479,0), (49669200,35132575331479,1), 
  (49685519,74777660972327,0), (50349600,9765097320604,1), (50689800,36782492600479,0), (51386519,23217746316077,1), (53071200,67099722418354,0), (53087519,51060100230452,1), 
  (53411400,14714849127604,0), (53751600,41732244407479,0), (54091800,68749639687354,0), (54788519,78902454144827,1), (55452600,18014683665604,0), (55792800,45032078945479,1), 
  (56489519,27342539488577,1), (58190519,55184893402952,0), (58514400,22964435472604,1), (58854600,49981830752479,0), (59194800,76999226032354,0), (59535000,24614352741604,1), 
  (59891519,3624978746702,0), (60215400,78649143301354,0), (60555600,26264270010604,0), (60895800,53281665290479,1), (61592519,31467332661077,1), (61916400,54931582559479,0), 
  (62256600,2546709268729,0), (62596800,29564104548604,0), (63293519,59309686575452,1), (64297800,5846543806729,0), (64994519,7749771919202,1), (65318400,7496461075729,0), 
  (66695519,35592125833577,1), (67359600,10796295613729,1), (68396519,63434479747952,1), (69060600,66481003442479,0), (70097519,11874565091702,1), (71798519,39716919006077,0), 
  (72122400,71430755249479,1), (72802800,46063277238604,1), (73143000,73080672518479,0), (73499519,67559272920452,0), (74163600,74730589787479,0), (74503800,22345716496729,1), 
  (75864600,51013029045604,1), (76901519,43841712178577,0), (80967600,59262615390604,0), (81307800,6877742099854,1), (82004519,47966505351077,1), (82668600,35545054648729,1), 
  (83705519,75808859265452,0), (84369600,11827493906854,0), (87107519,52091298523577,1), (88792200,45444558262729,0), (88808519,531383867327,1), (90509519,28373737781702,0), 
  (91513800,23376914789854,0), (92194200,77411705349604,1), (92210519,56216091696077,1), (93911519,4656177039827,0), (94235400,1309271316979,0), (94575600,28326666596854,1), 
  (95612519,32498530954202,1), (95936400,56993979145729,1), (96276600,4609105854979,1), (96616800,31626501134854,0), (97297200,6259023123979,1), (97313519,60340884868577,1), 
  (97637400,33276418403854,0), (97977600,60293813683729,1), (98317800,7908940392979,1), (98998200,61943730952729,1), (99014519,8780970212327,0), (99678600,36576252941854,1), 
  (100018800,63593648221729,0), (100715519,36623324126702,1), (101379600,12858692199979,0), (102416519,64465678041077,1), (103420800,16158526737979,1), (104101200,70193317297729,0), 
  (104117519,12905763384827,0), (105462000,19458361275979,0), (105818519,40748117299202,1), (106142400,73493151835729,1), (106482600,21108278544979,1), (106822800,48125673824854,1), 
  (107519519,68590471213577,0), (108183600,76792986373729,1), (108523800,24408113082979,0), (108864000,51425508362854,0), (109220519,17030556557327,0), (109544400,26058030351979,0), 
  (109884600,53075425631854,0), (110224800,690552341104,0), (111925800,56375260169854,1), (112622519,72715264386077,1), (114323519,21155349729827,0), (115327800,8940138686104,0), 
  (116024519,48997703644202,1), (117369000,12239973224104,0), (117725519,76840057558577,1), (119426519,25280142902327,1), (120430800,17189725031104,1), (121127519,53122496816702,1), 
  (122131800,72874432859854,0), (122828519,1562582160452,1), (124529519,29404936074827,1), (126230519,57247289989202,0), (127234800,1721750634229,0), (127931519,5687375332952,0), 
  (128595600,30389063183104,1), (128935800,57406458462979,1), (129632519,33529729247327,1), (130977000,60706293000979,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (126109485376875, 70370465299252, [
  (866819,123709695251201,1), (13267800,20618180592127,1), (21602700,33016823598877,1), (49345319,103146388111826,0), (63633719,95758155635201,0), (81137700,13484714752627,1), 
  (89642700,10694413488877,1), (90323100,76048121783752,0), (92210519,80981690681951,0), (92874600,100432928480002,1), (105988619,96376874611076,0), (109204200,29498617657627,1), 
  (121111200,101257887114502,1), (124513200,49697972458252,1), (133698600,112261379489377,0), (138647819,25442563788701,0), (151048800,76302888420877,1), (165337200,61526423467627,1), 
  (187636619,108205325620451,1), (196635600,41169355986877,1), (202248900,44372136567877,1), (207692100,62763861419377,0), (210600119,91827470376701,1), (212114700,46179766517002,1), 
  (215346600,9808796131252,0), (215703119,116212277072951,1), (219769200,119334186605752,1), (236115119,87642018481076,0), (246831419,113628215467826,1), (261630119,83456566585451,1), 
  (267907500,108585460868002,1), (269948700,52427614998877,1), (275918519,76068334108826,0), (276428819,53284917703076,1), (281855700,124186884455752,0), (294443100,9080891453752,0), 
  (296484300,79032530961502,0), (301943819,49099465807451,1), (304819200,91431173968252,1), (307557119,50700856097951,0), (311793300,99231885762127,1), (312660119,75085662794201,0), 
  (319107600,76654709015002,1), (321845519,43312623621326,1), (322355819,20529207215576,1), (326081700,84455420808877,1), (327612600,73864407751252,1), (355525319,52920965364326,1), 
  (370834319,126075385453076,1), (407575919,125092714138451,0), (413699519,103910688023201,1), (416761319,93319674965576,1), (417271619,70536258559826,0), (427477619,119305871952326,0), 
  (430539419,108714858894701,0), (433925100,38985641954377,0), (447533100,84964954083127,1), (448553700,119940773837002,1), (463198619,37780548072326,0), (475599600,100978856988127,1), 
  (488357100,96793405092502,0), (489888000,86202392034877,0), (495331200,104594116886377,1), (499429919,59581293163451,0), (505197000,106401746835502,1), (507238200,50243900966377,0), 
  (509125619,5024837584826,0), (522903719,20420021513951,1), (523924319,100962674079326,0), (529027319,125347480775576,0), (532089119,114756467717951,1), (533603700,92037761199502,1), 
  (554696100,100250952310627,0), (556397100,74470994982502,0), (568830719,113773796403326,0), (569851319,68206963591826,0), (572046300,64292461242127,0), (583119119,106385563926701,0), 
  (595009800,31536750754627,1), (600469319,88406318392451,1), (606082619,90007708682951,0), (623246400,32361709389127,0), (623432819,72028463148701,0), (624607200,36959640602002,0), 
  (626138100,26368627544377,1), (636344100,123907854329377,1), (660174419,71045791834076,0), (666808319,27080349313076,0), (677014319,75849962705576,1), (692323319,22894897417451,0), 
  (706101419,38290081346576,1), (712225019,17108055231326,0), (715440600,123179949651877,0), (724115700,105200704117627,1), (729064919,21912226102826,1), (730595819,79671462262451,1), 
  (748610100,61853980572502,0), (752028419,5534370859076,0), (764275619,89279804005451,1), (783990900,55290706730377,0), (789790619,85094352109826,1), (802361700,54308035415752,0), 
  (804079019,77706119633201,0), (807651119,44331690169826,1), (811377000,5950901340502,0), (817857119,93101303562326,1), (830614619,27953834926076,1), (832299300,29353036722127,1), 
  (837758819,87314461376201,1), (839613600,6775859975002,1), (839953800,102507456810877,0), (848288700,114906099817627,0), (853067819,34359396088076,0), (867356219,26971163611451,1), 
  (869551200,107930346658252,0), (884860200,2020216082002,1), (886747619,43967737831076,0), (890319719,10593308367701,0), (891340319,91135960933076,1), (893365200,125339400195127,1), 
  (896597100,88968429809377,0), (898994819,1603685600576,1), (906462900,90776059758502,0), (919406819,99142912385576,1), (921958319,111335315733701,0), (927571619,112936706024201,1), 
  (928235700,38233473787627,0), (929426400,58020349271002,0), (929612819,21803040401201,1), (939292200,59827979220127,0), (942370319,82765057141826,1), (944921819,94957460489951,0), 
  (947797200,57037677956377,0), (954771300,64838389750252,0), (962085600,42261213003127,1), (963106200,77237032757002,1), (981663419,93974789175326,0), (992023200,17306214309502,1), 
  (993043800,52282034063377,1), (998503319,98778960046826,0), (1000698300,125436454152127,0), (1001565119,88187946989201,0), (1004626919,77596933931576,1), (1011414600,51299362748752,1), 
  (1013812319,45823894758701,0), (1019069100,124453782837502,0), (1019425619,47425285049201,1), (1050553919,44841223444076,1), (1057341600,111897427150627,0), (1073517419,28463368200326,0), 
  (1073671200,40963116328252,0), (1079641019,7281342085076,0), (1085578200,112722385785127,0), (1085764619,112208801346701,0), (1096480919,12085512956576,0), (1098165600,123725878160002,0), 
  (1106176619,83638542754826,0), (1108728119,95830946102951,0), (1111279619,108023349451076,0), (1115515800,87767387091502,1), (1138479300,55011676604002,1), (1139346119,116030300903576,1), 
  (1149041819,61473845324951,1), (1171138500,39252540336127,0), (1172159100,74228360090002,1), (1174556819,57288393429326,0), (1179813600,21273294801877,0), (1184236200,4689199899502,1), 
  (1188845219,49900160952701,1), (1195122600,41472649602502,0), (1214854200,45087909500752,1), (1231200119,50518879928576,0), (1234415700,63892113669502,1), (1243447319,8154827698076,0), 
  (1246322700,9541897749502,1), (1251101819,44732037742451,1), (1252276200,108476275166377,1), (1260951300,90497029632127,1), (1263859319,105694054483076,0), (1279322100,89514358317502,1), 
  (1289884619,78725186181701,1), (1299053700,93129618215752,0), (1319992319,121707957388076,1), (1331883000,62181537677377,0), (1335811619,45969475694201,0), (1337326200,80573262528877,1), 
  (1340914619,70354282390451,1), (1344980700,27618197240752,1), (1355203019,62966049913826,0), (1358418600,88786453640002,0), (1372042919,67770220785326,0), (1373573819,125529456944951,1), 
  (1378166519,46588194670076,0), (1381738619,13213765206701,1), (1383083100,30250785824377,1), (1395006419,51392365541576,1), (1396537319,109151601701201,0), (1398392100,50450140625002,1), 
  (1407253619,9028313311076,0), (1409805119,21220716659201,0), (1413020700,5295787130752,0), (1417103100,19089580769377,0), (1426968900,20897210718502,1), (1430217119,118759943444201,1), 
  (1437871619,29227668111701,0), (1441443719,121962724025201,0), (1454355000,97666890705502,1), (1455732119,114574491548576,1), (1460835119,12849812867951,1), (1470530819,84402842666201,0), 
  (1471705200,61708399637002,0), (1487370719,89207013537701,0), (1491266700,80512603805752,0), (1493494319,68024987422451,1), (1498240800,88313315599627,1), (1510334219,72829158293951,0), 
  (1519163100,111715450981252,1), (1520864100,85935493653127,1), (1543827600,53179783165627,1), (1547586119,49063070573576,0), (1552689119,73447877269826,0), (1554884100,74774288598127,0), 
  (1559136600,73379137966252,0), (1564936319,31083825039326,1), (1572404400,23626853259127,1), (1572590819,67661035083701,1), (1587713400,43826208059752,1), (1587899819,14705969795576,1), 
  (1590605100,37833126215002,1), (1600811100,9262867623127,1), (1610863319,124437599928701,1), (1611373619,101654183522951,1), (1620542700,12878127521377,1), (1624641419,13723298480951,0), 
  (1629047700,10087826257627,1), (1630408500,14685757470502,0), (1636021800,17888538051502,0), (1643336100,121420846681252,1), (1643676300,91042958140252,0), (1649135819,55104679396826,0), 
  (1657300619,68898473035451,1), (1670568419,107077073370326,1), (1682815619,64713021139826,0), (1688582700,116665202788252,1), (1697768100,53119124442502,1), (1700319600,77503931138752,1), 
  (1710185400,79311561087877,0), (1713077100,73318479243127,0), (1713433619,84912375940451,1), (1715628600,97703285939377,1), (1718026319,5971113665576,0), (1728742619,31957310652326,1), 
  (1731958200,26768975117002,1), (1738592100,64947575451877,0), (1748644319,26170468466201,1), (1751519700,45573179285752,0), (1751706119,15579455408576,1), (1766828700,65772534086377,1), 
  (1768189500,70370465299252,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 46050332589739, [
  (4082400,95657036361364,1), (19577819,39620478866207,1), (19901700,82955099738989,0), (27232319,46717549471832,0), (27556200,97149240950239,1), (30634319,77896133158082,1), 
  (35210700,111343382161489,0), (37608419,28313692875707,1), (48324719,38249591723582,0), (50009400,54712398251989,1), (51216419,26918542243832,0), (63633719,52443732934832,1), 
  (69247019,15611756253332,1), (81137700,70398744052114,0), (93384900,93109369990114,0), (101039400,107303511201364,1), (114153419,99284398931957,0), (132524219,116317368385457,0), 
  (134719200,43648247153989,0), (137781000,49325903638489,1), (138137519,79485391703957,0), (139311900,52164731880739,0), (140178719,123414438991082,1), (145945800,22429825804864,1), 
  (150724919,119180460116957,0), (160760819,72436848076832,0), (162275400,94747155514489,1), (164826900,15405545666989,0), (180322319,62549476207457,0), (180646200,2703609044614,0), 
  (183724319,93728059893707,1), (187976819,69646546813082,1), (188300700,16897750255864,0), (198352919,51242690216957,0), (216367200,26906439571489,1), (249212819,313626281207,1), 
  (256867319,7410696886832,1), (291227519,95317318439582,1), (306690300,68287820487364,1), (308221200,71126648729614,0), (320468400,93837274667614,0), (321489000,11656836577864,0), 
  (321505319,95365845418082,0), (321845519,123705600862082,0), (323019900,14495664820114,0), (336814319,109559986629332,1), (341066819,85478473548707,1), (342921600,51400431969364,0), 
  (343788419,59977546346957,0), (359097419,74171687558207,1), (367416000,96821683845364,0), (369813719,84107586406082,1), (372705419,72776536926332,1), (376601400,113854653298864,0), 
  (389358900,95475060191989,1), (398544300,112508029645489,1), (400075200,115346857887739,0), (409957319,23242623622457,1), (412322400,11947998448864,1), (422528400,72910015189489,0), 
  (434621819,60123127282457,0), (434775600,95620641127489,1), (435285900,54530422082614,0), (435642419,19032908237582,0), (436306500,98459469369739,1), (449250419,17637757605707,0), 
  (451972019,118246315780832,0), (456208200,9254751142114,1), (456904919,24734828211332,0), (459626519,125343386386457,0), (481212900,13585783973239,0), (486502319,94213329678707,1), 
  (494480700,80225457198364,0), (501811319,108407470889957,0), (503666100,97258426651864,1), (511166819,4984347961832,0), (517444200,122807880832114,1), (522393419,57429879975707,1), 
  (536325300,115783600694239,1), (540407700,39280819088989,0), (551480519,84398748277082,1), (563371200,81863242722739,0), (573066900,57805993131364,1), (573423419,20670693761957,1), 
  (578356319,53268691569332,0), (595366319,83052124623707,0), (595520100,15369150433114,1), (597051000,18207978675364,0), (601133400,67814682446989,1), (606592919,9388171260707,0), 
  (608123819,10807585381832,0), (614247419,16485241866332,0), (632261700,83501028247114,0), (642994319,15114354723707,1), (657622919,98738470423832,0), (664410600,17006935957489,0), 
  (670023900,69452467971364,1), (670534200,28362248926489,1), (671911319,27913345303082,0), (678188700,42556390137739,1), (688905000,62428187833489,0), (710847900,61081564180114,1), 
  (711544619,50648234730332,0), (724115700,1611752028364,0), (733301100,18644721481864,1), (734167919,43599691103207,0), (744017400,38516519177614,0), (753559319,19542441511832,0), 
  (756110819,105981121964957,0), (762388200,72582458084614,0), (767337419,32317168601957,0), (768868319,33736582723082,0), (774991919,39414239207582,0), (777697200,100970740507114,0), 
  (788089619,121618940786582,1), (789944400,123681366445114,0), (793006200,3249537552739,0), (808315200,31637819975239,1), (810712919,114570397159457,0), (818367419,121667467765082,1), 
  (843882419,103287874658207,0), (846433919,63617069734457,1), (853731900,31783400910739,1), (857660519,116062601748332,0), (861896700,4887323077114,1), (871082100,21920292530614,0), 
  (872289119,73577232071582,0), (882665219,55173375475457,0), (884860200,47469746710864,1), (892190819,92029615646207,1), (897107400,70180372648864,1), (900015419,113296563973832,1), 
  (904761900,84374513860114,0), (906649319,35374368247457,0), (910221419,80722829655707,1), (928235700,85866718448989,1), (929612819,56665580064332,0), (934205519,60923822427707,0), 
  (938441700,20719249812739,0), (965997900,71818158173239,1), (968735819,36890836325582,0), (969059700,77495814657739,1), (971457419,11389909123832,1), (976560419,58157784653207,1), 
  (978091319,59577198774332,0), (979111919,18486979729457,1), (984368700,105884097080239,1), (986766419,25584050335082,0), (989317919,112022730788207,0), (997126200,87504503973364,1), 
  (999677700,8162894125864,1), (1002755819,96457702434332,1), (1020089700,3977442230239,1), (1025379119,89409158807207,0), (1033033619,96506229412832,1), (1035755219,71005302211082,0), 
  (1043053200,46559865863989,1), (1043409719,78102372816707,0), (1055656919,89457685785707,0), (1057851900,116038367331364,0), (1060759919,10116075938207,0), (1067393819,58303365588707,0), 
  (1075048319,65400436194332,1), (1088469900,46705446799489,0), (1090357319,79594577405582,1), (1103778900,75093729221989,1), (1110412800,45358823146114,0), (1111943700,48197651388364,1), 
  (1112300219,15866522890457,1), (1126742400,117676152855739,0), (1129293900,38334543008239,1), (1132201919,34318906465082,0), (1134396900,5760808690114,0), (1137304919,81086781994457,1), 
  (1138835819,82506196115582,0), (1139856419,41415977070707,1), (1143938819,3164586268082,0), (1151593319,10261656873707,0), (1155845819,112289629169957,1), (1157870700,7253013278989,0), 
  (1163500319,119386699775582,1), (1166902319,24455798084957,0), (1179303300,46996608670489,0), (1180323900,90925655957614,0), (1186123619,112338156148457,0), (1193778119,119435226754082,0), 
  (1196499719,93934299552332,0), (1202266800,89579032304239,1), (1216044900,115128486484489,1), (1216401419,112386683126957,1), (1221504419,33045073279457,0), (1228138319,81232362929957,0), 
  (1249214400,92563441481989,0), (1255014119,50102306222207,1), (1261971900,74183848375114,0), (1262992500,118112895662239,0), (1271157300,91216817828614,0), (1280699219,45892590837332,1), 
  (1284935400,116766272008864,0), (1298049419,104015779335707,0), (1299580319,105435193456832,1), (1308935819,2012070528707,1), (1310806919,31771240093832,1), (1313001900,665475947614,0), 
  (1317084300,50272179719239,1), (1330352100,116911852944364,0), (1341068400,10674165263239,1), (1353315600,33384791201239,1), (1357244219,116863296893582,0), (1364898719,123960367499207,0), 
  (1376279100,75967214834989,1), (1376789400,34876995790114,0), (1382248919,55974070620707,0), (1399242600,118549638468739,0), (1404855900,44885685105739,0), (1422716400,120041843057614,0), 
  (1426134719,54627446967332,0), (1429026419,43296397487582,0), (1436680919,50393468093207,0), (1460324819,2254705421207,1), (1468133100,120187423993114,1), (1469680319,24941067869957,1), 
  (1474256700,5433251585239,1), (1481911200,19627392796489,0), (1492627500,39499190492239,1), (1496709900,89105894263864,1), (1514060100,79242785883739,0), (1514570400,38152566838864,0), 
  (1517988719,13682808857957,1), (1559987100,38298147774364,0), (1560497400,123317414106364,0), (1571213700,17079726425239,1), (1582116419,59128324223207,0), (1588563900,7216618045114,1), 
  (1589770919,66225394828832,0), (1596728700,106430025588364,1), (1597425419,73322465434457,1), (1605914100,123462995041864,0), (1628877600,39935933298739,0), (1634490900,92381465312614,1), 
  (1634677319,23788552130582,1), (1638079319,54967135816832,0), (1642655700,65485387478989,0), (1645733819,62064206422457,0), (1655769719,15320594382332,0), (1674804600,125100780566239,1), 
  (1688582700,24540749369614,1), (1708484400,61445516518864,1), (1726344900,10492189093864,0), (1726855200,95511455425864,1), (1731958200,62937721107739,1), (1735206419,74960250958832,1), 
  (1737247619,118889298245957,1), (1739969219,93388371044207,1), (1742164200,123899737848364,0), (1742860919,82057321564457,1), (1754921700,105520144741489,1), (1757473200,26178534893989,0), 
  (1768189500,46050332589739,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 116226565971317, [
  (7654500,18505363016942,1), (21789119,18943072043296,1), (22963500,75281927861942,1), (27912719,80742179163046,0), (35567219,94936320374296,1), (39139319,67931056839046,1), 
  (40670219,20326090930546,1), (45927000,34337289752567,0), (46283519,13920529768546,1), (52917419,17814819793171,1), (67716119,104107919310796,1), (71442000,44891907576317,0), 
  (86751000,101668472421317,1), (107163000,9224578378817,0), (113643119,63163281201421,0), (121807919,19452605317546,1), (122472000,66001143223817,0), (123322500,83167561868192,0), 
  (130993319,112151265997171,1), (132524219,64546300088671,0), (144771419,62035028951296,0), (150384719,55629467789296,0), (152239500,36278368892567,1), (153940500,70611206181317,0), 
  (159570119,22218643092046,0), (167734919,104617452585046,0), (182533619,64801066725796,1), (182857500,23722013205692,0), (184558500,58054850494442,0), (185409000,75221269138817,0), 
  (196311719,14684829679921,0), (213475500,11165657518817,0), (213661919,63672814475671,0), (215176500,45498494807567,0), (216027000,62664913451942,1), (228460619,23856428616421,1), 
  (228784500,67942222363817,1), (234738000,61997667497567,1), (242238719,99849676947421,1), (250047000,118774232342567,1), (262140419,111532547021296,0), (268774319,115426837045921,0), 
  (272346419,88421573510671,0), (276412500,20385783433817,0), (280511219,44710897626796,1), (285768000,83106903145067,0), (295820219,73099180049296,0), (298525500,88384212056942,0), 
  (305515919,107893023633796,1), (311129219,101487462471796,1), (316386000,70550547458192,0), (321845519,20471671866046,1), (329143500,75827856370067,0), (341747219,32154541939921,1), 
  (349401719,46348683151171,1), (353808000,69216055549442,1), (357056219,60542824362421,0), (362313000,114770756616317,0), (387828000,125325374440067,1), (400585500,4493197975067,0), 
  (402983219,19598186253046,1), (408240000,32881480397567,1), (415230419,17086915115671,0), (415894500,61269762820067,0), (422884919,31281056326921,1), (443296919,111168594682546,0), 
  (446512500,48713407133192,0), (456054419,50752506450046,1), (456564719,118957174731796,1), (459626519,23747242914796,1), (461157419,102251762383171,0), (461821500,105489971978192,1), 
  (475429500,1824214157567,0), (484120919,18724700640046,0), (494991000,18323386847567,0), (502491719,78012536622421,1), (504346500,81044506558817,1), (506898000,6434277115067,0), 
  (510146219,92206677833671,0), (534964500,68488150871942,0), (537516000,119987406805067,1), (547908419,94972715608171,1), (552825000,50654486273192,1), (565582500,55931795185067,0), 
  (583443000,38098130586317,0), (598752000,94874695431317,1), (607257000,14319911121317,1), (637875000,1763555434442,1), (639762419,13083439389421,0), (643334519,112187661231046,0), 
  (644865419,64582695322546,0), (653184000,58540120279442,1), (660684719,35066160649921,0), (664767119,76265565396421,1), (689261519,71243023121671,1), (698446919,37832198424421,1), 
  (719523000,10316435395067,1), (727177500,38704717817567,1), (729575219,36703946174296,1), (731616419,57303648547546,1), (734832000,67093000240067,0), (744373919,122997045691921,0), 
  (752538719,79286369808046,0), (756621119,120485774554546,0), (758152019,72880808646046,0), (768001500,106035900486317,1), (775502219,121868793441796,1), (777543419,16359010438171,0), 
  (778053719,84563678719921,0), (783310500,36702979954442,0), (793516500,116590518310067,1), (798619500,93479544799442,0), (816326219,29424899399296,1), (816480000,75645880200692,1), 
  (825511619,122123560078921,0), (828387000,63756770468192,1), (831789000,6312959668817,1), (834340500,57812215601942,0), (839289719,72007323033046,1), (842861819,45002059497796,1), 
  (844392719,123506578966171,0), (859005000,51200414781317,0), (862253219,114589746666796,1), (869397419,60579219596296,1), (885216719,31062684923671,1), (890319719,82561940856796,1), 
  (904932000,95420623939442,1), (911752319,46639845022171,1), (915324419,19634581486921,1), (917365619,40234283860171,0), (918896519,118738803328546,1), (919390500,8921284763192,0), 
  (920241000,26087703407567,1), (934715819,89222268655921,1), (948493919,39106031610046,1), (950859000,13531347720692,1), (954107219,32700470448046,0), (955962000,116529859586942,1), 
  (961251419,104799428754421,1), (986256119,41872069384546,1), (992379719,103671176504296,0), (994420919,124270878877546,1), (997636500,74917975523192,1), (1000034219,117865317715546,0), 
  (1003606319,90860054180296,1), (1010394000,80195284435067,1), (1010750519,36849527109796,0), (1012945500,5585054991317,0), (1017198000,91417148213192,1), (1017384419,40743817134421,1), 
  (1041012000,67638928748192,1), (1045961219,76920679606171,0), (1048666500,96027211170692,1), (1049533319,49915416070921,1), (1055146619,43509854908921,1), (1065862919,88603549680046,1), 
  (1076068919,65492576169421,1), (1079284500,83470855483817,1), (1084233719,21781900285546,1), (1086939000,111859137906317,1), (1087789500,2916071173817,1), (1089490500,37248908462567,0), 
  (1094593500,14137934951942,0), (1099542719,50170182708046,0), (1109238419,84964026292546,1), (1111789919,47658911570671,0), (1114851719,78558465130546,0), (1115005500,47803526286317,0), 
  (1120108500,24692552775692,1), (1130160719,106946747553046,1), (1137969000,6858888176942,0), (1149025500,103912845176942,0), (1150726500,12136197088817,0), (1153278000,63635453021942,1), 
  (1155165419,44019388183171,1), (1166035500,68912761933817,0), (1183742219,80196250654921,0), (1192927619,46785425957671,1), (1206705719,122778674288671,0), (1211962500,113132971091942,1), 
  (1218952919,120267403151296,1), (1226607419,8352058985671,1), (1240879500,66243778116317,0), (1241730000,83410196760692,1), (1247019419,88239597341296,1), (1260287219,96028177390546,1), 
  (1272348000,70853841073817,0), (1287843419,121905188675671,0), (1290905219,26695256858671,0), (1292946419,47294959231921,1), (1303662719,92388654003046,1), (1306214219,55083539281171,1), 
  (1318275000,115074050231942,1), (1319125500,6130983499442,1), (1321523219,83471821703671,0), (1353996000,79406721034442,0), (1359949500,73462166168192,0), (1362501000,124961422101317,0), 
  (1369305000,10073800502567,1), (1377810000,55628501569442,0), (1379697419,40015912456921,0), (1387165500,118349621280692,0), (1400773500,14683863460067,0), (1402474500,49016700748817,1), 
  (1408428000,43072145882567,1), (1409278500,60238564526942,0), (1410315419,96792477301921,1), (1410979500,94571401815692,1), (1423737000,99848710727567,1), (1425624419,125180759724421,0), 
  (1426288500,25238481283817,1), (1436494500,105126019639442,0), (1439046000,30515790195692,0), (1439896500,47682208840067,1), (1441597500,82015046128817,1), (1448587919,41653697981296,0), 
  (1454355000,87292355040692,0), (1456242419,55847839192546,0), (1459458000,64181381530067,1), (1464407219,12137163308671,0), (1470514500,35125853153192,0), (1474767000,120957946375067,0), 
  (1477318500,46347716931317,1), (1487370719,54719586942421,0), (1502169419,14903201083171,0), (1512375419,117901712949421,1), (1518142500,113678899600067,0), (1563219000,14623204736942,1), 
  (1571059919,16540986607546,1), (1578528000,71399769581942,1), (1581265919,119539498473796,1), (1584838019,92534234938546,0), (1598940000,105065360916317,1), (1640614500,63453476852567,0), 
  (1646584319,22073062156546,1), (1652197619,15667500994546,1), (1655923500,120230041697567,0), (1662727500,5342420098817,1), (1662913919,60761195765671,1), (1675161119,58249924628296,1), 
  (1678036500,62118984943817,1), (1681438500,4675174144442,1), (1683990000,56174430077567,0), (1696747500,61451738989442,1), (1698124619,100832348262046,0), (1701850500,38340765478817,0), 
  (1717005719,102215367149296,0), (1721088119,17305286518921,1), (1737571500,2673436281317,0), (1747777500,82560974636942,0), (1757983500,36339027615692,1), (1763086500,13228054105067,1), 
  (1764973919,81870431413171,1), (1768189500,116226565971317,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (238206805711875, 143397108205058, [
  (1528319,30554513715079,0), (1701000,147521901377558,0), (3304919,154458717513454,1), (3418319,218118025475704,0), (3742200,57188930899808,0), (4968119,214703613349579,1), 
  (5005919,156521114099704,1), (5913119,189381966373954,1), (6253319,142153084548829,1), (6858119,164060319398329,0), (7878719,22373673922954,0), (8958600,196881926341808,1), 
  (10206000,168145867240058,0), (10222319,226367611820704,0), (12133800,188701086549683,1), (12738600,73711019107433,0), (13381200,159965027447933,1), (13494600,49076837660558,0), 
  (15665519,185325919754329,0), (17236800,201075466067183,1), (18538319,51178479577579,1), (18576119,231202786039579,1), (20638800,209325052412183,0), (20995319,80624919725704,1), 
  (21243600,94334984969933,0), (21999600,69700803523058,1), (22129319,2597582212579,0), (22566600,229880271721808,1), (25569119,186746681847079,1), (28593119,58076050382704,0), 
  (29748600,114958950832433,0), (29937600,168352106898683,0), (32221919,189519459479704,1), (32373119,194996268192079,0), (32675519,205949885616829,1), (38140200,8264300770433,0), 
  (39025919,197769045824704,0), (39139319,23221548075079,1), (40689119,19807135948954,0), (41634119,232692294685204,0), (41974319,185463412860079,1), (42579119,207370647709579,1), 
  (43243200,20638680287933,1), (43902119,76637619658954,0), (49912319,115685661691954,0), (50387400,180886895039558,1), (50932919,212205821928454,1), (52617600,143947080628058,1), 
  (54259319,94488807888829,0), (55960319,96551204475079,1), (56716319,123935248036954,1), (57699119,40431101811454,0), (57720600,156321460145558,0), (60253200,61886612012933,1), 
  (62613119,99323982107704,1), (68758200,82510577875433,1), (71269319,115112773751329,1), (71782200,222180657799808,0), (73726319,144559213899454,0), (74730600,197569391870558,1), 
  (75184200,230430244144808,1), (75427319,146621610485704,1), (77695319,228773741171329,0), (78300119,12474170308954,0), (79623119,119947947970204,0), (81421200,86749948636058,1), 
  (84180600,8745526640558,1), (85390200,16972197467933,1), (88678800,136109973600308,0), (92437319,167245576348204,0), (93781800,148484353117808,1), (93895200,37596163330433,0), 
  (94084200,90989319396683,1), (97313519,46114150182454,1), (98431200,127997880361058,0), (101190600,49993458365558,1), (106536719,141992675925454,1), (109447319,187869542210704,0), 
  (110430119,104365395985204,1), (110467919,46182896735329,0), (111396600,74742217400558,0), (112152600,50108035953683,0), (112266000,177426651878183,1), (113416319,33877263770704,1), 
  (114021119,55784498620204,0), (114685200,193879993532933,0), (115344119,163258276281454,0), (116121600,218537090497433,1), (118427400,107671816227683,1), (119296800,210356250705308,0), 
  (119599200,152861216984183,0), (119901600,95366183263058,1), (120090600,148759339329308,0), (120657600,70732001816183,0), (120673919,58557276252829,0), (121354319,202306318314454,1), 
  (121829400,115921402572683,0), (125323319,48314039874454,0), (128028600,9203836993058,0), (128158319,210555904659454,0), (128406600,115990149125558,1), (131997600,177632891536808,0), 
  (132904800,5147790373433,0), (134265600,103730347196183,1), (136609200,194109148709183,1), (139838519,97674064838704,0), (145168319,231179870521954,0), (146151119,147675724296454,1), 
  (147096119,122354077320829,1), (147852119,149738120882704,0), (148041119,97032430345204,1), (149590919,93618018219079,0), (152863200,21784456169183,0), (161422319,224419792822579,1), 
  (164862119,170362086745204,1), (165526200,26023826929808,0), (166698000,71213227686308,1), (167416200,83541776168558,1), (170440200,223211856092933,1), (175921200,104165742031058,1), 
  (176013119,157414819287079,0), (178432319,6836952973204,1), (182347200,13878602588558,1), (182536200,67271758654808,0), (182817119,165664405632079,0), (182838600,9776724933683,0), 
  (183708000,112461159411308,1), (185311919,136928346530329,1), (187336800,137141171893433,0), (188811000,124835538928808,0), (189869400,42706323760808,0), (190528319,206774844251329,0), 
  (191041200,87895724517308,0), (191986200,116654699136683,1), (199546200,108519690379808,1), (200583119,213672415056454,0), (200944800,170139517273433,1), (201171600,186569943410558,1), 
  (202321919,157552312392829,0), (204476519,176045135116204,1), (204951600,63399036176183,0), (205594200,149653044516683,1), (205707600,38764854729308,0), (208051200,129143656242308,0), 
  (208105319,69281738501329,1), (209125919,165801898737829,0), (211734119,200725147598329,1), (218538119,208974733943329,1), (219315600,71763200109308,1), (220012319,83718514605079,0), 
  (220487400,116952600865808,1), (222717600,80012786454308,0), (223284600,1985448941183,1), (226459800,232011414860933,0), (226762200,174516381139808,0), (227820600,92387165971808,1), 
  (227836919,188488261186579,0), (228992400,137576566728308,1), (229084319,174120231635704,1), (230655600,178664089829933,0), (234964800,14428575011558,0), (235267200,195140347002308,1), 
  (238042919,200862640704079,1), (238858200,18576283701683,1), (239160600,199288055692433,1), (241428600,125385511351808,0), (242600400,170574912108308,0), (243772200,215764312864808,1), 
  (243826319,112592066812579,0), (243961200,30950663219183,1), (244263600,211662435209933,1), (244846919,209112227049079,0), (245527319,114654463398829,1), (247455119,5828670197704,0), 
  (247719719,74964786872329,1), (251424119,90043197469579,1), (252466200,51574629081683,1), (253314119,39399903518329,1), (253335600,154259063559308,1), (254259119,14078256542704,0), 
  (255204119,226963415278954,0), (255733319,127028842916329,0), (256753919,223549003152829,1), (260026200,43439620324808,0), (261970319,55188695161954,1), (263995200,211868674868558,0), 
  (264805319,217430559946954,1), (265410119,1130989084579,0), (266943600,187257408939308,1), (267397200,220118261213558,1), (272386800,105174024806558,0), (272500200,232492640731058,0), 
  (273763919,5966163303454,1), (276636719,110025528838579,0), (277090319,126455954975704,0), (282420119,21754954947079,1), (285444119,131291129194579,1), (287469000,125866737221933,0), 
  (289396800,146421956531558,0), (289510200,35533766744183,1), (291454319,170339171227579,0), (294499800,158796336049058,0), (294726600,175226762186183,1), (298695600,105449011018058,0), 
  (299149200,138309863292308,0), (300526319,22534082546329,1), (302454119,151915095057079,0), (304344119,101271801105829,1), (306045119,103334197692079,0), (306709200,130174854535433,0), 
  (308334600,208225107566183,1), (309484919,49276491614704,0), (309938519,65706917751829,0), (312357719,153335857149829,0), (312870600,60420018884933,1), (314361119,166351871160829,0), 
  (315268319,199212723435079,0), (315403200,204191976464183,0), (315516600,93303786676808,1), (318141119,65065283258329,1), (320014800,220668233636558,0), (321845519,80143693855579,1), 
  (325474319,211587102952579,1), (326478600,93418364264933,1), (327650400,138607765021433,0), (331711319,139746955198204,1), (333622800,15459773304683,0), (334983600,114042330127433,1), 
  (336155400,159231730883933,0), (336852119,87751645707079,0), (337154519,98705263131829,0), (337818600,200319253985558,0), (340065119,144582129417079,1), (341728319,204827025253204,0), 
  (342127800,36083739167183,1), (346021200,40231447857308,1), (347058119,100126025224579,1), (348078719,196646185461079,1), (348532319,213076611598204,0), (350082119,209662199472079,1), 
  (350989319,4316246034454,1), (351124200,52605827374808,0), (354526200,60855413719808,1), (354882719,204895771806079,0), (358738319,225450991115704,0), (358911000,60901244755058,0), 
  (360498600,175914227714933,1), (365088719,217270151323579,1), (367189200,65094784480433,1), (371158200,233523839024183,1), (377449319,9930547852579,1), (379339319,197494059613204,0), 
  (379852200,69334155241058,0), (382779119,143436353535829,0), (383556600,20088707864933,0), (383799719,1749708060454,1), (384102119,12703325485204,0), (385803119,14765722071454,1), 
  (389885519,162639557305579,1), (392931000,143397108205058,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 1273888000819781, [
  (18370800,789431042709656,1), (39803400,2010782301086906,0), (44906400,566073492418781,0), (47304119,696706293913303,1), (48988800,696623196328406,0), (59211119,1512384143775178,0), 
  (79606800,603815349947156,1), (90849719,678350964295678,1), (91854000,995464461676031,1), (93231119,1699031034830803,1), (108540119,603898447532053,1), (132337800,682186420224656,1), 
  (136096319,776521041801178,1), (143580719,2916082298803,0), (154467119,1606223188449553,0), (157512600,415312301963906,1), (197332319,683713195419928,1), (214326000,624233076151031,0), 
  (215703119,1513415342068303,1), (228614400,9226414131281,1), (242238719,329805941219428,0), (244944000,531425229769781,1), (254129400,1361127376418156,1), (254809800,310955034699656,0), 
  (259232400,2060279819156906,1), (266052719,1961161640943178,1), (266733119,721455052948303,1), (289850400,1967471972775656,1), (292248119,325474908388303,1), (304155119,1141152758250178,1), 
  (321845519,1066700241486553,0), (380700119,2097073575977053,1), (388524719,1775545948180678,0), (394308119,885415581555178,1), (399394800,110902565833406,1), (415384200,1158187552331156,1), 
  (431049719,400958623445053,0), (438517800,1897969207819031,0), (446002200,1065379705949906,0), (446358719,1449687287553178,1), (455544119,792607735173928,0), (460630800,2069148124477781,0), 
  (475956119,47051369244553,0), (503172119,1911457883214553,1), (505553519,788276702342803,0), (507578400,354677842328156,0), (507594719,1356879441171928,0), (537856200,786956166806156,1), 
  (538196400,261869995946906,0), (538876800,1355558905635281,0), (539897400,1924161644464406,1), (552484800,1790724585334031,1), (572913119,257415821042053,1), (579700800,517194693324656,0), 
  (625644119,1725842190452053,0), (647400600,1074248011270781,0), (682781400,61817527080656,1), (686880119,1633034344070803,0), (687884400,760969969819406,1), (715456919,1018027682051053,1), 
  (718502400,668162123438156,1), (722584800,798711827347781,0), (730765919,2066756346159178,1), (744017400,2020063085725031,0), (749136719,752597241400678,1), (750497519,417045316817803,0), 
  (752538719,985648055646928,1), (753202800,705903980966531,1), (754223400,1274506719795656,0), (774635400,1927255239343781,1), (775315800,877082897625281,0), (808671719,543263987896303,1), 
  (810356400,389738584294406,0), (811733519,324237470436553,0), (827042519,1372966134544678,0), (836551800,691467204862781,1), (853237919,1881140653396678,0), (871608719,566981548638178,0), 
  (897787800,505851512100281,1), (902210400,111315045150656,0), (916855319,665151626143678,1), (930123119,1145277551422678,0), (931143719,357648295133803,0), (935890200,1724315415256781,1), 
  (978091319,572343779762428,0), (993400319,1621072443870553,1), (997126200,1538699722494281,0), (997466400,1013613551635031,1), (1011771119,306913339112053,1), (1036945919,1602717114252928,0), 
  (1069588800,1176130402631531,0), (1073007119,214105492730803,1), (1108728119,517277790909553,1), (1115872319,1435456751108053,1), (1133222519,908926902638428,1), (1150216200,1074660490588031,0), 
  (1161799319,293920240618678,0), (1222678800,712091170725281,1), (1290378600,1269144488671406,0), (1299580319,1157033211964303,1), (1304326800,1179223997510906,1), (1351614600,1083528795908906,0), 
  (1358775119,495622626753928,0), (1365562800,993608304748406,0), (1379187119,1893927512231428,0), (1386995400,71098311718781,0), (1397201400,1469403197196281,0), (1427819400,1376595350815031,0), 
  (1469664000,1106833877333531,1), (1483288319,878609672820553,1), (1501659119,1708311819468928,0), (1516951800,1011138675731531,1), (1528194719,524702418620053,0), (1537380119,2011484117647678,0), 
  (1540085400,1750920331219406,1), (1547569800,918330829350281,1), (1609486200,1826404046276156,0), (1613925119,823543683967678,0), (1640104200,1733596199894906,1), (1640444400,1208510029035656,0), 
  (1651347119,1243241389269553,1), (1680264119,1080312058955803,0), (1695232919,1676963391357928,0), (1701680400,1022894336273156,1), (1712566800,1371026880032156,0), (1712583119,1150433542888303,0), 
  (1717005719,595855100845678,1), (1720407719,828905915091928,1), (1732314719,1644583764953803,1), (1739782800,97496988022781,0), (1741500119,987504212574553,1), (1743184800,1278219033650906,1), 
  (1744205400,1846821772480031,1), (1762916400,837278643510656,0), (1773138719,153471033095053,1), (1774823400,1754013926098781,0), (1789128119,2106354360615178,0), (1793194200,1269556967988656,1), 
  (1793534400,744470797129406,0), (1793550719,1551775918572553,1), (1801018800,2055742546667156,0), (1823812200,1176749121607406,0), (1834374719,60663186713803,1), (1836059400,1568398233336281,1), 
  (1862254800,1870126853904656,1), (1865656800,906987648125906,0), (1866677400,1475590386955031,1), (1895610719,2111716591739428,0), (1911600119,1920738667852678,0), (1923490800,1684511161142156,0), 
  (1933356600,1464040966072031,0), (1957867319,1231279489069303,1), (1994592600,1278425273309531,0), (2016721919,117791572152928,0), (2019783719,2042626306100053,0), (2020788000,1580153893877906,1), 
  (2034072119,1735122975090178,0), (2035092719,947493718801303,0), (2040179400,1664299674596906,1), (2045962800,1313279775617156,1), (2060591400,173186942738156,0), (2068075800,1484458692275906,1), 
  (2070797400,1571491828215656,0), (2072514719,1367191424103178,1), (2077957919,24983725771678,1), (2080339319,1045663796306803,1), (2081019719,1949818459718803,1), (2086446600,1000001734165781,1), 
  (2098693800,1391650845894656,1), (2146321800,770869473433406,1), (2157564719,761878026038803,1), (2159946119,1782558096573928,0), (2173878000,1116114661971656,1), (2176939800,678061627052156,1), 
  (2194986719,1181575731340678,0), (2218800719,669070179657553,0), (2221182119,1689750250192678,1), (2221846200,2114108370058031,0), (2279356319,1815968921271178,1), (2283082200,1928492677295531,1), 
  (2296706519,1289439072801553,0), (2297727119,501809816512678,1), (2317458719,995960038578178,0), (2341272719,483454486895053,0), (2343654119,1504134557430178,1), (2344658400,1217790813673781,1), 
  (2355544800,1565923357432781,0), (2374936200,1650069138151781,0), (2386162800,1473115511051531,0), (2386519319,581624564400553,0), (2394003719,1951880856305053,0), (2394684119,712174268310178,0), 
  (2401828319,1630353228508678,0), (2402508719,390646640513803,1), (2404890119,1411326711048928,1), (2405894400,1032175120911281,0), (2419178519,1103823380039053,0), (2439930719,810344345815678,1), 
  (2443996800,106777772660906,1), (2463064319,1537545382127428,1), (2466790200,1371645599008031,1), (2467130400,846559428148781,1), (2479037400,1763294710736906,1), (2492661719,134909463818803,1), 
  (2509655400,1670486864355656,1), (2517156119,526558575547678,1), (2540273400,1577679017974406,0), (2553897719,42101617437553,0), (2576334600,1658937443472656,0), (2578392119,433750729166428,1), 
  (2606952600,1566129597091406,1), (2631123119,1902177098576428,0), (2638947719,1580649470780053,0), (2644731119,690519104154553,0), (2649817800,1864970862439031,0), (2665143119,2088823989632053,1), 
  (2683157400,1859196151997531,1), (2684874719,439112960290678,1), (2696781719,1254790810152553,0), (2705967119,597711257773303,0), (2711053800,1679355169676531,1), (2713775400,1766388305616281,1), 
  (2726379119,1996016143250803,1), (2755620000,1496626832134781,0), (2787615119,1903208296869553,1), (2789299800,965765950834031,0), (2814150719,719598896020678,1), (2816856000,1311011139372281,0), 
  (2864824200,165143596051781,0), (2926060200,2123389154696156,1), (2938307400,371177015018156,0), (2956678200,2030581308314906,0), (2968925400,278369168636906,0), (2981188919,1871859868758553,0), 
  (3002961719,790751578246303,0), (3006363719,1023802392492553,0), (3103660919,1686244175996053,0), (3122015400,1958191188137531,1), (3122031719,372085071237553,1), (3181566719,162751817733178,0), 
  (3183251400,1772575495375031,0), (3183267719,279277224856303,0), (3242802719,69943971351928,1), (3247889400,623820596833781,1), (3261173519,899646118000303,1), (3292795800,2059867339839656,0), 
  (3305059319,1333368120088678,1), (3321048719,1142390196201928,1), (3331918800,1703072730418406,1), (3354031800,1874251647077156,0), (3366295319,1240560273707428,0), (3370361400,252589211308781,0), 
  (3384649800,1781443800695906,0), (3432277800,1160662428234656,1), (3443520719,956774503439428,0), (3445885800,1595828107933406,1), (3473101800,322298215924031,1), (3476503800,1503020261552156,1), 
  (3480942719,1376472208741303,1), (3536379000,1273888000819781,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (321845519,966703996921163,0), (332731919,647857484686913,1), (346339919,1321229970097538,1), (347700719,745408843216538,0), (376957919,1228422123716288,0), (390225719,2045749890847163,1), 
  (393967919,462241791924413,1), (413699519,688280457777413,0), (415740719,1968410018862788,1), (446358719,1875602172481538,1), (455203919,276626099161913,1), (470172719,374177457691538,0), 
  (494326919,872658712588163,1), (501471119,2137320299276663,1), (502831919,1561499172395663,1), (507594719,1689986479719038,1), (516439919,91010406399413,0), (532089119,2044512452895413,1), 
  (533449919,1468691326014413,1), (536171519,317049072252413,0), (538212719,1597178633337788,0), (557944319,1823217299190788,0), (566789519,224241225871163,0), (604551719,1396094966178413,1), 
  (623943119,1766088913751663,0), (638911919,1863640272281288,1), (989317919,1516126447498163,0), (1021977119,559586910795413,0), (1036945919,657138269325038,0), (1047832319,338291757090788,0), 
  (1053955919,2034819188940038,0), (1068924719,2132370547469663,1), (1083213119,373971218032913,0), (1084573919,1942011342558788,0), (1137304919,1067555189988788,1), (1143768719,476266088710913,1), 
  (1150572719,1884882957119663,1), (1174386719,383458242329663,0), (1181190719,1792075110738413,1), (1211808719,1699267264357163,0), (1236303119,2053793237533538,1), (1247529719,1590991443579038,1), 
  (1278147719,1498183597197788,0), (1283250719,1482715622800913,1), (1609842719,492765261400913,1), (1627192919,1726490899295663,0), (1632295919,1711022924898788,0), (1633656719,1135201798017788,1), 
  (1635697919,271470107696288,0), (1640460719,399957415019663,1), (1690810319,533188234491413,0), (1695573119,661675541814788,0), (1696933919,85854414933788,1), (1711902719,183405773463413,1), 
  (1726191119,568867695433538,0), (1752046319,347572541728913,0), (1754767919,1339791539373788,0), (1773138719,2141651332107788,0), (1780282919,1262451667389413,1), (1785385919,1246983692992538,1), 
  (1791509519,799649873434913,1), (1793550719,2079779434520288,0), (1803756719,2048843485726538,1), (1816003919,1154175846611288,0), (1854786719,1894163741757788,0), (1879281119,104828463527288,0), 
  (1890507719,1785887920979663,0), (1909899119,12020617146038,0), (1921125719,1693080074598413,1), (1924867919,109571975675663,0), (2252820719,687661738801538,1), (2261665919,1232546916888788,0), 
  (2270170919,1921387376696288,0), (2275273919,1905919402299413,0), (2276634719,1330098275418413,0), (2278675919,466366585096913,1), (2300788919,1828579530315038,1), (2307933119,949379865596663,1), 
  (2333788319,728084711892038,0), (2337870719,1144482582655913,1), (2339911919,280750892334413,0), (2342633519,1272969889979288,0), (2369169119,763764172834163,0), (2370529919,187943045953163,1), 
  (2384137919,861315531363788,1), (2395024319,542469019129538,1), (2399106719,958866889893413,0), (2416116719,192686558101538,1), (2423260919,1457348144790038,1), (2429724719,866059043512163,1), 
  (2431765919,2327353190663,0), (2436528719,130814660514038,1), (2458981919,1349072324011913,0), (2461023119,485340633690413,0), (2462383919,2053380758216288,1), (2467146719,38006814132788,1), 
  (2486878319,264045479985788,0), (2489599919,1256264477630663,0), (2495723519,808930658073038,0), (2497764719,2089060219158413,0), (2533485719,1980784398380288,0), (2552877119,206917094546663,1), 
  (2564103719,1887976551999038,0), (2567845919,304468453076288,0), (2569206719,1872508577602163,1), (2895798719,882558216202163,0), (2904643919,1427443394289413,0), (2913148919,2116283854096913,1), 
  (2921653919,661263062497538,0), (2926416719,789750369820913,1), (2943766919,2023476007715663,1), (2950911119,1144276342997288,0), (2965879919,1241827701526913,1), (2976766319,922981189292663,1), 
  (2980848719,1339379060056538,0), (2982889919,475647369735038,1), (3007384319,830173342911413,0), (3012147119,958660650234788,0), (3018270719,511326830677163,1), (3027115919,1056212008764413,1), 
  (3040723919,1729584494175038,1), (3042084719,1153763367294038,0), (3042765119,865852803853538,0), (3074743919,197223830591288,1), (3077465519,1189442828236163,0), (3089712719,294775189120913,0), 
  (3101959919,1543968801412538,0), (3103320719,968147674531538,1), (3110124719,232903291533413,1), (3138701519,1003827135473663,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [99335, 102695, 106895, 107315, 116345, 120440, 121595, 127685, 128315, 137765, 140495, 145115, 152570, 154775, 155195, 156665, 159395, 164225, 164645, 165485, 166115, 172205, 174935, 186590, 192575, 197195, 305345, 315425, 320045, 323405, 325295, 329915, 334325, 334745, 351020, 353015, 355115, 362465, 364565, 374015]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,0,24),(14,0,85),(6,0,134),(12,0,123),(15,0,44),(11,0,238),(3,0,233),(4,0,236),(7,0,138),(8,0,140),(16,0,44),(17,0,52),(9,0,161),(10,0,163),(13,0,72),(18,0,222),(19,0,31),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,48,10),(14,26,117),(6,131,66),(12,139,41),(15,171,220),(11,108,89),(3,219,247),(4,250,11),(7,139,32),(8,13,160),(16,204,244),(17,18,68),(9,223,139),(10,112,38),(13,88,167),(18,144,110),(19,130,164),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,6,31),(14,55,168),(6,140,93),(12,37,164),(15,6,54),(11,249,243),(3,117,182),(4,106,189),(7,117,21),(8,94,243),(16,107,165),(17,97,156),(9,115,56),(10,242,184),(13,133,213),(18,61,30),(19,170,204),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,1,10),(14,58,171),(6,184,132),(12,29,154),(15,223,16),(11,135,128),(3,206,37),(4,48,117),(7,172,62),(8,129,21),(16,232,25),(17,138,191),(9,211,158),(10,129,78),(13,243,62),(18,76,50),(19,244,6),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,70,58),(14,114,97),(6,160,139),(12,32,171),(15,84,142),(11,100,121),(3,21,205),(4,58,258),(7,79,243),(8,210,120),(16,116,182),(17,101,166),(9,149,123),(10,227,210),(13,239,67),(18,190,176),(19,174,208),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,32,65),(14,56,53),(6,204,202),(12,44,194),(15,57,109),(11,215,237),(3,207,194),(4,7,253),(7,241,159),(8,219,134),(16,68,122),(17,59,109),(9,27,22),(10,142,140),(13,6,90),(18,99,98),(19,51,82),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,20,65),(14,152,155),(6,167,168),(12,129,49),(15,72,126),(11,80,112),(3,22,25),(4,140,146),(7,57,229),(8,249,165),(16,215,6),(17,24,82),(9,25,26),(10,91,95),(13,41,126),(18,135,136),(19,141,175),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,40,31),(14,11,46),(6,49,72),(12,206,135),(15,236,33),(11,86,140),(3,196,30),(4,96,186),(7,137,61),(8,98,20),(16,20,81),(17,8,70),(9,76,104),(10,218,249),(13,60,148),(18,127,140),(19,9,45),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,34,38),(14,16,51),(6,6,32),(12,192,125),(15,170,231),(11,44,88),(3,208,51),(4,122,227),(7,80,12),(8,18,201),(16,73,135),(17,60,113),(9,221,252),(10,61,85),(13,221,53),(18,152,173),(19,133,172),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,20,65),(14,78,155),(6,25,86),(12,182,130),(15,254,52),(11,172,235),(3,109,66),(4,76,32),(7,43,240),(8,142,77),(16,80,148),(17,64,123),(9,250,61),(10,49,113),(13,71,173),(18,26,62),(19,136,177),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,71,46),(14,100,1),(6,196,53),(12,119,62),(15,233,40),(11,59,136),(3,73,60),(4,41,29),(7,238,184),(8,228,175),(16,226,31),(17,29,89),(9,75,164),(10,71,143),(13,253,98),(18,133,178),(19,145,183),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,27,46),(14,121,57),(6,38,120),(12,7,181),(15,20,88),(11,74,174),(3,63,104),(4,90,138),(7,20,215),(8,89,42),(16,257,69),(17,149,224),(9,66,171),(10,94,185),(13,152,252),(18,67,114),(19,252,30),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,34,38),(14,91,51),(6,6,116),(12,153,125),(15,173,252),(11,30,144),(3,225,107),(4,34,182),(7,60,24),(8,112,69),(16,140,220),(17,111,188),(9,173,48),(10,110,232),(13,5,111),(18,113,180),(19,257,37),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,13,24),(14,13,163),(6,182,89),(12,223,184),(15,79,155),(11,10,117),(3,132,50),(4,135,53),(7,128,88),(8,96,60),(16,206,12),(17,173,236),(9,144,35),(10,26,159),(13,52,171),(18,199,7),(19,36,81),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,8,2),(14,15,166),(6,10,129),(12,210,169),(15,39,104),(11,161,3),(3,226,138),(4,73,257),(7,182,145),(8,132,93),(16,55,130),(17,202,16),(9,239,120),(10,161,58),(13,169,18),(18,218,34),(19,112,155),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,71,46),(14,27,1),(6,57,181),(12,165,140),(15,149,224),(11,142,251),(3,158,99),(4,239,178),(7,220,191),(8,121,85),(16,93,176),(17,67,137),(9,47,204),(10,23,168),(13,25,132),(18,18,100),(19,144,185),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,47,24),(14,50,37),(6,20,154),(12,110,70),(15,130,208),(11,26,156),(3,122,90),(4,204,176),(7,162,129),(8,209,186),(16,234,46),(17,34,100),(9,133,44),(10,52,196),(13,211,65),(18,124,209),(19,150,198),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,77,53),(14,73,89),(6,195,136),(12,215,193),(15,161,242),(11,127,258),(3,34,65),(4,86,115),(7,86,63),(8,213,191),(16,211,23),(17,176,245),(9,177,95),(10,13,186),(13,166,22),(18,69,157),(19,39,85),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,72,31),(14,77,95),(6,27,180),(12,203,176),(15,112,194),(11,12,145),(3,123,156),(4,26,63),(7,143,110),(8,248,223),(16,63,141),(17,204,26),(9,11,195),(10,148,81),(13,13,123),(18,86,181),(19,116,167),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,63,65),(14,84,102),(6,115,58),(12,178,156),(15,31,103),(11,35,180),(3,56,97),(4,156,210),(7,237,214),(8,63,41),(16,42,124),(17,14,90),(9,199,121),(10,174,111),(13,223,87),(18,117,213),(19,18,66),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,57,73),(14,92,110),(6,76,18),(12,159,145),(15,230,49),(11,253,132),(3,64,115),(4,187,243),(7,187,165),(8,236,215),(16,100,190),(17,72,144),(9,73,12),(10,8,189),(13,129,247),(18,143,241),(19,147,195),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,78,38),(14,122,172),(6,170,135),(12,21,8),(15,128,212),(11,1,153),(3,253,124),(4,131,18),(7,8,249),(8,88,74),(16,183,253),(17,56,128),(9,132,91),(10,139,105),(13,144,14),(18,131,244),(19,16,60),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,52,18),(14,146,28),(6,130,107),(12,170,162),(15,105,193),(11,165,49),(3,199,114),(4,99,13),(7,199,194),(8,184,171),(16,51,138),(17,17,95),(9,232,198),(10,167,134),(13,76,197),(18,246,106),(19,22,74),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,19,31),(14,130,62),(6,109,126),(12,6,13),(15,93,183),(11,246,179),(3,16,72),(4,164,225),(7,224,233),(8,27,36),(16,114,213),(17,75,164),(9,233,248),(10,73,93),(13,226,104),(18,203,84),(19,69,103),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,37,58),(14,86,49),(6,36,74),(12,195,211),(15,141,234),(11,224,168),(3,241,113),(4,201,71),(7,226,242),(8,62,73),(16,227,52),(17,180,11),(9,5,50),(10,225,27),(13,219,100),(18,191,80),(19,48,97),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,70,58),(14,114,97),(6,88,139),(12,79,107),(15,188,26),(11,239,198),(3,230,161),(4,256,191),(7,7,34),(8,179,195),(16,1,94),(17,44,129),(9,2,60),(10,253,69),(13,116,1),(18,116,22),(19,160,218),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,42,2),(14,116,44),(6,62,70),(12,138,63),(15,116,11),(11,103,54),(3,29,57),(4,64,85),(7,73,246),(8,23,199),(16,248,137),(17,151,41),(9,213,226),(10,18,32),(13,40,3),(18,123,258),(19,226,21),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,22,38),(14,5,151),(6,41,84),(12,120,54),(15,139,29),(11,188,154),(3,178,88),(4,43,207),(7,236,171),(8,65,250),(16,48,210),(17,208,94),(9,119,179),(10,92,136),(13,50,21),(18,23,183),(19,84,152),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,55,38),(14,42,22),(6,92,148),(12,10,173),(15,186,81),(11,207,194),(3,169,134),(4,92,55),(7,16,206),(8,185,118),(16,89,242),(17,73,226),(9,111,188),(10,114,182),(13,208,179),(18,210,115),(19,199,259),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,23,24),(14,59,60),(6,7,83),(12,148,101),(15,100,5),(11,52,42),(3,146,147),(4,87,88),(7,156,93),(8,194,137),(16,24,186),(17,86,235),(9,83,169),(10,215,60),(13,39,12),(18,97,256),(19,56,123),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,5,46),(14,68,79),(6,99,174),(12,109,51),(15,175,71),(11,189,186),(3,170,200),(4,188,217),(7,248,195),(8,216,164),(16,189,74),(17,238,135),(9,244,80),(10,211,65),(13,10,234),(18,164,85),(19,162,239),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,39,46),(14,104,124),(6,149,28),(12,219,166),(15,229,119),(11,209,217),(3,165,5),(4,240,66),(7,30,231),(8,76,28),(16,223,113),(17,98,4),(9,237,88),(10,235,102),(13,170,140),(18,102,27),(19,2,93),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,74,18),(14,125,177),(6,71,179),(12,113,65),(15,41,196),(11,163,176),(3,248,125),(4,206,75),(7,161,115),(8,50,6),(16,62,229),(17,215,104),(9,183,55),(10,72,191),(13,8,242),(18,15,212),(19,87,166),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,69,73),(14,129,4),(6,114,11),(12,98,55),(15,3,157),(11,33,55),(3,80,222),(4,123,24),(7,208,169),(8,80,44),(16,195,85),(17,241,142),(9,17,152),(10,199,87),(13,113,93),(18,36,230),(19,169,242),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,68,10),(14,157,99),(6,144,100),(12,35,24),(15,32,199),(11,158,216),(3,131,227),(4,246,77),(7,19,252),(8,47,24),(16,27,201),(17,168,74),(9,9,212),(10,128,80),(13,174,163),(18,184,148),(19,54,127),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,50,46),(14,75,32),(6,188,151),(12,106,88),(15,219,124),(11,56,115),(3,119,243),(4,5,111),(7,188,173),(8,139,124),(16,150,53),(17,196,99),(9,193,146),(10,104,64),(13,172,160),(18,255,239),(19,46,121),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,29,18),(14,94,54),(6,191,164),(12,46,38),(15,10,174),(11,255,62),(3,71,211),(4,192,74),(7,179,167),(8,53,43),(16,236,146),(17,106,22),(9,140,103),(10,50,4),(13,191,182),(18,94,70),(19,203,10),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,36,73),(14,139,127),(6,203,198),(12,96,94),(15,43,214),(11,182,257),(3,23,7),(4,214,193),(7,151,149),(8,4,2),(16,157,66),(17,199,107),(9,227,216),(10,97,86),(13,16,15),(18,126,122),(19,49,126),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,17,46),(14,158,160),(6,206,208),(12,42,43),(15,86,4),(11,110,205),(3,223,237),(4,127,143),(7,140,142),(8,170,172),(16,243,159),(17,110,31),(9,170,175),(10,36,40),(13,36,38),(18,215,217),(19,205,15),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,3,73),(14,43,80),(6,12,48),(12,36,47),(15,167,83),(11,234,73),(3,121,257),(4,80,222),(7,99,108),(8,33,51),(16,247,172),(17,112,39),(9,205,241),(10,25,68),(13,143,146),(18,82,107),(19,207,19),(20,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [381575, 385040, 394490, 396065, 496865, 502220, 503795, 504215, 504845, 506315, 521855, 523325, 523745, 528365, 532775, 540755, 541595, 547265, 549470, 551045, 552935, 553565, 556715, 560495, 572465, 580025, 583490, 589475, 592940, 594095, 695315, 698045, 700670, 702245, 702665, 703295, 710120, 712325, 720305, 721565]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,8,2),(14,90,166),(6,156,2),(12,71,104),(15,178,95),(11,226,84),(3,252,210),(4,208,175),(7,218,244),(8,128,153),(16,96,18),(17,227,140),(9,65,142),(10,15,88),(13,23,34),(18,129,172),(19,96,190),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,54,2),(14,21,113),(6,33,105),(12,111,132),(15,217,140),(11,101,242),(3,166,174),(4,108,116),(7,185,210),(8,211,240),(16,255,191),(17,114,47),(9,64,156),(10,99,180),(13,135,151),(18,12,63),(19,107,214),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,40,31),(14,83,46),(6,49,159),(12,105,135),(15,36,226),(11,229,120),(3,75,198),(4,61,198),(7,147,190),(8,75,119),(16,3,200),(17,117,54),(9,87,225),(10,84,203),(13,241,9),(18,138,206),(19,108,220),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,25,10),(14,3,147),(6,52,166),(12,167,218),(15,8,192),(11,241,149),(3,228,120),(4,130,33),(7,13,55),(8,138,188),(16,5,203),(17,118,55),(9,184,62),(10,164,53),(13,131,156),(18,204,14),(19,23,114),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,64,53),(14,135,9),(6,15,56),(12,187,127),(15,165,145),(11,199,69),(3,78,229),(4,195,78),(7,103,41),(8,40,222),(16,77,50),(17,143,119),(9,63,110),(10,127,179),(13,227,68),(18,179,201),(19,231,89),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,15,73),(14,82,161),(6,192,45),(12,163,117),(15,14,257),(11,212,95),(3,38,1),(4,203,163),(7,163,101),(8,149,87),(16,131,109),(17,197,181),(9,215,36),(10,204,34),(13,59,161),(18,134,174),(19,91,219),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,77,53),(14,2,89),(6,195,51),(12,20,193),(15,244,221),(11,231,126),(3,176,164),(4,20,1),(7,35,223),(8,207,152),(16,133,112),(17,198,182),(9,49,125),(10,46,119),(13,207,47),(18,200,240),(19,254,113),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,72,31),(14,6,95),(6,27,97),(12,11,176),(15,198,179),(11,105,11),(3,28,18),(4,219,202),(7,77,23),(8,242,189),(16,251,237),(17,233,220),(9,138,230),(10,175,2),(13,55,158),(18,219,251),(19,88,212),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,66,38),(14,10,101),(6,197,55),(12,222,158),(15,136,107),(11,67,233),(3,39,33),(4,242,238),(7,29,217),(8,166,110),(16,41,32),(17,30,10),(9,28,105),(10,10,98),(13,217,61),(18,243,29),(19,215,65),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,54,2),(14,21,113),(6,33,105),(12,177,132),(15,250,228),(11,46,220),(3,234,249),(4,133,157),(7,66,14),(8,159,100),(16,82,64),(17,148,125),(9,86,182),(10,121,201),(13,82,181),(18,48,96),(19,233,92),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,57,73),(14,118,110),(6,147,60),(12,28,226),(15,227,216),(11,178,113),(3,59,15),(4,47,3),(7,102,72),(8,125,90),(16,167,155),(17,133,120),(9,181,72),(10,239,141),(13,203,56),(18,158,238),(19,99,234),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,45,38),(14,128,119),(6,190,110),(12,220,189),(15,77,64),(11,164,94),(3,259,224),(4,213,181),(7,155,118),(8,114,82),(16,208,198),(17,250,240),(9,249,153),(10,103,6),(13,64,180),(18,221,47),(19,117,247),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,41,18),(14,134,123),(6,21,158),(12,207,174),(15,35,23),(11,37,245),(3,85,68),(4,129,110),(7,202,174),(8,148,117),(16,59,47),(17,35,21),(9,79,246),(10,236,147),(13,177,28),(18,236,64),(19,221,78),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,74,18),(14,167,177),(6,71,9),(12,93,65),(15,85,76),(11,63,20),(3,79,112),(4,196,235),(7,232,209),(8,9,235),(16,98,92),(17,153,141),(9,69,3),(10,11,188),(13,70,188),(18,165,252),(19,57,192),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,32,65),(14,18,53),(6,204,163),(12,214,194),(15,160,150),(11,15,240),(3,145,246),(4,151,245),(7,107,92),(8,230,212),(16,214,209),(17,252,248),(9,18,222),(10,96,43),(13,176,31),(18,90,193),(19,119,251),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,33,53),(14,66,137),(6,176,162),(12,16,12),(15,123,118),(11,147,138),(3,108,52),(4,209,126),(7,37,26),(8,104,97),(16,188,185),(17,136,134),(9,238,214),(10,216,192),(13,159,26),(18,151,11),(19,102,237),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,25,10),(14,74,147),(6,52,39),(12,224,218),(15,46,42),(11,183,173),(3,43,245),(4,70,19),(7,127,122),(8,174,167),(16,164,163),(17,209,207),(9,167,147),(10,247,223),(13,114,237),(18,192,55),(19,1,135),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,49,73),(14,112,34),(6,104,108),(12,77,81),(15,248,251),(11,31,39),(3,129,144),(4,82,104),(7,158,160),(8,241,245),(16,110,111),(17,158,159),(9,130,134),(10,238,245),(13,24,154),(18,160,38),(19,64,206),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,26,58),(14,45,145),(6,63,82),(12,136,143),(15,151,154),(11,13,19),(3,45,83),(4,205,248),(7,222,225),(8,227,231),(16,170,175),(17,212,216),(9,101,114),(10,150,170),(13,75,206),(18,249,125),(19,98,235),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,12,38),(14,138,70),(6,68,90),(12,217,225),(15,115,117),(11,25,41),(3,179,8),(4,22,79),(7,85,96),(8,38,48),(16,173,178),(17,213,218),(9,194,217),(10,230,5),(13,220,97),(18,58,197),(19,5,143),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,70,58),(14,154,97),(6,160,183),(12,160,171),(15,184,189),(11,170,184),(3,221,61),(4,107,211),(7,186,196),(8,59,67),(16,65,70),(17,101,105),(9,92,123),(10,227,16),(13,193,67),(18,130,19),(19,109,245),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,63,65),(14,159,102),(6,115,143),(12,149,156),(15,121,125),(11,111,134),(3,236,77),(4,134,244),(7,131,146),(8,233,246),(16,117,120),(17,162,167),(9,236,14),(10,70,101),(13,94,224),(18,156,51),(19,238,105),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,35,24),(14,173,132),(6,121,161),(12,66,90),(15,61,69),(11,157,187),(3,31,162),(4,35,185),(7,113,133),(8,107,123),(16,118,121),(17,163,170),(9,162,209),(10,222,29),(13,127,11),(18,32,185),(19,70,210),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,76,65),(14,24,174),(6,87,137),(12,209,4),(15,201,209),(11,150,192),(3,87,24),(4,229,160),(7,50,70),(8,154,178),(16,184,192),(17,217,225),(9,229,34),(10,220,41),(13,69,210),(18,186,87),(19,7,148),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,39,46),(14,104,124),(6,149,28),(12,137,166),(15,25,38),(11,83,155),(3,32,110),(4,36,113),(7,53,87),(8,217,3),(16,129,143),(17,169,179),(9,42,151),(10,51,152),(13,48,195),(18,149,78),(19,241,111),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,44,53),(14,156,40),(6,78,193),(12,175,1),(15,37,50),(11,72,171),(3,150,76),(4,154,72),(7,178,221),(8,58,105),(16,239,254),(17,12,27),(9,165,51),(10,42,173),(13,186,83),(18,202,146),(19,138,13),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,11,53),(14,88,165),(6,169,91),(12,212,31),(15,73,89),(11,230,53),(3,82,53),(4,67,30),(7,135,192),(8,144,198),(16,139,161),(17,171,186),(9,160,58),(10,118,24),(13,42,198),(18,88,41),(19,159,34),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,30,2),(14,41,140),(6,96,34),(12,168,5),(15,111,137),(11,201,36),(3,55,89),(4,97,137),(7,136,197),(8,181,234),(16,246,9),(17,13,36),(9,190,116),(10,31,198),(13,33,194),(18,71,37),(19,142,17),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,75,2),(14,150,93),(6,185,138),(12,205,34),(15,156,176),(11,76,200),(3,238,67),(4,15,95),(7,94,166),(8,7,70),(16,147,174),(17,174,192),(9,187,124),(10,108,57),(13,145,51),(18,211,187),(19,163,41),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,62,2),(14,63,12),(6,146,102),(12,56,124),(15,168,187),(11,223,68),(3,47,136),(4,161,6),(7,170,234),(8,37,102),(16,28,43),(17,132,157),(9,186,129),(10,55,248),(13,192,92),(18,253,233),(19,249,128),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,23,24),(14,25,60),(6,152,40),(12,59,27),(15,22,90),(11,47,148),(3,242,84),(4,139,251),(7,59,22),(8,221,183),(16,224,34),(17,194,5),(9,159,19),(10,149,22),(13,136,115),(18,247,182),(19,3,182),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,75,2),(14,47,93),(6,113,8),(12,227,185),(15,7,78),(11,210,45),(3,184,81),(4,103,247),(7,1,211),(8,61,17),(16,97,181),(17,161,231),(9,242,113),(10,176,63),(13,66,45),(18,105,39),(19,12,191),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,50,46),(14,149,32),(6,118,24),(12,45,15),(15,127,204),(11,65,181),(3,185,111),(4,148,65),(7,111,78),(8,79,45),(16,15,86),(17,242,63),(9,52,197),(10,226,120),(13,222,205),(18,205,147),(19,125,40),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,35,24),(14,65,132),(6,121,31),(12,122,90),(15,94,172),(11,79,202),(3,93,35),(4,232,168),(7,235,201),(8,143,103),(16,16,91),(17,243,65),(9,141,40),(10,67,202),(13,112,96),(18,5,216),(19,50,227),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,30,2),(14,69,140),(6,165,77),(12,116,72),(15,56,131),(11,232,75),(3,175,128),(4,170,98),(7,39,250),(8,177,141),(16,136,219),(17,23,93),(9,235,126),(10,193,100),(13,218,204),(18,31,234),(19,120,32),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,25,10),(14,74,147),(6,123,39),(12,95,58),(15,258,67),(11,193,34),(3,186,141),(4,197,132),(7,230,198),(8,95,64),(16,199,4),(17,78,150),(9,112,15),(10,37,183),(13,121,107),(18,56,254),(19,246,158),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,36,73),(14,36,127),(6,133,75),(12,39,22),(15,211,28),(11,190,50),(3,94,130),(4,93,124),(7,76,51),(8,197,173),(16,22,99),(17,244,71),(9,78,7),(10,217,146),(13,74,58),(18,75,40),(19,132,47),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,16,58),(14,133,64),(6,98,44),(12,100,74),(15,108,191),(11,166,28),(3,10,69),(4,215,12),(7,148,123),(8,187,162),(16,75,158),(17,46,115),(9,53,247),(10,131,75),(13,119,110),(18,161,128),(19,178,86),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,17,46),(14,8,160),(6,65,43),(12,128,121),(15,82,169),(11,24,196),(3,218,127),(4,2,169),(7,58,48),(8,56,49),(16,39,127),(17,184,6),(9,16,240),(10,17,228),(13,108,103),(18,229,214),(19,151,63),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,4,58),(14,19,170),(6,194,175),(12,99,91),(15,218,45),(11,206,93),(3,244,160),(4,59,241),(7,207,200),(8,157,146),(16,153,235),(17,28,103),(9,41,10),(10,177,151),(13,178,175),(18,25,1),(19,124,44),(20,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [722195, 723035, 731225, 731645, 735845, 739205, 740465, 745715, 747920, 749915, 750545, 752015, 758945, 759575, 759995, 761465, 767555, 768395, 770285, 770915, 781940, 787925, 791390, 792545, 792965, 893765, 896495, 899120, 901745, 903215, 908570, 910775, 915395, 918755, 920015, 920645, 928205, 929675, 931565, 934295]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,76,65),(14,24,174),(6,157,137),(12,80,67),(15,153,241),(11,169,58),(3,256,172),(4,84,25),(7,157,152),(8,78,68),(16,212,29),(17,81,165),(9,178,154),(10,12,237),(13,80,77),(18,54,42),(19,250,171),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,67,24),(14,31,7),(6,29,13),(12,57,52),(15,65,152),(11,195,82),(3,167,118),(4,224,165),(7,0,245),(8,145,140),(16,196,13),(17,146,232),(9,102,81),(10,45,20),(13,37,32),(18,83,74),(19,156,75),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,66,38),(14,81,101),(6,128,142),(12,87,92),(15,17,98),(11,133,48),(3,58,100),(4,102,147),(7,64,71),(8,163,169),(16,87,187),(17,51,130),(9,108,122),(10,117,126),(13,79,81),(18,154,163),(19,180,94),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,61,18),(14,87,106),(6,172,187),(12,69,78),(15,235,59),(11,16,203),(3,143,188),(4,37,83),(7,112,119),(8,196,202),(16,216,37),(17,83,175),(9,207,224),(10,251,19),(13,184,189),(18,177,188),(19,253,176),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,22,38),(14,111,151),(6,178,205),(12,200,213),(15,63,159),(11,159,81),(3,54,148),(4,166,10),(7,98,106),(8,19,35),(16,123,222),(17,172,253),(9,100,135),(10,132,169),(13,228,232),(18,91,108),(19,24,213),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,67,24),(14,131,7),(6,101,141),(12,118,131),(15,247,75),(11,4,211),(3,19,157),(4,155,40),(7,239,3),(8,39,55),(16,56,154),(17,187,19),(9,70,117),(10,240,47),(13,63,73),(18,225,248),(19,153,77),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,55,38),(14,143,22),(6,16,61),(12,86,108),(15,110,210),(11,185,118),(3,41,187),(4,220,112),(7,132,154),(8,136,156),(16,168,256),(17,32,121),(9,89,150),(10,155,207),(13,125,137),(18,16,49),(19,134,55),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,5,46),(14,176,79),(6,26,94),(12,179,208),(15,97,197),(11,162,109),(3,42,14),(4,42,17),(7,105,134),(8,176,200),(16,250,90),(17,203,45),(9,231,45),(10,14,89),(13,190,200),(18,232,4),(19,106,27),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,60,31),(14,107,14),(6,199,59),(12,17,40),(15,12,99),(11,131,87),(3,191,193),(4,150,153),(7,181,203),(8,161,190),(16,45,145),(17,251,91),(9,201,30),(10,172,9),(13,233,251),(18,66,109),(19,146,67),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,43,65),(14,30,120),(6,35,111),(12,76,114),(15,195,34),(11,27,259),(3,177,213),(4,171,194),(7,90,124),(8,1,31),(16,180,11),(17,37,126),(9,118,219),(10,144,233),(13,230,249),(18,141,195),(19,139,58),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,36,73),(14,36,127),(6,203,75),(12,60,94),(15,133,232),(11,247,221),(3,192,239),(4,199,234),(7,42,69),(8,182,206),(16,228,58),(17,85,185),(9,6,98),(10,224,76),(13,139,157),(18,170,220),(19,256,184),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,22,38),(14,48,151),(6,41,125),(12,30,54),(15,246,80),(11,236,208),(3,135,181),(4,89,145),(7,80,114),(8,168,201),(16,258,95),(17,208,50),(9,68,179),(10,92,187),(13,2,21),(18,228,24),(19,20,216),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,34,38),(14,91,51),(6,6,116),(12,83,125),(15,58,162),(11,8,252),(3,2,133),(4,184,62),(7,6,46),(8,83,130),(16,54,162),(17,1,96),(9,59,191),(10,250,124),(13,229,254),(18,250,65),(19,62,240),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,27,46),(14,96,57),(6,177,80),(12,64,115),(15,2,91),(11,227,219),(3,13,152),(4,216,94),(7,204,251),(8,8,54),(16,105,217),(17,58,155),(9,203,71),(10,82,209),(13,134,164),(18,20,95),(19,188,100),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,23,24),(14,98,60),(6,7,124),(12,53,101),(15,213,53),(11,98,91),(3,98,3),(4,136,39),(7,4,44),(8,46,86),(16,231,72),(17,86,190),(9,38,169),(10,215,106),(13,244,12),(18,43,111),(19,258,194),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,9,65),(14,108,72),(6,54,173),(12,26,61),(15,60,166),(11,85,78),(3,44,204),(4,44,223),(7,43,91),(8,29,77),(16,7,106),(17,211,57),(9,96,243),(10,79,212),(13,106,130),(18,104,169),(19,25,223),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,28,31),(14,144,142),(6,150,79),(12,102,147),(15,225,68),(11,90,96),(3,220,212),(4,4,255),(7,121,183),(8,135,192),(16,79,194),(17,193,42),(9,163,67),(10,206,122),(13,120,150),(18,89,175),(19,168,90),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,20,65),(14,152,155),(6,25,168),(12,73,130),(15,138,249),(11,119,137),(3,149,151),(4,119,120),(7,216,27),(8,203,5),(16,60,177),(17,3,102),(9,84,4),(10,231,153),(13,86,109),(18,119,207),(19,68,243),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,1,10),(14,164,171),(6,112,50),(12,33,84),(15,207,51),(11,250,7),(3,171,202),(4,226,249),(7,56,116),(8,224,30),(16,225,67),(17,160,9),(9,251,172),(10,229,158),(13,49,85),(18,198,35),(19,173,95),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,74,18),(14,167,177),(6,71,9),(12,19,65),(15,146,255),(11,213,228),(3,180,231),(4,254,28),(7,9,65),(8,150,205),(16,14,119),(17,215,61),(9,128,55),(10,72,244),(13,214,242),(18,224,59),(19,28,225),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,47,24),(14,153,37),(6,95,67),(12,85,150),(15,190,48),(11,77,125),(3,251,159),(4,23,200),(7,84,168),(8,72,151),(16,19,132),(17,219,69),(9,254,228),(10,135,116),(13,209,245),(18,153,9),(19,217,122),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,64,53),(14,103,9),(6,15,14),(12,48,127),(15,239,87),(11,51,107),(3,209,201),(4,54,51),(7,86,176),(8,106,191),(16,126,245),(17,62,178),(9,33,31),(10,56,54),(13,196,236),(18,137,3),(19,201,110),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,33,53),(14,39,137),(6,106,117),(12,75,152),(15,15,129),(11,204,5),(3,137,168),(4,230,8),(7,49,144),(8,193,25),(16,30,144),(17,222,76),(9,24,39),(10,125,138),(13,54,101),(18,28,159),(19,222,131),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,21,53),(14,126,61),(6,64,85),(12,157,23),(15,27,147),(11,70,146),(3,197,6),(4,105,172),(7,120,212),(8,218,57),(16,171,26),(17,183,43),(9,20,43),(10,74,90),(13,95,142),(18,73,208),(19,38,236),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,19,31),(14,130,62),(6,109,126),(12,151,13),(15,245,96),(11,225,23),(3,46,96),(4,46,101),(7,175,11),(8,252,91),(16,33,149),(17,223,79),(9,109,131),(10,205,221),(13,202,248),(18,93,226),(19,115,53),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,8,9),(5,57,73),(14,92,110),(6,76,18),(12,159,145),(15,144,49),(11,175,222),(3,140,195),(4,91,159),(7,18,247),(8,155,133),(16,100,8),(17,234,144),(9,253,185),(10,171,115),(13,43,168),(18,60,150),(19,59,4),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,14,1),(5,33,53),(14,109,137),(6,37,201),(12,103,82),(15,120,30),(11,64,116),(3,101,183),(4,60,152),(7,205,193),(8,244,226),(16,240,152),(17,206,108),(9,77,29),(10,194,145),(13,225,91),(18,168,6),(19,71,14),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,7,18),(14,38,76),(6,42,3),(12,146,134),(15,253,158),(11,191,244),(3,102,232),(4,100,233),(7,67,54),(8,12,247),(16,160,61),(17,38,201),(9,143,97),(10,1,208),(13,128,250),(18,17,121),(19,187,129),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,59,58),(14,141,17),(6,47,17),(12,196,186),(15,102,19),(11,40,106),(3,103,12),(4,142,49),(7,189,177),(8,26,15),(16,71,241),(17,116,33),(9,210,180),(10,62,28),(13,30,155),(18,120,237),(19,35,248),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,5),(5,47,24),(14,153,37),(6,95,67),(12,155,150),(15,222,132),(11,21,92),(3,49,217),(4,50,228),(7,228,219),(8,16,10),(16,104,17),(17,237,152),(9,23,1),(10,166,137),(13,147,20),(18,189,45),(19,61,11),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,71,46),(14,100,1),(6,57,53),(12,141,140),(15,66,243),(11,38,123),(3,9,254),(4,52,38),(7,38,36),(8,127,126),(16,166,76),(17,40,210),(9,176,168),(10,241,234),(13,231,105),(18,142,8),(19,189,140),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,51,31),(14,23,115),(6,19,23),(12,202,204),(15,237,148),(11,17,97),(3,163,173),(4,167,183),(7,97,100),(8,111,113),(16,221,128),(17,87,2),(9,145,155),(10,154,162),(13,29,162),(18,235,112),(19,229,179),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,6,31),(14,55,168),(6,69,93),(12,89,97),(15,24,200),(11,32,143),(3,153,235),(4,221,31),(7,130,141),(8,225,232),(16,249,179),(17,214,124),(9,137,166),(10,178,197),(13,183,57),(18,162,52),(19,76,26),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,2,17),(5,52,18),(14,71,28),(6,200,22),(12,9,18),(15,203,114),(11,151,256),(3,126,250),(4,218,69),(7,17,33),(8,238,251),(16,197,103),(17,228,145),(9,107,148),(10,44,77),(13,19,149),(18,46,194),(19,209,154),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,40,31),(14,83,46),(6,119,159),(12,201,216),(15,74,1),(11,60,177),(3,142,26),(4,14,141),(7,164,180),(8,84,99),(16,35,218),(17,77,247),(9,127,174),(10,195,243),(13,84,216),(18,101,245),(19,186,137),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,34,38),(14,91,51),(6,81,116),(12,183,198),(15,13,185),(11,18,129),(3,154,48),(4,45,190),(7,104,125),(8,11,22),(16,83,2),(17,122,49),(9,13,57),(10,39,83),(13,240,118),(18,118,10),(19,42,255),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,39,46),(14,136,124),(6,5,73),(12,3,25),(15,21,206),(11,6,141),(3,27,11),(4,162,128),(7,227,5),(8,101,131),(16,205,115),(17,230,154),(9,136,218),(10,33,107),(13,117,7),(18,167,77),(19,211,165),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,25,10),(14,148,147),(6,52,122),(12,191,218),(15,134,55),(11,248,122),(3,216,215),(4,57,56),(7,25,47),(8,92,122),(16,230,156),(17,88,15),(9,208,37),(10,133,214),(13,238,122),(18,227,139),(19,230,193),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,6,31),(14,162,168),(6,140,4),(12,142,164),(15,202,122),(11,114,254),(3,255,20),(4,149,180),(7,109,150),(8,116,147),(16,125,49),(17,246,177),(9,106,206),(10,130,219),(13,212,99),(18,53,223),(19,73,29),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,56,10),(14,175,20),(6,103,189),(12,68,112),(15,182,101),(11,14,167),(3,203,17),(4,109,177),(7,52,83),(8,204,239),(16,10,202),(17,221,139),(9,200,46),(10,156,7),(13,138,27),(18,155,79),(19,79,33),(20,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [938495, 938915, 939125, 948995, 949835, 953615, 957395, 957815, 959915, 968735]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,7,2),(2,20,15),(5,19,31),(14,29,62),(6,109,207),(12,199,13),(15,18,205),(11,152,43),(3,105,214),(4,237,81),(7,40,75),(8,34,71),(16,193,108),(17,48,229),(9,90,220),(10,48,160),(13,187,78),(18,72,257),(19,101,72),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,14,10),(14,33,67),(6,153,46),(12,190,2),(15,238,163),(11,29,197),(3,189,62),(4,174,27),(7,81,126),(8,66,109),(16,40,233),(17,80,7),(9,189,54),(10,181,59),(13,35,185),(18,92,21),(19,196,149),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,12,38),(14,35,70),(6,68,171),(12,180,225),(15,215,143),(11,99,2),(3,116,240),(4,9,118),(7,236,28),(8,208,250),(16,238,169),(17,92,25),(9,234,99),(10,123,246),(13,89,235),(18,103,33),(19,232,200),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,71,46),(14,100,1),(6,127,53),(12,161,221),(15,256,181),(11,102,22),(3,106,92),(4,144,125),(7,248,45),(8,108,164),(16,102,36),(17,127,66),(9,94,8),(10,254,165),(13,46,201),(18,242,196),(19,52,8),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,6,19),(5,62,2),(14,105,12),(6,1,145),(12,144,197),(15,164,92),(11,139,57),(3,40,36),(4,21,16),(7,89,153),(8,180,229),(16,88,21),(17,200,131),(9,32,202),(10,35,190),(13,4,165),(18,13,231),(19,224,181),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,16,13),(5,27,46),(14,121,57),(6,177,120),(12,50,115),(15,47,240),(11,130,61),(3,95,139),(4,212,252),(7,30,82),(8,220,28),(16,142,78),(17,249,189),(9,85,21),(10,30,200),(13,199,102),(18,171,132),(19,161,118),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,4,7),(5,68,10),(14,157,99),(6,144,100),(12,188,24),(15,177,106),(11,124,66),(3,155,4),(4,121,231),(7,213,31),(8,14,81),(16,207,134),(17,53,239),(9,157,93),(10,21,213),(13,141,44),(18,68,44),(19,104,83),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,10,21),(5,63,65),(14,159,102),(6,186,143),(12,172,14),(15,135,70),(11,9,218),(3,258,91),(4,68,173),(7,10,74),(8,52,115),(16,57,252),(17,84,20),(9,245,192),(10,157,109),(13,246,153),(18,81,57),(19,202,157),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,18,3),(5,45,38),(14,169,119),(6,190,155),(12,126,189),(15,180,113),(11,214,160),(3,190,74),(4,259,114),(7,2,68),(8,214,32),(16,151,84),(17,250,195),(9,196,153),(10,103,66),(13,17,180),(18,166,145),(19,80,43),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,12,11),(5,37,58),(14,52,49),(6,36,30),(12,133,211),(15,62,9),(11,104,71),(3,86,70),(4,179,158),(7,15,95),(8,158,237),(16,101,38),(17,205,147),(9,82,74),(10,3,252),(13,215,124),(18,2,259),(19,228,197),(20,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22Def : List ℕ := [976925, 980390, 990995, 1091585, 1092215, 1097570, 1099565, 1101665, 1108595, 1109225, 1112690, 1119095, 1119935, 1120565, 1126655, 1128545, 1132745, 1137365, 1144820, 1147025, 1148285, 1148915, 1152065, 1156265, 1157735, 1158365, 1161095, 1167815, 1175375, 1184825, 1188290, 1189445, 1290035, 1290665, 1296020, 1297595, 1298645, 1305470, 1307045, 1311140, 1312295, 1315655, 1318385, 1319015, 1322165, 1325105, 1326575, 1326995, 1335395, 1335815, 1336025, 1341065, 1343270, 1344845, 1345265, 1345475, 1347365, 1350095, 1350515, 1354295, 1354715, 1354925, 1356185, 1359545, 1366265, 1373825, 1377290, 1386740, 1387895, 1388315, 1489115, 1491845, 1494470, 1496465, 1498565, 1505495, 1509590, 1510745, 1514105, 1515365, 1515995, 1517465, 1525025, 1529645, 1533005, 1533845, 1534475, 1543925, 1548545, 1548965, 1561355, 1572275, 1585190, 1586765, 1686935, 1687565, 1692920, 1694915, 1695545, 1704575, 1709195, 1713815, 1715285, 1715915, 1719065, 1722005, 1723475, 1723895, 1725365, 1731455, 1732295, 1737965, 1741745, 1742165, 1742795, 1743635, 1744265, 1746995, 1747415, 1751195, 1752245, 1753715, 1756445, 1759805, 1760645, 1762535, 1763165, 1770725, 1774190, 1784795, 1886015, 1888745, 1892945, 1895465, 1902395, 1903025, 1906490, 1907645, 1911005, 1912265, 1912895, 1917515, 1923815, 1929905, 1931375, 1938620, 1940195, 1940615, 1941245, 1950695, 1951535, 1954895, 1958255, 1959095, 1969175, 1972640, 2084465, 2087195, 2089820, 2091395, 2101475, 2104940, 2106095, 2110715, 2115965, 2118905, 2122265, 2124995, 2139065, 2141165, 2143895, 2144315, 2148515, 2150615, 2157545, 2160065, 2167625, 2180540]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [105320, 109415, 114770, 116975, 126215, 126425, 126845, 131465, 135875, 143855, 150365, 154145, 156035, 159815, 168845, 175565, 183125, 197615, 297785, 301145, 303770, 306395, 307865, 313220, 314795, 318890, 324665, 326765, 336215, 338945, 343565, 343775, 348815, 352595, 353645, 358265, 362675, 363095, 370655, 391025, 496235, 511670, 513245, 513875, 518495, 524585, 525215, 542225, 560915, 561125, 562385, 704765, 715790, 716945, 729755, 733115, 740045, 740675, 749495, 750125, 759365, 893135, 900695, 901115, 910145, 920225, 925265, 930095, 937655, 948365, 948575, 958445, 962645, 966845, 969365, 991415, 1100195, 1113845, 1118465, 1118675, 1136105, 1136945, 1142615, 1146395, 1147445, 1151645, 1156475, 1156895, 1165295, 1167185, 1178840, 1298015, 1300115, 1307675, 1316915, 1331195, 1334555, 1345895, 1356815, 1363745, 1365635, 1497095, 1503920, 1525445, 1526915, 1534265, 1539515, 1541720, 1544345, 1552745, 1553165, 1553795, 1554635, 1564085, 1564715, 1575740, 1581725, 1708040, 1714025, 1728095, 1732715, 1742375, 1751825, 1783640, 1785215, 1891370, 1900820, 1912475, 1914365, 1920455, 1922345, 1926545, 1931165, 1942085, 1942715, 1945445, 1949645, 1961615, 1983665, 2083835, 2091815, 2093915, 2099270, 2100845, 2112815, 2120375, 2134865, 2139695, 2148725, 2149985, 2153345, 2159435, 2171090, 2177075, 2181695]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [99965, 107945, 124955, 134405, 136295, 144695, 145325, 154565, 163595, 164015, 173045, 196040, 298415, 305765, 324875, 326135, 332855, 342305, 343145, 353225, 354485, 357845, 362045, 363935, 367295, 371495, 373385, 395645, 499595, 517340, 523115, 531305, 533195, 534665, 537395, 542015, 551465, 551675, 552095, 556295, 561545, 563015, 565745, 569105, 569945, 571835, 594515, 694685, 711695, 721775, 723665, 726815, 751385, 754745, 755165, 760835, 764195, 778475, 914240, 921485, 922115, 944165, 946370, 947945, 950465, 953195, 958025, 959285, 966005, 986375, 989840, 1094945, 1099145, 1107020, 1117205, 1123715, 1128125, 1130015, 1137575, 1146815, 1155845, 1164455, 1189865, 1293395, 1317125, 1317545, 1328465, 1346735, 1355345, 1362905, 1383275, 1488485, 1496045, 1506125, 1515575, 1516835, 1520615, 1523555, 1543295, 1543715, 1545185, 1545815, 1553375, 1555265, 1557995, 1562195, 1586345, 1690295, 1694495, 1697015, 1702370, 1703945, 1712555, 1714445, 1732925, 1740170, 1751615, 1753085, 1780175, 1885385, 1893365, 1893995, 1913735, 1921925, 1930745, 1936415, 1940825, 1945865, 1950065, 1950275, 1952165, 1960985, 1978625, 1982090, 1983245, 2092445, 2109455, 2110925, 2111345, 2112185, 2120795, 2128355, 2129195, 2129615, 2129825, 2137070, 2138645, 2139275, 2140535, 2148095, 2149145, 2156705, 2182115]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([99335, 99965, 102695, 105320, 106895, 107315, 107945, 109415, 114770, 116345, 116975, 120440, 121595, 124955, 126215, 126425, 126845, 127685, 128315, 131465, 134405, 135875, 136295, 137765, 140495, 143855, 144695, 145115, 145325, 150365, 152570, 154145, 154565, 154775, 155195, 156035, 156665, 159395, 159815, 163595, 164015, 164225, 164645, 165485, 166115, 168845, 172205, 173045, 174935, 175565, 183125, 186590, 192575, 196040, 197195, 197615] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22Def ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([99335, 99965, 102695, 105320, 106895, 107315, 107945, 109415, 114770, 116345, 116975, 120440, 121595, 124955, 126215, 126425, 126845, 127685, 128315, 131465, 134405, 135875, 136295, 137765, 140495, 143855, 144695, 145115, 145325, 150365, 152570, 154145, 154565, 154775, 155195, 156035, 156665, 159395, 159815, 163595, 164015, 164225, 164645, 165485, 166115, 168845, 172205, 173045, 174935, 175565, 183125, 186590, 192575, 196040, 197195, 197615] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22Def ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([976925, 980390, 990995, 1091585, 1092215, 1097570, 1099565, 1101665, 1108595, 1109225, 1112690, 1119095, 1119935, 1120565, 1126655, 1128545, 1132745, 1137365, 1144820, 1147025, 1148285, 1148915, 1152065, 1156265, 1157735, 1158365, 1161095, 1167815, 1175375, 1184825, 1188290, 1189445, 1290035, 1290665, 1296020, 1297595, 1298645, 1305470, 1307045, 1311140, 1312295, 1315655, 1318385, 1319015, 1322165, 1325105, 1326575, 1326995, 1335395, 1335815, 1336025, 1341065, 1343270, 1344845, 1345265, 1345475, 1347365, 1350095, 1350515, 1354295, 1354715, 1354925, 1356185, 1359545, 1366265, 1373825, 1377290, 1386740, 1387895, 1388315, 1489115, 1491845, 1494470, 1496465, 1498565, 1505495, 1509590, 1510745, 1514105, 1515365, 1515995, 1517465, 1525025, 1529645, 1533005, 1533845, 1534475, 1543925, 1548545, 1548965, 1561355, 1572275, 1585190, 1586765, 1686935, 1687565, 1692920, 1694915, 1695545, 1704575, 1709195, 1713815, 1715285, 1715915, 1719065, 1722005, 1723475, 1723895, 1725365, 1731455, 1732295, 1737965, 1741745, 1742165, 1742795, 1743635, 1744265, 1746995, 1747415, 1751195, 1752245, 1753715, 1756445, 1759805, 1760645, 1762535, 1763165, 1770725, 1774190, 1784795, 1886015, 1888745, 1892945, 1895465, 1902395, 1903025, 1906490, 1907645, 1911005, 1912265, 1912895, 1917515, 1923815, 1929905, 1931375, 1938620, 1940195, 1940615, 1941245, 1950695, 1951535, 1954895, 1958255, 1959095, 1969175, 1972640, 2084465, 2087195, 2089820, 2091395, 2101475, 2104940, 2106095, 2110715, 2115965, 2118905, 2122265, 2124995, 2139065, 2141165, 2143895, 2144315, 2148515, 2150615, 2157545, 2160065, 2167625, 2180540] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([105320, 109415, 114770, 116975, 126215, 126425, 126845, 131465, 135875, 143855, 150365, 154145, 156035, 159815, 168845, 175565, 183125, 197615, 297785, 301145, 303770, 306395, 307865, 313220, 314795, 318890, 324665, 326765, 336215, 338945, 343565, 343775, 348815, 352595, 353645, 358265, 362675, 363095, 370655, 391025, 496235, 511670, 513245, 513875, 518495, 524585, 525215, 542225, 560915, 561125, 562385, 704765, 715790, 716945, 729755, 733115, 740045, 740675, 749495, 750125, 759365, 893135, 900695, 901115, 910145, 920225, 925265, 930095, 937655, 948365, 948575, 958445, 962645, 966845, 969365, 991415, 1100195, 1113845, 1118465, 1118675, 1136105, 1136945, 1142615, 1146395, 1147445, 1151645, 1156475, 1156895, 1165295, 1167185, 1178840, 1298015, 1300115, 1307675, 1316915, 1331195, 1334555, 1345895, 1356815, 1363745, 1365635, 1497095, 1503920, 1525445, 1526915, 1534265, 1539515, 1541720, 1544345, 1552745, 1553165, 1553795, 1554635, 1564085, 1564715, 1575740, 1581725, 1708040, 1714025, 1728095, 1732715, 1742375, 1751825, 1783640, 1785215, 1891370, 1900820, 1912475, 1914365, 1920455, 1922345, 1926545, 1931165, 1942085, 1942715, 1945445, 1949645, 1961615, 1983665, 2083835, 2091815, 2093915, 2099270, 2100845, 2112815, 2120375, 2134865, 2139695, 2148725, 2149985, 2153345, 2159435, 2171090, 2177075, 2181695] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([99965, 107945, 124955, 134405, 136295, 144695, 145325, 154565, 163595, 164015, 173045, 196040, 298415, 305765, 324875, 326135, 332855, 342305, 343145, 353225, 354485, 357845, 362045, 363935, 367295, 371495, 373385, 395645, 499595, 517340, 523115, 531305, 533195, 534665, 537395, 542015, 551465, 551675, 552095, 556295, 561545, 563015, 565745, 569105, 569945, 571835, 594515, 694685, 711695, 721775, 723665, 726815, 751385, 754745, 755165, 760835, 764195, 778475, 914240, 921485, 922115, 944165, 946370, 947945, 950465, 953195, 958025, 959285, 966005, 986375, 989840, 1094945, 1099145, 1107020, 1117205, 1123715, 1128125, 1130015, 1137575, 1146815, 1155845, 1164455, 1189865, 1293395, 1317125, 1317545, 1328465, 1346735, 1355345, 1362905, 1383275, 1488485, 1496045, 1506125, 1515575, 1516835, 1520615, 1523555, 1543295, 1543715, 1545185, 1545815, 1553375, 1555265, 1557995, 1562195, 1586345, 1690295, 1694495, 1697015, 1702370, 1703945, 1712555, 1714445, 1732925, 1740170, 1751615, 1753085, 1780175, 1885385, 1893365, 1893995, 1913735, 1921925, 1930745, 1936415, 1940825, 1945865, 1950065, 1950275, 1952165, 1960985, 1978625, 1982090, 1983245, 2092445, 2109455, 2110925, 2111345, 2112185, 2120795, 2128355, 2129195, 2129615, 2129825, 2137070, 2138645, 2139275, 2140535, 2148095, 2149145, 2156705, 2182115] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h22d h23 hrem q hq
  have hq' : q % 198450 ∈ ([99335, 99965, 102695, 105320, 106895, 107315, 107945, 109415, 114770, 116345, 116975, 120440, 121595, 124955, 126215, 126425, 126845, 127685, 128315, 131465, 134405, 135875, 136295, 137765, 140495, 143855, 144695, 145115, 145325, 150365, 152570, 154145, 154565, 154775, 155195, 156035, 156665, 159395, 159815, 163595, 164015, 164225, 164645, 165485, 166115, 168845, 172205, 173045, 174935, 175565, 183125, 186590, 192575, 196040, 197195, 197615] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22d _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
