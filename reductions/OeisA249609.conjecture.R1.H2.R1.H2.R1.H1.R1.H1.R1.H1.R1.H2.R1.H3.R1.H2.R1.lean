import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 66 classes mod 198450.
   Unconditionally proves 130/726 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (222 col-22 checks), H2 (194 col-23 checks), and H3 (180 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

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
private def orb3 : Orbit := (359286283125, 282470710831, [
  (257159,86225647778,0), (378000,26874552706,1), (482580,89095540381,0), (567000,78719615206,1), (1208459,264607226153,1), (1278000,188211449581,0), 
  (1644419,46553805953,0), (1674659,280644632153,0), (1855980,274216976881,1), (2342459,60856130528,0), (2494800,104538456331,0), (2750580,351950007256,0), 
  (2872919,215050259078,1), (2981819,339483346703,0), (3061919,240972790328,1), (3246419,232060377203,0), (4025819,157605929828,0), (4399319,174616047953,1), 
  (4663919,67193078453,0), (5103000,245142265831,0), (5744459,168175409903,1), (6180419,309408272828,0), (6210659,184212815903,0), (6958980,236888531881,1), 
  (7371000,148710449581,0), (7408919,118618442828,0), (7597919,144540974078,0), (7749000,252400574581,1), (7782419,135628560953,0), (8295959,158843298653,1), 
  (8781300,306314501956,1), (8826419,313037427203,1), (9329159,252648298403,0), (9348300,102563406331,1), (9450000,433570831,0), (9499500,287753969581,1), 
  (9960419,109286331578,1), (10716419,212976456578,0), (10746659,87780999653,0), (11113319,51842002328,0), (12133919,48109157828,0), (12831959,62411482403,0), 
  (12984300,107649160081,1), (13240080,355060711006,0), (13324500,344684785831,1), (13362419,216605610953,1), (13807080,151309615381,1), (13865159,156216482153,1), 
  (14496419,12854515328,1), (14734800,143002555081,0), (15180480,336431051881,1), (15252300,11217343831,1), (15252419,116544640328,1), (15403500,196407907081,1), 
  (15592500,248252969581,0), (15950459,130846964903,1), (15970500,351943094581,0), (16159500,44501873956,1), (16669919,310963624703,1), (17367959,325265949278,1), 
  (17448480,239999235631,1), (17569800,202105926331,0), (17860500,151821153331,1), (18015480,36248140006,1), (18238500,255511278331,0), (18343080,317732266006,1), 
  (18427500,307356340831,1), (19405919,292719100328,1), (19716480,143567419381,0), (19788419,20112824078,1), (19818659,254203650278,0), (20283480,299102606881,0), 
  (20449919,110841683453,0), (20486459,34415148653,1), (20695500,210924524581,1), (21205800,207191680081,1), (21205919,214531808453,1), (21602819,53397354203,1), 
  (21976319,70407472328,1), (22370159,244871539028,1), (24721319,121832836703,1), (25092000,253536228331,1), (25094819,138842954828,1), (25741800,14328047581,0), 
  (25741919,118099992203,0), (26138819,316251821078,1), (26439959,132402316778,1), (26460000,355053798331,0), (26512319,333261939203,0), (26649000,47612577706,1), 
  (26906159,148439722778,0), (27360000,157104412081,0), (28504980,39358843756,1), (28728000,258621982081,1), (29521919,277264334078,1), (29558459,200837799278,1), 
  (30674819,219820004828,0), (30772980,302213310631,1), (30996000,162190165831,1), (31185000,214035228331,0), (31411919,177203363453,1), (31442159,52007906528,1), 
  (31667580,20660057881,0), (32859659,246426890903,0), (33453000,117603412081,0), (33831000,221293537081,1), (34057919,180832517828,0), (34431419,197842635953,0), 
  (35475419,15965219078,1), (35511959,298824967403,1), (35848919,32975337203,0), (35947919,80771547203,0), (35978159,314862373403,0), (36798300,172973938831,1), 
  (37365419,275190531578,0), (37395659,149995074653,1), (37621080,216634394131,1), (38967419,101410819703,1), (38994480,42469547506,0), (39322080,323953673506,0), 
  (39406500,313577748331,1), (39784500,57981590206,0), (40011419,278819685953,0), (40684500,219318487081,0), (41829480,101572918756,1), (42241500,13394836456,0), 
  (43503419,4979003453,1), (43530480,208892198131,0), (43651800,170998888831,0), (44320500,224404240831,1), (44425080,286625228506,1), (44509500,276249303331,1), 
  (44547419,182387869703,0), (45019919,247194197828,1), (45790319,103069861703,1), (45919800,74567072581,1), (46467659,316417725278,1), (46588500,127972424581,0), 
  (46834319,280478727953,1), (47287800,176084642581,1), (48187800,337421539456,0), (48856500,31540608331,1), (49555800,79652826331,1), (49586159,25566924653,0), 
  (49952819,348914210453,1), (50122800,235188013831,0), (50326319,6638045453,0), (51174000,222429190831,0), (51634919,76623942203,1), (51671459,197407403,1), 
  (52137659,16234813403,0), (52318980,104683622506,1), (52646580,26881465381,0), (52731000,16505540206,1), (54141300,174109592581,1), (54488819,252482394203,0), 
  (54586980,8251806256,0), (54658800,42324381331,0), (54753419,145059424703,1), (54810000,227514944581,1), (55377000,23763848956,0), (55481580,85984836631,1), 
  (55509419,248749549703,1), (55710000,29565558331,1), (56170919,339478409078,1), (56854980,271106273131,1), (57182580,193304116006,1), (57267000,182928190831,1), 
  (58091159,114221981528,0), (59395500,321971710831,0), (59689980,330209644381,1), (60045419,152317733453,1), (60442319,350469562328,0), (60612300,238298717581,1), 
  (60706919,243046592828,1), (62596919,142985622203,0), (63560819,59618761703,1), (63703080,185527356631,0), (64198919,328492193453,0), (64498500,284643265831,1), 
  (65076480,11362510006,1), (65279459,70188241778,1), (65351819,271047864203,1), (65488500,282470710831,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 102907928818, [
  (189000,6994563193,0), (283500,138681021943,1), (808920,166656617668,0), (1227719,115374101459,1), (1426320,236578325293,1), (1644419,255153327584,1), 
  (1927919,93396732584,0), (2438219,17806631459,0), (2551500,65579483818,1), (3061919,164942918834,0), (3462599,113574830909,0), (3534419,134872782584,0), 
  (3685500,208671856318,0), (3741419,142229843834,1), (3874500,112758490693,1), (4725000,220077770068,1), (4951919,44662373834,1), (5235419,242192061959,0), 
  (5270699,271564018034,0), (6309000,15042891943,0), (6971699,19597014284,0), (7748219,347121530834,0), (7881419,289371068834,1), (8164919,127614473834,1), 
  (8282099,238002980909,1), (8565599,76246385909,0), (8958719,249554060834,1), (10261919,14690990084,1), (10546200,212093630443,1), (11188919,78880115084,0), 
  (11581920,88889023918,0), (11680200,355186002943,0), (11791199,144025164284,1), (11915820,123037638418,1), (11963700,31672812943,0), (12074699,341554852409,0), 
  (12715920,231981396418,0), (12980700,114378031693,0), (13230000,215411714443,0), (13324500,347098173193,1), (13333320,301903104043,1), (14061719,212225615834,1), 
  (14183820,49936100293,1), (14231700,317857557943,0), (14268719,219582677084,0), (14364000,358504086943,1), (14398200,293243497318,1), (14685419,75620084,1), 
  (14802599,110464127159,0), (15267420,194652951418,0), (15498000,142310176318,0), (15592500,273996635068,1), (15664500,117696115693,0), (16726500,57802724443,0), 
  (16915500,321175641943,1), (18216000,80367670693,1), (19221419,286260365084,0), (19350000,223460043193,1), (19622099,234892277159,0), (20015219,48913668959,1), 
  (20222219,56270730209,0), (20638919,196049956334,0), (20922419,34293361334,0), (21318419,173336881334,1), (21323099,342211556534,1), (22245419,237526006334,0), 
  (22812419,273299099459,1), (23131199,140914460534,0), (24548699,50704051784,0), (24832199,248233739909,0), (24956820,331454789668,1), (25240320,7941599668,1), 
  (25458419,320478106334,0), (25741919,158721511334,0), (26040420,116885357668,0), (26138700,23896053568,0), (26365500,196229041318,0), (27174420,259977730168,1), 
  (27272700,166988426068,0), (27405000,207634955068,0), (27439200,142374365443,1), (27508320,294126344668,0), (27555419,207554622584,0), (27688500,243408048193,0), 
  (28573200,285466737943,1), (28633500,123127503193,1), (28765919,109987152584,1), (29651699,13375606784,1), (29707200,69272827318,1), (31257000,288784821943,0), 
  (31355219,45802965209,0), (31845719,250689714584,0), (32096099,303327759659,0), (32262419,31182657584,1), (32379599,141571164659,1), (32391000,72590911318,1), 
  (33585419,234415302584,1), (35888699,47593348034,1), (36665219,15831581459,0), (37147320,73266378418,0), (37799219,87377767709,1), (37875719,277550394584,1), 
  (37947420,182210136418,0), (37997820,180585657793,1), (38045700,89220832318,1), (38215919,227156993834,0), (38499419,65400398834,1), (38616599,175788905909,1), 
  (38895419,204443918834,1), (39081420,325302508918,0), (39406500,45359909443,0), (39822419,268633043834,1), (40105919,106876448834,0), (40215420,109108598293,0), 
  (40446000,56765823193,0), (40540500,188452281943,0), (40549320,143257212793,1), (40729500,92538916318,1), (40824000,224225375068,1), (41632920,287974063918,0), 
  (41674500,331544654443,1), (41863500,235631288818,0), (41958000,8031464443,1), (42125699,81811089284,0), (42748200,277689978568,0), (43031700,313463071693,0), 
  (43092000,151123836943,1), (43318919,189828548834,1), (43436099,300217055909,0), (43719599,138460460909,1), (44298000,137915690068,0), (44853599,210006647159,1), 
  (45132419,238661660084,1), (45137099,48250052159,1), (46342919,141094190084,1), (46566000,64814151943,1), (46945199,206239239284,1), (49139219,84267063959,0), 
  (49215719,274439690834,1), (49952700,154545611068,1), (50188320,281683529668,0), (50349719,345985877084,1), (50633219,184229282084,0), (51162419,265522340084,1), 
  (51322320,65489619043,0), (51369419,272879401334,1), (51445919,103765745084,0), (52122420,174433377043,1), (52447500,253777060693,1), (52456320,208581991543,1), 
  (52636500,157863695068,1), (53182199,240456980534,0), (53256420,317525749543,1), (53539920,353298842668,1), (53638200,260309538568,0), (53865000,73356243193,0), 
  (54390420,101331838918,0), (54673920,137104932043,1), (54904500,84762156943,1), (54999000,216448615693,0), (55792919,258264031334,1), (56038500,227854529443,1), 
  (56076419,96507436334,0), (56193599,206895943409,0), (56205000,203240468818,1), (57172500,11660618818,0), (57399419,299740081334,1), (57606419,307097142584,0), 
  (57682919,137983486334,1), (61296599,169567498409,0), (61689719,342875173334,0), (61973219,181118578334,1), (62313419,130725177584,1), (62430599,241113684659,1), 
  (62709419,269768697584,0), (62714099,79357089659,1), (62993700,3676479193,0), (64029420,239758155793,0), (64203419,10444632584,1), (64805699,75589681784,1), 
  (65261700,289861224193,0), (65428200,265247163568,0), (65446920,59337338293,0), (65488500,102907928818,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 68059941181, [
  (2835000,127163312431,0), (5103000,30731496181,0), (5530439,120810089978,0), (5569200,302330496931,0), (6947939,315229074353,1), (7105439,217069089353,1), 
  (7502339,55934635103,1), (7711200,171335305681,0), (7837200,205898680681,1), (8522939,52201790603,1), (8919839,250353619478,0), (10105200,109466864431,1), 
  (10672200,265002051931,0), (11483939,218797258103,1), (12940200,168570235681,0), (13058939,315056257478,0), (13455839,153921803228,0), (16019939,122365441853,1), 
  (16574339,222357285728,0), (18427500,92945571181,1), (18767700,329981196931,0), (20695500,355800038056,0), (21035700,233549380681,1), (21161700,268112755681,1), 
  (22130939,122192624978,1), (23107439,16601514353,0), (23264939,277727812478,0), (23429700,171680939431,0), (24682439,112860513728,1), (25571700,40685748181,1), 
  (25646339,29493653228,1), (26138700,196220935681,0), (27800939,181295996228,0), (29218439,16428697478,0), (31525200,236660084431,1), (31651200,271223459431,0), 
  (32092200,32908988806,0), (32179439,183024164978,0), (33453000,262478925556,0), (33596939,18156866228,0), (33793200,140228268181,0), (34486200,330326830681,0), 
  (35721000,166047109306,1), (36628200,199331639431,1), (36715439,86592348728,0), (37269839,186584192603,0), (38132939,281011333103,1), (38290439,182851348103,1), 
  (39406500,99166978681,0), (41408939,251286830603,1), (42668939,184579516853,1), (44849700,298874159431,0), (44975700,333437534431,1), (45787439,253014999353,1), 
  (45944939,154855014353,1), (46341839,353006843228,0), (46777500,324693000556,1), (47759339,188139544478,0), (50877839,256575026978,0), (51740939,351002167478,0), 
  (52220700,165113898181,0), (54292439,341670056228,0), (54999000,64949237431,1), (55413839,160143210728,0), (56831339,354562195103,0), (57267000,327803704306,0), 
  (58300200,36365326306,1), (60001200,143684605681,0), (60102000,27620792431,0), (60568200,299219793181,0), (62501339,54379283228,1), (62836200,202787976931,0), 
  (63364439,148806423728,1), (64939439,245065423103,1), (64978200,71792785681,1), (65488500,68059941181,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 273281996143, [
  (1417500,92861178643,0), (1889039,2418687734,0), (2551500,235953551143,0), (2778300,49000255768,1), (6463800,154764183268,0), (7093800,74577153268,1), 
  (7785839,87029829734,1), (8126039,36636428984,0), (8409539,234166117109,1), (8511300,253442618893,1), (8919839,158576015984,1), (9039539,74310507734,1), 
  (9323039,271840195859,0), (13229039,358594267109,1), (13859039,198738657734,1), (14022839,121247570984,0), (15560039,306057937109,1), (16726500,228176791768,0), 
  (16953300,41223496393,1), (17860500,11982881143,1), (19182539,195282320234,0), (20259839,155465312234,0), (20379539,71199803984,1), (20418300,318767397643,1), 
  (20543339,352995000359,0), (20883539,302601599609,0), (21268800,66800393893,1), (21552300,102573487018,1), (22686300,245665859518,0), (25362839,118136867234,1), 
  (26496839,189683053484,0), (26616539,105417545234,0), (27499500,150409198018,1), (28633500,293501570518,0), (28860300,106548275143,1), (29143800,142321368268,1), 
  (29994300,249640647643,0), (30051000,113080753018,1), (31411800,69219830143,1), (31719539,68089100234,0), (31940039,101961207734,0), (34593300,310990638268,0), 
  (35727300,94796727643,1), (37956539,102306841484,0), (38460539,333708637109,1), (41958000,178405531768,1), (43092000,321497904268,1), (44193539,136524582734,0), 
  (44357339,59033495984,1), (44477039,334054270859,1), (44640839,256563184109,1), (45586800,61443070768,1), (46500300,17029133893,1), (49176839,183461645984,0), 
  (49517039,133068245234,1), (50714039,8985728984,0), (52447500,64864844893,1), (55225800,199869387643,1), (55413839,217679387234,1), (55533539,133413878984,0), 
  (55697339,55922792234,0), (55817039,330943567109,1), (56133000,170628772393,0), (56321039,203059079609,0), (56359800,342961760143,0), (58627800,269860222018,1), 
  (58911300,305633315143,0), (59541300,225446285143,1), (60675300,9252374518,0), (61140539,327487229609,0), (61809300,152344747018,0), (62054039,5875025234,1), 
  (62092800,188117840143,1), (62274539,39747132734,1), (63226800,331210212643,0), (65488500,273281996143,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 287820688499, [
  (22680,631553452874,1), (38880,725834439674,0), (45360,975286217249,0), (45479,348807999712,0), (84240,354603054149,1), (113400,947787596099,0), 
  (113519,335058689137,0), (129600,1042068582899,0), (136080,232823446199,0), (152280,327104432999,1), (181440,920288974949,0), (204239,1022524217887,1), 
  (220320,299605811849,1), (226800,549057589424,1), (243000,643338576224,1), (249480,892790353799,1), (265680,987071340599,1), (272160,177826203899,0), 
  (272279,1008774907312,1), (294840,521558968274,1), (311040,615839955074,0), (317520,865291732649,0), (340200,150327582749,0), (362999,637543521787,0), 
  (379080,588341333924,0), (385560,837793111499,0), (401760,932074098299,0), (408240,122828961599,0), (430920,466561725974,0), (431039,623794211212,0), 
  (447120,560842712774,1), (453600,810294490349,0), (476280,95330340449,0), (498960,439063104824,1), (515160,533344091624,1), (521640,782795869199,0), 
  (521759,252562825687,0), (544320,67831719299,1), (567000,411564483674,0), (583200,505845470474,1), (589799,238813515112,1), (628560,134614084949,0), 
  (635040,384065862524,0), (657720,727798626899,0), (673920,822079613699,0), (680400,12834476999,1), (680519,926279043862,0), (703080,356567241374,1), 
  (741960,794580992549,0), (748440,1044032770124,0), (748559,912529733287,1), (771120,329068620224,0), (810000,767082371399,0), (832680,52118221499,1), 
  (839279,541298347762,0), (861840,645302763449,1), (878040,739583750249,1), (900720,24619600349,0), (907200,274071377924,1), (907319,527549037187,0), 
  (929880,617804142299,0), (946080,712085129099,1), (968760,1055817893474,0), (997920,590305521149,1), (998039,156317651662,1), (1014120,684586507949,0), 
  (1043280,219074135624,1), (1065960,562806899999,1), (1066079,142568341087,1), (1088640,906539664374,1), (1104840,1000820651174,1), (1127520,285856501274,1), 
  (1134000,535308278849,0), (1156680,879041043224,1), (1156799,830033869837,0), (1172880,973322030024,1), (1179360,164076893324,0), (1195560,258357880124,0), 
  (1202040,507809657699,1), (1218240,602090644499,0), (1224720,851542422074,1), (1224839,816284559262,0), (1240920,945823408874,1), (1247400,136578272174,0), 
  (1263600,230859258974,0), (1286280,574592023349,1), (1292760,824043800924,1), (1308960,918324787724,0), (1315559,445053173737,0), (1338120,452812415399,1), 
  (1354320,547093402199,0), (1360800,796545179774,0), (1377000,890826166574,1), (1383480,81581029874,1), (1383599,431303863162,0), (1399680,175862016674,0), 
  (1406160,425313794249,0), (1422360,519594781049,0), (1428840,769046558624,1), (1451520,54082408724,0), (1467720,148363395524,0), (1474319,60072477637,0), 
  (1496880,741547937474,0), (1519560,26583787574,0), (1542359,46323167062,0), (1564920,714049316324,0), (1587600,1057782080699,1), (1603800,93366153224,0), 
  (1632960,686550695174,1), (1633079,733788695812,1), (1671840,65867532074,1), (1694520,409600296449,0), (1701119,720039385237,0), (1723680,1002784838399,1), 
  (1746360,287820688499,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 529146484399, [
  (1710839,868321191812,0), (2211419,848510452787,0), (2551500,641131819399,1), (3061800,663528886399,1), (3912300,700857331399,1), (4017600,294866053399,1), 
  (4354679,679972523612,1), (5103000,753117154399,1), (5783519,926900187287,0), (6682500,52542231274,1), (6813839,980306526812,0), (6949919,336577492787,1), 
  (7416479,747163724612,0), (9457679,791957858612,0), (9865919,1016488455287,1), (10206000,977087824399,0), (10522019,414967227287,0), (12417419,1072481122787,1), 
  (12757500,11214310024,0), (13267800,33611377024,1), (14223600,742807393399,0), (14604419,504555495287,1), (15309000,123199645024,1), (15488939,92822746937,1), 
  (17520419,106607608412,1), (19221300,294910492024,1), (20071919,162600275912,1), (20412000,347170315024,1), (20728019,638937897287,0), (22725479,5260880237,1), 
  (22728600,38232994024,1), (24324300,518881162024,1), (24674339,294396349937,0), (24810419,728526165287,0), (25174919,274585610912,1), (25694939,316793416937,0), 
  (27094500,948424911274,1), (27318179,106047681737,0), (27831600,262203664024,0), (28576800,705523387024,0), (29532600,336860554024,0), (29777339,406381684937,1), 
  (30618000,795111655024,1), (32328839,462374352437,0), (32829419,442563613412,1), (33485519,918901234787,1), (34530300,966822502024,0), (34880339,518367019937,0), 
  (35721000,1019082325024,1), (37431839,574359687437,1), (40585979,397209552737,1), (40589100,822130339024,0), (41140019,9020387912,0), (42290100,896787229024,1), 
  (42534839,686345022437,1), (42670919,42615988412,0), (43137479,453202220237,0), (43140600,934115674024,0), (43375500,277179480649,1), (43555439,708742089437,1), 
  (44056019,688931350412,1), (44841600,1008772564024,1), (45927000,389164815649,0), (47506500,766448741899,0), (48138419,778519618412,0), (48478500,501150150649,1), 
  (51030000,613135485649,1), (51710519,856909352912,0), (52496100,266869719649,1), (52609500,990419411899,0), (52876919,266586658412,0), (53241419,890504953412,1), 
  (53343479,677172890237,1), (53346600,304198164649,0), (53581500,725120820649,1), (54091800,747517887649,1), (55384679,721967024237,1), (55792919,946497620912,1), 
  (55898100,416183499649,0), (56133000,837106155649,0), (57493800,896831667649,0), (58446479,789158225237,1), (58684500,949091490649,1), (60895919,1058482955912,1), 
  (61001100,640154169649,0), (61236000,1061076825649,0), (61916519,3021173537,1), (63447419,36616774037,1), (63552600,752139504649,0), (63787500,95203311274,1), 
  (65148300,154928823274,1), (65498339,112420180562,0), (65998919,92609441537,0), (66339000,207188646274,0), (66518939,134817247562,0), (68142179,1001930361737,1), 
  (68550419,148602109037,1), (68890500,319173981274,1), (70601339,224405515562,0), (70737419,658535330912,1), (71101919,204594776537,1), (71203979,1069121562737,0), 
  (71621939,246802582562,0), (73758600,122221995274,1), (74503800,565541718274,1), (75459600,196878885274,1), (75704339,336390850562,0), (76204919,316580111537,1), 
  (76545000,655129986274,0), (78255839,392383518062,0), (78756419,372572779037,1), (78861600,346192665274,0), (79777019,394969846037,1), (81409979,215233383362,0), 
  (83114100,532834890274,1), (83859419,484558114037,0), (84199500,991085991274,0), (84709800,1013483058274,1), (86751000,25212476899,1), (87067019,1016888402912,1), 
  (88461839,616354188062,1), (89064479,383211385862,0), (89302500,137197811899,1), (91105679,428005519862,0), (91619100,906119340274,1), (93700919,84610489037,1), 
  (94405500,361168481899,0), (95766300,420893993899,1), (96116339,784332190562,1), (96616919,764521451537,1), (96722100,52231160899,0), (96957000,473153816899,0), 
  (97273019,163000223537,1), (97637519,786918518537,1), (98423100,126888050899,0), (98667839,840324858062,1), (98803919,196595824037,0), (99168419,820514119037,1), 
  (99270479,607182055862,1), (99508500,585139151899,0), (100018800,607536218899,0), (101088000,962423078149,1), (101719919,876506786537,1), (103420800,756849998899,0), 
  (103639500,1074408413149,1), (103863179,707968857362,1), (104611500,809109821899,0), (106822919,988492121537,0), (106928100,500172500899,0), (107342939,1030699927562,0), 
  (107673300,943492223899,1), (108629100,574829390899,0), (109714500,1033080491899,0), (111925919,22618607162,1), (112266000,67206977524,1), (114477419,78611274662,0), 
  (114817500,179192312524,0), (115327800,201589379524,1), (116397000,556476238774,0), (116528339,154414681187,0), (116664419,588544496537,1), (117130979,999130728362,0), 
  (117548939,176811748187,1), (118729800,350903159524,0), (120601019,212993676662,1), (122237100,94225661524,0), (124683419,302581944662,1), (127575000,739118987524,1), 
  (129041100,392853221524,1), (129285839,434378018687,1), (129786419,414567279662,0), (130126500,851104322524,0), (130306439,456775085687,0), (131706000,150529399399,0), 
  (132443100,542167001524,1), (134388839,546363353687,1), (135229500,1075074992524,1), (135409439,568760420687,1), (135910019,548949681662,0), (137960939,624753088187,1), 
  (138461519,604942349162,0), (139247100,840794561524,1), (139360500,486485404399,0), (139992419,638537949662,1), (140094479,425205886487,0), (140332500,221186813149,0), 
  (140842800,243583880149,1), (145435500,445157483149,1), (145945800,467554550149,0), (147015000,822441409399,1), (147146339,826326691187,1), (147238679,581985355487,1), 
  (148166939,848723758187,1), (149347800,616868330149,1), (149790179,637978022987,0), (151899300,728853665149,1), (152855100,360190832149,1), (153600300,803510555149,0), 
  (154669500,80538565024,0), (154893179,749963357987,0), (156151800,915495890149,1), (157352339,1050297361187,1), (157954979,817154558987,1), (160404419,8620440287,0), 
  (161060519,484958061662,1), (162324000,416494570024,0), (162955919,64613107787,1), (163057979,929139893987,0), (163061100,808132172149,0), (164875500,528479905024,0), 
  (165099179,973934027987,0), (167208300,322906825774,0), (169865100,28900882774,1), (170109839,252401849312,1), (170610419,232591110287,1), (170715600,66229327774,0), 
  (171631019,254988177287,0), (172530000,864435910024,1), (173263979,75251714612,1), (174862800,658862830774,1), (175713419,344576445287,1), (175815479,131244382112,0), 
  (175818600,290199997774,1), (179115300,845505055774,0), (180184500,122533065649,0), (180918479,243229717112,1), (181156500,935093323774,0), (182959679,288023851112,1), 
  (183887939,554762253812,1), (184024019,988892069162,1), (184218300,1069475725774,1), (185174100,700812892774,0), (185919419,568547115287,0), (186769800,103602211399,0), 
  (187839000,458489070649,1), (187970339,644350521812,1), (191127600,962112007774,1), (191362500,305175814399,0), (193073339,756335856812,1), (193679100,1074097342774,1), 
  (193914000,417161149399,0), (194424300,439558216399,1), (194594519,758922184787,1), (195493500,794445075649,1), (195717179,567987188612,1), (196465500,529146484399,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 626096720026, [
  (3572100,2429060613526,1), (5953500,397459994401,0), (6496859,2354312933438,1), (9684360,555981457501,1), (10716419,401187963488,0), (12281339,149407601963,1), 
  (13081619,998087574488,1), (16896600,1609390175401,1), (17860500,3173763091276,1), (20922419,2976850668488,0), (22096919,39679749113,1), (26025419,1031105472863,1), 
  (27798120,2944047988351,0), (30277919,2104298266613,1), (31128419,2318936825363,1), (34870619,29769935738,1), (35721000,2487852914401,0), (37720620,407269080226,1), 
  (39293100,1057240259776,1), (40483919,1446384423488,0), (43296239,1509407281463,1), (43351859,1954587501563,1), (45405360,2417737651876,1), (45586919,2734215775988,1), 
  (45658620,2258137811476,1), (46199160,662678596126,1), (49872359,366573237188,1), (53502239,851493438338,1), (54465059,1525621454438,1), (54975359,1654404589688,0), 
  (54999000,1439545750651,0), (59153220,1524322796851,0), (63519120,1572227634601,0), (65181359,996490746563,0), (65862839,737330610713,1), (69400919,2276942324738,1), 
  (70478100,2785236192901,0), (70965839,2025161963213,0), (71766119,2873841935738,1), (73441620,2269025274601,0), (75678419,627602757863,1), (77395500,887395835026,0), 
  (80781419,1915434110363,1), (81920160,2524434790501,0), (88962419,746476079738,1), (89302500,430122383776,0), (89812919,961114638488,1), (95256000,201485658151,1), 
  (96877739,2097330290213,1), (98986860,360007121251,0), (99168419,88562236613,1), (99780660,1838524613626,0), (102036359,596765314688,0), (107139359,1884596667188,0), 
  (107163000,2977788755026,0), (108046559,2113544463188,1), (108556859,2242327598438,1), (109162620,897204920851,1), (110735100,1547176100401,0), (112186739,2727247799588,0), 
  (112242359,3172428019688,0), (113149559,167799267563,0), (116847360,2907673492501,0), (117100620,2748073652101,0), (119444339,1325253619463,0), (128085419,919120137863,0), 
  (128595600,861265923526,1), (130977000,2063241852526,1), (133188419,2206951490363,0), (134362919,2503357119113,0), (134961120,2062163475226,1), (138291419,261206294738,0), 
  (139465919,557611923488,1), (142033619,1205615953238,1), (142884000,1605968401276,0), (144301500,1243571414401,1), (147646919,2622230440988,0), (148455720,1328348460601,0), 
  (148837500,1377331675651,0), (152239619,547702110113,1), (152568360,1535853138751,1), (152749919,676485245363,0), (153362160,3014370631126,1), (155562239,739508103338,1), 
  (157852919,1964316597863,0), (160665239,2027339455838,0), (160720859,2472519675938,1), (162162000,557661237526,1), (165768239,81594260213,1), (166316220,642438283726,1), 
  (166698000,691421498776,0), (171222660,2328460454251,0), (171834059,2043553628813,1), (172344359,2172336764063,1), (178605000,234148047526,0), (188334839,2543094137588,0), 
  (191872919,849129303488,0), (193047419,1145534932238,0), (196465500,2781814418776,0), (198465120,701230584601,1), (202419000,2553177693151,1), (203253419,487621089113,1), 
  (205821119,1135625118863,1), (206149860,2711699156251,0), (206331419,1264408254113,1), (206943660,956640100501,1), (206995619,1432030747613,1), (210924119,2423456471363,0), 
  (213362100,531531326026,0), (217898100,665291587276,1), (220279500,1867267516276,0), (220312559,1343645285063,0), (224508359,2402528841563,1), (225415559,2631476637563,1), 
  (225925859,2760259772813,0), (231028859,814514577188,1), (232186500,1409994065026,1), (233604000,1047597078151,1), (234186120,2562986778976,1), (236813339,1843185793838,0), 
  (237758220,1132374124351,1), (241916339,3131017146338,0), (242124120,1180278962101,1), (246628919,1733457940988,1), (250557419,2724883664738,0), (251464500,361686901276,0), 
  (252046620,1877076602101,1), (253619100,2527047781651,1), (259402619,1723548127613,0), (259731360,653968625626,1), (260525160,2132486118001,0), (265015919,3140162615363,0), 
  (278034239,2545271630213,0), (285768000,2585840082526,0), (288240239,1887357787088,0), (289203059,2561485803188,0), (290394839,2431108802588,0), (291721500,2357203356901,1), 
  (294306059,615740607563,1), (295497839,485363606963,0), (295705620,2356124979601,0), (300600839,1773194959463,0), (302664600,335556989776,1), (305046000,1537532918776,1), 
  (307200600,469317251026,1), (312984119,2311471136363,0), (313312860,1829814643126,0), (313566120,1670214802726,0), (321489000,1214019728776,1), (325061100,3016983622276,0), 
  (331173360,1143904466251,1), (331426620,984304625851,0), (336718739,1187449443338,0), (337681559,1861577459438,0), (340767000,165712565026,0), (341349120,1681102265851,1), 
  (342784559,3149408811938,1), (344921220,250489611226,1), (345303000,299472826276,0), (349033860,457994289376,1), (354182339,2361117968213,0), (358894919,963558762863,1), 
  (359285339,415372772588,0), (361155359,1318448584688,1), (362781720,2798155982476,0), (363163500,2847139197526,1), (364388339,1703204125088,0), (367688160,1250601604876,0), 
  (371668619,953648949488,1), (372843119,1250054578238,0), (375070500,2389865746276,1), (380683919,3228817672238,0), (381024000,2161229020651,0), (381874619,295735106363,1), 
  (385548660,564691428001,0), (391967100,139582653526,1), (392931000,1703955569401,0), (395403239,3063203804588,1), (398502720,1426335628726,0), (407763839,2949040976963,0), 
  (408216359,260809309688,1), (410791500,1018045392526,0), (412791120,2171038106476,1), (413319359,1548640662188,0), (416363220,740425451851,0), (417969839,2291127133838,0), 
  (419839859,3194202945938,1), (420729120,788330289601,0), (430353119,2829403310738,1), (430651620,1485127929601,1), (431527619,3125808939488,0), (432224100,2135099109151,1), 
  (435456119,883658115113,0), (436630619,1180063743863,1), (438589620,102420112726,1), (439368419,1870995485363,1), (441733619,2467895096363,1), (447930000,2517404600026,0), 
  (448723919,998443083488,1), (449947559,1091678281313,0), (452466000,2651164861276,0), (453826919,2286274435988,1), (456990660,1054627268626,0), (458929919,340529240363,0), 
  (461797859,848732318438,1), (466448339,1591218790088,0), (470326500,1965254684401,1), (471551339,2879050142588,1), (474057360,2123776147501,0), (474851160,368717091751,0), 
  (487846919,1171087141613,0), (492171120,1278266130226,1), (492711660,2916383463001,0), (500094000,822071056276,1), (500418119,1110072909488,1), (502093620,1975063770226,0), 
  (507408419,2874197444738,0), (508632059,2967432642563,1), (509778360,751955793751,1), (512511419,928452249113,1), (515379359,1436655327188,1), (516990600,1805364511651,0), 
  (517954500,136160879401,1), (519954120,1289153593351,1), (520482359,2724486679688,1), (521899859,3082217610938,0), (523526220,3092117486851,0), (525529739,333561263963,0), 
  (525585359,778741484063,0), (527638860,66045616876,1), (528432660,1544563109251,0), (532105859,2424303767813,1), (535815000,2683827250651,0), (539387100,1253214596026,1), 
  (541386720,2406207309976,1), (541768500,2455190525026,1), (545752620,2454112147726,0), (546293160,858652932376,0), (546531419,3046841502863,0), (551634419,1101096307238,0), 
  (560989919,228543905363,0), (564153660,172742755501,1), (570572100,2981210529151,0), (571195919,2804206610363,1), (576298919,858461414738,1), (579111239,921484272713,1), 
  (579166859,1366664492813,0), (582014160,2720409126751,0), (584269859,2654495845313,0), (588432600,2295300352276,1), (589396500,626096720026,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1562943243724, [
  (526500,1153441314349,1), (4127760,2750112222874,0), (5002020,1907621069524,0), (5643659,2956453785062,1), (9015419,2130520463387,1), (11226600,2979557731474,0), 
  (14968919,1183311171512,1), (18813060,879646057999,0), (20412000,611067896224,1), (22113119,1340090640512,1), (23916060,641677221124,0), (25515000,373099059349,0), 
  (35925239,1212054074162,1), (36016920,1215800555524,0), (38586359,2242236204062,0), (38799000,985463311849,1), (39973500,1315642295599,0), (39973619,1732039313012,0), 
  (47503260,2344165383499,0), (50689919,1967208516512,1), (53480520,1263705393274,1), (53785739,1604002746662,1), (57267119,2676137901137,1), (57834119,2123987985512,1), 
  (58151639,262667289662,0), (59225159,898723254437,1), (62029919,624939848387,1), (62665920,2128792106149,1), (63787500,205121056849,1), (67291560,235730381749,1), 
  (67768920,1890823269274,0), (68550419,2359157189012,1), (73892520,311830045774,1), (77085659,1290671926937,0), (78121260,916352362249,1), (78246000,1147664293099,1), 
  (79392420,809853716149,0), (79890419,1016888520887,1), (80117100,1383766707724,0), (80457419,464738605262,0), (84045600,815618887099,1), (85023659,27726204437,1), 
  (86410919,2751105861512,0), (94946159,1682620599437,0), (110667060,3063360090499,1), (110848619,618407370512,0), (111144420,1484876429899,0), (111415619,66257454887,1), 
  (112266000,2794781928724,0), (112792500,2385279999349,1), (112806659,2074569271937,1), (116393760,748374359749,1), (118389600,1215788705224,0), (123492600,977819868349,0), 
  (126724500,503748616849,0), (127870920,165938039899,0), (128709119,1010356043012,0), (129593639,1830461979662,1), (132524100,171703210849,0), (134038919,1640584622762,0), 
  (146569619,1402304715512,0), (151899419,2032533295262,0), (152936100,2453404411474,0), (156168000,1979333159974,0), (156465659,1595520894437,0), (160948739,722118233537,1), 
  (165314639,2614359324662,1), (169192919,2976631883387,1), (169759919,2424481967762,0), (179557560,1467569066749,1), (180034920,3122661954274,1), (181156500,1198990904974,1), 
  (183175139,3006307997162,1), (184248659,408787413812,1), (184660560,1229600229874,1), (185284260,2386159884124,1), (186259500,961022068099,1), (187053419,135004007762,1), 
  (191658420,2041692401149,0), (195615000,2141534141224,0), (196761420,1803723564274,0), (200718000,1903565304349,0), (201035639,164680121537,1), (201414600,1809488735224,0), 
  (202109159,800736086312,0), (205480919,3208379312762,1), (211434419,2261170020887,1), (214530239,1897964251037,0), (218578619,2417949489887,0), (219969659,1192684758812,1), 
  (222933060,1061622227374,1), (224532000,793044065599,0), (228036060,823653390499,1), (228513420,2478746278024,0), (228659760,1980213044749,1), (229635000,555075228724,1), 
  (233887500,1973556138724,1), (235051859,86518505312,0), (239687100,1641510732724,1), (240136920,1397776724899,0), (244093500,1497618464974,0), (245768159,321687708812,1), 
  (247155419,3045067365887,1), (248448060,3105354591124,0), (250251239,2681861596037,0), (252912359,478467177812,1), (255690659,1976582103812,1), (265015919,203439490262,1), 
  (267907500,387097226224,1), (268111739,3073810268537,0), (271888920,2072799438649,1), (273010500,149128389349,0), (273537000,2973203008099,1), (273551159,2368530776312,0), 
  (276355919,2094747370262,0), (276922919,1542597454637,0), (281489159,1105585053812,1), (282876419,595388162762,0), (283512420,991829885524,1), (284237100,1565742877099,0), 
  (290338139,2124423484037,1), (292300920,1120924091149,0), (294783419,1934546127137,0), (298525500,2192860753099,1), (299349659,1497533726312,0), (300736919,987336835262,1), 
  (306493859,1654313195312,0), (307881000,139796278099,1), (312984000,3135403989349,1), (315410760,1168319365999,0), (316912500,2567256168724,1), (317210159,1889482398812,0), 
  (320513760,930350529124,0), (321693239,1016079737912,1), (322509600,1397764874599,0), (324354359,2046261867812,1), (325741619,1536064976762,1), (326491020,3083467087024,0), 
  (326887920,585883046149,1), (327612600,1159796037724,1), (339553739,1408028410412,1), (340302060,2055492075499,1), (342214859,2438210540312,0), (343035119,2480163564887,0), 
  (343602119,1928013649262,0), (343919639,66692953412,0), (346028760,2974082892874,0), (346903020,2131591739524,0), (348024600,207920690224,0), (348364919,3110392144637,0), 
  (354318419,2163182852762,0), (357505920,2391646573024,1), (361780139,458641625912,0), (365391000,1923340492474,1), (365658419,820914184637,1), (366225419,268764269012,0), 
  (372178919,2555131525262,1), (375274739,2191925755412,0), (378574560,1887514072999,1), (379051920,309030412399,0), (379640639,850590298412,0), (380173500,1618935911224,1), 
  (390039419,2947080197762,1), (390278520,1725644900149,0), (391400100,3035550398974,1), (394507260,2330167216624,1), (395381520,1487676063274,1), (395778420,2223668570524,1), 
  (396616619,422433034262,1), (397501139,1242538970912,1), (398574659,1878594935687,0), (399735000,2323510310599,0), (400881420,1985699733649,0), (409192560,459701051749,0), 
  (413656859,772428682187,0), (419806919,1444610286512,0), (427530420,2898691284274,1), (428856239,134195224787,1), (429178500,565518305599,0), (431517359,1164377354687,1), 
  (432337619,1206330379262,0), (432904619,654180463637,1), (433654020,1319698060774,1), (438757020,1081729223899,0), (439153920,1817721731149,0), (443110500,1917563471224,0), 
  (444256920,1579752894274,1), (446716739,526143897287,0), (448910100,1585518065224,0), (449377859,1556326027187,1), (451082639,2418384988412,0), (454167000,3018752598724,1), 
  (455527919,2228507631512,0), (458148420,1470878263024,0), (460094159,1791495230687,1), (461481419,1281298339637,1), (464577239,918092569787,1), (472821419,3172606219637,1), 
  (477657000,3155179177474,1), (477954659,2183443903187,0), (482437739,1310041242287,0), (483254100,1985687883349,0), (485098859,2340223372187,0), (487877159,604761750062,0), 
  (491248919,3012404976512,1), (495943560,2881383921124,0), (497202419,2065195684637,1), (497542500,2612805759349,0), (501523920,1064931423649,0), (502645500,2374836922474,0), 
  (504664139,360654457787,0), (506773260,328429353499,1), (507647520,2719514748274,0), (512001000,321772447474,0), (513147420,3217538418649,0), (517104000,83803610599,1), 
  (517800600,3223303589599,1), (521640119,3166073741762,1), (526402919,1114875689012,0), (536019239,2485887259787,1), (539319060,2475437081749,0), (540067619,3005872498637,0), 
  (540918000,2206858919974,1), (544422060,2237468244874,0), (544830419,954674445887,1), (545045760,160451350999,1), (546021000,1968890083099,1), (549396659,517662045062,0), 
  (550148760,3156059062249,0), (550273500,153794444974,1), (550783919,7465154012,1), (551023020,2313567908899,1), (552144600,389896859599,1), (553879739,2877835932287,0), 
  (555376500,3149402156224,1), (556073100,3055325587099,0), (557928119,164244623012,1), (558245639,1536500475287,1), (564834060,1285592897374,0), (565311420,2940685784899,0), 
  (567257159,909610717562,0), (568644419,399413826512,0), (569937060,1047624060499,0), (571740239,36208056662,1), (577179659,2564505112562,0), (580551419,1738571790887,0), 
  (580891500,1959557971849,1), (585117659,1301559390062,1), (586504919,791362499012,0), (589295520,2145589906399,1), (589396500,1562943243724,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 2805577251874, [
  (280919,10715437871837,1), (1698419,2748925568087,1), (1927919,4261542298712,1), (2714040,2864348814724,1), (3132000,5901097804999,1), (4540680,3680808809074,0), 
  (4946400,3442397560999,1), (7281180,4637868662824,0), (7654500,6445100639374,1), (8221500,5676756813124,0), (8259419,2306983442462,0), (9072000,4524241073749,0), 
  (10035900,3218056569124,1), (10897740,10457472978349,0), (11778419,6817553256212,1), (12439919,8704713531212,0), (12511919,6431776614962,1), (12757500,13542171244999,0), 
  (13324500,12773827418749,1), (13362419,12861601266212,0), (14576580,4093288126324,0), (15819419,1855412948087,1), (15889500,2625526756249,1), (16386419,1471241034962,1), 
  (16692419,12829506703712,0), (17236919,7901065686212,1), (17298180,405237760324,0), (17542919,5247166313087,0), (18552240,84831323974,1), (19842419,4467589389962,0), 
  (20409419,4083417476837,1), (22056419,11641686945587,0), (22113000,864498111874,0), (22401180,7502308365949,0), (22906919,4059346554962,0), (23655240,7181901929599,1), 
  (23932080,5427780035074,0), (27820919,10071300002462,0), (27907740,1419323232724,1), (29394180,2696789522824,1), (30277919,13077276726212,1), (30334500,3735677673124,1), 
  (30489419,8152045164962,1), (31128419,5494936335587,0), (31185000,2583161933749,1), (32001419,2456865049337,0), (34497180,9793860128449,1), (34870500,11601092104999,0), 
  (35097419,2805732943712,1), (35403419,151833570587,1), (35437500,10832748278749,0), (35947919,9235557594962,1), (36689580,2152208986324,1), (37702919,13384421689337,0), 
  (39973500,4685997668749,1), (41617919,5393838463712,1), (42151680,13433383515949,0), (43105500,7781518221874,1), (44226000,12935584013749,1), (44514180,5561229225949,1), 
  (46531919,11405791911212,0), (48195000,7557177229999,1), (48766680,13810815570949,0), (49200419,9486537073712,1), (49839419,6829428244337,1), (50050919,1904196683087,0), 
  (51507180,755710382824,0), (53241419,4524396765587,1), (53869680,6895721134699,1), (54091919,10954221416837,0), (54261900,13348063330999,0), (54429419,9057432773087,0), 
  (55123740,6575314698349,1), (55509419,2987709113087,0), (56076419,2603537199962,0), (56295540,316682443474,0), (56926919,9033361851212,1), (56983500,9660012964999,1), 
  (60328919,6728330372462,1), (61179419,13158155023712,0), (62086500,2744918528749,0), (63617400,670390197874,1), (63950040,3956205830974,1), (64297919,4039126980587,1), 
  (65148419,10468951631837,0), (65170919,1001055694337,1), (65218500,5840439081874,0), (65242919,12740283819962,1), (66339000,10994504873749,0), (67881240,3299743649599,0), 
  (68158080,1545621755074,1), (68550419,8163920153087,0), (68720400,7767460803499,1), (68761919,3238688591837,1), (69053040,11053276436599,0), (69967919,197407849337,0), 
  (70308000,5616098089999,1), (70321500,12937509687499,0), (70879680,11869736430949,1), (72573419,10776096594962,1), (73140419,10391924681837,0), (73261080,8642692360699,1), 
  (74220419,4322201021837,1), (75070919,10752025673087,0), (75982680,4954641994699,1), (77236740,4634235558349,0), (78408540,12387768345349,1), (78723180,5911701848449,0), 
  (79701419,9949982556212,0), (82339740,11731306163974,0), (83008919,5373618889337,1), (83220419,448387328087,1), (83859419,11803443540587,0), (84070919,6878211979337,1), 
  (84766500,35495562499,0), (85582919,1183031863712,1), (87031919,7985795331212,0), (87261419,9498412061837,0), (87331500,3899359941874,0), (88111919,1916071671212,0), 
  (88452000,9053425733749,0), (88984919,12890165426837,0), (89835419,5307825036212,0), (89994240,1358664509599,0), (90433919,5680763852462,1), (91166040,9112197296599,0), 
  (91480680,2636130799699,0), (91851419,11726416590587,1), (92931419,5656692930587,0), (93398400,9690246042874,1), (93555000,2138331297499,1), (94348919,11702345668712,1), 
  (95418540,3349618599724,0), (95733180,10885717144699,1), (96687000,5233851850624,0), (98412419,11284474464962,0), (99349740,2693156418349,1), (100041419,12404895641837,1), 
  (100521540,10446689205349,1), (101776500,5009510858749,1), (102753900,11024737951624,0), (102781919,8212703888087,1), (103420919,5555595058712,0), (103443419,10099864163087,0), 
  (104452740,9790227023974,1), (104729580,8036105129449,1), (105972419,10832903970587,1), (106312500,12874925290624,1), (107843400,10800396959749,0), (109657919,1329704014337,1), 
  (110562419,13060908499337,0), (110565000,7112346593749,0), (110853180,13750156847824,1), (113059919,13036837577462,1), (113910419,5454497186837,1), (115105680,7987578150949,0), 
  (117028919,10347634185587,1), (117487080,4760534080699,1), (117531540,1408539459724,1), (118752419,13739387550587,1), (120208680,1072483714699,1), (121281419,460262316212,1), 
  (122131919,6890086967462,0), (122154419,11434356071837,0), (122949180,2029543568449,0), (123004919,3852015681212,1), (123889500,3068431718749,1), (124453919,10654779148712,0), 
  (124866900,9083658811624,0), (125533919,4585055488712,1), (125871419,2688266844962,1), (126100919,4200883575587,0), (126565740,7849147883974,0), (126842580,6095025989449,0), 
  (127801919,3048367836212,1), (128052180,9126614174074,0), (128992500,10165502324374,1), (132621419,6788989095587,0), (132966180,11809077707824,1), (133282919,8676149370587,1), 
  (135059400,1944223383499,0), (135392040,5230039016599,0), (135739919,11682126094337,1), (136590419,4099785703712,0), (137463419,1061714417462,0), (138313919,7491539068712,1), 
  (140203919,10881687705587,0), (140842919,8224578876212,0), (141054419,3299347314962,1), (142884000,5353243623124,1), (143575740,12823163180224,1), (144414900,3278715292249,1), 
  (144703080,9916525546324,1), (144747540,6564530925349,0), (145062180,88464428449,0), (145432919,10452583404962,1), (145662419,11965200135587,1), (147079919,3998687831837,0), 
  (147930419,10428512483087,0), (148678740,5908068743974,0), (151105500,8224423184374,0), (151143419,3580816628087,1), (152082900,227485235374,0), (152772419,4701237804962,0), 
  (153781740,13005139349599,0), (154662419,8091386441837,1), (156151919,11864102263712,1), (156246419,123269409962,1), (158034240,7242560652724,1), (158703419,3129246133712,1), 
  (159765419,4633839223712,0), (160120919,9174898871837,0), (161438400,1561977144124,0), (161713080,878375800699,1), (164994419,4204734923087,0), (164997000,3412164483124,1), 
  (166527900,1337636152249,0), (166641419,11763004391837,0), (167175180,12159550330324,1), (168129000,6507685036249,0), (170632919,13618070104337,1), (170704919,11345133188087,1), 
  (171555419,3762792797462,1), (172278180,5244455894074,1), (174012419,6768769521212,0), (174223919,1843537959962,0), (174862919,13198594172462,1), (175735919,10160522886212,0), 
  (177184919,2951121311837,0), (178321500,13380414649999,0), (178831919,10509390780587,0), (179137919,7855491407462,0), (179298900,5383476700999,0), (179682419,2927050389962,1), 
  (180147240,5301481512724,1), (181099919,8972703128087,1), (182007000,8386179779374,0), (182574000,7617835953124,0), (183551400,13633063045999,0), (184388400,5159135709124,0), 
  (186202919,5515155909962,0), (187110000,1471085343124,0), (187677000,702741516874,0), (188640900,13408722054124,1), (188929080,6034367266324,1), (188973540,2682372645349,1), 
  (189321419,10408292908712,0), (190242000,4566605896249,1), (192723419,8103261429962,1), (192934919,3178029868712,0), (193743900,6493627617874,0), (194032080,13131437871949,1), 
  (194076540,9779443250974,1), (194391180,3303376754074,0), (194446919,11495014794962,1), (196465500,2805577251874,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 3680734975403, [
  (823500,1448879099153,1), (885539,13703952133114,0), (1077419,4413872909689,0), (1701000,13082837059778,0), (3118500,9241117928528,1), (3192300,4370382934403,1), 
  (4933019,13201299933064,1), (8505000,8654750271653,0), (8540039,3331310478739,1), (8720579,2463897156964,0), (9328500,6422894395403,0), (9355500,6349718792903,0), 
  (10206000,4044687314153,1), (10222139,10393333822114,0), (10902539,9471321230614,0), (11623500,202968182903,1), (14288519,523626799939,1), (14825279,3532838655589,1), 
  (14968919,13613779250314,1), (15155039,3708742533739,0), (16159500,1921632004778,1), (16375079,6103420544464,0), (17895539,4665802387489,0), (18711000,9018702610403,0), 
  (19391519,7620697405564,0), (19561500,6713671131653,1), (20202300,306248485028,1), (20258039,10805813139364,1), (21052800,12013382048153,0), (21478079,13200491150089,0), 
  (22479779,7172362043089,1), (23190419,2472793769689,1), (23220000,10810542034778,1), (25730579,7437912453214,1), (25966800,12707587435028,0), (26365500,2285584343528,1), 
  (27216000,13992717906653,0), (27582779,257267606839,0), (28707300,5280263781278,0), (29557800,2975232302528,0), (30874500,4077423767903,0), (31581900,2160222982403,1), 
  (31725000,1772392289153,0), (32432400,13867356545528,0), (34020000,9564631118528,1), (34870500,7259599639778,1), (35721000,4954568161028,0), (36571500,2649536682278,1), 
  (36938279,1591759515589,0), (37081919,11672700110314,1), (37212300,10254279077528,1), (37268039,1767663393739,1), (37438139,1537160245864,0), (38062800,7949247598778,1), 
  (38913300,5644216120028,0), (39379500,9051439064153,0), (40213919,2757793484689,1), (42371039,8864733999364,1), (42449400,731373059903,1), (42541139,8634230851489,1), 
  (42976800,8643452985653,0), (44069519,11545220508064,1), (44199000,10001759059778,0), (45076500,7623551978528,1), (45111539,9821793853114,1), (48591900,12108253574903,1), 
  (49442400,9803222096153,0), (49695779,12328353508714,0), (50292900,7498190617403,1), (50406419,7628785235314,1), (50436000,7110359924153,0), (50954400,5705388356153,0), 
  (51481800,13617468281903,1), (52946579,12593903918839,1), (53425019,12879712416814,1), (53948279,6565774811839,1), (54091919,2634550364689,1), (54658919,1866206538439,1), 
  (55072800,3885113149403,1), (55923300,1580081670653,1), (57096900,3070103829278,1), (57869039,6546222804364,1), (57947400,765072350528,1), (58090500,377241657278,1), 
  (58514519,10653633561814,1), (59051279,13662845417464,1), (59136300,6884350015028,1), (59194919,9731620970314,1), (59551139,13608246147739,0), (59761919,8963277144064,0), 
  (60309900,8374372173653,1), (62121539,783644107489,1), (62326919,816714344689,0), (64428300,6554096966903,1), (65278800,4249065488153,0), (65704079,9318332870089,1), 
  (66452400,5739087646778,0), (66790800,151231748153,1), (68153400,1129024689278,0), (68491800,9553333832528,1), (68550419,11066112879064,0), (68906639,930573014614,1), 
  (69342300,7248302353778,0), (71682419,2151206253439,1), (72082800,13833143741903,1), (75059579,10652824778839,1), (75295800,5125247044403,1), (75538019,10938633276814,0), 
  (75807900,8408071464278,1), (76061279,4624695671839,0), (76146300,2820215565653,1), (76204919,693471224689,0), (76658400,6103039985528,0), (76771919,13937292440314,0), 
  (77241539,3648083810614,1), (77319900,4310237724278,0), (77622419,12784776700939,0), (78170400,2005206245528,0), (78697800,9917286171278,0), (79548300,7612254692528,0), 
  (80162579,3737730342589,0), (81307919,7790541830314,0), (81438300,2489962517528,0), (81494039,11897670155614,0), (81664139,11667167007739,1), (81874919,7022198004064,0), 
  (83462400,1674953197403,1), (84312900,13382086760528,0), (84439919,12887800246564,1), (84456000,12994256067278,1), (85501800,5489199383153,0), (85730519,1797459985564,0), 
  (86352300,3184167904403,1), (86597039,4982575719364,1), (87817079,7377253730089,0), (88053300,12586269988778,0), (89337539,5939635573114,1), (90663419,9125033739064,1), 
  (92817900,4343937014903,0), (92961000,3956106321653,1), (93668400,2038905536153,1), (93921779,8446195228714,0), (94122000,809555414153,1), (94329900,246103274903,0), 
  (94440539,13036706178739,0), (94857300,8158183200653,1), (95086019,3131951894314,1), (96030900,9648205359278,0), (97172579,8711745638839,1), (98884919,11996213300314,0), 
  (99354539,1707004670614,1), (99735419,10843697560939,0), (101322900,9317952311153,0), (102275579,1796651202589,1), (102511800,1425064933778,1), (102627000,5783570710403,0), 
  (102754019,2082459700564,0), (102834900,5220118571153,0), (103277279,9780687137464,0), (103362300,13132198496903,0), (103420919,5849462690314,1), (103477500,3478539231653,0), 
  (103685400,2915087092403,1), (103987919,5081118864064,1), (108523919,12946533295939,1), (111132000,10757586006653,0), (111339900,10194133867403,1), (111450539,3998556433114,0), 
  (111655919,4031626670314,1), (111982500,8452554527903,1), (112109519,3416951609314,0), (112776419,7183954599064,1), (113040900,5584070909903,0), (113132639,11060579776489,1), 
  (113568300,13496150835653,0), (116745419,1805547815314,1), (117199019,1190872754314,1), (118235639,4145485340239,1), (119183400,2948786383028,0), (120372300,9068064047528,0), 
  (121545900,10558086206153,1), (122073300,4458001090028,1), (124388579,13867737104464,1), (125533919,3908383550314,1), (129970019,7238451166189,0), (130636919,11005454155939,0), 
  (133563539,2057477293114,0), (133768919,2090547530314,1), (134222519,1475872469314,1), (134889419,5242875459064,0), (135059519,5012372311189,0), (137497500,9362435374778,1), 
  (138348000,7057403896028,0), (138666539,9154547898739,0), (138858419,13876633717189,1), (138871919,9187618135939,0), (139198500,4752372417278,0), (139312019,13261958656189,1), 
  (141398579,4829587358839,1), (144415019,6346864219939,0), (146002500,324285629153,1), (146501579,11926657964464,0), (146737800,7672913415653,1), (146853000,12031419192278,1), 
  (147060900,11467967053028,0), (147503279,5898528857464,0), (147703500,9726387713528,1), (149704139,3538898108989,1), (151604579,5011563528214,0), (152083019,5297372026189,0), 
  (152606279,12995599463089,0), (153316919,8296031189689,0), (153940500,6834988577903,1), (154507500,5298300925403,0), (155857079,13261149873214,1), (155881919,149468390314,1), 
  (157002419,3301796319064,0), (157172519,3071293171189,0), (157709279,6080505026839,1), (160717500,2480077392278,1), (160779539,7213468758739,0), (162105419,10398866924689,1), 
  (162445500,11809003874153,1), (162461639,263327060239,0), (163296000,9503972395403,1), (163863000,7967284742903,1), (165237419,1483960299064,1), (167394539,7590900813739,1), 
  (169249500,7380917086028,1), (170073000,5149061209778,1), (170100000,5075885607278,0), (170135039,8547960667489,0), (170326919,13270046485939,0), (170923500,2844029731028,1), 
  (170950500,2770854128528,1), (171801000,465822649778,0), (171817139,1597818968989,1), (173218500,10636268560403,0), (174862919,7123295875939,1), (177754500,12354932382278,0), 
  (177970079,11320070733214,0), (179115419,1360717179064,0), (179428500,7818045027278,0), (179455500,7744869424778,0), (180152039,4315329764989,1), (185255039,11412400370614,1), 
  (186259500,3316782636653,1), (187110000,1011751157903,0), (187933500,12792060323528,1), (187960500,12718884721028,0), (188784000,10487028844778,1), (189661500,8108821763528,1), 
  (189677639,5419318525864,0), (192248039,6606881527489,0), (192439919,11328967345939,1), (196465500,3680734975403,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 9894840811087, [
  (680519,8580027020681,0), (6804119,15240354819806,0), (8529419,2604276239681,1), (17860500,19321206384712,0), (19391400,10040421746587,1), (20922300,759637108462,0), 
  (22346280,12464690943937,1), (24591600,534333279712,0), (26122500,16475445716962,0), (26705819,17969997360431,1), (28226999,9315557366231,1), (29767619,8689212722306,1), 
  (34554719,11994246579431,0), (36911819,20663244667181,1), (37047780,2208167416687,0), (49465199,15400493848856,0), (52526999,6119709210731,1), (52964280,3402277709062,0), 
  (54602100,23579448748087,1), (55112400,3671255818462,0), (56643300,19612368255712,0), (58174200,10331583617587,1), (59802300,14073360281212,0), (62864100,20733688080337,1), 
  (69196680,9086866619062,1), (71101919,22119054022181,1), (72258480,15747194418187,0), (75490499,24790464188606,0), (78950819,16143303241181,0), (85900619,23502072909431,1), 
  (88792200,1269170382712,0), (91854000,7929498181837,1), (93384900,23870610619087,1), (98648399,22854584367731,1), (100189019,22228239723806,0), (101209619,2320046794181,0), 
  (101914319,9592161143681,0), (104271419,18261159231431,0), (104407380,22625893620562,0), (111138480,3839020515562,1), (111245400,8075079117337,1), (116824799,12998408413106,1), 
  (121611899,16303442270231,1), (123152519,15677097626306,0), (124002900,14808197384212,0), (127064700,21468525183337,0), (127234919,11710017133931,0), (130296719,2429232495806,1), 
  (138087180,20223808184812,1), (141148980,1662238908562,1), (143394300,14953778319712,0), (144925200,5672993681587,1), (145911899,13107594114731,0), (152239619,15786283327931,1), 
  (153260219,21099987473681,1), (156322019,11819202835556,0), (159213600,3125327310337,0), (162946199,4511386494731,0), (167548619,19826154288056,0), (169273919,7190075707931,0), 
  (170610419,10545369649931,1), (177074100,12551692883962,1), (178498080,24256746719437,0), (180028980,14975962081312,1), (181559880,5695177443187,0), (183197700,650451406837,0), 
  (185336100,9705932216212,1), (187246199,1315538339231,0), (190512119,13275012190556,1), (193573919,3994227552431,0), (197656319,27147060056,0), (198361019,7299261409556,0), 
  (213815700,16809935247337,1), (219015900,7303846780462,1), (220546800,23244959217712,0), (226743419,136332761681,1), (234908219,17424068852306,0), (236633519,4787990272181,0), 
  (242358599,10814694380606,1), (247388580,10171791209812,0), (249536700,10440769319212,1), (249706919,18807087739556,1), (251067600,1159984681087,1), (252695700,4901761344712,0), 
  (252768719,9526303101431,0), (260933519,1592142116681,1), (265015919,22846958699681,0), (265151880,6575595481687,0), (265720619,4897175973806,0), (266682780,22516707918937,0), 
  (268383899,20204664720356,1), (270459000,1305565616587,1), (280631099,8303423243231,1), (283216500,8038683883462,1), (283692899,24244535680481,0), (286278300,14699011682587,0), 
  (286375500,2499675908962,0), (287809200,5418227044462,0), (288479999,2327672462231,1), (291041219,7015031964056,1), (291745919,14287146313556,0), (294103019,22956144401306,1), 
  (297300780,13454294684062,1), (302607900,8184264818962,0), (306656399,17693393582981,1), (311443499,20998427440106,1), (312984119,20372082796181,1), (316045919,11091298158056,1), 
  (317066519,16405002303806,0), (318427200,21577710884962,1), (319958100,12296926246837,1), (320128319,7124217665681,0), (321489000,3016141608712,1), (332511480,1771424610187,0), 
  (334042380,17712537047437,0), (336287700,5782179383212,1), (337711680,17487233218687,0), (339349500,12442507182337,1), (340530599,21107613141731,0), (340880400,3161722544212,1), 
  (342411300,19102834981462,0), (346153619,16514188005431,1), (352777799,9206371664606,1), (353637900,9894840811087,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 6998288572507, [
  (17384220,18191036163532,0), (24092759,12845571538916,0), (25283459,19044893042291,1), (39707939,23523933157841,1), (42769739,14243148519716,0), (44089920,2019420578407,0), 
  (50118059,22235541878666,0), (51308759,3212966306666,1), (52594920,6508166089657,1), (53179859,12954757240541,0), (54125820,22449278526907,0), (54370559,19154078743916,1), 
  (56643300,16715816017132,1), (58174200,7435031379007,0), (65733239,7692006422216,1), (68795039,23633118859466,1), (74707920,18178904418907,0), (77769720,24839232218032,1), 
  (86274720,4106080653907,1), (87805620,20047193091157,0), (89336520,10766408453032,1), (90323100,14313730581382,1), (91854000,5032945943257,1), (92643059,16642807606541,0), 
  (94820339,7801192123841,1), (105230459,6512800844666,0), (107067539,21121847722091,0), (109918620,6496034345032,0), (111449520,22437146782282,1), (114511320,3875577506032,1), 
  (121730159,16751993308166,1), (123016320,8364323017282,1), (125533800,2630860507507,1), (127064700,18571972944757,0), (143502959,4001529707291,1), (146660220,10754276708407,1), 
  (147755459,920066572541,1), (159213600,228775071757,0), (169528259,13391500047041,1), (178128720,2140738024657,0), (179659620,18081850461907,1), (187899059,8150586369041,0), 
  (203303520,20471804153032,1), (210277620,9019437227032,0), (211808520,24960549664282,0), (213339420,15679765026157,0), (215115059,23739878212166,1), (216986159,8259772070666,1), 
  (217387800,665517878257,1), (245488320,22558464228532,1), (252598500,14204544879757,1), (256449359,11947822436666,0), (258626639,3106206953966,0), (259511159,2667037798541,0), 
  (269036759,1817815674791,1), (270873839,16426862552216,0), (273724920,22327961080657,1), (280699020,10875594154657,0), (281283959,15138471273041,0), (282474659,21337792776416,1), 
  (285536459,12057008138291,1), (287809200,2521674805882,0), (289340100,18462787243132,0), (299960939,16536048253841,1), (303022739,7255263615716,1), (304342920,13265547845782,1), 
  (307309259,24528441612791,1), (308499959,5505866040791,0), (325986239,704121518216,1), (326870759,264952362791,0), (336396359,24637627314416,1), (339553620,1582677771907,0), 
  (341084520,17523790209157,1), (352011539,10094091857966,0), (352896059,9654922702541,0), (353637900,6998288572507,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 3215587490347, [
  (1530900,19156699927597,1), (18132660,18838848218422,0), (21194460,277278942172,0), (22725479,3995683361786,0), (23678039,19043899394636,1), (41096279,23976666759161,1), 
  (52765139,19153085096261,0), (53343360,7155978144547,1), (56643300,12933114934972,1), (58174200,3652330296847,1), (64059779,17425524661661,0), (68074139,23192956056386,1), 
  (71135939,13912171418261,0), (93384900,17191357298347,1), (108455760,932393151922,0), (119172179,1702783627661,0), (123186539,7470215022386,1), (124002900,8128944063472,0), 
  (125533800,24070056500722,0), (127064700,14789271862597,1), (131419379,15023439225911,0), (134481179,5742654587786,1), (140604660,7811092354297,1), (145197360,5190635515297,1), 
  (149211839,16860185362136,1), (157444679,24413409565661,1), (159213600,21667971064972,1), (160506479,15132624927536,0), (162275400,3106401788722,1), (190546139,5068129586636,0), 
  (201840779,3340569152036,0), (212556960,386464643797,0), (213509639,23738884564511,0), (217387800,22104713871472,1), (227866079,12730539491786,1), (231880439,18497970886511,0), 
  (249536700,3761515998472,0), (253891379,22120509831536,1), (256953179,12839725193411,0), (257905739,2666044150886,0), (269200260,10103992088422,0), (279916679,6288583095911,1), 
  (282978479,22229695533161,1), (283931039,12056014490636,1), (284747400,17300542999972,0), (286278300,8019758361847,0), (286992839,2775229852511,1), (295225679,10328454056036,0), 
  (298287479,1047669417911,1), (301349160,16982691290797,0), (304410960,23643019089922,1), (309956339,21445984830386,0), (319958100,5617672926097,0), (321489000,21558785363347,1), 
  (323019900,12278000725222,0), (324312779,10437639757661,1), (335028960,14580605855047,1), (336559860,5299821216922,1), (338090760,21240933654172,1), (353637900,3215587490347,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 35014149099308, [
  (2721719,16857956505079,1), (5103000,24459531275558,1), (10765019,34762678465204,0), (12417419,2627420059954,0), (13316519,11105776446454,1), (16473780,3049659442208,0), 
  (16839900,25405807356308,0), (20971019,24208060641454,0), (26074019,18930751729579,0), (26433540,12288965067758,0), (31782780,13422301096583,0), (32270400,33525410723183,0), 
  (33339719,27230598159454,1), (33728519,32033035924579,1), (39924900,17693483987558,1), (40994219,40332882354454,0), (41212919,29897848870579,1), (41742540,22661606722133,1), 
  (43934519,21478418100829,0), (47457900,4114595539433,0), (47579400,1861557251933,1), (51030000,13540961113058,1), (55233900,28066125641933,0), (56303219,24500955618829,0), 
  (56692019,29303393383954,0), (57051540,33034248376508,0), (62766900,14487237193808,1), (64346519,369182453329,0), (64706040,17202321640883,0), (65998919,10270419173704,0), 
  (66339000,23913602767433,0), (70421400,40691805583808,0), (72360540,1370394905258,0), (73653419,23372703368704,0), (74552519,31851059755204,0), (79655519,26573750843329,1), 
  (81307919,36474987563704,0), (81648000,34286244421808,0), (86921219,34873597273204,1), (88962419,7540776633079,1), (89030340,3323605789883,0), (89861519,16019133019579,0), 
  (95324040,37947604949633,0), (101039400,19400593766933,0), (102204180,19099957581083,0), (102448919,8606637053704,1), (104271419,33745345023079,1), (110103419,21708921248704,0), 
  (110273519,36946392497704,0), (110633040,6283751478383,1), (111925919,4811134092454,0), (117757919,34811205443704,0), (119580419,17913418287454,1), (119648340,24068889098633,0), 
  (120479519,26391774673954,0), (122642219,39968930015704,0), (125167680,13640672499833,1), (125412419,5876994513079,1), (127234919,31015702482454,0), (132822180,39845240889833,0), 
  (133066919,18979278708079,0), (134889419,2081491551829,0), (134957340,34441530753008,0), (140646780,12451761526583,0), (140721419,32081562903079,1), (142611840,18609604017383,0), 
  (143443019,23662132133329,1), (146966400,8482023604433,1), (153090000,12631080266183,0), (153260219,8305076544454,0), (157852919,41388344136829,1), (163440180,18554029072958,1), 
  (165507419,12454133206204,1), (168569219,34509644934454,1), (171264780,33197044835333,1), (173161919,25556417401204,0), (173229840,39354887326133,1), (176053500,7171795184933,0), 
  (176223719,5575434003829,0), (180816419,38658701596204,0), (180884340,23522960590508,1), (183708000,33376363574933,0), (183878219,18677718198829,0), (186573780,1533191364083,1), 
  (186648419,26622277821829,1), (191362500,17544436839308,1), (194228280,27737759754083,0), (196125419,22826774860579,0), (199017000,1712510103683,1), (203779919,35929059055579,1), 
  (203847840,18063675509258,1), (214496219,29050359853204,0), (217021680,33840027300458,1), (217191780,22278474672833,1), (219156840,28436317163633,1), (222150719,116148922579,1), 
  (224846280,6446547937208,0), (227205000,25482064036808,0), (232330680,2176173829208,0), (234465840,38808958818008,0), (234859500,9650137301183,1), (238454280,6325230490958,0), 
  (240155280,16819189591583,0), (242514000,35854705691183,1), (248414040,15564536116508,1), (249706919,30469773974329,1), (252598500,16998508331183,0), (252768719,10488790576954,0), 
  (255464280,27191831245958,1), (257823000,4190852219933,1), (261417780,865945409708,0), (263723040,25937177770883,1), (265015919,14637847238704,0), (265915019,23116203625204,1), 
  (268077719,36693358966954,1), (280324919,40842415628704,0), (280665000,984605426183,1), (285938219,39241025338204,1), (286327019,2006967977704,1), (288319500,27189173816183,0), 
  (292035780,21611228718458,0), (294341040,4645965954008,0), (295633919,25010488893079,0), (295974000,11357247080558,0), (296533019,33488845279579,0), (301247219,23409098602579,0), 
  (301995540,30850534344008,1), (303628500,37561815470558,0), (304187519,4554634348954,1), (307344780,31983870372833,1), (308901719,36511382797579,1), (310942919,9178562157454,0), 
  (316945019,12379609632079,1), (318597419,22280846352454,0), (326251919,35383130547454,0), (326592000,32102530389308,1), (326713500,29849492101808,0), (332613540,9559322527133,0), 
  (333906419,6448919616829,1), (334246500,16270603653683,1), (334805519,14927276003329,1), (337962780,10692658555958,1), (338450400,30795768182558,1), (340268040,35763890917133,1), 
  (341560919,19551203811829,0), (341901000,438676918058,0), (347563019,22752251286454,1), (347922540,19931964181508,1), (349215419,32653488006829,0), (350114519,41131844393329,1), 
  (354828719,31052097716329,0), (357210000,10811318572433,1), (362872019,6920324550829,1), (363231540,30304605835883,0), (364524419,16821561271204,0), (365423519,25299917657704,0), 
  (368946900,11757594653183,0), (370111680,11456958467333,1), (378010919,17887421691829,1), (378181019,33124892940829,0), (379833419,989634535579,0), (385420680,21829600121708,1), 
  (393849540,9013394019008,1), (395142419,27194202925579,0), (396041519,35672559312079,0), (400729680,32202241776083,1), (405858719,20315503723204,0), (407340900,14417912938808,1), 
  (410451419,11362276189954,0), (410519340,10966604903633,0), (414873900,839024490683,0), (416453519,14563323664579,0), (419005019,32942916771454,1), (421167719,4483576987579,1), 
  (422528400,27043592880683,1), (422649900,24790554593183,1), (423863280,15181404067208,1), (431347680,10911029959208,0), (431592419,25530420805579,0), (434314019,17110990035829,0), 
  (437837400,37416234535058,1), (439002180,37115598349208,0), (444131219,1753934446954,0), (446901419,9698494069954,0), (451785719,14856218641954,1), (453146400,5752381063808,1), 
  (456378419,5902991108704,1), (456446340,48034741133,0), (459270000,9901437725558,0), (459440219,27958502836954,0), (462135780,20094760640333,0), (462210419,35903062459954,1), 
  (464032919,19005275303704,1), (464100840,26252603131133,0), (469620180,15824386532333,1), (469864919,6968851529329,0), (471687419,32107559498704,1), (474579000,20274079379933,1), 
  (474749219,12126576101329,0), (475743780,19973443194083,1), (477444780,30467402294708,1), (477519419,20071135724329,0), (479409840,36625244785508,1), (480241019,11651704954579,0), 
  (485173919,33173419919329,1), (489888000,30646721034308,1), (490058219,38331144491329,0), (491052780,30346084848458,0), (492753780,40840043949083,1), (492828419,4239208988704,1), 
  (495112500,17839064923058,0), (495550019,37856273344579,1), (503204519,8922062413954,1), (505197000,41019362688683,0), (509959919,13545990222454,0), (510421500,28211706577433,1), 
  (512851500,25187435953058,0), (517614419,26648274417454,0), (518513519,35126630803954,1), (520506000,9355509217433,0), (523371780,19548832132208,1), (525268919,39750558612454,0), 
  (525609000,40837386519308,1), (525730500,38584348231808,0), (528160500,35560077607433,0), (530882219,38149168321954,0), (535815000,19728150871808,1), (535985219,32871859410079,1), 
  (536979780,19427514685958,0), (540918000,9173533048058,1), (543469500,3896224136183,0), (546191219,22317241586329,1), (548232419,37020916071829,1), (552288780,29800156340333,1), 
  (553989780,40294115440958,1), (554064419,24984492297454,0), (555886919,8086705141204,1), (558778500,14268865790558,0), (560430900,34071339231308,0), (561500219,6485314850704,1), 
  (569903040,23207535230258,0), (571195919,34291273531204,0), (572095019,733134792079,0), (574087500,24641507444933,1), (575252280,24340871259083,0), (579190500,14086889621183,0), 
  (579312000,11833851333683,0), (584463719,3755672310079,1), (584852519,8558110075204,1), (586845000,40291458011183,0), (589396500,35014149099308,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 12498409063891, [
  (8251319,24691401794858,0), (23560319,26833121326733,1), (27001080,26832040156441,1), (29597400,28109164762891,1), (30277919,6269340175358,0), (34995240,9178479379666,0), 
  (35380919,43630447564733,0), (43480919,31384495673483,1), (43557480,40829895961066,0), (45201240,48681306300916,1), (53298119,36771656866358,0), (54091919,34032371144108,1), 
  (56133000,9880751858266,1), (60283440,36206451052291,1), (65518319,46954708533608,0), (66339000,49383578779516,0), (79947119,54751524541358,0), (95256119,1922442755108,0), 
  (101107440,29305354782916,1), (101334240,46063649095291,0), (112266000,7263094652641,1), (115327919,42599249271608,1), (117028919,36729351295358,1), (120430919,24989555342858,1), 
  (120771000,3534916208266,1), (122472000,46765921573891,1), (126226080,19983825850816,0), (131857319,37911892732358,0), (133633919,50104710840983,0), (135739919,27131274874733,1), 
  (135826319,24215464121108,1), (136432080,4515851453941,0), (136760400,3122436891016,0), (140049119,12260866668233,0), (140842919,9521580945983,0), (147261240,3943164968416,1), 
  (156238319,8747489724233,1), (157240440,26687697577291,1), (161595119,47850428271983,1), (180091080,14695629475816,0), (182687400,15972754082266,1), (190297080,54198456397066,1), 
  (199972919,41061895039733,1), (206388119,3218050866983,0), (213373440,24070040371666,1), (217728000,48986964051391,1), (222577319,54675475241108,0), (236224080,12077972270191,1), 
  (238492080,14748511439566,0), (244603919,36253413621608,0), (246430080,51580799191441,1), (265015919,20785439224733,1), (273861000,46369306845766,1), (275562000,34629510893266,1), 
  (278218919,45900594722858,0), (278802000,54150510083266,1), (288036119,51287755915733,0), (288829919,48548470193483,0), (302563080,48963141985816,1), (304225319,47774378971733,0), 
  (309582119,31906516201358,0), (310557240,31309581209041,1), (319788000,4248822718891,1), (321489000,47479828084516,0), (334935000,51532852877641,0), (344557919,36857778921608,0), 
  (345983400,43339170322891,1), (346663919,13884342955358,0), (347959919,25117982969108,1), (355168919,39505654392233,1), (365461319,1370455781108,0), (366463440,11933629691041,0), 
  (370564319,38731563170483,0), (375252480,5372539266691,0), (375667319,21121869241733,1), (376669440,51436456612291,0), (377622000,44862170878891,0), (387828000,29394196482016,1), 
  (391068000,48915195672016,1), (396333119,7395726003233,0), (397693919,2699807622233,0), (399520080,39444388510816,0), (401788080,42114927680191,1), (405793919,45424657049108,1), 
  (414298919,16075167167858,0), (416076480,53442244315441,1), (416404919,48072532519733,0), (420714119,33202124313233,1), (422596440,9315972485416,1), (422823240,26074266797791,0), 
  (426951000,34232896165141,0), (432934319,43385175980483,1), (436023119,35343843845108,1), (436995000,6794711545141,0), (437157000,18764921768266,0), (441126119,17734149916358,0), 
  (447201000,46297538466391,0), (452212319,31830466901108,1), (457921080,39497270474566,0), (458249400,38103855911641,1), (462672119,53323711520108,0), (483084000,31615238959516,1), 
  (484444919,33159818742233,0), (484785000,19875443007016,1), (488935440,46201142201041,1), (493290000,16147264562641,1), (494170319,51952054107983,0), (499753919,35301538274108,1), 
  (503242319,20645931567983,1), (511786080,34209074099566,0), (514054080,36879613268941,0), (518551319,22787651099858,1), (519323400,43267401943516,0), (519780240,16555513322791,0), 
  (523654319,5177957171108,1), (523908119,6919788329483,1), (529986240,1087538925916,0), (539217000,28997581753891,0), (545680919,41726696869733,0), (560509319,42909238306733,1), 
  (560989919,43868416401608,0), (562285919,131255097233,0), (565250400,1146917816641,0), (566092919,26258722472858,0), (567919080,31591416893941,0), (568701119,17258212242608,1), 
  (575913240,13937856117166,1), (580921319,27441263909858,0), (582697919,39634082018483,0), (584475480,45589272698566,1), (585892440,36682388726041,0), (597051000,14640128595766,0), 
  (605302319,53247662219858,0), (611011080,27360859793941,0), (611339400,25967445231016,0), (612019919,32683881068483,1), (625222919,2828235248483,0), (627328919,34825600600358,0), 
  (631589400,38032087532266,1), (632046240,11320198911541,0), (632431919,17215906671608,1), (642025440,34064731520416,1), (642157319,36008142037358,0), (647260319,18398448108608,1), 
  (647740919,19357626203483,0), (651142919,7617830250983,1), (653184000,12022471390141,0), (656424000,31543470580141,1), (666538319,6843739029233,1), (672413400,31130991262891,0), 
  (676998119,28336983648233,0), (677678400,7881813628516,1), (686950319,46346565950483,0), (687952440,46915048711666,0), (693667919,25782784799108,1), (698770919,8173090870358,0), 
  (714079919,10314810402233,1), (717481919,53545815767858,1), (723605400,20732130819766,1), (728908319,11497351839233,1), (729003240,1801445436541,1), (731215080,3987031816441,1), 
  (743337119,19294167846983,1), (747771480,17984887621066,0), (753289319,37303750149233,0), (754291440,28829417109166,1), (758646000,53746340788891,0), (760006919,16739968997858,0), 
  (760347000,42006544836391,0), (763749119,3826193450108,0), (778717919,7141892577233,0), (780418919,1271994600983,1), (783820919,44502999966608,1), (784679400,25895676851641,0), 
  (793698480,30835204812316,1), (795247319,2454536037983,1), (799216319,43728908744858,0), (803904480,15367230415441,1), (804232919,29035025569733,0), (804573000,11625856662016,1), 
  (806274000,54856862027641,1), (814779000,51128683583266,0), (816480000,39388887630766,1), (824985119,12393071577608,0), (830088119,49754178966983,0), (830440080,52109618828941,0), 
  (830768400,50716204266016,0), (851475240,36068957946541,0), (859960919,17344334297858,0), (861586319,48382521554858,1), (862407000,52239204822016,1), (863362919,5604538345358,1), 
  (864675119,40341189419483,1), (865468919,37601903697233,1), (870571919,19992209768483,0), (875853000,1321428297016,1), (884305080,46821422453941,1), (886901400,48098547060391,0), 
  (891324119,3350255776358,1), (900861480,5848476940441,1), (907381440,16693006428541,0), (911736000,41609930108266,0), (911736119,42853082697608,0), (913096919,38157164316608,1), 
  (917587440,1225032031666,1), (921196919,25911212425358,1), (921942000,26141955711391,1), (924598919,14171416472858,0), (928405919,40298883848483,1), (932500080,7371477496441,1), 
  (940438080,44203765248316,1), (941608919,10443238028483,0), (943234319,41481425285483,0), (951426119,15830399221358,1), (952306319,10175302745483,1), (956529119,53191506610733,1), 
  (956994480,3230819734816,0), (963514440,14075349222916,0), (969570000,27252476950141,1), (978075000,23524298505766,1), (978075119,33810266896358,1), (994744919,31256068047233,1), 
  (998839080,44256647212066,0), (999167400,42863232649141,1), (1004108400,50644435886641,1), (1009573319,32438609484233,1), (1013127480,613162529191,0), (1017765119,6787583420108,1), 
  (1018645319,1132486944233,0), (1033954319,3274206476108,1), (1039663080,37355550942691,0), (1044414119,24767451095108,1), (1050035400,8523951759766,1), (1050492240,36782864457166,0), 
  (1059054480,13463479720441,0), (1061083919,22213252245983,0), (1069260480,52966306641691,1), (1077688919,35588611791608,0), (1081836000,22017162538891,0), (1085076000,41538161728891,0), 
  (1091221319,25537513214858,0), (1106002080,19269919340191,0), (1116604440,1938938542291,1), (1126062119,17866354825733,1), (1126810440,41441765463541,1), (1131165000,11387887825141,0), 
  (1141209000,38920504523266,0), (1142731919,15312155976608,0), (1147834919,52673263365983,1), (1149661080,29449697362066,0), (1157198400,38508025206016,1), (1159867080,13981722965191,1), 
  (1163143919,54814982897858,0), (1166545919,43075186945358,1), (1170855119,28204778738858,1), (1178793000,12498409063891,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 59017091987479, [
  (1360919,32351216912327,1), (1769040,72463917729829,1), (3061919,60193570826702,1), (3304919,52827868732952,0), (3910680,47442136670554,0), (5171040,25028796246079,0), 
  (6292080,77759366488429,0), (6706919,29110307991077,0), (6804000,43549117590604,0), (9013680,55691723015554,0), (9865919,12758449342952,0), (10206000,75516264677479,1), 
  (10714680,31974162273679,0), (11566919,40600803257327,0), (12415680,8256601531804,1), (14116680,63941309360554,0), (14774400,52653125378479,0), (14797080,38573831349679,1), 
  (14968919,16883242515452,0), (15211919,9517540421702,0), (15309000,4363582451854,1), (15817680,40223748618679,1), (15989400,58398373011604,1), (16498080,14856270607804,1), 
  (16669919,44725596429827,1), (17010000,60048290280604,1), (17518680,16506187876804,0), (18370919,72567950344202,0), (19119240,21110242732204,0), (19219680,72190895705554,1), 
  (20071919,21008035687952,0), (20820240,76794950560954,0), (20898000,62552628992479,1), (21772919,48850389602327,1), (22113000,68297876625604,1), (22621680,24755774221804,0), 
  (23279400,13467590239729,1), (23473919,76692743516702,0), (24494400,19212837872854,1), (24980400,69152298068479,1), (25003080,55073004039679,1), (25174919,25132828860452,0), 
  (25417919,17767126766702,1), (25923240,5642268335329,1), (26681400,45434737326604,0), (27118919,45609480681077,0), (27624240,61326976164079,0), (27896400,51179984959729,0), 
  (28576919,1415268118577,0), (28819919,73451834595452,0), (28917000,52829902228729,0), (29325240,37609415422204,1), (30520919,21891919939202,0), (30618000,29112341486854,1), 
  (31104000,79051801682479,1), (32221919,49734273853577,1), (33679919,5540061291077,0), (33922919,77576627767952,0), (34088040,18841606487329,1), (34428240,45859001767204,1), 
  (34506000,31616680198729,0), (35623919,26016713111702,1), (39191040,27091192832329,0), (39609000,39866266543729,0), (40483919,37507208377952,1), (40892040,3373632090454,1), 
  (42184919,65349562292327,0), (42427919,57983860198577,0), (42593040,59058339919204,1), (43033680,57754119601804,0), (43885919,13789647636077,1), (44128919,6423945542327,1), 
  (44734680,34036558859929,0), (45927000,53861100521854,0), (47287919,69474355464827,0), (47530919,62108653371077,1), (48988919,17914440808577,0), (49397040,43590365522329,1), 
  (49837680,42286145204929,1), (50689919,45756794722952,1), (51538680,18568584463054,0), (52219080,72603375022804,1), (52390919,73599148637327,0), (52633919,66233446543577,0), 
  (52731000,38393126124979,1), (54091919,22039233981077,1), (54334919,14673531887327,1), (54940680,50535731549929,0), (55112400,68710355942854,0), (55792919,49881587895452,0), 
  (56035919,42515885801702,0), (56133000,70360273211854,1), (56813400,44992795200979,1), (57493919,77723941809827,1), (57834000,46642712469979,0), (59194919,26164027153577,0), 
  (61138919,46640678974202,0), (61236000,78609859556854,0), (62839919,74483032888577,1), (62937000,54892298814979,0), (63445680,11350196411179,1), (63617400,29524820804104,0), 
  (64126080,65384986970929,0), (64297919,30288820326077,0), (64638000,31174738073104,0), (65046240,15954251266579,0), (65827080,41667426229054,1), (66241919,50765472146702,1), 
  (67699919,6571259584202,0), (67942919,78607826061077,1), (68040000,63141885159979,0), (68448240,47921398353454,0), (69206400,8311598774104,1), (69229080,73634573315929,0), 
  (69400919,34413613498577,1), (69643919,27047911404827,1), (70930080,49917012574054,1), (71442000,15706763676229,0), (72802919,10696052756702,0), (73045919,3330350662952,1), 
  (73143000,71391471504979,0), (73551240,56170984698454,0), (74503919,38538406671077,1), (74746919,31172704577327,0), (74844000,47673910763104,0), (75252240,32453423956579,0), 
  (76447919,59015058491702,0), (77031000,73895810216854,1), (77905919,14820845929202,0), (78732000,50178249474979,0), (79412400,24810771464104,0), (79606919,42663199843577,0), 
  (79849919,35297497749827,0), (79947000,55923497108104,1), (80015040,13685615021704,0), (81307919,70505553757952,1), (82056240,16985449559704,0), (83008919,18945639101702,0), 
  (83251919,11579937007952,0), (83417040,45652762108579,1), (83757240,72670157388454,0), (85118040,21935201366704,0), (88111919,23070432274202,1), (88354919,15704730180452,0), 
  (89812919,50912786188577,1), (90055919,43547084094827,1), (90221040,30184787711704,1), (90661680,28880567394304,0), (91513919,78755140102952,0), (91756919,71389438009202,1), 
  (91854000,48705109056229,1), (93214919,27195225446702,0), (93555000,24987548314354,1), (94063680,60847714481179,0), (94915919,55037579361077,0), (95158919,47671877267327,1), 
  (95256000,1269987572479,1), (96616919,3477664704827,0), (96859919,75514231181702,0), (97025040,14716813314829,0), (98560919,23954316525452,0), (98658000,33237134659354,0), 
  (99824400,57809116844104,1), (100018919,59162372533577,0), (100867680,45379740084304,0), (101039400,63554364477229,1), (101719919,7602457877327,0), (101962919,236755783577,1), 
  (102060000,65204281746229,1), (102568680,21662179342429,0), (103761000,41486721004354,1), (104269680,77346887171179,0), (104441400,16119242993479,0), (105121919,63287165706077,1), 
  (105364919,55921463612327,1), (106651080,28261848418429,1), (107065919,4361548956077,0), (107163000,73453868091229,1), (107671680,29911765687429,0), (108352080,4544287676554,1), 
  (108523919,39569604964202,0), (108864000,49736307349354,1), (110224919,67411958878577,0), (110467919,60046256784827,1), (110565000,26018746607479,0), (111073680,61878912774304,1), 
  (111245400,651268596604,1), (111731400,50590728792229,1), (112168919,8486342128577,0), (112674240,66482967629704,1), (112774680,38161352032429,1), (112946400,56335976425354,0), 
  (113626919,43694398136702,1), (114375240,42765406887829,0), (114453000,28523085319354,1), (115327919,71536752051077,0), (115570919,64171049957327,0), (115668000,34268332952479,1), 
  (116076240,19047846145954,1), (116857080,44761021108429,1), (117028919,19976837394827,1), (117369000,10550772210604,1), (118729919,47819191309202,1), (119138040,23997597952954,0), 
  (119750400,40868002028479,1), (122131919,24101630567327,1), (122880240,3579871749079,1), (122958000,68739818751229,1), (123832919,51943984481702,0), (124075919,44578282387952,0), 
  (124659000,45022258009354,0), (125533919,384069825452,0), (125874000,50767505642479,0), (127234919,28226423739827,0), (128935919,56068777654202,1), (129178919,48703075560452,1), 
  (129684240,67514165922829,0), (130977000,59017091987479,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 73239334052002, [
  (4510199,112608109055501,1), (4762919,89314466132951,0), (18383760,101125477787452,1), (20873819,54603811654451,0), (21058380,84490314017227,1), (26603759,123060126981851,1), 
  (27473699,96230253811751,0), (44566319,77740781760701,1), (72530759,90304416494351,0), (73400699,63474543324251,1), (73653419,40180900401701,1), (89764319,5470245923201,0), 
  (90493319,44985071273201,0), (95887919,110397705184826,0), (99521460,44239727240827,1), (100835280,23006632257727,1), (113456819,28607216029451,0), (116144280,43205987058352,1), 
  (118457759,57548706006851,0), (119580419,7425189914201,1), (120566880,26621892155977,0), (135807959,39569460472601,0), (139107780,10450276570852,1), (140855760,10501345438702,0), 
  (141421259,41170850763101,0), (150198419,27624544714826,0), (151476599,108677423797001,1), (157366800,91511474563627,1), (163806300,74986305278002,1), (178012199,58925139089876,0), 
  (190026000,75752338295752,0), (196125419,120978319604201,1), (197403599,75921713309501,1), (204698459,116545380118226,0), (212989500,42996627808252,0), (216039960,106900188228952,1), 
  (219088919,104600464360451,0), (221993460,79725080268952,0), (223939199,26169428602376,1), (238616280,78691340086477,0), (244944000,18100554731377,1), (256875300,33643052702377,1), 
  (257108699,58561186751126,0), (260265960,67168724582077,1), (261579780,45935629598977,1), (265015919,71844753872951,1), (276888780,66134984399602,1), (279838800,887342214877,0), 
  (281311380,49550889497227,1), (286278300,110471658306127,0), (301587300,4561527729877,1), (303035699,25805476263626,1), (316909260,53629697580577,0), (324550800,97915302619252,0), 
  (338511960,16276055880202,0), (348092759,19879638946226,0), (348486419,56350782880451,1), (349215419,95865608230451,0), (366055319,100669779101951,1), (371926199,102781395909251,0), 
  (372178919,79487752986701,1), (376397280,8266562538352,0), (382725000,73785262560127,0), (388289819,44777098508201,0), (394019759,113233413835601,1), (395142419,63109897742951,1), 
  (395482500,69599810664502,1), (398046960,122853432410827,0), (399360780,101620337427727,0), (403783380,85036242525352,0), (405688500,41029552072627,0), (411982319,67914068614451,1), 
  (416983259,96855558591851,1), (419092380,105235597325977,0), (424059300,40046880758002,0), (430610699,4878216785501,0), (439381260,89115050608702,0), (447022800,7291170270502,1), 
  (448723919,66931397299826,0), (457180319,121753018153826,1), (460983960,51761408908327,1), (473242500,8057203288252,0), (476537699,98231991674876,1), (494991000,11731388803252,0), 
  (503223959,29742747326351,0), (517614419,17797831568576,1), (517954500,105085163692627,1), (518892599,98850710650751,0), (520518960,32229300062077,0), (526187459,13364892082601,1), 
  (528160500,76514905100752,1), (537141780,31195559879602,1), (540091800,92057403071752,0), (541564380,14611464977227,1), (543469500,96714259901377,0), (545428199,49098425943626,0), 
  (564527880,107965239866602,1), (572114459,106718666971976,0), (587783099,49717144919501,0), (598764960,107446116737077,0), (621728460,74690406249577,1), (633987000,30986200629502,1), 
  (640426500,14461031343877,1), (646618259,59186491531226,1), (647488199,32356618361126,1), (647740919,9062975438576,1), (658299960,87914007890827,0), (659613780,66680912907727,1), 
  (669581759,42808636287476,1), (669975419,79279780221701,1), (678699000,1904675657002,0), (686815319,84083951093201,0), (687544319,123598776443201,1), (693415199,125710393250501,1), 
  (699634260,54175626088702,0), (709895459,8451535509476,1), (721236960,16821984388327,1), (724285919,122616105128576,1), (725564099,77559498833876,0), (739594919,69661039840451,1), 
  (752099699,27807214126751,1), (755822459,101805310398851,1), (756459000,66471553657627,0), (759509460,4265628701452,1), (761435759,103406700689351,1), (770212919,89860394641076,0), 
  (778207500,70145739172627,1), (788413500,41575480580752,0), (793176419,73482539397326,1), (794454599,28425933102626,0), (800344800,57117978551752,0), (801171000,37390028685127,1), 
  (801749459,69049599911351,0), (820358280,89609910248977,1), (822106260,89660979116827,0), (823308300,24362268064252,0), (824712959,52671744667601,0), (831196199,27443261788001,1), 
  (839103419,40726828909826,0), (843953699,88405278528626,0), (860378760,77104623429952,0), (871252319,118685419870076,1), (881981460,39750981729577,0), (917179319,85929709382576,1), 
  (926194500,97260188409502,0), (938952000,93074736513877,0), (942830280,125095263277102,1), (946266419,48369828023576,1), (949158000,64504477922002,1), (962561880,2601037798477,1), 
  (967528800,63521806607377,0), (968500919,118586632806701,0), (991070759,65737633628726,0), (992193419,15614117536076,0), (1005801300,50965450920502,1), (1015156919,125345747669201,1), 
  (1016712000,31532129137627,0), (1019762460,95435689558327,1), (1031384459,31380532850726,1), (1038460500,35206314652627,1), (1041024960,88459936398952,0), (1045774919,19435617092951,0), 
  (1047053099,100488496175126,0), (1048666500,6636056060752,1), (1050625199,67114066711751,0), (1054984500,18975773450752,0), (1061424000,2450604165127,0), (1065302280,34471130928352,0), 
  (1070016599,84110640931376,1), (1073588699,50736211468001,0), (1077311459,124734307740101,1), (1086939000,120189185750752,1), (1096552199,34358356224251,1), (1105322760,21965844109327,1), 
  (1119515699,17980500980501,1), (1123238459,91978597252601,1), (1128273300,86450803948627,1), (1142234460,4811557209577,0), (1146201959,75600742008851,1), (1161870599,18599219956376,0), 
  (1183896000,37935957193252,1), (1186447500,62320763889502,0), (1198864919,120432391096076,0), (1199205000,58135311993877,0), (1201769460,111388933740202,1), (1203083280,90155838757102,1), 
  (1206033300,24908196572377,0), (1207505880,73571743854727,0), (1222168500,25379601506377,1), (1244791919,87676680608576,0), (1260902819,52966026130076,0), (1266054300,16026026400502,1), 
  (1267026419,31784000014826,1), (1280015460,60496265038327,1), (1283866319,36588170886326,0), (1289596259,105044486213726,1), (1289989919,15406144771076,0), (1302978960,27740554550827,1), 
  (1303223699,13067144407376,0), (1307558819,59725140992576,1), (1313682419,38543114877326,1), (1325555280,125641191785227,0), (1335523259,72288775726226,1), (1340864280,19731061208977,1), 
  (1344300419,58742469677951,1), (1344640500,60864954534502,1), (1345286880,3146966306602,0), (1345578599,13685863383251,1), (1347192000,85249761230752,1), (1347204960,114118576280827,0), 
  (1352873459,54309530191976,1), (1358880419,92382064416701,0), (1365575760,113135904966202,1), (1367263919,42364614434201,1), (1368250380,96500741195977,0), (1372114199,90043064053001,1), 
  (1382086800,68036548714252,1), (1390227419,25986759190451,1), (1398800459,21553819704476,0), (1413190919,9608903946701,0), (1414469099,90661783028876,1), (1425450960,63225907578952,1), 
  (1437709500,19521701958877,1), (1444727459,114907594593851,1), (1446713460,56250154419577,1), (1469664000,120735114258877,0), (1483067880,58831674135352,0), (1484985960,43693798732702,0), 
  (1491266819,54811784419451,1), (1497137699,56923401226751,1), (1503356760,42711127418077,0), (1514230319,38433929175701,1), (1520101199,40545545983001,0), (1526320260,9955416930577,1), 
  (1542588419,87468707843576,0), (1543317419,874047816701,0), (1549270800,74440376769877,0), (1560181500,55007054987002,0), (1566028199,7789835495501,1), (1584494460,111934862248327,0), 
  (1589244419,94227822706076,1), (1596898919,4695547373576,1), (1607445000,50310336710752,0), (1611478919,38335142112326,0), (1619862419,114427177506701,1), (1620202500,46124884815127,0), 
  (1624080780,78145411578352,1), (1630408500,17554626223252,0), (1642825919,98049322262951,1), (1643812380,81760671476602,1), (1651282319,26761457740076,0), (1667067599,36614860724501,0), 
  (1693603199,112972061394251,1), (1697325959,60860672289476,1), (1701012960,48485837859577,0), (1729917000,85795689738877,1), (1752880500,53039979251377,0), (1763609760,7771702898077,0), 
  (1765638000,48854527355752,1), (1768189500,73239334052002,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 112572154581364, [
  (4495619,116614307277707,1), (7756560,17660663682139,1), (13301939,21489644294357,0), (15921360,116874071225389,1), (20071919,81012836122457,0), (45927000,71627516471989,0), 
  (53241419,69730313621207,1), (53683560,102825510949639,0), (76647060,19298449206514,0), (88962419,18776986196207,0), (91854000,30682878362614,1), (96616919,25874056801832,0), 
  (107163000,59071160785114,1), (107775360,34984795006639,1), (114477419,397393089332,1), (122131919,7494463694957,1), (129786419,14591534300582,0), (130738860,77567218640389,0), 
  (137781000,115847725630114,1), (140988600,55738397225989,1), (142287959,77160256191257,0), (142519500,58577225468239,0), (153090000,18126522675739,0), (158737439,30224500424357,0), 
  (160744500,32320663886989,0), (166391939,37321571029982,0), (171470520,47806662590164,0), (173161919,96844762858082,0), (176053500,60708946309489,0), (180816419,103941833463707,1), 
  (183708000,74903087520739,0), (186915600,14793759116614,1), (191022419,71368099145582,1), (198676919,78465169751207,1), (199017000,103291369943239,0), (206331419,85562240356832,0), 
  (206671500,117485511154489,1), (214428060,22574020255264,1), (217397520,6862024480789,1), (222592860,121787427798514,1), (229635000,33958449411364,0), (241785119,84404525298332,0), 
  (249706919,41705983537457,1), (252598500,76540873045114,1), (265015919,55900124748707,0), (266376600,102090327225364,1), (267907500,104929155467614,1), (268519860,80842789689139,0), 
  (277102620,117576325928539,1), (290871000,21402093724489,0), (295377959,92992182926882,0), (298525500,35596234935739,1), (303032459,100089253532507,1), (303264000,104435220150739,1), 
  (309251520,51082233638914,1), (310675619,22168675372082,0), (313834500,63984517358239,1), (319481939,53153497765607,1), (323029620,76631687819164,1), (326251919,112676689593707,1), 
  (336798000,106566940991989,0), (341560919,761345428082,0), (344452500,120761082203239,1), (349191000,63490582041364,0), (371922959,37853403606257,0), (378142020,52720019163289,1), 
  (390379500,79816444093864,0), (393587100,19707115689739,1), (395118000,22545943931989,1), (403681439,5111789050607,0), (404157600,105365898274114,0), (410184119,114430593245207,0), 
  (414107759,20917488109757,1), (418105919,71732051484332,0), (418310039,88735904750732,0), (424069020,11775381053914,1), (435966419,46255387771832,1), (443620919,53352458377457,1), 
  (448467959,108824109662507,1), (456122459,115921180268132,0), (479074619,52194743318957,0), (480226439,76082495106857,0), (482753520,78560635214539,1), (483774120,122489682501664,1), 
  (484687919,15362766637457,1), (486729119,59291813924582,0), (486996419,9496201558082,0), (494650919,16593272163707,1), (496011600,23476622055364,0), (498307259,98985264771632,1), 
  (512511419,117226093828082,1), (518975100,66059045689114,0), (520165919,124323164433707,0), (528680520,37615997105164,1), (540321959,67879471553132,0), (547976459,74976542158757,0), 
  (555619619,123165449375207,1), (559543259,29652344239757,1), (561850020,15050952102664,1), (563541419,80466907614332,0), (564902100,25114407579739,1), (567197759,36749414845382,1), 
  (571195919,87563978219957,0), (574607520,122780844372664,0), (575628120,40600406282914,1), (579054539,111664902091982,0), (596710919,69184385113082,1), (597571020,39253782629539,0), 
  (598591620,83182829916664,0), (607777020,100215799370164,1), (609212459,5643621626882,1), (624521459,19837762838132,1), (643742759,107720120901632,1), (647740919,32425198899332,0), 
  (647945039,49429052165732,1), (651397259,114817191507257,1), (655599539,56526122771357,0), (656756100,69334616737864,0), (666461520,40891568153914,1), (667482120,84820615441039,1), 
  (681862860,90669502835389,1), (689425020,83473991787664,0), (693411959,83711398288757,1), (727789860,49724864726014,1), (732144539,1387343450732,1), (735352020,42529353678289,0), 
  (739799039,8484414056357,1), (742588560,119203366193389,0), (788515560,78258728084014,1), (796680360,51362650250389,0), (796832759,123552047637257,0), (798522419,54123690714332,0), 
  (801035039,65260978901357,0), (804487259,4539632866007,0), (808689539,72358049506982,0), (812141759,11636703471632,1), (819643860,93945073884139,0), (827206020,86749562836414,0), 
  (834254759,88188012055382,0), (834442560,37314089974639,1), (842607360,10418012141014,1), (875067419,125094396770582,0), (877580039,10122199580732,0), (881032259,75510338922257,0), 
  (888534360,95582859408514,1), (888686759,82607409527882,0), (892889039,24316340791982,0), (900315000,76592866236364,1), (903333060,38951875499014,0), (910799759,33049232734757,0), 
  (926296560,81534299132764,1), (933849000,78724587077614,0), (934461360,54638221299139,0), (951612419,69955617449957,0), (957577259,20371559601632,0), (959266919,77052688055582,0), 
  (965231759,27468630207257,0), (969434039,95287046848232,0), (977088539,102384117453857,0), (979776000,37779948968239,1), (1010394000,94556513813239,0), (1012095119,118026788973332,0), 
  (1018150560,125754508290889,0), (1019749619,125123859578957,0), (1021120020,110042512516414,1), (1025703000,122944796235739,1), (1035811919,21913908734957,0), (1038324539,33051196921982,0), 
  (1041114060,42227446547764,0), (1045979039,40148267527607,0), (1053633539,47245338133232,0), (1072242360,57913792347889,1), (1079198759,63075300681632,1), (1087041060,1282808438389,1), 
  (1088640119,62888009652707,1), (1106986500,81506222809489,0), (1112356919,92884614791207,0), (1112974020,28153236297664,1), (1116026100,38216691774739,1), (1118321759,43300556942882,0), 
  (1120011419,99981685396832,1), (1140434759,119851865526632,0), (1152913500,40561584700114,0), (1155743759,7936521361007,1), (1158901020,113318083565164,0), (1161953100,123381539042239,0), 
  (1163484000,110881907614,0), (1171138500,14305023118864,1), (1175877000,83144008333864,0), (1178895060,45503017596514,1), (1180494119,21943371543332,1), (1186447500,42693305541364,0), 
  (1194102000,56887446752614,0), (1198840500,125726431967614,0), (1199069039,55980194263232,0), (1204210919,51939976681832,0), (1206723539,63077264868857,1), (1207880100,82436900932864,0), 
  (1209411000,85275729175114,0), (1216979759,64713086206007,0), (1217065500,99469870386364,0), (1224634259,71810156811632,0), (1230843600,125019324566614,1), (1240029000,15942808643239,1), 
  (1241730119,78719936388332,0), (1243236600,81942965615989,0), (1249384619,85817006993957,1), (1250755020,31428807346414,0), (1266200100,124525389249739,0), (1289163600,40998327506614,1), 
  (1306912439,85909208253107,0), (1308833759,23768448096632,0), (1308919500,17580594167614,1), (1312127100,83580751140364,0), (1316488259,30865518702257,0), (1319645520,33066592870789,1), 
  (1324228500,45968876590114,0), (1333423620,58616047051039,1), (1339197419,943321597457,0), (1355366520,57269423397664,0), (1368624600,2185410238489,1), (1370155500,5024238480739,0), 
  (1410129119,108746004335207,0), (1415742419,71914027653707,0), (1417783619,115843074940832,0), (1425277620,102836256209164,0), (1447220520,101489632555789,1), (1448241120,19309194466039,1), 
  (1469578259,46697445437882,0), (1494328619,60704295620207,1), (1495835100,45911684079739,0), (1536547439,46602355668107,1), (1539074520,19600356337039,0), (1540095120,63529403624164,1), 
  (1546123259,117668151494132,1), (1563219119,124577931070832,0), (1570873619,5565516299582,0), (1585001520,104765203604539,0), (1586022120,22584765514789,1), (1600402860,28433652909139,0), 
  (1613092439,117573061724357,0), (1627516919,58083838781207,0), (1628401439,5657717558732,1), (1630928520,63820565495164,1), (1631949120,107749612782289,1), (1653031919,39704245674332,0), 
  (1673187959,109370038170632,1), (1692256860,72653862067264,1), (1696140119,45643601221457,1), (1697291939,69531353009357,1), (1699213259,7390592852882,1), (1704061919,2945059460582,0), 
  (1704946439,76628423614982,0), (1711716419,10042130066207,1), (1737231419,117772022336207,0), (1738183860,31709223957889,1), (1745746020,24513712910164,0), (1761147360,74291647591639,0), 
  (1766182439,7295503083107,0), (1768189500,112572154581364,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 106394075803817, [
  (850500,123560494448192,0), (1296000,90515932898192,1), (15309000,37061155271942,0), (30618000,93837720116942,0), (31468500,111004138761317,0), (35721000,70726746606317,1), 
  (36411239,95535281937496,1), (45927000,24504799585067,0), (51030000,1393826074442,1), (61236000,81281364430067,1), (66339000,58170390919442,0), (76545000,11948443898192,1), 
  (79786739,91895758549996,0), (82338239,54590643828121,0), (136809000,93326453736317,0), (174192239,98810852986246,1), (182449379,77050315963021,1), (186259500,82555197615692,1), 
  (187839000,114435689383817,0), (215622000,2621443090067,1), (228376379,36105677853646,1), (232186500,665921396942,1), (243082739,100448638510621,1), (255595500,52786207114442,1), 
  (256860839,50332401464746,1), (262804500,114219051086942,1), (265015919,90596622011296,1), (270904500,109562771959442,1), (274303379,121270525121146,1), (278113500,44886130555067,1), 
  (286213500,40229851427567,0), (290871000,50163439466942,1), (306180000,106940004311942,0), (310942919,49651983901921,0), (311283000,83829030801317,0), (316831500,27673495740692,1), 
  (326592000,14496110269442,1), (336798000,94383648625067,1), (338094000,78505505719442,1), (341901000,71272675114442,0), (343193879,122908310645521,0), (348714839,94552610622871,0), 
  (356869919,8707345792546,1), (366157379,39381248902396,1), (371678339,11025548879746,1), (372178919,37095628215046,0), (387828000,115492884272567,0), (398034000,69270937251317,1), 
  (402796919,93872193060046,1), (403137000,46159963740692,0), (413343000,126047502096317,1), (418105919,122260475482546,1), (425760419,10345131316921,1), (427680000,37095817399442,0), 
  (441069419,38733413739421,1), (442989000,93872382244442,1), (448723919,52927554950671,0), (450867179,11502499754146,1), (458011379,83601458060521,0), (463532339,55245758037871,0), 
  (464032919,81315837373171,0), (471687419,95509978584421,1), (480974879,74396317396,0), (491734919,108664255970671,1), (494650919,11982916841296,0), (504225000,68759670870692,0), 
  (509459339,14301119928496,1), (517614419,54565340475046,1), (524637000,102425262205067,0), (526901879,85239243584896,0), (531392519,4449103429171,1), (532923419,82953622897546,0), 
  (542721179,55722708912271,0), (546466500,122665056154442,1), (555386339,99465967195996,1), (555886919,125536046531296,1), (563541419,13620702365671,0), (577084500,110108700467567,0), 
  (578850419,42008984788171,0), (584983739,19833195477496,1), (588648179,14778070802896,0), (601813919,84591408421921,1), (607702500,97552344780692,1), (609468419,98785549633171,0), 
  (611611679,57360494436646,0), (613656000,91607789914442,0), (618755879,3349967366146,0), (623011500,28219424248817,1), (628965000,22274869382567,0), (630910739,104998042744996,1), 
  (634575179,99942918070396,0), (638320500,84995989093817,1), (642978000,94929577133192,1), (648081000,71818603622567,0), (655395419,57840911523796,1), (658287000,25596656601317,1), 
  (669173519,7724674477921,1), (673596000,82373221446317,1), (674892000,66495078540692,0), (676837739,64053404635621,0), (678699000,59262247935692,0), (688905000,13040300914442,0), 
  (690201000,123271643385692,1), (694008000,116038812780692,1), (697855500,25550440431317,0), (698406419,113577612543796,1), (699801239,106635828269371,1), (704214000,69816865759442,1), 
  (713164500,82327005276317,0), (719523000,483945227567,0), (726429179,18053641851646,0), (744333419,72632974434421,1), (749392679,60636065485396,1), (761027519,51944883636046,0), 
  (767296919,115215398068171,1), (768691739,108273613793746,1), (783991019,94527307269796,1), (790260419,31688336325046,0), (791655239,24746552050621,1), (819882000,8369579233817,1), 
  (829918019,53582669160421,1), (834656519,38348664124171,1), (835191000,65146144078817,1), (837582239,109911399318121,0), (841246679,104856274643521,0), (846126000,33638270181317,1), 
  (857620019,80931087757921,1), (861435000,90414835026317,1), (863097239,115188708229996,1), (876744000,21081914494442,1), (880583519,123513511391671,0), (883264500,110654628975692,1), 
  (887173679,63911636534146,0), (903547019,39986449648546,1), (909024239,74244070120621,0), (913882500,98098273288817,0), (921772019,97802878318546,0), (929191500,28765352756942,0), 
  (929436239,28022123099371,1), (959809500,16208997070067,1), (968729339,109292680342246,1), (979776000,82919149954442,0), (984879000,59808176443817,0), (995085000,13586229422567,0), 
  (1000878239,118464279278746,1), (1005291000,93473767778192,1), (1014656339,68348042232871,0), (1020600000,24140847246317,0), (1025703000,1029873735692,0), (1030806000,104028385601942,0), 
  (1046115000,34695465070067,0), (1049962500,70316578097567,1), (1051218000,11584491559442,1), (1064826000,34028219115692,1), (1069768739,120102064803121,0), (1079284500,73638365316317,1), 
  (1080135000,90804783960692,1), (1080580500,57760222410692,1), (1087255019,2317382587921,1), (1094593500,4305444784442,1), (1095444000,21471863428817,1), (1109902500,61082009629442,1), 
  (1115695739,79157426693746,0), (1126062000,8915507741942,0), (1156680000,122468637431942,0), (1167615000,90960763534442,0), (1175400839,114206036915371,1), (1182924000,21627843002567,0), 
  (1198233000,78404407847567,0), (1198864919,56749054507546,1), (1215806879,101617098828646,1), (1231402500,117347308093817,1), (1244791919,15804416398171,1), (1246711500,48014387561942,1), 
  (1253476739,82432997742496,0), (1261733879,60672460719271,0), (1265989500,16754925578192,1), (1267254839,32316760696621,0), (1275409919,72580981243171,0), (1275750000,3577540106942,1), 
  (1284697379,103254884353021,1), (1290218339,74899184330371,0), (1290718919,100969263665671,1), (1291059000,60354104951942,0), (1299403739,41488359633121,0), (1300516679,73738349680396,0), 
  (1311471000,94019696286317,0), (1342089000,81463340599442,0), (1346443679,32793711571021,0), (1356142500,70862506605692,1), (1357398000,12130420067567,1), (1359108839,76536969854746,0), 
  (1372707000,68906984912567,1), (1381042019,66684953355421,1), (1385464500,74184293824442,0), (1386760500,58306150918817,1), (1403325000,56350629225692,1), (1415334179,34431497095396,1), 
  (1417378500,45749795231942,1), (1422478379,106530455401771,1), (1426969019,25740315246046,1), (1428499919,104244834714421,1), (1431391500,118404502982567,1), (1432242000,9461436250067,1), 
  (1436154419,118438975925671,1), (1438297679,77013920729146,1), (1447996500,33193439545067,0), (1451463419,20717772971296,1), (1457596739,124651469037496,1), (1458486000,34730127197567,0), 
  (1459117919,34911914182546,1), (1461261179,119596344362896,0), (1462009500,105848147295692,0), (1463305500,89970004390067,0), (1472896019,110905162513546,1), (1474426919,63300196605046,0), 
  (1478169000,53681645408192,0), (1482081419,77494337816296,1), (1493923500,77413648703192,1), (1495859519,27378100770421,1), (1500598019,12144095734171,0), (1502128919,90648615202546,0), 
  (1505044919,120076761450046,0), (1507188179,78651706253521,1), (1546525019,97308943001671,0), (1549450739,42762192818746,0), (1553115179,37707068144146,1), (1573935419,121714546974421,0), 
  (1589244419,23993344020046,0), (1598818500,92780525228192,1), (1614127500,23447604696317,1), (1632960000,25232704262567,0), (1633640519,30653671819171,1), (1635171419,109158191287546,1), 
  (1641304739,86982401976871,1), (1648269000,82009269107567,0), (1662873419,10397124508171,1), (1663578000,12676348575692,1), (1677631500,2075514581942,0), (1678887000,69452913420692,0), 
  (1687231739,46037763867496,1), (1690896179,40982639192896,0), (1706953500,5397301800692,1), (1707804000,22563720445067,1), (1708249500,115628644271942,1), (1708800419,95561971775671,0), 
  (1712746739,51315072779371,0), (1723558500,46295723740067,1), (1724814000,113673122578817,0), (1733158739,5093125758121,0), (1738867500,103072288585067,0), (1752880500,49617510958817,1), 
  (1753196519,102222299574796,1), (1753731000,66783929603192,1), (1754727419,54617333666296,1), (1768189500,106394075803817,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 169595000926058, [
  (1630800,4158058255058,1), (5103000,181969380443558,1), (5896919,178262484250204,0), (6463800,42345131554433,1), (7938000,30039498589808,1), (8872319,192457010596204,1), 
  (10573319,194519407182454,0), (10684199,150894372429154,1), (12201959,144617921273179,0), (12272760,174299665815983,0), (13608000,202593346306058,0), (13708199,22223740964779,0), 
  (14968800,62969097416933,0), (15238800,37156403635058,1), (16443000,50663464452308,0), (19988759,69363361392679,1), (22097880,47436959570708,0), (23196960,211376973333233,1), 
  (23473919,40769378500204,1), (25218000,45474736532933,0), (27583319,215143373044954,1), (29211959,165241887135679,0), (29395199,173580734877904,0), (31701960,232000939195733,0), 
  (32248800,78404335360058,1), (37081800,116591408659433,1), (38242919,5741372987704,0), (38556000,104285775694808,0), (40206960,14418099346358,0), (41617919,221572812561454,0), 
  (42625199,57284482931029,1), (46405199,194204700740404,1), (47922959,187928249584429,1), (47968319,213391972769329,1), (48408599,207220714751404,0), (52715880,121683236675708,0), 
  (53774280,39554021507708,1), (53814960,47416444726358,0), (55709759,112673689703929,0), (58627919,3989972712079,1), (59194919,84079706811454,1), (62279280,60177987370208,0), 
  (62319960,68040410588858,0), (64932959,208552215446929,0), (65915759,125048069221429,0), (73510319,32621275161829,0), (73963919,49051701298954,1), (75322199,229265442706654,1), 
  (75637919,24613938574579,0), (75887280,93176332750208,1), (76204919,104703672673954,0), (76645199,98532414656029,1), (78346199,100594811242279,1), (81648000,129378267494183,0), 
  (82126199,237515029051654,1), (84392280,113800298612708,0), (84483000,215655191352308,0), (84626759,147734431670179,0), (87456960,23125996043858,1), (88155000,198092083915433,1), 
  (90858960,31375582388858,0), (92674919,71738063747704,1), (93849959,5406151701304,1), (94335599,24698616868279,1), (94915919,127390035122704,0), (95356199,121218777104779,1), 
  (97322760,142332518729108,0), (100724760,150582105074108,0), (101493000,18696317365433,0), (101636759,168358397532679,1), (101763000,231090429295433,1), (103690800,13438842893183,0), 
  (104466960,64373927768858,1), (104554919,59674680540829,0), (105827760,162956484591608,1), (106596000,31070696882933,1), (108523800,51625916192558,0), (109998000,39320283227933,0), 
  (110859959,26030117563804,0), (114332760,183580450454108,1), (117298800,46437188273183,1), (119890919,104736409127704,1), (120771000,224248510461683,1), (122131800,84624261572558,1), 
  (128053199,54992931168529,0), (128935919,168637966847704,1), (129260880,69092123726333,0), (130056599,68008945179529,1), (130069919,90610629334579,0), (130359960,233032137488858,1), 
  (131077199,164529105416029,1), (136445760,237202761696608,0), (137765880,89716089588833,0), (138864960,15449297639483,0), (145063199,75616897031029,0), (146270880,110340055451333,0), 
  (146580959,69340445875054,1), (147066599,88632911042029,1), (147079919,111234595197079,0), (147369960,36073263501983,1), (147646919,191324329296454,1), (152432280,40585219800833,1), 
  (152472960,48447643019483,1), (154775880,130964021313833,0), (155874960,56697229364483,1), (159878880,143338400831333,1), (160937280,61209185663333,0), (161962319,139865897646829,0), 
  (163590959,89964411737554,0), (163636319,115428134922454,1), (164656919,211948295158954,1), (165291959,92026808323804,1), (167403960,216991275151358,0), (169442280,81833151525833,0), 
  (174545280,94207531043333,0), (175203000,118035086269808,0), (175908960,237615241013858,0), (177947280,102457117388333,0), (178038000,204312010127933,1), (180673319,162552260095579,0), 
  (181011960,11782814819483,1), (181710000,186748902691058,0), (182301959,112650774186304,1), (182787599,131943239353279,0), (182800919,154544923508329,1), (183050280,114831496905833,0), 
  (183284759,29146627960804,1), (183708000,138659052132308,1), (186543000,224935975990433,0), (186813000,199123282208558,1), (190877760,130989337504733,0), (192213000,159283017994808,0), 
  (193006919,166919303025829,1), (193573919,8802231413329,1), (194014199,2630973395404,0), (195318000,219747248071058,1), (197316000,171657397512308,1), (199357319,158738463233704,0), 
  (199382760,151613303367233,1), (199495199,141613587791029,0), (199797599,152567205215779,1), (200151000,19727515658558,0), (200377919,17051817758329,1), (201498599,154629601802029,1), 
  (202348800,14470041186308,1), (204485760,163987682884733,1), (205821000,192281363374808,1), (208342919,211981031612704,0), (210583919,29426197275829,0), (211717919,189605665474579,0), 
  (212725199,25317335844154,0), (212990760,184611648747233,1), (214326000,212905329237308,1), (216367319,179362429096204,1), (216505199,162237553653529,1), (218068319,181424825682454,1), 
  (220789800,85655459865683,1), (221495760,205235614609733,1), (222815880,57748942501958,0), (224191800,93905046210683,0), (225809759,80706542617054,0), (228228959,168335482015054,1), 
  (228714599,187627947182029,0), (229294800,106279425728183,0), (230769000,93973792763558,1), (232419960,4106116415108,0), (232966800,88716318291308,1), (235078319,202048791544954,0), 
  (235518599,195877533527029,1), (236423880,90747287881958,1), (237522960,16480495932608,0), (244063919,17084554212079,0), (246027960,37104461795108,1), (246304919,72736525587079,0), 
  (250414319,8903714419954,1), (254726759,115767284583304,1), (259595280,62240383956458,0), (261073919,37708520074579,0), (262997280,70489970301458,0), (263314919,93360491449579,0), 
  (263949959,211645810326304,0), (264448919,15333153936454,1), (265015919,95422888035829,0), (270799319,7152314144329,1), (274566960,439633595108,0), (276605280,103488315681458,1), 
  (279669960,12814013112608,1), (279784919,60394882523329,0), (281143199,2401818219154,0), (281458919,35957119798954,0), (282366000,139690250425433,0), (282466199,109875595880404,0), 
  (283071960,21063599457608,0), (285110280,124112281543958,1), (285201000,225967174283558,1), (287809319,27776280006829,1), (288746759,157015216308304,0), (292937760,140270122142858,0), 
  (293976000,220778446364183,0), (296341319,64588422248704,1), (296679960,54061944837608,1), (296794919,81018848385829,0), (298468919,56581085661454,1), (298809000,20758713951683,1), 
  (299035919,136670819760829,1), (299376000,180938182150433,0), (299476199,130499561742904,1), (299670959,16749332925679,1), (300736800,41313933261308,1), (302211000,29008300296683,0), 
  (302481000,3195606514808,0), (304408800,23750825824433,1), (304479000,193312561667933,0), (307457759,179701578757054,0), (309241800,61937899123808,0), (312984000,213936527530433,0), 
  (315819000,62006645676683,1), (316680959,37373298788179,1), (316726319,62837021973079,0), (317746919,159357182209579,0), (327385919,91641827627704,1), (331077960,5137314708233,0), 
  (331354800,115560210366308,0), (333736319,83460987835579,0), (333874199,66336112392904,1), (341477759,220949510482054,1), (343586880,112402452037583,0), (346988880,120652038382583,0), 
  (350884199,86960078255404,0), (351111960,186055326357608,1), (352091880,133026417900083,1), (352401959,80683627099429,1), (352447319,106147350284329,0), (352900919,122577776421454,0), 
  (353908199,196496252502904,0), (359616960,206679292220108,0), (360188759,5429067218929,0), (361655280,71521168594583,0), (364114199,208870632020404,0), (366758280,83895548112083,1), 
  (369101880,174274349625083,1), (369595199,109646440704154,1), (369897599,120600058128904,1), (369910919,143201742283954,1), (370477919,223291476383329,1), (371598599,122662454715154,1), 
  (375921000,128347069201058,0), (377198759,26053033081429,0), (378756000,214623993059183,1), (380683919,235665855900829,0), (384426000,148971035063558,1), (386421959,121931558824429,0), 
  (386605199,130270406566654,0), (387487919,5708636533954,0), (387531000,209435265139808,0), (388122959,123993955410679,0), (388608599,143286420577654,0), (389529000,161345414581058,0), 
  (392273280,145767445699583,1), (392931000,169595000926058,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1493788581594656, [
  (3680640,1284806917603556,0), (17628840,1194886426443056,1), (30618000,1400980735213406,1), (34298640,1191999071222306,1), (44362199,773229064012078,1), (61236000,1308172888832156,0), 
  (76642200,1724276131512281,1), (79402799,172246698778828,0), (91854000,1215365042450906,1), (95534640,1006383378459806,1), (107260200,1631468285131031,0), (122472000,1122557196069656,1), 
  (153090000,1029749349688406,0), (193914000,191385137377781,1), (224532000,98577290996531,0), (238674719,927242948511553,1), (239513879,470202115687978,0), (257884679,1299904262336353,0), 
  (265015919,710367216063178,0), (302450879,493919676429853,0), (326251919,617559369681928,1), (363686879,401111830048603,1), (380356679,1114288569573853,1), (387487919,524751523300678,0), 
  (407423520,373164772489856,1), (424922879,308303983667353,0), (438041520,280356926108606,1), (448723919,431943676919428,0), (456901679,2070209387300728,1), (457326000,1570833825495281,1), 
  (487944000,1478025979114031,1), (499277520,94741233346106,0), (499753919,1783844639206303,0), (509959919,339135830538178,1), (518562000,1385218132732781,0), (538134840,1761014289368681,1), 
  (547394879,122688290904853,1), (554804640,1758126934147931,0), (571195919,246327984156928,0), (586708920,210854161151981,0), (599370840,1575398596606181,0), (616040640,1572511241385431,0), 
  (617326920,118046314770731,1), (622225919,1598228946443803,0), (629988840,1482590750224931,0), (647740919,1202248801883803,1), (660606840,1389782903843681,1), (673596000,1595877212614031,0), 
  (677276640,1386895548622931,0), (683461919,1505421100062553,0), (689002200,2011980455294156,1), (702649199,847475341117078,0), (707894640,1294087702241681,0), (708976919,1109440955502553,1), 
  (724904640,766114176161681,1), (727347719,1939143102150928,1), (738512640,1201279855860431,1), (763885199,754667494735828,0), (786140640,580498483399181,1), (791839919,660575069909428,0), 
  (796068000,1224645827089031,1), (807647879,800185569487978,1), (816758640,487690637017931,1), (826686000,1131837980707781,1), (831448919,923825262740053,0), (877994640,302074944255431,0), 
  (886357199,569051801973328,0), (911055719,1660719563007178,1), (962902199,1524972619700203,0), (982633799,2019122841765703,1), (990856919,1430880194873803,1), (997942799,923990254466953,0), 
  (1019783520,660869096271731,0), (1020272879,358832700030478,0), (1043869799,1926314995384453,1), (1076596920,869789870458856,1), (1080669719,723065686472803,0), (1081019520,475253403509231,0), 
  (1100304000,1765730302895906,0), (1107214920,776982024077606,0), (1111637520,382445557127981,1), (1130922000,1672922456514656,1), (1137832920,684174177696356,1), (1141905719,630257840091553,1), 
  (1142255520,289637710746731,1), (1142744879,173217007267978,1), (1146610199,1246549080556453,1), (1150494840,2048718613150556,1), (1161540000,1580114610133406,0), (1181650799,645566715323203,1), 
  (1199068920,498558484933856,0), (1203491520,104022017984231,1), (1203980879,80409160886728,1), (1228400640,1860215565167306,1), (1242886799,552758868941953,0), (1250235000,1277236940038406,0), 
  (1260304920,312942792171356,0), (1269082199,1060933387793953,1), (1270744200,248631374050406,0), (1280853000,1184429093657156,1), (1285956000,1883581536395906,0), (1289636640,1674599872404806,1), 
  (1301362200,155823527669156,1), (1311471000,1091621247275906,1), (1316574000,1790773690014656,0), (1320254640,1581792026023556,0), (1326452879,2038654719531103,0), (1330318199,968125541412703,1), 
  (1337264640,1053818499943556,1), (1341761879,943522132232353,1), (1347192000,1697965843633406,1), (1365358799,367143176179453,0), (1367882640,961010653562306,0), (1377810000,1605157997252156,1), 
  (1381490640,1396176333261056,1), (1402997879,850714285851103,1), (1408428000,1512350150870906,1), (1423834200,1928453393551031,1), (1429118640,775394960799806,0), (1439046000,1419542304489656,0), 
  (1451293200,1811191416218531,1), (1465934879,874431846592978,0), (1481911200,1718383569837281,1), (1482604679,1587608586118228,0), (1512529200,1625575723456031,1), (1586692919,1208435991642553,1), 
  (1586705879,572290746707353,1), (1588406879,688816153830478,0), (1605076679,1401992893355728,1), (1612207919,812455847082553,0), (1647928919,1115628145261303,0), (1647941879,479482900326103,0), 
  (1662761520,855765573672356,0), (1682046000,2381221652156,0), (1693379520,762957727291106,1), (1709164919,1022820298880053,1), (1710878879,503200461067978,1), (1723997520,670149880909856,0), 
  (1727548679,1216377200593228,1), (1753050719,1456542300968428,0), (1754615520,577342034528606,0), (1772114879,410392614686728,0), (1801359000,1750556956582781,0), (1811428920,786262808715731,1), 
  (1814286719,1363734454587178,0), (1831977000,1657749110201531,1), (1833350879,317584768305478,0), (1846469520,298918495384856,0), (1846945919,1885933270225678,0), (1857151919,441224461557553,0), 
  (1862595000,1564941263820281,0), (1875522719,1270926608205928,1), (1903282920,507839269571981,1), (1918387919,348416615176303,1), (1927369199,1135179664898953,1), (1954449000,1286517724676531,1), 
  (1959552000,1985670167415281,0), (1962409799,534197299665703,1), (1985067000,1193709878295281,1), (1990170000,1892862321034031,1), (1993850640,1683880657042931,1), (2023645799,441389453284453,1), 
  (2030653919,1607509731081928,1), (2049841199,949563972136453,0), (2051406000,1707246628271531,1), (2063653200,2098895740000406,0), (2077795919,855471547310053,0), (2084881799,348581606903203,1), 
  (2091889919,1514701884700678,0), (2102714640,877483591819181,1), (2111077199,856756125755203,1), (2114961840,1269132703548056,1), (2135775719,1948423886789053,1), (2139031919,762663700928803,0), 
  (2145579840,1176324857166806,0), (2155507200,1820472200856656,0), (2172313199,763948279373953,1), (2197011719,1855616040407803,1), (2200267919,669855854547553,1), (2207353799,162965914140703,0), 
  (2216743200,1634856508094156,1), (2244992879,646537023812353,0), (2294785199,578332586611453,1), (2305389719,1010770010254678,1), (2305739520,1050662051072981,0), (2306228879,553729177431103,1), 
  (2319483719,1670000347645303,0), (2329825799,2121211472785078,0), (2362552920,1259582825260106,1), (2385835679,1290623477698228,1), (2397593520,772238511929231,0), (2428700879,368113484668603,0), 
  (2447071679,1197815631316978,0), (2454406920,981159286116356,1), (2458829520,586622819166731,0), (2474955000,1852645587602156,0), (2485024920,888351439735106,1), (2489447520,493814972785481,0), 
  (2536191000,1667029894839656,0), (2546260920,702735746972606,0), (2566809000,1574222048458406,0), (2653838640,1350803608363556,0), (2677131000,1273848717075281,1), (2684456640,1257995761982306,1), 
  (2688940919,1681756008186928,0), (2706631200,149930965994156,0), (2750176919,1588948161805678,0), (2768560679,1782505063518853,0), (2776310640,979572222838556,1), (2798485200,2015368678257281,0), 
  (2806928640,886764376457306,1), (2811412919,1496140315424428,1), (2813126879,976520477612353,0), (2819175840,1278413488186181,0), (2836927919,1100160170864428,1), (2878189200,1807803193255406,1), 
  (2880411840,1092797795423681,1), (2891032679,1596889370756353,1), (2898163919,1007352324483178,0), (2908807200,1714995346874156,1), (2935598879,790904784849853,1), (2952268679,1504081524375103,0), 
  (2959399919,914544478101928,1), (2977770719,1744246624750303,1), (2981026919,558486438890053,1), (2995120919,1217716776280678,1), (2996834879,698096938468603,0), (3010429919,122584188981928,1), 
  (3013504679,1411273677993853,1), (3020635919,821736631720678,0), (3056356919,1124908929899428,0), (3071665919,29776342600678,0), (3081871919,728928785339428,0), (3119306879,512481245706103,1), 
  (3143107919,636120938958178,1), (3147384719,806592748215928,1), (3148551000,1954734218621531,0), (3161478719,1465823085606553,0), (3208620719,713784901834678,1), (3213325199,1330076142299578,1), 
  (3240405000,1676310679477781,1), (3271023000,1583502833096531,0), (3274561199,1237268295918328,0), (3283950719,1280207392844053,1), (3335797199,1144460449537078,0), (3350727000,1375937348094656,1), 
  (3363751919,1050368024710678,1), (3397033199,1051652603155828,1), (3410845200,159211750632281,0), (3424987919,957560178329428,0), (3431535840,1566117811968056,0), (3432073799,450670237922578,1), 
  (3441463200,66403904251031,0), (3468873719,1391282180417803,0), (3486223919,864752331948178,0), (3492771840,1380502119205556,0), (3502699200,2024649462895406,1), (3509441640,1377614763984806,0), 
  (3530109719,1298474334036553,1), (3536379000,1493788581594656,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (265015919,1023262768065038,0), (269195519,173466986104913,0), (270873839,1464224764264763,0), (295225679,674429009466713,0), (295368239,1818750737441138,1), (295633919,930454921683788,1), 
  (299813519,80659139723663,1), (301491839,1371416917883513,1), (301757519,483121102126163,0), (303895919,497057010487538,1), (325843679,581621163085463,1), (326251919,837647075302538,0), 
  (329388239,286390073857388,0), (332375519,390313255744913,1), (336457919,806711126508788,1), (356604239,1633135044678638,1), (356869919,744839228921288,1), (360006239,193582227476138,0), 
  (362993519,297505409363663,0), (367075919,713903280127538,0), (387079679,396005470322963,1), (387222239,1540327198297388,1), (387487919,652031382540038,0), (390624239,100774381094888,1), 
  (395924879,940890648410213,0), (397693919,621095433746288,1), (418105919,559223536158788,1), (426542879,848082802028963,0), (448458239,1354711505534888,0), (451860239,2059019939739263,1), 
  (885812879,1599826357717088,0), (887581919,1280031143053163,1), (907585679,962133333248588,1), (907728239,2106455061223013,0), (911130239,666902244020513,1), (914117519,770825425908038,1), 
  (916430879,1507018511335838,0), (918199919,1187223296671913,0), (938346239,2013647214841763,1), (938611919,1125351399084413,1), (947048879,1414210664954588,1), (948817919,1094415450290663,0), 
  (968821679,776517640486088,0), (972366239,481286551258013,1), (975087839,1473505548902888,1), (977491919,599145641506913,0), (999439679,683709794104838,1), (999582239,1828031522079263,1), 
  (1004027519,89939924361788,0), (1005971519,492401886764288,1), (1008284879,1228594972192088,1), (1030057679,590901947723588,1), (1033602239,295670858495513,1), (1034645519,2140993329387413,0), 
  (1036323839,1287889856140388,1), (1040671919,815991911146913,0), (1061083919,754120013559413,1), (1064220239,202863012114263,0), (1067207519,306786194001788,1), (1069520879,1042979279429588,0), 
  (1071289919,723184064765663,0), (1091293679,405286254961088,1), (1091701919,661312167178163,1), (1094838239,110055165733013,1), (1550563679,1157029810649213,1), (1550971919,1413055722866288,1), 
  (1557095519,965721903308663,1), (1561177919,1382119774072538,0), (1581181679,1064221964267963,0), (1581589919,1320247876485038,1), (1584726239,768990875039888,1), (1587447839,1761209872684763,0), 
  (1611799679,971414117886713,1), (1612207919,1227440030103788,0), (1616387519,377644248143663,0), (1620469919,794042118907538,0), (1620644879,1516299295973963,0), (1622413919,1196504081310038,0), 
  (1642417679,878606271505463,1), (1642825919,1134632183722538,0), (1645962239,583375182277388,0), (1648683839,1575594179922263,1), (1648949519,687298364164913,0), (1651087919,701234272526288,0), 
  (1653031919,1103696234928788,1), (1673178239,1930120153098638,1), (1673443919,1041824337341288,1), (1676580239,490567335896138,1), (1681705919,608426426145038,0), (1704061919,949016490960038,0), 
  (1709919839,1389978487159763,0), (1712498879,1237875756830213,0), (1734271679,600182732361713,1), (1737816239,304951643133638,0), (2171768879,1989619312518338,0), (2193541679,1351926288049838,1), 
  (2198129519,758156418306788,0), (2224302239,259578918236138,1), (2224567919,1515144353885663,1), (2228747519,665348571925538,1), (2230425839,1956106350085388,0), (2234773919,1484208405091913,1), 
  (2254920239,166771071854888,1), (2255185919,1422336507504413,0), (2261309519,975002687946788,1), (2263447919,988938596308163,0), (2263622879,1711195773374588,1), (2285395679,1073502748906088,1), 
  (2291661839,1770490657322888,0), (2291927519,882194841565538,0), (2294065919,896130749926913,0), (2294240879,1618387926993338,1), (2316421919,1236720814741913,0), (2322279839,1677682810941638,0), 
  (2324683919,803322903545663,0), (2326627919,1205784865948163,0), (2346631679,887887056143588,1), (2346774239,2032208784118013,0), (2350176239,592655966915513,0), (2351219519,294117186400538,0), 
  (2352897839,1584874964560388,1), (2353163519,696579148803038,0), (2355476879,1432772234230838,0), (2357245919,1112977019566913,0), (2377249679,795079209762338,0), (2377392239,1939400937736763,1), 
  (2816515919,1864720575255038,0), (2842785839,99949422460388,0), (2845189919,1369450766471288,0), (2847133919,1771912728873788,1), (3536379000,1,1)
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

private def list22_0 : List ℕ := [81795, 83085, 83603, 91119, 91163, 91245, 92535, 93053, 93135, 93795, 100569, 100695, 101663, 102585, 103845, 110063, 110145, 111113, 112035, 113295, 119469, 119513, 119595, 120563, 122199, 122745, 129045, 131649, 138413, 139463, 273399, 273945, 280119, 280163, 281213, 282135, 282849, 283395, 289613, 289695]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,0,89),(18,0,3),(8,0,97),(16,0,113),(19,0,46),(13,0,87),(3,0,15),(4,0,10),(9,0,132),(10,0,108),(20,0,45),(21,0,27),(11,0,92),(12,0,101),(17,0,52),(22,0,183),(23,0,19),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(7,63,82),(18,163,177),(8,210,53),(16,176,46),(19,217,251),(13,80,58),(3,50,79),(4,38,61),(9,176,39),(10,189,57),(20,20,72),(21,172,221),(11,213,54),(12,56,171),(17,150,212),(22,212,120),(23,216,236),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(7,111,7),(18,7,20),(8,89,180),(16,99,213),(19,53,99),(14,0,56),(5,0,11),(6,0,11),(9,121,218),(10,21,136),(20,49,96),(21,105,141),(11,146,232),(12,107,208),(17,86,153),(22,68,246),(23,172,190),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,29,37),(18,29,83),(8,187,57),(16,50,167),(19,47,98),(15,0,48),(3,181,104),(4,31,132),(9,92,206),(10,224,105),(20,121,159),(21,146,186),(11,209,79),(12,81,215),(17,19,80),(22,179,112),(23,25,52),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(7,2,19),(18,70,127),(8,240,129),(16,142,19),(19,68,114),(14,72,59),(5,35,74),(6,35,74),(9,224,115),(10,111,241),(20,165,215),(21,199,247),(11,6,144),(12,100,228),(17,231,37),(22,117,53),(23,55,74),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,100,12),(18,74,132),(8,23,156),(16,244,116),(19,95,139),(13,57,36),(3,121,27),(4,149,62),(9,214,105),(10,112,242),(20,6,62),(21,3,34),(11,33,162),(12,250,138),(17,104,172),(22,132,65),(23,3,21),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(7,45,7),(18,17,84),(8,225,120),(16,168,52),(19,28,80),(13,18,123),(3,155,89),(4,182,101),(9,143,7),(10,59,181),(20,32,86),(21,174,225),(11,239,125),(12,41,189),(17,251,55),(22,72,7),(23,220,239),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,93,51),(18,82,150),(8,112,229),(16,93,219),(19,141,180),(14,38,27),(5,49,17),(6,57,31),(9,78,200),(10,138,15),(20,59,112),(21,109,147),(11,174,50),(12,98,237),(17,200,2),(22,198,144),(23,175,193),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,67,47),(18,89,155),(8,132,9),(16,186,73),(19,155,200),(13,114,93),(3,140,78),(4,29,142),(9,67,189),(10,140,18),(20,179,225),(21,156,194),(11,192,68),(12,247,147),(17,67,145),(22,215,156),(23,121,140),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,27,30),(18,33,99),(8,145,22),(16,137,17),(19,166,212),(13,97,78),(3,170,111),(4,53,168),(9,31,162),(10,154,38),(20,148,196),(21,19,64),(11,5,151),(12,220,104),(17,56,129),(22,122,62),(23,203,225),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,9,75),(18,106,215),(8,201,122),(16,43,174),(19,134,179),(15,27,21),(3,119,116),(4,178,174),(9,44,180),(10,93,234),(20,124,171),(21,148,189),(11,235,154),(12,66,241),(17,131,203),(22,42,256),(23,27,58),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,74,55),(18,151,42),(8,43,204),(16,238,123),(19,172,220),(13,110,100),(3,45,41),(4,111,106),(9,182,77),(10,227,118),(20,11,74),(21,4,43),(11,59,225),(12,244,172),(17,219,23),(22,251,220),(23,6,24),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(7,85,41),(18,154,53),(8,21,191),(16,109,249),(19,36,96),(14,58,52),(5,36,40),(6,6,12),(9,188,87),(10,187,74),(20,83,136),(21,24,80),(11,8,187),(12,51,232),(17,82,160),(22,29,242),(23,258,20),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,50,89),(18,166,65),(8,155,68),(16,181,80),(19,237,17),(13,49,42),(3,76,86),(4,177,8),(9,19,169),(10,6,145),(20,186,230),(21,160,201),(11,217,147),(12,240,177),(17,187,253),(22,77,34),(23,123,145),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(7,33,110),(18,178,80),(8,49,221),(16,152,47),(19,111,156),(13,4,1),(3,88,109),(4,39,66),(9,173,66),(10,101,246),(20,13,78),(21,6,46),(11,238,172),(12,166,78),(17,246,58),(22,129,89),(23,96,126),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,78,105),(18,5,161),(8,39,236),(16,130,35),(19,228,10),(14,66,67),(5,52,10),(6,4,41),(9,156,57),(10,94,248),(20,178,229),(21,207,7),(11,63,16),(12,73,20),(17,186,1),(22,113,91),(23,59,86),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,56,102),(18,9,167),(8,63,15),(16,231,132),(19,248,37),(13,45,47),(3,154,59),(4,77,161),(9,149,45),(10,96,249),(20,19,88),(21,8,49),(11,89,41),(12,235,190),(17,54,141),(22,128,101),(23,9,28),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(7,63,82),(18,10,177),(8,41,239),(16,103,3),(19,124,175),(14,19,24),(5,4,47),(6,68,32),(9,152,53),(10,56,204),(20,94,146),(21,28,90),(11,40,250),(12,39,254),(17,197,15),(22,166,140),(23,1,22),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,32,12),(18,23,201),(8,168,134),(16,175,88),(19,54,113),(13,103,105),(3,174,97),(4,140,60),(9,234,146),(10,120,24),(20,198,237),(21,162,215),(11,244,210),(12,229,198),(17,33,108),(22,209,184),(23,125,152),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,11,37),(18,35,214),(8,67,35),(16,146,53),(19,189,241),(13,62,69),(3,2,123),(4,1,112),(9,138,36),(10,216,123),(20,23,93),(21,9,52),(11,10,231),(12,156,114),(17,95,179),(22,249,234),(23,100,131),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,87,47),(18,44,31),(8,234,226),(16,29,185),(19,23,90),(15,18,26),(3,152,137),(4,103,93),(9,213,137),(10,75,244),(20,137,197),(21,153,206),(11,39,32),(12,42,34),(17,76,170),(22,37,33),(23,32,67),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,58,30),(18,79,72),(8,58,50),(16,121,42),(19,44,105),(14,28,35),(5,21,16),(6,58,55),(9,127,27),(10,209,125),(20,185,235),(21,214,14),(11,99,86),(12,61,52),(17,32,115),(22,236,235),(23,63,93),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,39,24),(18,85,75),(8,86,78),(16,225,135),(19,71,129),(13,94,109),(3,90,77),(4,40,23),(9,117,14),(10,210,126),(20,31,103),(21,10,57),(11,121,111),(12,223,217),(17,169,249),(22,247,245),(23,12,34),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(7,45,7),(18,88,84),(8,62,55),(16,97,9),(19,198,253),(14,50,60),(5,53,51),(6,53,48),(9,123,22),(10,173,85),(20,104,157),(21,31,100),(11,67,64),(12,27,23),(17,42,128),(22,24,23),(23,4,26),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,48,12),(18,63,67),(8,196,200),(16,203,118),(19,5,73),(15,57,5),(3,178,5),(4,141,152),(9,160,84),(10,166,83),(20,2,70),(21,120,171),(11,133,136),(12,72,76),(17,10,96),(22,159,161),(23,40,70),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,109,75),(18,111,119),(8,94,101),(16,136,62),(19,259,66),(13,116,10),(3,122,133),(4,151,167),(9,101,5),(10,82,5),(20,35,107),(21,11,61),(11,42,49),(12,143,150),(17,207,35),(22,119,125),(23,104,136),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,18,65),(18,162,209),(8,109,143),(16,217,145),(19,149,214),(13,31,55),(3,4,85),(4,2,73),(9,75,241),(10,77,7),(20,41,114),(21,12,65),(11,152,183),(12,213,242),(17,16,103),(22,116,143),(23,13,39),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,28,55),(18,142,203),(8,212,7),(16,194,126),(19,97,153),(15,23,33),(3,117,21),(4,100,19),(9,130,49),(10,35,211),(20,8,82),(21,123,176),(11,159,202),(12,59,110),(17,117,216),(22,17,39),(23,43,75),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(7,21,113),(18,13,108),(8,104,170),(16,111,55),(19,210,7),(14,17,39),(5,37,25),(6,36,21),(9,40,226),(10,194,132),(20,208,251),(21,219,16),(11,156,221),(12,35,124),(17,242,75),(22,230,12),(23,66,107),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(7,5,95),(18,22,124),(8,106,176),(16,87,25),(19,101,170),(14,44,68),(5,67,60),(6,24,15),(9,33,221),(10,152,90),(20,119,180),(21,36,116),(11,134,206),(12,6,92),(17,252,92),(22,18,55),(23,10,37),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(7,81,110),(18,204,143),(8,5,146),(16,100,226),(19,250,125),(15,8,36),(3,120,30),(4,104,21),(9,50,178),(10,19,146),(20,128,243),(21,154,17),(11,76,208),(12,167,18),(17,161,93),(22,104,176),(23,76,158),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,28,55),(18,26,203),(8,157,27),(16,38,161),(19,246,120),(13,19,77),(3,54,149),(4,115,30),(9,236,125),(10,186,62),(20,152,7),(21,35,170),(11,243,129),(12,214,90),(17,91,30),(22,78,150),(23,143,205),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,104,65),(18,32,14),(8,76,222),(16,163,56),(19,92,224),(15,1,31),(3,9,169),(4,37,11),(9,83,208),(10,45,178),(20,240,127),(21,187,58),(11,14,178),(12,127,10),(17,72,18),(22,118,208),(23,73,155),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,72,51),(18,73,62),(8,149,44),(16,11,150),(19,107,239),(14,73,42),(5,41,29),(6,37,26),(9,216,116),(10,177,65),(20,27,173),(21,248,129),(11,69,228),(12,146,28),(17,27,230),(22,61,151),(23,109,182),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,58,30),(18,79,72),(8,152,50),(16,235,119),(19,255,140),(14,32,70),(5,68,62),(6,27,17),(9,212,113),(10,139,26),(20,220,90),(21,74,209),(11,47,211),(12,105,2),(17,40,241),(22,105,189),(23,38,122),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,26,75),(18,93,86),(8,16,181),(16,68,197),(19,192,72),(13,115,68),(3,143,139),(4,32,27),(9,59,193),(10,202,89),(20,46,191),(21,195,71),(11,251,170),(12,21,200),(17,135,68),(22,160,233),(23,166,224),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,61,37),(18,59,57),(8,26,195),(16,95,232),(19,74,203),(15,32,12),(3,44,42),(4,71,69),(9,4,153),(10,133,25),(20,129,253),(21,157,21),(11,107,17),(12,158,49),(17,6,214),(22,228,58),(23,80,162),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,6,102),(18,100,104),(8,172,93),(16,31,164),(19,67,201),(13,73,26),(3,160,165),(4,80,87),(9,201,97),(10,55,193),(20,160,17),(21,37,173),(11,19,197),(12,201,126),(17,202,146),(22,210,30),(23,146,207),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(7,54,95),(18,148,189),(8,166,110),(16,6,156),(19,185,60),(14,36,2),(5,8,34),(6,19,45),(9,183,94),(10,47,195),(20,39,184),(21,251,135),(11,105,46),(12,133,58),(17,134,73),(22,193,31),(23,113,186),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,34,89),(18,153,196),(8,186,130),(16,107,4),(19,209,86),(13,111,71),(3,55,115),(4,116,173),(9,177,82),(10,49,196),(20,161,30),(21,38,179),(11,131,65),(12,12,222),(17,13,222),(22,206,41),(23,48,130),(24,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [292299, 292845, 299019, 300113, 300953, 301695, 308469, 308513, 309885, 310485, 311199, 317919, 319013, 319335, 319853, 321195, 327495, 328463, 329385, 330099, 330645, 336819, 336945, 337913, 478569, 478695, 480585, 481845, 488019, 488145, 489113, 489953, 497469, 497595, 498885, 500145, 500199, 500745, 506919, 507045]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,43,75),(18,135,183),(8,47,245),(16,91,240),(19,150,25),(15,2,40),(3,153,60),(4,34,124),(9,219,133),(10,2,153),(20,140,3),(21,161,29),(11,139,88),(12,144,86),(17,114,57),(22,96,214),(23,83,168),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,106,24),(18,182,11),(8,188,154),(16,22,169),(19,146,20),(13,5,86),(3,94,175),(4,46,135),(9,166,69),(10,172,69),(20,166,36),(21,40,183),(11,51,3),(12,192,164),(17,46,254),(22,69,182),(23,151,212),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,61,37),(18,190,57),(8,118,102),(16,154,70),(19,247,137),(15,53,35),(3,51,8),(4,148,108),(9,242,161),(10,30,188),(20,248,147),(21,188,73),(11,73,56),(12,97,74),(17,38,244),(22,114,232),(23,78,164),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(7,21,113),(18,13,108),(8,182,170),(16,221,133),(19,158,39),(14,20,75),(5,9,73),(6,69,56),(9,148,54),(10,119,34),(20,227,116),(21,78,226),(11,108,94),(12,79,65),(17,250,213),(22,100,225),(23,42,128),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,8,51),(18,18,120),(8,31,24),(16,195,114),(19,77,221),(14,33,4),(5,63,58),(6,33,22),(9,235,154),(10,184,98),(20,218,95),(21,152,25),(11,37,25),(12,111,102),(17,217,165),(22,139,257),(23,214,18),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,58,30),(18,195,72),(8,64,56),(16,247,159),(19,102,244),(13,84,60),(3,36,19),(4,165,146),(9,198,124),(10,199,115),(20,22,181),(21,69,222),(11,135,128),(12,230,227),(17,65,29),(22,60,188),(23,246,60),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,43,75),(18,47,183),(8,141,162),(16,148,74),(19,69,219),(15,19,11),(3,157,23),(4,110,164),(9,210,140),(10,142,66),(20,256,158),(21,191,81),(11,106,132),(12,83,106),(17,142,101),(22,238,123),(23,81,171),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(7,15,60),(18,81,4),(8,197,214),(16,245,165),(19,89,233),(14,29,7),(5,23,48),(6,65,8),(9,119,30),(10,31,200),(20,55,212),(21,2,145),(11,161,185),(12,103,134),(17,83,47),(22,185,66),(23,119,192),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,57,51),(18,37,184),(8,183,205),(16,23,196),(19,48,195),(13,63,43),(3,129,183),(4,81,138),(9,8,191),(10,217,144),(20,206,81),(21,230,122),(11,141,168),(12,43,75),(17,113,66),(22,145,21),(23,7,77),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,84,89),(18,102,34),(8,80,113),(16,44,218),(19,177,59),(13,39,16),(3,114,173),(4,105,171),(9,192,129),(10,54,222),(20,71,223),(21,203,97),(11,82,118),(12,248,17),(17,198,157),(22,13,168),(23,176,238),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,3,47),(18,66,1),(8,91,124),(16,77,1),(19,49,196),(15,58,44),(3,3,87),(4,145,33),(9,151,86),(10,229,161),(20,151,26),(21,164,44),(11,194,222),(12,116,159),(17,62,34),(22,93,237),(23,91,180),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,23,4),(18,122,90),(8,158,208),(16,138,83),(19,147,34),(15,45,38),(3,93,39),(4,75,25),(9,175,120),(10,11,197),(20,4,170),(21,193,91),(11,137,198),(12,67,149),(17,245,221),(22,107,9),(23,85,177),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(7,101,82),(18,170,144),(8,213,33),(16,209,147),(19,55,216),(14,9,3),(5,24,5),(6,42,23),(9,71,247),(10,100,44),(20,233,134),(21,83,235),(11,165,226),(12,54,137),(17,211,176),(22,94,253),(23,49,137),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(7,40,95),(18,113,91),(8,199,17),(16,15,205),(19,136,12),(13,117,106),(3,62,18),(4,47,4),(9,222,170),(10,84,23),(20,210,97),(21,231,131),(11,169,229),(12,33,108),(17,225,189),(22,1,175),(23,11,84),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(7,86,19),(18,176,156),(8,74,150),(16,182,125),(19,234,130),(14,22,15),(5,1,65),(6,1,59),(9,165,112),(10,167,106),(20,226,123),(21,158,42),(11,91,164),(12,87,174),(17,164,133),(22,131,35),(23,217,23),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,46,37),(18,198,181),(8,238,72),(16,2,187),(19,132,11),(13,51,44),(3,57,32),(4,118,97),(9,48,239),(10,17,205),(20,187,77),(21,47,202),(11,140,212),(12,170,233),(17,106,70),(22,195,99),(23,156,226),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,68,24),(18,21,49),(8,8,116),(16,86,34),(19,257,162),(13,81,82),(3,126,163),(4,156,6),(9,17,217),(10,12,207),(20,193,87),(21,48,211),(11,237,84),(12,236,77),(17,183,156),(22,191,111),(23,61,150),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(7,76,7),(18,27,58),(8,232,99),(16,201,153),(19,143,30),(14,45,47),(5,70,14),(6,28,44),(9,25,225),(10,215,171),(20,238,144),(21,88,241),(11,195,43),(12,40,168),(17,51,28),(22,222,155),(23,53,142),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,44,55),(18,39,71),(8,119,217),(16,32,233),(19,78,232),(13,25,28),(3,146,17),(4,35,91),(9,128,74),(10,39,237),(20,89,236),(21,213,114),(11,149,249),(12,231,85),(17,152,124),(22,4,196),(23,181,244),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,79,12),(18,2,38),(8,128,228),(16,66,13),(19,215,109),(15,50,52),(3,47,110),(4,72,137),(9,81,21),(10,212,170),(20,163,58),(21,165,59),(11,246,109),(12,91,206),(17,20,255),(22,87,16),(23,97,188),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,26,75),(18,54,86),(8,16,138),(16,246,197),(19,206,106),(13,104,107),(3,161,46),(4,84,144),(9,2,211),(10,129,86),(20,199,91),(21,50,216),(11,167,24),(12,162,255),(17,220,195),(22,57,244),(23,159,231),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,103,89),(18,60,129),(8,189,82),(16,127,92),(19,45,211),(15,37,42),(3,125,71),(4,183,129),(9,106,65),(10,243,201),(20,14,195),(21,197,111),(11,191,75),(12,44,199),(17,205,185),(22,102,44),(23,92,183),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,52,65),(18,98,174),(8,28,171),(16,78,40),(19,91,245),(13,20,30),(3,58,172),(4,119,57),(9,233,199),(10,124,87),(20,204,100),(21,51,223),(11,9,157),(12,225,112),(17,26,7),(22,54,254),(23,64,154),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,57,51),(18,101,184),(8,6,160),(16,191,160),(19,222,121),(14,1,8),(5,42,18),(6,10,60),(9,237,205),(10,81,51),(20,244,155),(21,92,250),(11,219,112),(12,29,187),(17,162,144),(22,90,32),(23,57,147),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,39,24),(18,112,75),(8,224,203),(16,33,183),(19,204,176),(15,29,49),(3,128,80),(4,3,134),(9,26,186),(10,221,134),(20,130,106),(21,232,198),(11,110,80),(12,153,121),(17,243,61),(22,194,181),(23,133,240),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,107,4),(18,157,123),(8,75,45),(16,227,134),(19,243,218),(13,113,38),(3,63,176),(4,121,63),(9,171,85),(10,109,20),(20,25,254),(21,93,53),(11,190,163),(12,47,19),(17,64,155),(22,153,134),(23,101,215),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,77,37),(18,173,145),(8,177,165),(16,171,90),(19,51,13),(13,50,95),(3,84,40),(4,181,143),(9,1,174),(10,135,48),(20,203,164),(21,243,220),(11,93,70),(12,45,25),(17,41,121),(22,223,219),(23,206,56),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,59,55),(18,185,164),(8,83,65),(16,140,59),(19,184,154),(13,6,59),(3,99,73),(4,51,17),(9,159,72),(10,235,150),(20,29,255),(21,94,55),(11,115,103),(12,226,212),(17,102,194),(22,15,3),(23,196,33),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,18,65),(18,194,209),(8,242,13),(16,26,190),(19,18,254),(15,54,22),(3,61,91),(4,153,176),(9,238,163),(10,91,13),(20,141,117),(21,236,212),(11,145,155),(12,139,154),(17,89,184),(22,56,63),(23,135,243),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,87,47),(18,12,31),(8,98,111),(16,220,139),(19,63,32),(13,46,102),(3,168,7),(4,86,107),(9,134,51),(10,223,151),(20,37,5),(21,96,62),(11,216,227),(12,37,50),(17,181,5),(22,11,19),(23,105,219),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,96,30),(18,15,43),(8,69,92),(16,94,14),(19,194,173),(14,21,54),(5,12,26),(6,71,13),(9,141,61),(10,185,107),(20,108,73),(21,132,107),(11,176,189),(12,123,145),(17,48,143),(22,43,48),(23,94,213),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(7,80,82),(18,24,56),(8,175,193),(16,72,243),(19,115,88),(14,34,64),(5,66,7),(6,34,49),(9,227,157),(10,3,175),(20,84,53),(21,190,167),(11,102,122),(12,155,178),(17,9,98),(22,80,88),(23,251,124),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(7,114,110),(18,52,115),(8,20,73),(16,18,199),(19,108,85),(15,20,56),(3,166,102),(4,114,49),(9,203,142),(10,206,141),(20,145,125),(21,238,224),(11,173,218),(12,128,183),(17,201,39),(22,186,218),(23,138,245),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,64,89),(18,92,158),(8,117,167),(16,214,149),(19,145,126),(13,96,48),(3,100,22),(4,52,163),(9,99,20),(10,92,32),(20,44,12),(21,98,68),(11,242,44),(12,24,88),(17,21,119),(22,147,174),(23,111,223),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(7,13,82),(18,40,116),(8,70,133),(16,143,85),(19,93,64),(13,64,11),(3,136,83),(4,85,22),(9,250,194),(10,41,218),(20,68,42),(21,15,253),(11,203,1),(12,84,157),(17,174,8),(22,81,108),(23,51,184),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,112,105),(18,55,133),(8,218,34),(16,110,48),(19,223,197),(13,23,89),(3,148,108),(4,131,83),(9,155,98),(10,131,68),(20,176,156),(21,126,106),(11,220,31),(12,249,57),(17,240,69),(22,136,172),(23,30,167),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,73,75),(18,69,149),(8,220,38),(16,188,131),(19,94,65),(15,59,30),(3,12,150),(4,150,98),(9,147,89),(10,52,238),(20,9,250),(21,204,181),(11,253,61),(12,163,211),(17,127,228),(22,36,70),(23,144,252),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,22,24),(18,118,206),(8,123,184),(16,128,71),(19,87,61),(13,118,70),(3,130,95),(4,159,113),(9,91,10),(10,214,156),(20,47,16),(21,101,72),(11,177,234),(12,204,3),(17,53,158),(22,5,40),(23,199,44),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,99,37),(18,126,19),(8,40,139),(16,10,207),(19,186,171),(15,46,28),(3,98,113),(4,78,95),(9,168,122),(10,70,22),(20,153,135),(21,240,227),(11,200,35),(12,109,202),(17,45,151),(22,50,97),(23,141,248),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,48,12),(18,169,67),(8,140,215),(16,206,155),(19,226,205),(13,32,112),(3,20,38),(4,9,24),(9,55,244),(10,208,157),(20,52,28),(21,102,77),(11,18,113),(12,13,122),(17,132,236),(22,2,51),(23,114,230),(24,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [508013, 508853, 508935, 509595, 510195, 516413, 516495, 517463, 519045, 525945, 527753, 528549, 535269, 536363, 670299, 677019, 678435, 686513, 686595, 687885, 688403, 689745, 695963, 696045, 697935, 698595, 698649, 705369, 707303, 707385, 708045, 708099, 714945, 716753, 717495, 718095, 724269, 724313, 725363, 725685]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(7,53,113),(18,172,76),(8,115,202),(16,84,28),(19,100,83),(14,11,61),(5,28,38),(6,43,50),(9,64,249),(10,168,114),(20,122,102),(21,136,119),(11,224,66),(12,94,194),(17,3,107),(22,38,85),(23,102,221),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,42,51),(18,180,87),(8,209,60),(16,60,5),(19,3,252),(14,23,69),(5,2,19),(6,3,16),(9,158,114),(10,232,180),(20,105,80),(21,196,178),(11,158,255),(12,131,224),(17,227,60),(22,75,124),(23,256,129),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,20,47),(18,187,94),(8,227,87),(16,157,106),(19,29,8),(13,88,53),(3,43,81),(4,76,102),(9,150,103),(10,233,182),(20,221,207),(21,252,233),(11,181,22),(12,8,132),(17,100,209),(22,84,138),(23,210,68),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,96,30),(18,128,43),(8,235,100),(16,104,58),(19,35,14),(13,74,37),(3,82,118),(4,90,133),(9,126,70),(10,1,198),(20,183,167),(21,128,112),(11,248,101),(12,243,93),(17,79,192),(22,255,47),(23,31,174),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,1,65),(18,202,109),(8,147,233),(16,120,76),(19,167,148),(13,52,12),(3,65,107),(4,122,169),(9,42,240),(10,80,40),(20,57,34),(21,104,79),(11,201,52),(12,193,32),(17,167,12),(22,142,190),(23,201,50),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(7,49,60),(18,16,197),(8,131,1),(16,102,67),(19,15,1),(14,18,71),(5,44,6),(6,39,2),(9,18,232),(10,71,42),(20,216,202),(21,39,23),(11,27,160),(12,119,245),(17,99,215),(22,121,192),(23,170,17),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,28,55),(18,26,203),(8,157,27),(16,198,161),(19,41,26),(13,83,56),(3,132,53),(4,160,74),(9,9,220),(10,72,43),(20,63,43),(21,108,84),(11,48,184),(12,4,161),(17,239,81),(22,137,205),(23,117,233),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(7,35,41),(18,30,210),(8,135,11),(16,75,36),(19,178,165),(14,46,31),(5,72,45),(6,29,72),(9,13,229),(10,37,245),(20,126,113),(21,138,124),(11,254,142),(12,80,221),(17,110,226),(22,173,229),(23,106,227),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(7,71,69),(18,208,168),(8,10,161),(16,98,65),(19,123,110),(13,8,101),(3,180,127),(4,56,175),(9,88,41),(10,113,78),(20,194,177),(21,130,118),(11,23,171),(12,234,129),(17,196,43),(22,130,202),(23,35,179),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,6,102),(18,100,104),(8,172,93),(16,189,164),(19,128,118),(13,21,122),(3,67,70),(4,123,128),(9,223,202),(10,192,163),(20,67,60),(21,110,95),(11,78,247),(12,252,184),(17,78,204),(22,258,86),(23,120,235),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(7,2,19),(18,114,127),(8,240,178),(16,45,19),(19,174,163),(14,13,74),(5,20,31),(6,46,54),(9,90,56),(10,213,190),(20,120,111),(21,199,192),(11,214,144),(12,100,14),(17,178,37),(22,67,169),(23,2,139),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,16,89),(18,78,96),(8,32,211),(16,170,151),(19,70,56),(15,15,7),(3,162,182),(4,41,68),(9,23,246),(10,147,121),(20,38,24),(21,217,200),(11,83,11),(12,118,31),(17,188,44),(22,170,248),(23,153,8),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,38,47),(18,137,193),(8,105,51),(16,241,228),(19,168,159),(15,9,4),(3,64,144),(4,154,59),(9,52,35),(10,174,158),(20,172,168),(21,249,242),(11,29,236),(12,69,22),(17,105,232),(22,177,22),(23,148,5),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(7,111,7),(18,186,20),(8,169,136),(16,64,49),(19,81,76),(14,40,37),(5,13,54),(6,73,40),(9,195,181),(10,14,4),(20,138,131),(21,140,139),(11,57,15),(12,55,9),(17,59,190),(22,171,8),(23,115,234),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,68,24),(18,140,49),(8,81,96),(16,81,248),(19,227,19),(15,3,13),(3,167,10),(4,43,70),(9,209,135),(10,130,58),(20,149,211),(21,244,41),(11,4,20),(12,205,219),(17,234,193),(22,241,127),(23,189,72),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,92,102),(18,199,138),(8,151,185),(16,144,79),(19,62,133),(15,55,6),(3,69,151),(4,157,65),(9,231,167),(10,159,88),(20,258,75),(21,18,85),(11,205,241),(12,179,209),(17,154,116),(22,259,162),(23,185,69),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(7,108,69),(18,188,139),(8,190,230),(16,21,202),(19,42,112),(13,7,34),(3,31,135),(4,125,45),(9,37,215),(10,236,169),(20,209,249),(21,54,127),(11,233,30),(12,140,185),(17,123,84),(22,167,46),(23,99,254),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(7,45,7),(18,88,84),(8,223,55),(16,234,173),(19,161,230),(14,30,48),(5,30,27),(6,66,64),(9,100,34),(10,160,102),(20,66,139),(21,86,155),(11,34,116),(12,182,246),(17,210,177),(22,73,239),(23,202,110),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,23,4),(18,95,90),(8,241,84),(16,89,30),(19,182,249),(13,98,14),(3,105,101),(4,54,48),(9,95,24),(10,162,103),(20,188,242),(21,142,205),(11,55,143),(12,64,165),(17,77,50),(22,83,250),(23,157,46),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(7,88,113),(18,45,50),(8,206,46),(16,12,210),(19,131,191),(13,65,99),(3,141,147),(4,89,92),(9,243,197),(10,99,46),(20,214,1),(21,56,134),(11,7,100),(12,130,210),(17,233,206),(22,25,200),(23,103,259),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(7,17,41),(18,103,110),(8,85,173),(16,178,129),(19,231,33),(14,62,5),(5,39,46),(6,18,25),(9,185,136),(10,183,127),(20,228,21),(21,239,45),(11,193,28),(12,180,253),(17,175,149),(22,158,64),(23,36,208),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,97,55),(18,121,136),(8,3,108),(16,250,193),(19,127,190),(13,120,35),(3,138,159),(4,162,179),(9,79,12),(10,36,225),(20,192,246),(21,143,208),(11,230,74),(12,238,70),(17,118,87),(22,217,133),(23,237,149),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,25,51),(18,165,216),(8,237,121),(16,229,180),(19,240,52),(14,57,10),(5,75,33),(6,52,9),(9,58,3),(10,28,228),(20,76,150),(21,89,163),(11,60,186),(12,175,15),(17,49,31),(22,201,135),(23,204,116),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,3,47),(18,171,1),(8,19,148),(16,82,37),(19,256,79),(13,33,76),(3,25,112),(4,13,94),(9,46,245),(10,29,231),(20,201,252),(21,144,218),(11,81,207),(12,48,186),(17,191,168),(22,216,149),(23,160,54),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,94,75),(18,192,25),(8,127,243),(16,27,237),(19,75,144),(13,90,17),(3,52,145),(4,79,172),(9,145,108),(10,53,10),(20,92,162),(21,32,117),(11,240,120),(12,46,191),(17,159,138),(22,26,224),(23,249,173),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(7,49,60),(18,130,197),(8,142,12),(16,224,179),(19,82,152),(13,75,3),(3,92,179),(4,96,14),(9,118,73),(10,64,27),(20,54,132),(21,166,237),(11,58,196),(12,11,169),(17,148,122),(22,211,148),(23,79,247),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,11,37),(18,147,214),(8,144,14),(16,63,16),(19,207,9),(15,24,47),(3,131,56),(4,117,36),(9,104,60),(10,226,191),(20,169,232),(21,254,63),(11,95,223),(12,181,38),(17,36,11),(22,106,45),(23,194,90),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(7,33,110),(18,207,80),(8,198,114),(16,122,96),(19,40,122),(15,14,39),(3,24,1),(4,50,26),(9,131,96),(10,8,220),(20,18,115),(21,22,113),(11,36,199),(12,141,30),(17,218,199),(22,126,79),(23,191,87),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(7,98,7),(18,41,146),(8,125,36),(16,166,141),(19,135,208),(14,51,16),(5,57,56),(6,63,61),(9,121,93),(10,164,136),(20,234,51),(21,245,60),(11,245,166),(12,160,53),(17,130,112),(22,152,98),(23,41,218),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,70,4),(18,48,152),(8,153,61),(16,20,242),(19,151,229),(13,27,79),(3,158,156),(4,44,42),(9,110,80),(10,165,137),(20,101,175),(21,33,121),(11,13,188),(12,36,218),(17,4,248),(22,164,110),(23,253,178),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,31,105),(18,211,97),(8,159,71),(16,216,184),(19,157,235),(13,9,72),(3,6,16),(4,58,64),(9,76,43),(10,179,155),(20,64,142),(21,168,246),(11,87,2),(12,1,188),(17,247,238),(22,71,27),(23,82,250),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,109,75),(18,6,119),(8,164,77),(16,54,24),(19,21,104),(15,51,17),(3,66,74),(4,82,88),(9,63,28),(10,95,67),(20,174,241),(21,1,70),(11,126,38),(12,173,68),(17,140,126),(22,231,197),(23,197,95),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,79,12),(18,105,38),(8,59,2),(16,69,51),(19,164,242),(13,22,85),(3,75,134),(4,127,7),(9,214,204),(10,9,242),(20,213,10),(21,149,228),(11,148,85),(12,26,239),(17,147,136),(22,213,180),(23,165,65),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,72,51),(18,117,62),(8,149,103),(16,162,150),(19,213,27),(14,14,53),(5,22,59),(6,47,7),(9,78,62),(10,33,15),(20,239,65),(21,248,67),(11,21,228),(12,146,89),(17,237,230),(22,10,243),(23,45,222),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,10,30),(18,64,8),(8,174,137),(16,211,192),(19,238,57),(13,67,13),(3,124,29),(4,20,109),(9,31,11),(10,50,38),(20,69,154),(21,169,255),(11,119,72),(12,251,216),(17,97,85),(22,199,178),(23,89,255),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,36,65),(18,134,77),(8,66,25),(16,230,215),(19,103,183),(13,41,108),(3,106,13),(4,55,147),(9,207,196),(10,128,116),(20,217,15),(21,150,229),(11,62,26),(12,207,176),(17,182,173),(22,76,49),(23,241,163),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,109,75),(18,141,119),(8,231,219),(16,112,108),(19,202,22),(15,10,43),(3,72,33),(4,158,130),(9,44,38),(10,239,234),(20,40,133),(21,26,125),(11,90,77),(12,113,96),(17,166,163),(22,115,109),(23,195,98),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(7,83,60),(18,179,159),(8,52,42),(16,208,204),(19,225,43),(14,6,55),(5,61,50),(6,5,70),(9,190,187),(10,122,117),(20,99,182),(21,99,175),(11,153,138),(12,136,115),(17,111,109),(22,59,52),(23,209,127),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(7,66,41),(18,191,175),(8,54,48),(16,177,172),(19,117,199),(14,41,12),(5,15,3),(6,75,62),(9,188,184),(10,79,74),(20,257,98),(21,177,13),(11,127,114),(12,95,82),(17,125,120),(22,103,95),(23,161,62),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,8,51),(18,131,120),(8,37,29),(16,239,236),(19,187,4),(13,40,119),(3,34,14),(4,126,99),(9,109,107),(10,63,61),(20,231,56),(21,66,159),(11,130,117),(12,71,62),(17,139,137),(22,14,6),(23,118,16),(24,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [726203, 726285, 726999, 727545, 733719, 733763, 869295, 877403, 878145, 878745]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(7,54,95),(18,200,189),(8,166,163),(16,158,156),(19,24,119),(14,49,25),(5,69,64),(6,38,30),(9,32,29),(10,148,143),(20,245,79),(21,251,75),(11,53,46),(12,133,125),(17,74,73),(22,146,141),(23,47,229),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,34,89),(18,205,196),(8,186,179),(16,7,4),(19,50,142),(13,15,91),(3,11,177),(4,155,139),(9,19,16),(10,149,145),(20,118,205),(21,38,137),(11,71,65),(12,12,7),(17,224,222),(22,157,154),(23,257,187),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,67,47),(18,160,155),(8,194,192),(16,41,39),(19,188,6),(15,41,25),(3,103,96),(4,5,180),(9,230,228),(10,76,73),(20,190,259),(21,5,87),(11,182,180),(12,148,142),(17,90,88),(22,227,226),(23,200,112),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(7,14,110),(18,213,212),(8,90,88),(16,223,222),(19,181,2),(13,92,54),(3,28,26),(4,15,12),(9,173,172),(10,247,246),(20,222,33),(21,151,234),(11,97,96),(12,197,195),(17,25,24),(22,204,203),(23,242,169),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,90,4),(18,217,28),(8,4,30),(16,105,115),(19,16,116),(15,34,16),(3,171,48),(4,120,170),(9,248,6),(10,104,110),(20,48,143),(21,30,133),(11,124,150),(12,99,135),(17,14,17),(22,240,252),(23,198,108),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,62,105),(18,36,68),(8,79,107),(16,200,212),(19,38,138),(14,43,26),(5,32,55),(6,67,14),(9,156,164),(10,240,248),(20,110,200),(21,103,185),(11,179,204),(12,120,151),(17,223,229),(22,187,207),(23,211,132),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,67,47),(18,51,155),(8,132,207),(16,124,73),(19,84,236),(13,66,61),(3,35,37),(4,16,18),(9,111,47),(10,230,176),(20,50,219),(21,180,76),(11,12,104),(12,16,117),(17,63,171),(22,28,74),(23,14,228),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(7,91,69),(18,107,46),(8,216,95),(16,57,8),(19,258,169),(14,63,65),(5,43,71),(6,20,51),(9,179,139),(10,250,203),(20,109,247),(21,20,182),(11,252,123),(12,203,60),(17,235,71),(22,92,163),(23,88,29),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,25,51),(18,61,216),(8,244,126),(16,101,61),(19,31,193),(13,24,29),(3,164,68),(4,136,28),(9,144,102),(10,16,219),(20,189,85),(21,210,115),(11,98,215),(12,63,196),(17,94,208),(22,20,82),(23,134,71),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,50,89),(18,125,65),(8,155,18),(16,117,80),(19,160,58),(13,121,2),(3,142,49),(4,166,67),(9,68,15),(10,97,60),(20,61,224),(21,184,82),(11,45,175),(12,5,152),(17,180,22),(22,165,221),(23,15,232),(24,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [886335, 886853, 887649, 888195, 894413, 895785, 896303, 897099, 903819, 903863, 904913, 907095, 913269, 914363, 914685, 915945, 922763, 923813, 924735, 925395, 925449, 932213, 932295, 933263, 1067745, 1075013, 1075335, 1075853, 1083413, 1086045, 1086099, 1086645, 1092945, 1093913, 1094235, 1095495, 1096095, 1102313, 1102395, 1103363, 1104285, 1105545, 1111719, 1113135, 1113735, 1114395, 1114995, 1121295, 1122263, 1122585, 1123103, 1123899, 1130745, 1131713, 1266195, 1272369, 1272413, 1273785, 1274303, 1275099, 1281819, 1281863, 1281945, 1282913, 1283235, 1284549, 1291269, 1291313, 1293203, 1293945, 1293999, 1300719, 1300763, 1301813, 1302653, 1302735, 1303395, 1310295, 1311263, 1312103, 1312899, 1321035, 1321635, 1322295, 1329069, 1329195, 1330163, 1464099, 1470819, 1472753, 1472835, 1473495, 1473549, 1480269, 1480395, 1482203, 1490813, 1492449, 1492995, 1499169, 1500263, 1500585, 1501185, 1501845, 1501899, 1509713, 1510035, 1518069, 1520003, 1520085, 1520745]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1520799, 1527519, 1527645, 1528613, 1663095, 1669313, 1669395, 1670685, 1671945, 1671999, 1678763, 1680135, 1680653, 1681449, 1688213, 1689263, 1689585, 1690103, 1697745, 1698713, 1699035, 1699553, 1699635, 1700295, 1700349, 1700895, 1707069, 1707113, 1708163, 1709085, 1710345, 1717935, 1726013, 1726095, 1727063, 1860999, 1867719, 1868813, 1869135, 1869653, 1869735, 1870449, 1877169, 1877213, 1878263, 1878585, 1879185, 1879899, 1880445, 1886663, 1887713, 1888035, 1888553, 1889295, 1889349, 1889895, 1896069, 1896113, 1898085, 1898745, 1899345, 1905519, 1905563, 1905645, 1906935, 1907453, 1907535, 1908195, 1908795, 1915013, 1915095, 1916063, 1916385, 1916903, 1917645, 1917699, 1918245, 1924545, 1925513, 2059449, 2059995, 2066169, 2066213, 2067263, 2067585, 2068899, 2075663, 2077553, 2077635, 2078349, 2078895, 2085113, 2085195, 2086163, 2086485, 2094519, 2095935, 2096535, 2097249, 2104013, 2104095, 2105985, 2107245, 2113419, 2113545, 2114835, 2115353, 2116095, 2122869, 2122913, 2122995]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [75495, 81669, 82763, 83685, 92213, 94395, 100613, 101985, 102503, 103245, 103299, 110019, 111435, 111953, 112695, 112749, 120885, 121485, 122145, 130013, 131595, 138369, 280245, 281535, 282053, 290663, 290985, 299063, 301035, 302295, 311145, 311745, 317963, 319935, 320595, 327413, 328785, 471849, 472395, 479663, 480503, 481299, 488063, 490695, 490749, 491295, 508335, 517785, 519099, 519645, 525819, 526913, 527235, 527835, 528495, 529095, 670845, 678113, 679035, 679695, 680295, 686469, 687563, 688485, 695919, 697335, 697853, 705413, 705495, 706463, 706785, 714819, 714863, 726945, 733845, 734813, 875469, 875595, 876885, 877485, 884963, 886013, 886935, 887595, 894369, 894495, 895463, 896385, 897045, 897645, 906495, 913313, 913395, 915285, 924135, 925995, 932169, 1073919, 1074045, 1075935, 1076595, 1084463, 1084785, 1092863, 1094753, 1094835, 1095549, 1104203, 1104945, 1104999, 1111763, 1111845, 1113653, 1114449, 1121213, 1123845, 1124445, 1265649, 1273463, 1275645, 1284495, 1292363, 1292685, 1294545, 1302135, 1310169, 1312845, 1319663, 1319745, 1320713, 1322349, 1329113, 1464645, 1471913, 1480313, 1481685, 1482945, 1482999, 1489719, 1489763, 1491135, 1491735, 1499295, 1501103, 1502445, 1508745, 1510553, 1510635, 1511295, 1511895, 1518113, 1519163, 1519485, 1669269, 1671203, 1678719, 1678845, 1680735, 1681395, 1681995, 1690185, 1697663, 1707195, 1716563, 1718453, 1719795, 1867763, 1877295, 1879103, 1888635, 1896195, 1897485, 1898799, 1916985, 2066295, 2068103, 2068845, 2075619, 2075745, 2076713, 2077035, 2078295, 2085069, 2087003, 2087085, 2087799, 2088345, 2094645, 2097195, 2105063, 2106645, 2114513, 2116149, 2123963]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [74949, 81713, 84345, 84399, 84945, 93849, 121403, 128919, 128963, 130335, 130853, 130935, 132195, 138495, 282795, 289569, 291503, 291585, 292245, 299145, 300435, 301749, 308595, 309563, 310403, 318045, 320649, 327369, 329303, 330045, 336863, 478613, 479985, 481245, 489435, 490035, 497513, 498563, 499403, 499485, 506963, 509649, 516369, 518303, 518385, 525863, 535313, 535395, 677063, 677145, 678953, 679749, 689145, 689199, 697013, 699195, 708645, 715913, 716235, 716835, 717549, 724395, 868749, 875513, 876563, 878199, 884919, 885045, 903945, 905235, 905753, 905835, 906549, 915203, 915999, 916545, 922719, 922845, 924653, 1067199, 1073963, 1076649, 1077195, 1083369, 1083495, 1085303, 1085385, 1092819, 1102269, 1103685, 1112813, 1121169, 1123185, 1130619, 1130663, 1272495, 1274385, 1275045, 1283753, 1283835, 1285095, 1291395, 1293285, 1300845, 1303449, 1303995, 1310213, 1311585, 1312185, 1313445, 1319619, 1321553, 1322895, 1470863, 1470945, 1472235, 1474095, 1481363, 1482285, 1483545, 1489845, 1491653, 1492395, 1499213, 1508619, 1508663, 1511349, 1518195, 1521345, 1527563, 1662549, 1670363, 1671285, 1672545, 1679813, 1688169, 1688295, 1690845, 1690899, 1691445, 1697619, 1708485, 1709003, 1709745, 1709799, 1716519, 1716645, 1717613, 1718535, 1719195, 1719249, 1725969, 1861545, 1867845, 1870395, 1870995, 1879845, 1886619, 1886745, 1897163, 1898003, 1906613, 1908249, 1914969, 1924419, 1924463, 2068185, 2069445, 2087745, 2094563, 2095613, 2096453, 2097795, 2103969, 2105385, 2105903, 2106699, 2113463, 2115435, 2116695]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([74949, 75495, 81669, 81713, 81795, 82763, 83085, 83603, 83685, 84345, 84399, 84945, 91119, 91163, 91245, 92213, 92535, 93053, 93135, 93795, 93849, 94395, 100569, 100613, 100695, 101663, 101985, 102503, 102585, 103245, 103299, 103845, 110019, 110063, 110145, 111113, 111435, 111953, 112035, 112695, 112749, 113295, 119469, 119513, 119595, 120563, 120885, 121403, 121485, 122145, 122199, 122745, 128919, 128963, 129045, 130013, 130335, 130853, 130935, 131595, 131649, 132195, 138369, 138413, 138495, 139463] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([74949, 75495, 81669, 81713, 81795, 82763, 83085, 83603, 83685, 84345, 84399, 84945, 91119, 91163, 91245, 92213, 92535, 93053, 93135, 93795, 93849, 94395, 100569, 100613, 100695, 101663, 101985, 102503, 102585, 103245, 103299, 103845, 110019, 110063, 110145, 111113, 111435, 111953, 112035, 112695, 112749, 113295, 119469, 119513, 119595, 120563, 120885, 121403, 121485, 122145, 122199, 122745, 128919, 128963, 129045, 130013, 130335, 130853, 130935, 131595, 131649, 132195, 138369, 138413, 138495, 139463] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([886335, 886853, 887649, 888195, 894413, 895785, 896303, 897099, 903819, 903863, 904913, 907095, 913269, 914363, 914685, 915945, 922763, 923813, 924735, 925395, 925449, 932213, 932295, 933263, 1067745, 1075013, 1075335, 1075853, 1083413, 1086045, 1086099, 1086645, 1092945, 1093913, 1094235, 1095495, 1096095, 1102313, 1102395, 1103363, 1104285, 1105545, 1111719, 1113135, 1113735, 1114395, 1114995, 1121295, 1122263, 1122585, 1123103, 1123899, 1130745, 1131713, 1266195, 1272369, 1272413, 1273785, 1274303, 1275099, 1281819, 1281863, 1281945, 1282913, 1283235, 1284549, 1291269, 1291313, 1293203, 1293945, 1293999, 1300719, 1300763, 1301813, 1302653, 1302735, 1303395, 1310295, 1311263, 1312103, 1312899, 1321035, 1321635, 1322295, 1329069, 1329195, 1330163, 1464099, 1470819, 1472753, 1472835, 1473495, 1473549, 1480269, 1480395, 1482203, 1490813, 1492449, 1492995, 1499169, 1500263, 1500585, 1501185, 1501845, 1501899, 1509713, 1510035, 1518069, 1520003, 1520085, 1520745] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1520799, 1527519, 1527645, 1528613, 1663095, 1669313, 1669395, 1670685, 1671945, 1671999, 1678763, 1680135, 1680653, 1681449, 1688213, 1689263, 1689585, 1690103, 1697745, 1698713, 1699035, 1699553, 1699635, 1700295, 1700349, 1700895, 1707069, 1707113, 1708163, 1709085, 1710345, 1717935, 1726013, 1726095, 1727063, 1860999, 1867719, 1868813, 1869135, 1869653, 1869735, 1870449, 1877169, 1877213, 1878263, 1878585, 1879185, 1879899, 1880445, 1886663, 1887713, 1888035, 1888553, 1889295, 1889349, 1889895, 1896069, 1896113, 1898085, 1898745, 1899345, 1905519, 1905563, 1905645, 1906935, 1907453, 1907535, 1908195, 1908795, 1915013, 1915095, 1916063, 1916385, 1916903, 1917645, 1917699, 1918245, 1924545, 1925513, 2059449, 2059995, 2066169, 2066213, 2067263, 2067585, 2068899, 2075663, 2077553, 2077635, 2078349, 2078895, 2085113, 2085195, 2086163, 2086485, 2094519, 2095935, 2096535, 2097249, 2104013, 2104095, 2105985, 2107245, 2113419, 2113545, 2114835, 2115353, 2116095, 2122869, 2122913, 2122995] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([75495, 81669, 82763, 83685, 92213, 94395, 100613, 101985, 102503, 103245, 103299, 110019, 111435, 111953, 112695, 112749, 120885, 121485, 122145, 130013, 131595, 138369, 280245, 281535, 282053, 290663, 290985, 299063, 301035, 302295, 311145, 311745, 317963, 319935, 320595, 327413, 328785, 471849, 472395, 479663, 480503, 481299, 488063, 490695, 490749, 491295, 508335, 517785, 519099, 519645, 525819, 526913, 527235, 527835, 528495, 529095, 670845, 678113, 679035, 679695, 680295, 686469, 687563, 688485, 695919, 697335, 697853, 705413, 705495, 706463, 706785, 714819, 714863, 726945, 733845, 734813, 875469, 875595, 876885, 877485, 884963, 886013, 886935, 887595, 894369, 894495, 895463, 896385, 897045, 897645, 906495, 913313, 913395, 915285, 924135, 925995, 932169, 1073919, 1074045, 1075935, 1076595, 1084463, 1084785, 1092863, 1094753, 1094835, 1095549, 1104203, 1104945, 1104999, 1111763, 1111845, 1113653, 1114449, 1121213, 1123845, 1124445, 1265649, 1273463, 1275645, 1284495, 1292363, 1292685, 1294545, 1302135, 1310169, 1312845, 1319663, 1319745, 1320713, 1322349, 1329113, 1464645, 1471913, 1480313, 1481685, 1482945, 1482999, 1489719, 1489763, 1491135, 1491735, 1499295, 1501103, 1502445, 1508745, 1510553, 1510635, 1511295, 1511895, 1518113, 1519163, 1519485, 1669269, 1671203, 1678719, 1678845, 1680735, 1681395, 1681995, 1690185, 1697663, 1707195, 1716563, 1718453, 1719795, 1867763, 1877295, 1879103, 1888635, 1896195, 1897485, 1898799, 1916985, 2066295, 2068103, 2068845, 2075619, 2075745, 2076713, 2077035, 2078295, 2085069, 2087003, 2087085, 2087799, 2088345, 2094645, 2097195, 2105063, 2106645, 2114513, 2116149, 2123963] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([74949, 81713, 84345, 84399, 84945, 93849, 121403, 128919, 128963, 130335, 130853, 130935, 132195, 138495, 282795, 289569, 291503, 291585, 292245, 299145, 300435, 301749, 308595, 309563, 310403, 318045, 320649, 327369, 329303, 330045, 336863, 478613, 479985, 481245, 489435, 490035, 497513, 498563, 499403, 499485, 506963, 509649, 516369, 518303, 518385, 525863, 535313, 535395, 677063, 677145, 678953, 679749, 689145, 689199, 697013, 699195, 708645, 715913, 716235, 716835, 717549, 724395, 868749, 875513, 876563, 878199, 884919, 885045, 903945, 905235, 905753, 905835, 906549, 915203, 915999, 916545, 922719, 922845, 924653, 1067199, 1073963, 1076649, 1077195, 1083369, 1083495, 1085303, 1085385, 1092819, 1102269, 1103685, 1112813, 1121169, 1123185, 1130619, 1130663, 1272495, 1274385, 1275045, 1283753, 1283835, 1285095, 1291395, 1293285, 1300845, 1303449, 1303995, 1310213, 1311585, 1312185, 1313445, 1319619, 1321553, 1322895, 1470863, 1470945, 1472235, 1474095, 1481363, 1482285, 1483545, 1489845, 1491653, 1492395, 1499213, 1508619, 1508663, 1511349, 1518195, 1521345, 1527563, 1662549, 1670363, 1671285, 1672545, 1679813, 1688169, 1688295, 1690845, 1690899, 1691445, 1697619, 1708485, 1709003, 1709745, 1709799, 1716519, 1716645, 1717613, 1718535, 1719195, 1719249, 1725969, 1861545, 1867845, 1870395, 1870995, 1879845, 1886619, 1886745, 1897163, 1898003, 1906613, 1908249, 1914969, 1924419, 1924463, 2068185, 2069445, 2087745, 2094563, 2095613, 2096453, 2097795, 2103969, 2105385, 2105903, 2106699, 2113463, 2115435, 2116695] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([74949, 75495, 81669, 81713, 81795, 82763, 83085, 83603, 83685, 84345, 84399, 84945, 91119, 91163, 91245, 92213, 92535, 93053, 93135, 93795, 93849, 94395, 100569, 100613, 100695, 101663, 101985, 102503, 102585, 103245, 103299, 103845, 110019, 110063, 110145, 111113, 111435, 111953, 112035, 112695, 112749, 113295, 119469, 119513, 119595, 120563, 120885, 121403, 121485, 122145, 122199, 122745, 128919, 128963, 129045, 130013, 130335, 130853, 130935, 131595, 131649, 132195, 138369, 138413, 138495, 139463] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
