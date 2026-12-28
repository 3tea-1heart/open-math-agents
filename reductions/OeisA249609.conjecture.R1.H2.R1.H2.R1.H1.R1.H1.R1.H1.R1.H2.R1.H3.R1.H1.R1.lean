import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 65 classes mod 198450.
   Unconditionally proves 130/715 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (239 col-22 checks), H2 (165 col-23 checks), and H3 (181 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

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
private def orb1 : Orbit := (3556553, 190459, [
  (360,3100366,0), (720,2453720,1), (1080,1807074,0), (1440,1160428,1), (1800,513782,1), (2160,3423689,0), 
  (2279,2945577,0), (2520,2777043,0), (2880,2130397,0), (3240,1483751,0), (3600,837105,1), (3960,190459,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 1415247716, [
  (119,2943657658,1), (1080,7700646836,0), (7560,5081730536,0), (7679,4776899068,1), (8640,1284301901,0), (15120,8748213356,0), 
  (15239,6610140478,0), (16200,4950784721,1), (22680,2331868421,1), (22799,8443381888,1), (23760,8617267541,1), (30240,5998351241,1), 
  (30359,193795543,1), (31320,2200922606,0), (37800,9664834061,1), (37919,2027036953,0), (38880,5867405426,0), (45360,3248489126,0), 
  (45479,3860278363,0), (46440,9533888246,0), (52920,6914971946,1), (53039,5693519773,1), (54000,3117543311,1), (60480,498627011,0), 
  (60599,7526761183,0), (61560,6784026131,1), (68040,4165109831,0), (68159,9360002593,0), (69120,367681196,1), (75600,7831592651,0), 
  (75719,1110416248,1), (76680,4034164016,0), (83160,1415247716,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 90685455631, [
  (71820,124758030706,0), (539939,23643225953,0), (638820,280293218206,0), (669179,305530262153,1), (979020,158042560831,0), (1620479,124625557403,1), 
  (1690020,267534395206,0), (2056439,265858420328,0), (2453339,104723966078,0), (2754479,280160744903,0), (2956320,111895517581,0), (3247020,61610744581,1), 
  (3284939,75068590328,0), (3393839,199501677953,1), (3729600,227521857256,1), (4437839,17624261078,1), (4702439,269487574703,0), (4811339,34634379203,1), 
  (5224320,15463701331,1), (5515020,324465211456,0), (5893020,68869053331,1), (5997600,131090041006,1), (6082020,120714115831,1), (6622679,44231147153,1), 
  (8009939,4559305328,0), (8350020,24282299581,1), (8406839,202711134203,1), (9347339,297488846078,1), (9611939,190065876578,1), (9760320,181886351956,0), 
  (10478520,163325819581,0), (11128439,72994787828,0), (11826479,87297112403,0), (12545939,267413772203,0), (13710179,297753502778,1), (13891500,308434718131,1), 
  (14147939,93634060328,0), (15592500,56467714381,1), (15664439,335849254703,1), (16061339,174714800453,0), (16382520,71979757081,0), (16434839,191724918578,1), 
  (17779979,185284280528,1), (17860500,319322181256,1), (18215939,326517143453,1), (18683939,356488527203,0), (19663679,36454387778,0), (20200439,239417438453,1), 
  (20249820,184997055706,1), (20597339,78282984203,0), (20898479,253719763028,0), (20968020,166436523331,0), (21107520,290247470206,0), (21485520,34651312081,1), 
  (22014839,272701968578,0), (23084820,244100426956,1), (23236020,70004707081,1), (23885820,190082809456,1), (24199679,299308854653,0), (25133339,341137451078,0), 
  (25397939,233714481578,0), (25504020,332859173956,1), (25506839,358147569203,0), (25771439,250724599703,1), (26720820,249186180706,1), (26851979,351706931153,1), 
  (26924339,193280270453,1), (27061020,126935523331,1), (27287939,133653510953,1), (28917000,118681789381,1), (29038320,80788480081,0), (29329020,30503707081,0), 
  (29669339,244705634828,1), (29707020,134193832081,1), (29811600,196414819756,1), (29933939,137282665328,1), (30307439,154292783453,1), (31752000,177785160631,0), 
  (31823939,37221694703,0), (31854179,271312520903,1), (31975020,37762015831,0), (32164020,89607078331,0), (33241439,231640679078,0), (33271679,106445222153,0), 
  (33453000,285104440006,1), (33574320,247211130706,0), (33865020,196926357706,1), (34243020,300616482706,1), (34292520,228650598331,1), (34469939,40850849078,1), 
  (34578839,165283936703,1), (34843439,57860967203,1), (34942320,348728700706,0), (35996339,416637953,1), (36359939,300076161578,1), (36560520,132218782081,0), 
  (37210320,252296884456,1), (37777320,48545788831,1), (37777439,135208862828,1), (38033100,295957339756,0), (38174339,333360691703,1), (38828520,35786965831,1), 
  (39005939,303705315953,1), (39406500,121792493131,1), (39973500,277327680631,1), (40045320,311400255706,0), (40158839,246260986703,1), (40301100,199525523506,0), 
  (40423439,138838017203,0), (40532339,263271104828,1), (40796939,155848135328,1), (40926179,78448888403,1), (41096520,298641432706,1), (41292839,42509891078,0), 
  (41795820,346753650706,1), (42241500,180895864381,0), (42313320,214968439456,0), (42464520,40872719581,0), (42569100,103093707256,0), (42710339,236928875453,0), 
  (43011479,53079371153,1), (43477679,69116777153,1), (44428979,247498355528,1), (44509500,84464048131,0), (44630820,46570738831,1), (44837100,6661891006,0), 
  (44921520,355572248956,0), (45068339,166839288578,0), (45299520,99976090831,0), (45332939,59416319078,0), (45431939,107212529078,0), (45462179,341303355278,0), 
  (46777500,347318515006,1), (46879679,176436056528,1), (46898820,309425205706,1), (47189520,259140432706,0), (47246339,140497059203,1), (47699820,255407588206,0), 
  (47756520,55389337081,0), (48013679,331971244028,0), (49166820,212993389456,0), (49868939,322270785953,0), (49885020,194432857081,0), (49967939,10780712828,1), 
  (50629439,101509572203,1), (50790600,202636227256,0), (51357600,358171414756,0), (51385439,205199697203,0), (51415679,80004240278,1), (52731000,184006568131,1), 
  (52802820,218079143206,1), (53521020,199518610831,1), (53625600,261739598506,0), (53936939,195867585953,1), (53967179,70672129028,1), (54900839,112500725453,0), 
  (55070820,121647326956,1), (55120320,49681442581,1), (55165439,5077755953,0), (55274339,129510843578,1), (55538939,22087874078,0), (55978020,154931857081,0), 
  (56582939,199496740328,1), (56619479,123070205528,0), (57085679,139107611528,0), (57388320,312535909456,1), (57679020,262251136456,1), (57834000,146678123131,0), 
  (58036979,317489189903,0), (58057020,6654978331,0), (58161600,68875966006,1), (58246020,58500040831,1), (59535000,253997402506,0), (59810339,33079027328,0), 
  (60074939,284942340953,1), (60102000,50246306881,1), (60325020,269509445206,1), (60374520,197543560831,0), (60514020,321354507706,1), (61118939,103064924078,1), 
  (61155479,26638389278,0), (61227839,227498011703,0), (61591320,113870567581,1), (62491320,275207464456,0), (63008939,3003953453,0), (63039179,237094779653,0), 
  (63292320,221189846956,0), (63859320,17438751331,0), (64346339,295933494203,1), (64910520,4679928331,1), (65390339,114056077328,1), (65488500,90685455631,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 168211969543, [
  (135299,98265230834,1), (268499,40514768834,0), (551999,238044456959,1), (617400,238133677168,1), (664499,179558288834,1), (952679,186676369034,0), 
  (1345799,697760834,1), (1515780,254088131068,0), (1742580,67134835693,1), (1874999,81990818834,0), (2158499,279520506959,1), (2649780,37894220443,1), 
  (2876580,210227208193,1), (2885400,165032139043,1), (3065580,114313842568,0), (3950280,156372532318,1), (4178279,254455147409,1), (4199580,257406215068,1), 
  (4294080,29806390693,1), (4366080,232792154443,0), (4671299,25163692709,1), (4954799,222693380834,0), (5144580,137125670068,0), (5333580,41212304443,0), 
  (5367780,335237997943,1), (5371499,3186323834,0), (6634080,159690616318,0), (6788999,272262198209,1), (6901499,213776030084,1), (6906179,23364422159,0), 
  (7768080,302782988818,0), (8395499,313738248209,0), (8678999,151981653209,1), (11475299,95154527084,1), (11608499,37404065084,1), (11725679,147792572159,1), 
  (12009179,345322260284,1), (12402299,159343652084,0), (13309499,144723344459,1), (13426679,255111851534,0), (13498499,276409803209,0), (13705499,283766864459,1), 
  (13710179,93355256534,1), (14458500,196208303293,1), (14723280,78604938568,0), (14972580,179638621318,0), (15234779,53814755534,0), (15518279,251344443659,0), 
  (15876000,15787485793,0), (16140780,257470404193,1), (16201080,95131169443,1), (16726500,123106765168,1), (17051580,202450448818,0), (17221799,283771802084,1), 
  (17240580,106537083193,1), (17274780,41276493568,0), (17335080,238223541943,1), (17407080,81923022568,1), (17505299,122015207084,0), (18246179,20253718409,1), 
  (18374580,249629455693,1), (18408780,184368866068,1), (18469080,22029631318,0), (18541080,225015395068,0), (18922799,31804798334,1), (19663679,289329592784,1), 
  (19675080,8821484443,0), (19735499,310627544459,1), (19942499,317984605709,0), (22038779,123805589909,0), (24365999,303369235709,1), (24649499,141612640709,0), 
  (25159799,66022539584,0), (25329780,25451405443,1), (25565400,152589324043,1), (26255999,183088690709,1), (26365500,261533082043,0), (26463780,168543777943,1), 
  (26699400,295681696543,0), (26747280,204316871068,0), (27833400,79487785918,1), (27881280,347409243568,1), (28047780,322795182943,1), (28275779,158023331159,0), 
  (28768799,288018159584,1), (28917000,224204637043,1), (28967400,222580158418,0), (29015280,131215332943,0), (29052299,126261564584,0), (29147580,171861861943,0), 
  (29181780,106601272318,1), (29468999,266040790709,0), (29586179,17143014659,0), (29767500,331523916418,0), (30051000,8010726418,0), (30262799,28694094584,1), 
  (30998999,117344213834,0), (31287179,124462294034,0), (31449780,33499734193,0), (31510080,230446782568,1), (31699080,134533416943,0), (31865580,109919356318,0), 
  (33095279,282451481159,0), (35005799,322235900834,1), (35289299,160479305834,0), (35705999,300258531959,1), (36106679,248890444034,0), (36499799,62911835834,0), 
  (37235999,151561955084,1), (37240679,320436630284,1), (37312499,341734581959,1), (37519499,349091643209,1), (37524179,158680035284,0), (38654280,269641649818,1), 
  (39332279,316669222409,0), (39504780,17674646068,0), (39690000,146437043293,0), (39788280,53447739193,1), (40540500,253756322668,0), (40638780,160767018568,1), 
  (40922280,196540111693,1), (41088780,171926051068,1), (41157900,323678030293,0), (41319299,187339985834,1), (41602799,25583390834,1), (41674500,37562412043,1), 
  (42188580,20992730068,1), (42226499,172719678209,0), (42291900,107484119668,0), (42343679,283108185284,1), (43020299,294659265209,1), (43356780,98824512943,0), 
  (43417080,295771561318,0), (43549499,16666040084,1), (43606080,199858195693,1), (44551080,79577650693,1), (44834580,115350743818,0), (44906580,318336507568,0), 
  (45569279,350886963659,0), (46345799,319125197084,0), (46629299,157368602084,1), (47045999,297147828209,0), (47839799,59801132084,1), (48179999,9407731334,1), 
  (48463499,206937419459,1), (48575999,148451251334,0), (48580679,317325926534,1), (50069999,248413469459,1), (52373279,61591514909,0), (52447500,319081101418,0), 
  (52545780,226091797318,0), (52582799,353342938334,1), (52731000,354854194543,1), (53282999,331365569459,1), (53865000,138660283918,0), (53963280,45670979818,0), 
  (54129780,21056919193,1), (54190080,218003967568,1), (54198900,172808898418,0), (54360299,291548561459,0), (54812999,182668992584,1), (54983999,79398565709,0), 
  (54999000,281752656418,0), (55096499,20912397584,0), (55263780,164149291693,0), (55324080,1810056943,1), (56133000,65558745793,0), (56306999,282631210709,1), 
  (56458080,144902429443,0), (56647080,48989063818,0), (56741580,180675522568,1), (56813580,24375003193,1), (57192779,186019664909,1), (57815280,126820846693,0), 
  (57875580,323767895068,1), (57947580,167467375693,1), (58326779,257565851159,1), (58896299,218447023334,0), (59081580,310559748193,1), (59103299,225804084584,0), 
  (59637179,116685534659,0), (59803499,203826715709,0), (60215580,94365837568,0), (61333499,55130138834,1), (61616999,252659826959,1), (64206299,188475639584,1), 
  (64452780,291416576068,0), (64688400,59268211543,0), (64971900,95041304668,0), (65340299,260021825834,1), (65416799,90908169584,1), (65488500,168211969543,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 178489924306, [
  (56700,337757956306,0), (567000,334025111806,0), (1844939,209465146853,1), (2002439,111305161853,0), (2835000,237593295556,1), (3419939,305724146228,1), 
  (8278200,78014193181,1), (8352839,48157875728,1), (8404200,112577568181,0), (10105200,219896847556,1), (10349939,298120203728,1), (10672200,16145751931,0), 
  (12888839,311012342603,1), (12940200,279000218806,0), (13891500,36952903681,1), (15592500,144272183056,0), (16159500,299807370556,0), (17424839,214580526353,1), 
  (18427500,203375554306,0), (19421939,105256571228,0), (19579439,7096586228,0), (21035700,343979363806,0), (21161700,19256455681,0), (21960839,118148710103,0), 
  (22540439,173692053728,1), (23870700,43796451931,0), (23957939,8824754978,1), (24115439,269951053103,0), (25532939,105083754353,0), (25929839,303235583228,0), 
  (26138700,306650918806,1), (26649000,302918074306,0), (29048339,12384782603,0), (31185000,110054441806,0), (31651200,22367159431,0), (31752000,265589629306,0), 
  (33919200,285221626306,1), (36628200,309761622556,0), (37565939,78815589353,0), (37723439,339941887478,0), (40117439,69483478103,0), (42241500,268700333056,0), 
  (42656339,82375616978,0), (44073839,276794601353,0), (44653439,332337944978,1), (44849700,50017859431,0), (44975700,84581234431,0), (46070939,167470646228,1), 
  (46777500,75836700556,0), (47243700,347435701306,0), (48609839,180362785103,1), (49511700,251003885056,1), (50078700,47252789431,1), (50606939,71038829978,0), 
  (51728339,248798267603,0), (53725439,139474312478,1), (55300439,235733311853,1), (55566000,330914408056,0), (57681839,346785435728,1), (57733200,350546405056,0), 
  (59678939,237461480603,0), (60233339,337453324478,0), (62710200,278654585056,0), (62797439,305896963103,1), (62836200,313217960056,1), (62954939,207736978103,0), 
  (63351839,46602523853,1), (65488500,178489924306,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 144187790518, [
  (283500,179960883643,0), (698339,293891629109,0), (818039,209626120859,1), (1322039,81741633359,1), (1417500,323053256143,1), (2778300,279192333268,0), 
  (6141539,206169783359,1), (6935339,328109370359,1), (7093800,304769230768,0), (7218839,166352775359,0), (7338539,82087267109,0), (8227800,88575320143,1), 
  (8472539,153633453359,1), (12378539,240387524609,0), (13324500,29091751768,1), (13455839,200570516609,0), (13575539,116305008359,0), (15592500,315276496768,1), 
  (15876000,351049589893,1), (17236800,307188667018,0), (17991839,127468978484,0), (18899039,112848670859,0), (19692839,234788257859,1), (19812539,150522749609,1), 
  (20134800,153900098893,1), (22686300,116571653893,1), (24512339,359216407859,0), (24632039,274950899609,1), (25136039,147066412109,1), (25929839,269005999109,0), 
  (26049539,184740490859,1), (26333039,22983895859,0), (27783000,57088085518,0), (30239039,109737967109,0), (30749339,34147865984,1), (31411800,299411907643,0), 
  (34593300,181896432643,0), (35852339,356105704109,0), (37389539,181629787109,1), (39690000,122412864268,1), (40540500,229732143643,1), (40824000,265505236768,1), 
  (41958000,49311326143,0), (42089339,31037162234,1), (43910039,54090933359,1), (44452800,148542775768,1), (45870300,327408241393,0), (46500300,247221211393,1), 
  (47634300,31027300768,1), (47816039,140845004609,0), (48326339,65254903484,1), (48729539,178519083359,0), (48768300,174119673268,1), (48950039,212391190859,0), 
  (49051800,209892766393,1), (50147039,88308674609,0), (53865000,114636104893,0), (56133000,41534566768,0), (56359800,213867554518,0), (57777300,33446737018,1), 
  (58911300,176539109518,1), (59666339,62144199734,1), (60958800,275217545143,0), (61203539,246954565859,0), (61809300,23250541393,0), (62092800,59023634518,0), 
  (63226800,202116007018,1), (65488500,144187790518,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 452812415399, [
  (16200,547093402199,1), (45360,81581029874,0), (45479,431303863162,1), (61560,175862016674,1), (90720,769046558624,0), (136080,397815173099,0), 
  (136199,60072477637,1), (158760,741547937474,1), (197640,120864774374,1), (204239,46323167062,1), (220320,464597538749,0), (243000,808330303124,0), 
  (249480,1057782080699,0), (265680,93366153224,1), (272160,342817930799,1), (288360,437098917599,0), (294840,686550695174,0), (294959,733788695812,0), 
  (311040,780831681974,0), (317520,1030283459549,1), (340200,315319309649,1), (362999,720039385237,1), (379080,753333060824,0), (385560,1002784838399,0), 
  (408240,287820688499,0), (430920,631553452874,1), (447120,725834439674,0), (453600,975286217249,0), (453719,348807999712,0), (469800,10870289774,1), 
  (476280,260322067349,1), (498960,604054831724,1), (515160,698335818524,0), (521759,335058689137,0), (537840,1042068582899,0), (544320,232823446199,0), 
  (560520,327104432999,1), (612360,205324825049,1), (612479,1022524217887,1), (628560,299605811849,1), (635040,549057589424,1), (651240,643338576224,1), 
  (657720,892790353799,1), (673920,987071340599,1), (680519,1008774907312,1), (696600,272107190699,1), (719280,615839955074,0), (725760,865291732649,0), 
  (741960,959572719449,0), (748440,150327582749,0), (771120,494060347124,0), (771239,637543521787,0), (816480,122828961599,0), (832680,217109948399,0), 
  (839160,466561725974,0), (839279,623794211212,0), (855360,560842712774,1), (861840,810294490349,0), (878040,904575477149,1), (907200,439063104824,1), 
  (929880,782795869199,0), (929999,252562825687,0), (946080,877076855999,0), (952560,67831719299,1), (968760,162112706099,0), (975240,411564483674,0), 
  (998039,238813515112,1), (1014120,849578234849,0), (1020600,40333098149,0), (1036800,134614084949,0), (1043280,384065862524,0), (1059480,478346849324,0), 
  (1065960,727798626899,0), (1088640,12834476999,1), (1088759,926279043862,0), (1104840,107115463799,0), (1111320,356567241374,1), (1134000,700300005749,0), 
  (1150200,794580992549,0), (1156799,912529733287,1), (1218240,767082371399,0), (1224720,1016534148974,0), (1240920,52118221499,1), (1247519,541298347762,0), 
  (1263600,395850985874,1), (1270080,645302763449,1), (1315440,274071377924,1), (1315559,527549037187,0), (1338120,617804142299,0), (1383480,246572756774,0), 
  (1406160,590305521149,1), (1406279,156317651662,1), (1422360,684586507949,0), (1428840,934038285524,1), (1445040,1028319272324,1), (1451520,219074135624,1), 
  (1467720,313355122424,0), (1474200,562806899999,1), (1474319,142568341087,1), (1496880,906539664374,1), (1513080,1000820651174,1), (1519560,191575514474,1), 
  (1535760,285856501274,1), (1564920,879041043224,1), (1565039,830033869837,0), (1587600,164076893324,0), (1603800,258357880124,0), (1626480,602090644499,0), 
  (1632960,851542422074,1), (1633079,816284559262,0), (1655640,136578272174,0), (1671840,230859258974,0), (1694520,574592023349,1), (1717200,918324787724,0), 
  (1723680,109079651024,0), (1723799,445053173737,0), (1746360,452812415399,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 663528886399, [
  (1200539,924313859312,1), (2041200,753117154399,0), (3507300,406851388399,1), (4592700,865102489399,0), (4908719,358974559787,1), (5103000,887499556399,0), 
  (6439619,392570160287,1), (8947379,847950526112,1), (9695700,11214310024,1), (10376219,17019340412,0), (11907119,50614940912,1), (12009179,915141727112,1), 
  (13958039,126418347437,0), (14458619,106607608412,0), (14563800,892121173399,1), (14798700,235184980024,1), (15114719,582945229787,0), (15309000,257582047024,0), 
  (17115300,1004106508399,0), (18816300,904549024,0), (19663679,5260880237,0), (19901700,459155650024,0), (20081639,260800749437,1), (20582219,240990010412,1), 
  (22218300,150218329024,1), (23814000,630866497024,1), (24032700,948424911274,0), (24164039,350389017437,0), (24300119,784518832787,1), (24664619,330578278412,0), 
  (25004700,683126320024,0), (25184639,372786084437,0), (25685219,352975345412,1), (26365500,742851832024,1), (27321300,374188999024,0), (28066500,817508722024,1), 
  (29022300,448845889024,1), (29135700,94536731899,1), (29267039,462374352437,1), (29403119,896504167787,0), (29767619,442563613412,0), (30107700,907096990024,0), 
  (32319119,498556280912,0), (32975219,974893902287,1), (34972679,341216885237,0), (35210700,53208810649,1), (37013879,386011019237,0), (37422119,610541615912,0), 
  (39341700,542478071899,0), (39565379,442003686737,0), (43181219,121005722912,0), (43545719,744924017912,0), (44331300,42899049649,1), (45181800,80227494649,0), 
  (45416700,501150150649,0), (45927000,523547217649,1), (46996200,878434076899,0), (47127539,854323024937,0), (47263619,210593990912,1), (47730179,621180222737,0), 
  (48148139,876720091937,0), (49329000,672860997649,0), (49771379,665974356737,0), (50519700,725120820649,0), (52366619,322579325912,1), (53071200,837106155649,1), 
  (53251139,988705426937,1), (53581500,859503222649,1), (54650700,136531232524,0), (55282619,1002490288412,1), (55622700,949091490649,0), (56303219,1024887355412,1), 
  (56983500,1008817002649,0), (57333539,434845562,0), (57834119,1058482955912,0), (58684500,5615043274,0), (59753700,360501902524,1), (62305200,472487237524,0), 
  (63039179,957136227737,1), (63277200,207188646274,1), (64988039,168412848062,1), (65590679,1013128895237,1), (68145300,10236660274,0), (69846300,84893550274,0), 
  (70227119,714527998412,0), (70931700,543144651274,1), (71111639,302795250062,1), (72734879,92049514862,1), (73248300,234207330274,1), (75062700,1032413912524,0), 
  (75330119,826513333412,0), (77614200,66540398149,1), (77837879,204034849862,0), (78246119,428565446537,1), (78351300,458178000274,1), (81137700,991085991274,1), 
  (82717200,290511068149,1), (83689200,25212476899,0), (84369719,562947848537,0), (85155300,756805560274,1), (85268700,402496403149,1), (86240700,137197811899,0), 
  (87951539,672346855562,0), (88452119,652536116537,0), (88792200,249183146899,0), (88972139,694743922562,1), (89108219,51014888537,1), (89472719,674933183537,1), 
  (90258300,980776230274,1), (91343700,361168481899,1), (91854000,383565548899,0), (93190619,140603156537,0), (95256000,532879328899,1), (96446700,585139151899,1), 
  (96762719,218992891037,0), (98026200,962423078149,0), (98157539,896317525562,1), (98293619,252588491537,0), (98760179,663174723362,1), (98763300,276201830899,1), 
  (98998200,697124486899,1), (101549700,809109821899,1), (103761119,988492121537,1), (103863179,775160058362,0), (104101200,921095156899,1), (105812039,1064295528062,1), 
  (106968719,442963561037,0), (107163000,1055477558899,1), (107333219,1066881856037,0), (108966179,887145393362,0), (110565000,126932489524,1), (111051119,532551829037,0), 
  (111755700,179192312524,1), (113221800,910785395899,0), (113335200,556476238774,1), (113558879,987932194862,0), (114307200,291177647524,0), (114817500,313574714524,0), 
  (115773300,1022770730899,1), (115886700,668461573774,0), (116518619,190596609662,0), (116858700,403162982524,1), (119726219,722926898537,0), (120090719,268986344162,1), 
  (121121039,322392683687,0), (121621619,302581944662,0), (123427800,280867886524,0), (123541200,1004417578774,0), (123672539,378385351187,1), (124278300,318196331524,0), 
  (124513200,739118987524,0), (124829219,834912233537,1), (126829800,430181666524,0), (128644200,150529399399,1), (129276119,470559947162,1), (129796139,512767753187,1), 
  (130296719,492957014162,1), (131195700,262514734399,0), (131827619,526552614662,1), (132167700,1075074992524,0), (133747200,374500069399,1), (133878539,602356021187,1), 
  (134379119,582545282162,1), (134484300,766137671524,0), (135035219,1058882903537,1), (136080000,168926990149,1), (138736800,952779896524,1), (139117619,70612322162,1), 
  (139482119,694530617162,1), (139584179,481198553987,1), (139587300,990108341524,1), (140332500,355569215149,1), (142138800,24234827149,0), (142689719,149002056662,0), 
  (143054219,772920351662,0), (144084539,826326691187,0), (144585119,806515952162,1), (144687179,593183888987,0), (144925200,557142818149,1), (145435500,579539885149,1), 
  (146504700,934426744399,1), (147136619,862508619662,0), (147656639,904716425687,1), (149688119,918501287162,0), (150028200,781113488149,1), (152239619,974493954662,0), 
  (152344800,472176167149,1), (152579700,893098823149,1), (154159200,192523900024,0), (154896300,584161502149,1), (155131200,1005084158149,0), (157444679,873147226487,1), 
  (157862639,50828246312,1), (158363219,31017507287,0), (159043500,98936155774,1), (160234200,151195978774,0), (160414139,106820913812,1), (160744500,173593045774,1), 
  (160914719,87010174787,0), (161945039,140416514312,1), (162445619,120605775287,1), (162547679,985132561487,0), (162550800,920117507149,0), (164365200,640465240024,0), 
  (164997119,176598442787,0), (165337200,375166648774,1), (166698000,434892160774,1), (167048039,252401849312,0), (167650679,19259047112,0), (167653800,66229327774,1), 
  (169354800,140886217774,1), (169599539,308394516812,0), (169691879,64053181112,0), (170205300,178214662774,1), (170440200,599137318774,0), (170756219,764921399162,1), 
  (170950500,621534385774,0), (172019700,976421245024,1), (172991700,711122653774,0), (174702539,420379851812,0), (174838619,854509667162,0), (175203119,400569112787,1), 
  (175543200,823107988774,1), (175723139,442776918812,0), (176223719,422966179787,1), (176904000,882833500774,0), (177346379,232031183612,1), (178605000,957490390774,1), 
  (178775219,478958847287,0), (179674200,234518400649,0), (180306119,512554447787,1), (180408179,299222384612,0), (182449379,344016518612,1), (184777200,458489070649,0), 
  (184908539,644350521812,0), (187328700,570474405649,1), (187552379,456001853612,0), (188300700,305175814399,1), (188480639,722740256312,0), (188616719,79011222287,0), 
  (189661500,364901326399,1), (190512119,736525117787,1), (190852200,417161149399,1), (192563039,812328524312,0), (193063619,792517785287,1), (193583639,834725591312,1), 
  (193719719,190996557287,1), (193914000,551543551399,1), (194869800,182880718399,0), (194983200,906430410649,1), (195717179,635178389612,0), (195720300,220209163399,1), 
  (196465500,663528886399,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 564691428001, [
  (3162899,1805584791938,1), (7382340,1703955569401,0), (12145259,1054435750988,0), (12954060,1426335628726,0), (13335840,1475318843776,0), (14957579,1117458608963,1), 
  (17860500,3112357799251,0), (19663679,2305125300713,1), (20060579,2405289961463,1), (20116199,2850470181563,0), (26636699,1262455917188,1), (26660340,655648405651,0), 
  (31196340,789408666901,0), (34927200,947930130001,0), (35180460,788330289601,0), (35721000,2426447622376,0), (35959259,597162299738,0), (37133759,893567928488,0), 
  (42139440,2001338847901,0), (43103340,332135215651,0), (46165259,3172825004738,1), (46675440,2135099109151,1), (51268259,1227079809113,1), (52787700,262019953126,0), 
  (53581500,1740537445501,0), (60963840,2879801586901,1), (64535940,1449188932276,0), (65726759,1642358759738,1), (70648200,2809686324376,1), (70829759,2930190112238,0), 
  (73642079,2993212970213,0), (73697699,204816642188,1), (74604899,433764438188,1), (77860440,629518494151,0), (78824340,2193891410026,0), (80241840,1831494423151,1), 
  (80823960,113307575851,1), (85321199,3138210278438,1), (88508700,2123776147501,0), (88761960,1964176307101,0), (91105679,933304946963,0), (95720940,3177184865401,1), 
  (95818259,2769322289738,1), (98102340,1145584246276,1), (98684460,2660973947101,0), (99746759,527171465363,1), (102256560,1230361292476,0), (108591959,2759412476363,0), 
  (113694959,813667280738,0), (114205259,942450415988,1), (114545340,822071056276,1), (115962840,459674069401,0), (118797959,2101498633238,0), (119308259,2230281768488,1), 
  (120117060,544451115601,0), (122120579,2293304626463,0), (124411259,284536572863,1), (127223579,347559430838,1), (127279199,792739650938,0), (128186399,1021687446938,0), 
  (132382199,2080571003438,1), (137429579,2923222135838,1), (137485199,134825807813,0), (138359340,3141100701901,1), (138902699,492556739063,1), (142343460,3140022324601,0), 
  (149302440,1119454334776,0), (149399759,123668750363,1), (149790179,2809059308213,1), (154502759,1411500102863,0), (154893179,863314112588,0), (158431259,2402925826613,1), 
  (159605759,2699331455363,0), (160203960,2454112147726,0), (162173459,113758936988,0), (164708759,753586259738,0), (167276459,1401590289488,1), (168126840,1997917073776,1), 
  (172379459,2689421641988,1), (172889759,2818204777238,1), (173553959,2985827270738,0), (173698560,1720297133101,1), (177992759,872459581613,1), (178064460,1768201970851,1), 
  (178605000,172742755501,1), (181767899,1609610455688,0), (185023440,2981210529151,0), (186870899,2897441808188,1), (188198759,214545738488,1), (191973899,951696612563,1), 
  (192484199,1080479747813,1), (195924960,1082291793976,1), (196169699,2010580169063,1), (198268679,2109150964463,0), (208084259,1999423111613,0), (209419560,348476779351,1), 
  (214326000,2034498949876,0), (218290259,1341509268488,1), (223393259,2629340620988,0), (227661840,2945126365651,0), (231063959,1331599455113,1), (232238459,1628005083863,1), 
  (239489579,2811236800838,0), (239568840,2487852914401,0), (241780259,802468747238,0), (244592579,865491605213,1), (244648199,1310671825313,0), (245555399,1539619621313,0), 
  (249506460,2258137811476,1), (249695579,2153322957713,0), (249751199,2598503177813,1), (254798579,207577762088,0), (255761399,881705778188,0), (256465440,237569821651,1), 
  (256953179,751328777588,1), (257429340,1801942737526,1), (261001440,371330082901,0), (262056179,2039160130088,1), (266768759,641600924738,0), (267113700,1731827475001,0), 
  (267159179,93414934463,1), (267907500,3210344967376,1), (271871759,1929432277238,0), (272262179,1381246286963,0), (274325940,2785236192901,0), (275289840,1116032560651,1), 
  (276974759,3217263629738,0), (278861940,2918996454151,1), (280716959,928096740113,1), (284974200,1045917298126,0), (285819959,2215928092613,1), (289748459,3207353816363,0), 
  (290922959,270182896988,1), (294851459,1261608620738,0), (295149960,1583115097726,0), (299103840,201485658151,1), (299136899,2127542630063,1), (303332699,3186426186563,1), 
  (304239899,181797434438,1), (316582560,2700168814351,1), (316964340,2749152029401,1), (321489000,1152614436751,1), (327907440,727505662276,0), (328871340,2291878578151,0), 
  (330288840,1929481591276,0), (332443440,861265923526,1), (334298459,1516019748863,0), (334824840,2063241852526,1), (339349500,466704259876,0), (339401459,2803851101363,0), 
  (349607459,2145937258238,0), (350303940,175355746651,0), (356416200,1535853138751,1), (356669460,1376253298351,0), (357821399,769720443188,0), (363628440,2589261856651,0), 
  (366591960,2073050938351,0), (366803759,18571402238,1), (368027399,111806600063,0), (368164440,2723022117901,0), (370164060,642438283726,1), (374276700,849942961876,0), 
  (375070500,2328460454251,0), (379425179,2557092304463,0), (386024940,2037111941026,1), (386398199,1514422920938,1), (388406340,5511321901,0), (389631179,1899178461338,0), 
  (392931000,1642550277376,0), (392982959,158197561988,0), (396911459,1149623285738,0), (402014459,2437454638238,1), (403188959,2733860266988,1), (403885440,1351201764151,0), 
  (405926759,191215460363,0), (406266840,2553177693151,1), (410791500,956640100501,1), (415543079,1971346788338,1), (418173840,2095904241901,1), (419591340,1733507255026,1), 
  (420385259,606494410988,0), (423745560,1818284301226,0), (425488259,1894325763488,0), (428652000,270729923626,1), (433006679,3145015313213,0), (433459199,456783645938,0), 
  (436034340,1409994065026,1), (439606440,3212957958526,1), (439979699,2102345929688,0), (441987840,1181357339401,1), (445082699,156600734063,0), (445718700,1339878802501,0), 
  (448315679,541356274463,1), (451667459,2033951923238,1), (452930940,2393287520401,1), (455894460,1877076602101,1), (456770459,88206727613,1), (459508259,779138469113,1), 
  (460698959,1079632451363,1), (463832460,494368785226,0), (465801959,2367463803863,1), (473172840,2909353272526,1), (475327440,1841137604776,1), (479069759,2482248772238,0), 
  (480293399,2575483970063,0), (481439700,3201634996876,1), (487040699,1044706654688,0), (491033340,2223443095651,1), (492143699,2332538007188,1), (493187940,1155227427901,1), 
  (495187560,2308220141851,1), (496794179,3075024478838,1), (497246699,386792811563,1), (499300200,2515724820001,0), (500094000,760665764251,1), (501897179,1129279283213,1), 
  (508893840,1537532918776,1), (511048440,469317251026,1), (513048060,1622309964976,0), (513429840,1671293180026,1), (518192759,2654892830363,1), (519383459,2955386812613,1), 
  (520557959,18215893238,1), (525336840,1214019728776,1), (526754340,851622741901,0), (530908560,936399788101,0), (532651259,3070171780988,1), (535274460,984304625851,0), 
  (537754259,1124426585363,0), (542233440,2197313184151,0), (542857259,2412257937863,0), (543197340,528109551901,1), (546769440,2331073445401,0), (550375679,429370939463,1), 
  (552245699,1332446751563,1), (553134960,298394448976,0), (553675500,1936511781751,1), (560093940,1511403007276,0), (561057840,3075775923151,1), (562475340,2713378936276,1), 
  (563057460,995192088976,0), (564629940,1645163268526,1), (566629560,2798155982476,0), (569036459,2551884097613,1), (570995460,2846060820226,1), (571774259,9239290988,1), 
  (572964959,309733273238,0), (576877259,1297070643488,1), (577954440,825492830401,1), (580335840,2027468759401,1), (580917960,309281912101,0), (581980259,2584901995988,1), 
  (589396500,564691428001,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 2027495741749, [
  (623700,3184055395999,1), (1803179,526143897287,1), (2125440,1349415650599,0), (4464299,1556326027187,0), (5284559,1598279051762,0), (5851559,1046129136137,1), 
  (6600960,2103595405774,1), (7228440,1111446813724,1), (12825540,3175532067724,0), (16567859,1281298339637,0), (19663679,918092569787,0), (23145059,1990227724262,0), 
  (25515000,837651557374,1), (25992360,2492744444899,1), (27113940,569073395599,1), (34428359,1673247012137,1), (37524179,1310041242287,1), (37615860,1411774891774,0), 
  (40185299,2340223372187,1), (41005559,2382176396762,0), (41572440,1511616631849,0), (41890079,3202282333412,0), (42963599,604761750062,1), (45500940,943468811224,0), 
  (46335359,3012404976512,0), (47372040,1179571225849,0), (51098040,3007554065224,1), (52288859,2065195684637,0), (58045799,2732172044687,0), (59433059,2221975153637,0), 
  (60824099,996710422562,1), (63628859,722927016512,1), (65386440,401095393099,1), (68762099,2967341248187,1), (68890500,431704717999,0), (70149359,2457144357137,1), 
  (73245179,2093938587287,1), (74617200,1350295535374,0), (76613040,1817709880849,0), (77611079,752603130287,0), (78684599,1388659095062,1), (79720200,1112326698499,1), 
  (79844940,1343638629349,0), (80594460,269835545149,0), (81489359,1114875689012,1), (81716040,1579741043974,1), (84947940,1105669792474,1), (95154059,3005872498637,1), 
  (99349859,1506824361512,1), (107163000,263726715499,0), (112266000,25757878624,1), (113864940,2990756264974,0), (118866960,101857542649,0), (119494440,2343285498724,0), 
  (123095700,706379859124,1), (123730859,399413826512,1), (123969960,3097465253899,1), (129469860,361912376149,0), (130308059,1108343211137,0), (130875059,556193295512,0), 
  (135070859,2290721706512,0), (137781000,2069490242374,1), (138258360,491006581774,1), (139379940,1800912080599,0), (141591359,791362499012,1), (142884000,1831521405499,0), 
  (147348299,1458338859062,0), (148168559,1500291883637,1), (153498359,2130520463387,1), (153838440,2743455316849,1), (154535040,2649378747724,0), (157766940,2175307496224,0), 
  (158064599,1693508062562,0), (159638040,2411409910849,0), (162547679,820105401662,1), (165208799,1850287531562,1), (166596059,1340090640512,1), (167742360,193934373649,0), 
  (167987099,114825909437,1), (168467040,767847365224,1), (171358859,2522469135887,1), (172845360,3189542084899,1), (177312359,1575259844012,0), (181156500,1663543402999,1), 
  (182755440,1394965241224,1), (184456559,1732039313012,0), (188652359,232991175887,0), (192860460,1501674230149,1), (197213940,2337508477474,0), (197910540,2243431908349,1), 
  (198360360,1999697900524,1), (200929799,2634184876562,0), (202316940,2099539640599,0), (211842540,361900525849,0), (216129179,1995951419162,1), (219610559,3068086573637,0), 
  (220177559,2515936658012,0), (220495079,654615962162,0), (225009360,2912689451149,1), (226130940,989018401849,1), (229635000,1019627726749,0), (231233940,751049564974,0), 
  (233989679,2387900091662,1), (235361700,1938218544124,0), (236235960,1095727390774,0), (237357540,2405632889599,0), (237471059,226458698012,1), (238038059,2907885330512,1), 
  (238355579,1046564634662,1), (242233859,1408837193387,0), (248754359,3143054534012,0), (251850179,2779848764162,0), (255331559,618407370512,0), (256216079,1438513307162,0), 
  (257289599,2074569271937,1), (260094359,1800785865887,1), (260661359,1248635950262,1), (267907500,851649724249,1), (273010500,613680887374,1), (274076579,1830461979662,1), 
  (275150099,2466517944437,0), (278521859,1640584622762,0), (278737200,1532271704749,0), (280238940,2931208507474,0), (280733040,1999686050224,0), (283088099,1203572221937,1), 
  (284475359,693375330887,1), (284714460,451811714524,1), (285111360,1187804221774,1), (287571179,330169561037,1), (291619559,850154799887,1), (291937079,2222410652162,0), 
  (293422500,2895382087999,1), (293899860,1316898427399,1), (295021440,2626803926224,0), (309480059,1242103472387,1), (315279540,3725208349,1), (318511440,2763230504974,1), 
  (320382540,2999332919599,1), (323292179,1114066906037,1), (323614440,2525261668099,0), (325953299,2144249035937,0), (328486860,781857382399,1), (328731599,408787413812,1), 
  (332103359,2816430640262,1), (336798000,2489435248624,1), (338056859,1869221348387,1), (338396940,2220857086849,0), (341152679,1506015578537,1), (343813799,2536197708437,1), 
  (345201059,2026000817387,0), (347627700,3170057229124,0), (352855440,3163400323099,1), (353604960,2089597238899,1), (354001860,2825589746149,1), (354726540,165926189599,1), 
  (358655040,2831354917099,0), (363379079,556628794037,1), (363758040,2593386080224,0), (367824359,366751437137,0), (371465460,2873494583899,1), (372390599,3163315584437,1), 
  (372587040,949823534599,1), (373777859,2653118693387,0), (376873679,2289912923537,1), (380173500,2083488409249,1), (381772440,1814910247474,0), (382313099,1584633431312,1), 
  (385117859,1310850025262,0), (385684859,758700109637,0), (385753860,267035911774,0), (386875440,1576941410599,1), (392504940,929470644349,0), (394734179,2681861596037,0), 
  (396980460,1683650399524,0), (397377360,2419642906774,1), (397395299,478467177812,1), (398782559,3201846834887,0), (401333940,2519484646849,1), (402030540,2425408077724,1), 
  (407133540,2187439240849,0), (410791500,655675387999,0), (416643059,360218959262,1), (425147940,1408963408099,1), (427545540,1235563893349,0), (430455179,232182392912,1), 
  (433116299,1262364522812,1), (434378700,2358163550374,1), (435880440,523523804974,0), (435894599,2760479448812,0), (436374540,2825577895849,1), (438699359,2486696042762,1), 
  (440752860,2013696067399,0), (443832599,1497533726312,0), (445219859,987336835262,1), (448315679,624131065412,1), (451797059,1696266219887,0), (452681579,2516372156537,1), 
  (453755099,3152428121312,0), (455765940,3214726934974,1), (457126859,2326494799637,1), (459270000,11759711749,1), (463080359,1379285507762,1), (470224440,923693623099,1), 
  (470542079,2908320829037,0), (470921040,829617053974,0), (474152940,355545802474,0), (474420359,37016839637,0), (474987359,2718443472137,1), (476024040,591648217099,0), 
  (479255940,117576965599,0), (479553599,2281431071312,1), (480940859,1771234180262,1), (482857200,1714247874124,0), (483731460,871756720774,1), (484853040,2181662219599,1), 
  (489231360,1369780391149,0), (489476099,702748918187,1), (492280859,428965512137,1), (498019860,1498874596774,1), (503269200,762372526624,0), (505378559,2872112237387,1), 
  (505945559,2319962321762,0), (509643360,417905043649,0), (510368040,991818035224,0), (513599940,517746783724,0), (514349460,2677520247649,0), (515471040,753849198349,1), 
  (519399540,185701377724,1), (522418799,3222107885312,1), (523239059,30484361762,1), (523806059,2711910994262,0), (540279299,380480009687,1), (541099559,422433034262,1), 
  (541984079,1242538970912,1), (542516940,2402833256224,1), (543057599,1878594935687,0), (545862359,1604811529637,1), (546429359,1052661614012,0), (546498360,854958920524,0), 
  (546644700,356425687249,0), (547619940,2164864419349,1), (550995599,615649213187,1), (552382859,105452322137,1), (553743540,585871195849,0), (557724960,2271573408274,1), 
  (558121860,3007565915524,1), (558960059,814381706762,1), (566910360,3136660121149,0), (568031940,1212989071849,1), (582490440,2155532308099,1), (585892440,1996886416849,0), 
  (589396500,2027495741749,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 10700107870849, [
  (952679,4665933786212,1), (1703160,7324555840999,1), (1803179,11095758437462,0), (1859760,13784806137499,0), (3723300,983928397849,1), (4921679,1976730394337,1), 
  (6962760,6869711701249,1), (8094179,12171247226837,1), (8826300,8080999003474,0), (9196679,10645792671212,1), (9385679,1176292005587,0), (9741179,5717351653712,0), 
  (11496179,9866215748087,0), (12346679,2283875357462,0), (12576179,3796492088087,0), (13764179,8329528095587,0), (14243940,8702003112199,1), (14617260,10509235088749,1), 
  (15184260,9740891262499,0), (15411179,1875632522462,1), (16148160,8434706757874,1), (16161660,1743953313499,1), (17860500,509442385849,1), (19157940,11384466645949,1), 
  (19474679,1457761318712,1), (19663679,6000425694962,0), (20325179,7887585969962,1), (21103679,2578182495587,0), (21251160,1519612321624,1), (22113000,8759028730849,1), 
  (23844179,12398155783712,1), (24483179,9741046954337,0), (24505679,273151016837,0), (25791840,2394843878824,0), (25954679,7075914484337,0), (26805179,13505739135587,1), 
  (27104760,927082508749,0), (27885179,7436015475587,0), (28096679,2510783914337,1), (28452179,7051843562462,1), (32207760,8024153114374,0), (32475179,9664020004337,0), 
  (33171660,6717968609749,0), (34870500,5483457682099,0), (36730260,8568155948749,1), (37297260,7799812122499,0), (38941679,6950745690587,0), (39886679,1639737488087,0), 
  (39973500,12580528287724,1), (42343679,4645714211837,1), (43194179,11075538863087,1), (43216679,1607642925587,1), (43364160,13590698223499,0), (45712440,8095415880949,1), 
  (46366679,7257890653712,1), (46596179,8770507384337,0), (48013679,803995080587,0), (48467160,6675603787249,0), (49217760,12998168410624,0), (49431179,6849647818712,1), 
  (50626440,10777879414699,0), (51188760,2987553421249,0), (52719660,913025090374,1), (53007840,7550835344449,0), (53052300,4198840723474,1), (53366940,11734939268449,1), 
  (54320760,6083073974374,0), (54534179,3392100600587,0), (55284660,4776889469749,1), (55729440,3862784978449,0), (57260340,1788256647574,0), (57652679,8285237599337,1), 
  (57822660,8010095695999,0), (58155300,11295911329099,0), (58469940,4819844832199,0), (58597679,2974229396837,1), (59410260,5858732982499,1), (60387660,11873960075374,0), 
  (61054679,5980206120587,0), (61266179,1054974559337,1), (61905179,12410030771837,1), (61927679,2942134834337,0), (62363340,8885327253199,1), (62755679,4827690381212,0), 
  (64513260,12955803588124,1), (65477160,11649619083499,0), (65644679,8208210649337,0), (66157679,2522658902462,0), (66339000,4876870450849,0), (66724679,2138486989337,1), 
  (67825440,6154336740949,1), (68198760,7961568717499,1), (68992679,601799336837,0), (70017840,12524850640699,0), (71330760,11057089270624,1), (72394679,12308932899962,0), 
  (73056179,183928133087,0), (73245179,4726592509337,0), (73301760,1046474281249,1), (76433760,4141994834374,1), (76575179,4694497946837,1), (77214179,2037389117462,1), 
  (77842440,1921705838449,0), (78087179,13011482873087,1), (78404760,8143544886874,1), (79096500,1601299402099,0), (79373340,13859342549449,1), (79935660,6069016555999,1), 
  (80616179,13744522680587,1), (81523260,3917653842499,0), (84199500,8698370007724,1), (84355679,9542702558087,0), (85206179,1960362167462,1), (86626260,11014724448124,1), 
  (87703679,1936291245587,0), (89623800,10689324097849,0), (91767179,1518420041837,0), (91856160,11267372844124,0), (92545679,10221181609337,0), (93555000,10032861916474,0), 
  (95074679,10954221416837,1), (95925179,3371881026212,1), (95947679,7916150130587,1), (96136679,12458814506837,1), (98247179,7136573207462,0), (99097679,13566397858712,0), 
  (99538679,10153783028087,1), (99894179,682677634337,0), (100177679,7496674198712,0), (100744679,7112502285587,0), (101209500,13672385303974,0), (102048660,4127937415999,1), 
  (102695940,937686552199,0), (103649760,9297986299999,1), (104613660,7991801795374,0), (106414679,3270783154337,1), (107484300,498658612849,0), (109310940,1315118607199,1), 
  (110383679,581579762462,1), (110478179,2852911950587,0), (111256679,11555673518087,1), (112051440,2272178460949,1), (112991760,3311066611249,0), (113785679,12288713325587,1), 
  (114636179,4706372934962,0), (114806160,852366367249,1), (114847679,13793306415587,1), (115509179,1668301648712,0), (116958179,8471065116212,0), (117154440,9369249066574,0), 
  (117527760,11176481043124,1), (117808679,888724725587,0), (118094760,10408137216874,0), (118375679,504552812462,1), (119455679,8446994194337,0), (120306179,864653803712,0), 
  (122630760,4261386606874,1), (123599340,9977184269449,0), (124494300,5472673909099,1), (124808940,13008772454074,0), (125762760,7356907159999,0), (126883260,12510972951874,1), 
  (128425500,4816211727724,1), (128702340,3062089833199,0), (129094679,1916071671212,1), (129264660,9283928881624,1), (130015260,1594328463124,0), (130818179,5307825036212,1), 
  (130890179,3034888119962,1), (131829660,13147793260999,1), (132678000,13065798072724,1), (133347179,6040864843712,0), (133558679,1115633282462,0), (134197679,12470689494962,1), 
  (134220179,3002793557462,0), (134764679,12086517581837,0), (135070679,9432618208712,1), (136082160,7385214564124,0), (137086679,1839044721212,0), (137599679,10165658016212,0), 
  (137781000,6150703636474,0), (137937179,8268869372462,1), (139584179,1814973799337,1), (139640760,9235401903124,1), (140207760,8467058076874,1), (141171660,7160873572249,1), 
  (142884000,13247774242099,1), (144181440,10110633460324,0), (144743760,2320307466874,0), (145348679,244586856212,0), (146607300,3531594769099,1), (148017179,12337497060587,0), 
  (148750679,11951720419337,1), (148996260,10569893811874,0), (149529179,6642316944962,0), (150815340,1121010693199,1), (150978179,13445080412462,1), (151710300,10628665374724,0), 
  (151828679,5862740021837,0), (152024940,4152598877824,1), (152128260,13665414364999,1), (152269679,2450125191212,0), (152965260,5191487028124,0), (153120179,8879949842462,0), 
  (153475679,13421009490587,0), (153781679,10767110117462,1), (153942660,11206714120999,1), (154791000,11124718932724,0), (155918340,8218081298824,1), (155962800,4866086677849,0), 
  (156648179,9603361281212,0), (157498679,2021020890587,0), (158195160,5444135424124,1), (159996179,1996949968712,1), (161380440,5487090786574,0), (161753760,7294322763124,1), 
  (164838179,10281840332462,0), (165273840,9552573207574,0), (166856760,379228326874,0), (167367179,11014880139962,1), (167389679,1546984202462,1), (168217679,3432539749337,1), 
  (169689179,767407279337,1), (170769179,8709848661212,1), (171106679,6813060017462,0), (172492679,12101602026212,1), (172928340,13192096595074,1), (173037179,7173161008712,0), 
  (174241260,11724335224999,0), (176055660,9265634980999,1), (176212260,1713720235624,0), (177856679,10913782268087,0), (179344260,4809240788749,0), (180308160,3503056284124,1), 
  (180752940,2588951792824,1), (182007000,2268545356474,0), (182676179,642238485587,1), (182770679,2913570673712,1), (182846160,6736262510374,1), (183493440,3546011646574,0), 
  (184433760,4584899796874,1), (185227679,5919547397462,0), (185411160,10600126889749,0), (186078179,12349372048712,1), (186289679,7424140487462,0), (186951179,9311300762462,0), 
  (188596440,10643082252199,1), (189250679,8531723839337,1), (189817679,8147551926212,1), (190330679,2462000179337,1), (190500660,10375785897874,0), (191203679,13436093934962,1), 
  (192315179,8123481004337,0), (193165679,541140613712,0), (193510440,13325545785949,1), (195041340,11251017455074,1), (195603660,3460691461624,1), (195936300,6746507094724,1), 
  (196465500,10700107870849,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 5799746369903, [
  (1701000,1189683412403,1), (2473139,12612095116864,0), (2889900,7308961076903,1), (3740400,5003929598153,1), (4063500,8798983235528,1), (5205179,8287134576964,0), 
  (5441400,393866640653,1), (5683619,8572943074939,1), (6917519,11571602238439,1), (7331400,9283739507528,0), (7387139,1282393608739,1), (9355500,8468730187403,0), 
  (9693900,2880874288778,1), (10867500,4370896447403,1), (11056500,3858667229903,1), (11453519,5424851628439,0), (11718000,2065864968653,1), (12020519,4656507802189,0), 
  (12568500,13772998531778,0), (13095900,7672913415653,1), (13946400,5367881936903,1), (15836400,245589761903,0), (15876119,13443934825564,1), (16556519,12521922234064,1), 
  (19049400,5549858106278,0), (19663679,2706532049464,0), (19688519,3607015608439,0), (20015100,7603332404153,0), (20809019,6759343537189,1), (20979119,6528840389314,1), 
  (21165239,10635968714614,1), (21600900,12646928711903,0), (23941019,11856601953439,1), (25231619,766261692439,1), (26268239,3720874278364,0), (27796619,6631863934939,0), 
  (28066500,13806697822403,1), (28404900,8218841923778,0), (30334619,7863332298064,1), (30429000,7403832603653,1), (32899619,13728934540564,0), (33422879,7414996935589,0), 
  (33566519,3483772488439,1), (33941639,12005507885614,0), (34133519,2715428662189,0), (35623739,5055366187114,0), (35721000,7073579555528,1), (37524179,6528031606339,0), 
  (37760400,10887825741278,1), (37875600,1234166476028,0), (37989119,11502855685564,1), (38083500,670714336778,0), (38525879,499902499339,0), (38669519,10580843094064,0), 
  (38855639,675806377489,1), (41596139,1632866231239,1), (41776679,765452909464,1), (42922019,4818264397189,1), (43278239,8694889574614,0), (43958639,7772876983114,0), 
  (45076500,9742563373028,1), (46054019,9915522813439,0), (46699139,8729936836864,0), (46891019,13452022655314,1), (47231100,3903150293528,0), (47439000,3339698154278,1), 
  (52447619,5922253158064,1), (52590600,3389958239153,1), (53581500,704413627403,1), (54534179,11502046902589,0), (54885600,11182197068528,0), (55679519,1542693348439,1), 
  (55736100,8877165589778,0), (56054639,10064428745614,1), (59637179,4586952466339,1), (60782519,8639763954064,0), (61095600,8363973535403,1), (61946100,6058942056653,1), 
  (63390600,2144047322903,1), (64241100,13851180886028,0), (64368119,13122347309314,0), (64449000,13287728746778,1), (65091600,11546149407278,0), (65391239,6753810434614,1), 
  (66071639,5831797843114,1), (68167019,7974443673439,0), (69600600,13337988831653,1), (69627600,13264813229153,0), (69994379,13905480309964,1), (70138019,9974255862814,0), 
  (70451100,11032957352903,0), (72746100,4813031140403,0), (73270019,1059349237189,1), (74560619,3981174018064,1), (77125619,9846776260564,1), (78359519,12845435424064,0), 
  (78956100,1994807607278,0), (86002679,10895459671339,0), (87318119,705602969314,1), (87488100,6895647301028,1), (87854879,3714814824964,0), (90606600,12456030254153,0), 
  (90925139,4847778556864,1), (92251019,8033176722814,0), (92607239,11909801900239,0), (95966100,11942838199778,1), (95993100,11869662597278,1), (96843600,9564631118528,0), 
  (97354019,1118082286564,1), (97540139,5225210611864,0), (97694100,7259599639778,0), (98760179,7619888622589,0), (99111600,3417880508528,1), (100280639,6182270465614,1), 
  (101776619,9137165483689,0), (103647600,5136544330403,1), (103863179,704794186339,0), (104341619,990602684314,1), (104864879,8688830121214,1), (105008519,4757605674064,1), 
  (105321600,599656975403,1), (105348600,526481372903,1), (105383639,13279341071239,1), (105575519,3989261847814,1), (107049600,9928583457278,1), (108594119,9240189029314,0), 
  (110708100,13289318528,1), (113038139,2906699416864,0), (113218679,2039286095089,0), (113683619,7014110174314,0), (113826600,5573672271653,0), (113853600,5500496669153,0), 
  (115554600,890433711653,0), (117496019,11189355999064,1), (119213100,4987304614778,1), (119823239,3053628323989,0), (120873179,5678809482589,0), (122331600,10547687567903,0), 
  (122358600,10474511965403,1), (122599019,4274261562814,0), (123209100,8169480486653,1), (124059600,5864449007903,0), (124075739,11303214668989,0), (124910100,3559417529153,1), 
  (126454619,13061688586189,1), (126977879,6747750981214,0), (127121519,2816526534064,1), (127688519,2048182707814,1), (127718100,9961319911028,0), (128568600,7656288432278,1), 
  (129162600,6046425177278,0), (129178739,4388120232739,0), (130013100,3741393698528,1), (130707119,7299109889314,1), (130863600,1436362219778,0), (131687100,13216671385403,0), 
  (131714100,13143495782903,0), (132080879,13844821586839,0), (132410639,8560423114,0), (133415100,8533432825403,1), (136333379,8082242889964,0), (136833239,8027643620239,0), 
  (136930500,13018134421778,1), (137073600,12630303728528,0), (138518100,8715408994778,0), (139368600,6410377516028,0), (139609019,9248276859064,1), (140192100,4178521639778,1), 
  (140219100,4105346037278,0), (140254139,8062690882489,1), (141069600,1800314558528,1), (141580019,11248089048439,1), (143411400,4794993996278,0), (144712019,2333182422814,0), 
  (144728100,5897185461653,1), (145435500,3979984676153,1), (146188739,9362135528989,0), (146624400,10099262340653,0), (147023100,13689424291028,1), (148089179,10834800948214,0), 
  (148567619,11120609446189,1), (149574600,6774329854778,0), (149609639,9397182791239,1), (149801519,107103567814,1), (150425100,4469298376028,1), (151065900,12074040771278,0), 
  (152341679,5072222251339,1), (152820119,5358030749314,1), (154083600,8566169279153,1), (154904519,7204174173439,1), (154934100,6261137800403,1), (155358119,6589499112439,0), 
  (157444679,12169292856964,1), (157923119,12455101354939,1), (158590019,2209939302814,0), (158930100,9443313672278,0), (161271900,12437993110028,0), (161722019,7307197719064,0), 
  (162547679,5254198420714,0), (163012619,10229022499939,0), (163634400,6035127891278,1), (163693019,9307009908439,0), (164289600,8930121617903,1), (164484900,3730096412528,1), 
  (164808000,7525150049903,1), (164883600,7320258362903,1), (165734100,5015226884153,1), (166584600,2710195405403,1), (166825019,392103282814,1), (167435100,405163926653,0), 
  (168075900,8009906321903,1), (168115619,3313928063689,0), (168796019,2391915472189,0), (168926400,5704874843153,0), (168982139,6499043797489,1), (169776900,3399843364403,1), 
  (170680619,9179530306189,0), (170950500,4889865523028,1), (171722639,7456103651239,1), (171801000,2584834044278,1), (171914519,12178189469689,0), (171944100,2197003351028,1), 
  (172139400,11009143187528,1), (172651500,279802565528,0), (172794600,13904136914153,1), (172989900,8704111708778,0), (174454679,3131143111339,1), (174690900,4094048751278,0), 
  (176306879,9962663306839,1), (176580900,12983921618153,1), (176825639,541009214989,0), (177017519,5263095033439,0), (177431400,10678890139403,1), (180559379,4200084609964,1), 
  (181156500,5253817861778,0), (181299600,4865987168528,1), (181494900,13678127005028,1), (181739639,3223472748739,0), (181818000,3461015600528,0), (182345400,11373095526278,1), 
  (184046400,6763032568778,0), (184445100,10353194519153,0), (185125619,8287943359939,0), (185139119,3598927778689,1), (185662379,11297155215589,0), (186786900,13347873956903,0), 
  (187960500,825731073653,0), (188811000,12532864636778,0), (188954100,12145033943528,1), (189804600,9840002464778,1), (189999900,4639977259403,1), (190228619,1372848923689,1), 
  (190414739,5479977248989,0), (191173500,6129999418028,1), (194041019,5548094748439,0), (194441400,6614755690028,1), (195517739,12577047854614,0), (196142400,2004692732528,0), 
  (196465500,5799746369903,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 13697414846347, [
  (4354679,14477510717786,0), (11430839,10964157474386,0), (16601760,13379563137172,0), (19663679,18517381677911,0), (21432600,9875915289472,0), (37456139,20354127814136,1), 
  (53581500,16754614491847,0), (63481439,4522201078511,0), (73245060,23097090581797,0), (74775960,13816305943672,1), (75728639,17842856676761,0), (97739579,21465395621786,1), 
  (104815739,17952042378386,0), (105393960,4753892708797,1), (106924860,20695005146047,1), (109986660,2133435869797,0), (124002900,18610771419472,0), (126826679,21574581323411,1), 
  (128595600,15990314580472,0), (140604660,18292919710297,1), (142135560,9012135072172,1), (143666460,24953247509422,1), (145197360,15672462871297,0), (145197479,16333667645411,0), 
  (156866339,11510085982511,0), (159213600,6927901345597,1), (171222779,501740909786,1), (197248079,9891711249536,0), (198200639,24939927282386,1), (209495279,23212366847786,0), 
  (212557079,13931582209661,1), (215856900,16645428790222,1), (217387800,7364644152097,0), (224225939,9108000546761,0), (235520579,7380440112161,1), (248005800,23524127992597,1), 
  (249536700,14243343354472,1), (251067600,4962558716347,0), (252598500,20903671153597,0), (264607679,7489625813786,0), (267669360,4644707007172,1), (284747400,2560473280597,1), 
  (287571179,938483716286,0), (287809200,9220801079722,1), (290632979,16879596153536,0), (291585539,6705915111011,1), (305941979,20919467113661,0), (309003779,11638682475536,1), 
  (317610839,16095885450761,1), (319958100,16099500282097,0), (320672639,6815100812636,1), (321489000,6818715643972,1), (331967279,5087540378036,1), (353637900,13697414846347,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 10710602427757, [
  (8879220,17414604507532,1), (10620839,49007308466,1), (11505359,24831735228416,0), (14567159,15550950590291,1), (21030959,23982513104666,1), (21432600,6889102870882,0), 
  (25929839,4088878268591,1), (36646139,9438977648216,0), (37530659,8999808492791,0), (50118059,24091698806291,1), (52594920,10220479944907,0), (53581500,13767802073257,1), 
  (55112400,4487017435132,0), (56643300,20428129872382,0), (62365259,12190457329166,1), (77769720,3329648997907,1), (77980439,22868818948091,0), (88792200,2084931999382,0), 
  (89336520,14478722308282,1), (90323100,18026044436632,1), (91452359,12299643030791,0), (92643059,18498964534166,1), (107067539,22978004649716,1), (111449520,927563562157,1), 
  (121485420,21357421510657,0), (133092839,7146077914091,0), (133977359,6706908758666,1), (158811959,9897557595041,0), (163064459,6816094460291,0), (174427139,20575919213966,1), 
  (175311659,20136750058541,1), (176597820,15133836518032,1), (177488939,11295134575841,0), (178128720,5853051879907,0), (179659620,21794164317157,0), (200452439,4743992478341,0), 
  (201772620,8243005571032,0), (203303520,24184118008282,1), (204398759,20245935760166,0), (213339420,19392078881407,0), (213924359,19396713636416,1), (214326000,22939401009757,1), 
  (230424059,4414009024541,1), (235452420,5840920135282,1), (244848539,8893049140091,1), (245488320,1048881008407,1), (247019220,16989993445657,0), (248550120,7709208807532,1), 
  (249536700,11256530935882,1), (252598500,17916858735007,1), (255258659,7604657860916,0), (256449359,13803979364291,1), (267812039,2341907042591,1), (271758359,17843850324416,1), 
  (272194020,10099162498657,0), (280699020,14587908009907,1), (282229920,5307123371782,1), (283216500,8854445500132,0), (286278300,15514773299257,0), (293837339,11731877382341,0), 
  (297783659,2011923588791,0), (304342920,16977861701032,1), (307309259,1162701465041,1), (312208139,6490963704341,0), (319958100,13112687863507,1), (337342320,24305435454532,1), 
  (349834259,20791864268291,0), (353637900,10710602427757,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 12253251966187, [
  (5307120,6983222101087,0), (6731100,18688275936562,0), (8879220,18957254045962,0), (8976420,6757918272337,0), (12611819,25038298400231,1), (15673619,15757513762106,0), 
  (21296639,11164088625806,0), (26195519,16492350865106,1), (32523239,19171040078306,1), (34248539,6534961498181,0), (36911819,21842450244731,0), (37310339,22476073935431,0), 
  (39667439,5923174947806,0), (42559020,16555168610212,1), (42656220,4355832836587,1), (45718020,11016160635712,0), (47248920,1735375997587,0), (50383739,11273274327431,1), 
  (53581500,15310451611687,0), (55112400,6029666973562,0), (56643300,21970779410812,1), (60273839,15924931837931,1), (61610339,19280225779931,1), (62630939,24593929925681,0), 
  (65692739,15313145287556,1), (79300620,20813410973587,1), (81307919,769609831106,0), (86095019,4074643688231,1), (91854000,10287909336937,0), (93384900,1007124698812,0), 
  (95630220,14298664109962,1), (97054200,781820870062,1), (107333219,10159580170856,0), (109058519,22745398666106,1), (109918620,11750997738712,0), (111449520,2470213100587,1), 
  (112120319,13464614027981,0), (112980420,18411325537837,1), (117743339,8871188891681,0), (122642219,14199451130981,1), (124002900,17166608539312,0), (125533800,7885823901187,1), 
  (127672200,16941304710562,1), (129203100,7660520072437,1), (129310020,11896578674212,0), (130840920,2615794036087,1), (132264900,14320847871562,1), (132371820,18556906473337,0), 
  (133757039,20183174201306,0), (136114139,3630275213681,1), (148191120,6728455463962,1), (148667519,23589421470731,1), (151933439,10326998246681,0), (154995239,1046213608556,0), 
  (156720539,13632032103806,1), (159077639,22301030191556,0), (160744500,21424850902687,0), (162139439,13020245553431,1), (162882900,5258434636687,1), (164413800,21199547073937,0), 
  (164520720,213708600337,1), (168190020,25210301846962,1), (176418119,20343313230356,1), (181020539,10436183948306,0), (188164739,22410215893181,1), (198093600,18797461638187,0), 
  (200718119,17147465074856,1), (201116639,17781088765556,1), (201772620,9785655109462,0), (201869820,22808216411212,1), (203303520,504870471337,0), (203400720,13527431773087,0), 
  (203779919,7866680436731,1), (204931620,4246647134962,1), (206462520,20187759572212,1), (214190039,6578289157556,1), (214326000,24482050548187,0), (215856900,15201265910062,0), 
  (217387800,5920481271937,0), (219088919,11906551396856,1), (222354839,23866025248181,0), (224080139,11229946668056,0), (225416639,14585240610056,1), (227141939,1949162029931,0), 
  (235452420,7383569673712,0), (236983320,23324682110962,0), (237080520,11125346337337,0), (238514220,14043897472837,0), (238611420,1844561699212,0), (240142320,17785674136462,0), 
  (242052419,5355409299356,0), (246839519,8660443156481,1), (248380139,8034098512556,0), (251067600,3518395836187,0), (252462539,4067018020181,0), (255524339,20008130457431,1), 
  (256267800,19234204444687,1), (256374720,23470263046462,0), (271139519,5464595000981,0), (272194020,11641812037087,1), (272864819,18050413496231,0), (273724920,2361027398962,1), 
  (275926619,8769628858106,0), (277467239,8143284214181,0), (281549639,4176203721806,0), (288416700,891006571687,0), (289947600,16832119008937,1), (290054520,21068177610712,1), 
  (291478500,7551334370812,1), (294103019,24135349978856,0), (294501539,24768973669556,1), (297164819,14854565340731,1), (297563339,15488189031431,1), (301951919,18159599197856,0), 
  (304342920,18520511239462,1), (305873820,9239726601337,1), (307574939,13566174061556,1), (308935620,15900054400462,1), (312473819,18894436300856,0), (314199119,6258357720731,0), 
  (317260919,22199470157981,0), (318801539,21573125514056,1), (319958100,14655337401937,0), (320526839,8937046933931,0), (321489000,5374552763812,0), (322096500,23710818211312,1), 
  (322203420,2724979737712,1), (322883939,17606045021681,0), (325158300,5149248935062,1), (325265220,9385307536837,1), (326796120,104522898712,0), (340224419,15648328060481,1), 
  (341560919,19003622002481,0), (343286219,6367543422356,1), (344826839,5741198778431,0), (346552139,18327017273681,1), (351971039,17715230723306,0), (353637900,12253251966187,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 15564536116508, [
  (5715360,39054020059433,1), (14704740,11359904510333,0), (16669800,17517747001133,0), (19663679,36693358966954,0), (21024360,7390166588183,0), (22189140,7089530402333,1), 
  (22433879,2601423464329,1), (22603979,17838894713329,0), (24256379,27740131433704,0), (24324300,1685820265508,0), (25155479,36218487820204,1), (27147960,11539223249933,0), 
  (29843640,33294098792333,1), (34972679,20861432231329,0), (39565379,11908204698079,0), (42456960,21911864904308,0), (45152640,1630245321083,0), (45322740,32105187819083,1), 
  (45567479,15109252172704,1), (47287800,38263030309883,0), (50111460,6079938168683,1), (53051879,12974065118704,0), (54874379,38112773088079,0), (57765960,32284506558683,0), 
  (60706379,26076349313704,1), (65590679,31234073885704,0), (66585240,16151943637208,1), (68360879,39178633508704,0), (70183379,22280846352454,1), (71082479,30759202738954,0), 
  (73245179,2299862955079,0), (75940740,10813976002208,1), (76015379,10244422578079,1), (83669879,23346706773079,0), (88383960,10993294741808,0), (91249740,21186617656583,1), 
  (96038460,37197863131808,1), (98904240,5354690920958,1), (100801379,32653488006829,1), (101262960,24390207020558,0), (106388640,1084316812958,1), (108455879,3719277076204,0), 
  (111347460,5534009660558,0), (111517679,25774788804454,1), (112512240,5233373474708,1), (114287879,33719348427454,1), (116110379,16821561271204,1), (116450460,37015886962433,0), 
  (116571960,34762848674933,1), (123764879,29923845466204,1), (124226460,18930921939308,1), (124663979,38402201852704,1), (126826679,9942862068829,1), (127821240,15606015129083,0), 
  (129522240,26099974229708,0), (131419379,989634535579,1), (131759460,5352033491183,0), (131880960,3098995203683,0), (132318479,9467990922079,0), (134481179,23045146263829,1), 
  (137781000,24845320754633,0), (139535460,29303563593683,0), (139972979,22570275117079,1), (144831240,36472615884083,0), (144905879,2055494956204,0), (147068460,15724675145558,0), 
  (151272360,30249839674433,0), (154844460,39676205248058,0), (160214879,28260063346204,0), (162377460,26097316799933,1), (165099179,33417787918204,0), (167869379,41362347541204,1), 
  (168399000,3554108937758,1), (169691879,24464560384954,1), (180408179,17585861182579,0), (181402740,30892013356583,1), (181890360,8958627857558,1), (183178379,25530420805579,1), 
  (185000879,8632633649329,0), (185340960,20638031718683,1), (189544860,35163196247558,0), (191362500,40131318982133,0), (192655379,21734917844329,0), (193554479,30213274230829,1), 
  (197077860,21584307799433,0), (198487379,9698494069954,1), (198657479,24935965318954,1), (199017000,24299392246508,1), (204853860,3499342776308,0), (207964379,5902991108704,0), 
  (208863479,14381347495204,1), (212386860,31956949453808,1), (212508360,29703911166308,0), (213796379,35903062459954,0), (213966479,9104038583329,1), (214326000,34672033900883,0), 
  (216517979,27483631690204,0), (220162860,13871984430683,0), (221232179,17403885013204,0), (221980500,18840107165258,1), (227695860,293095982558,0), (230927879,3173348568079,1), 
  (235350360,26497664372558,0), (239481479,24753989149579,1), (243004860,10665737636933,1), (244195679,14674242472579,0), (244584479,19476680237704,1), (246236879,29377916958079,0), 
  (250780860,34617267739433,0), (251850179,27776526667579,1), (252238979,32578964432704,0), (252598500,39585390474008,0), (261545879,13545990222454,1), (262444979,22024346608954,0), 
  (267133140,4905816369833,1), (267547979,16747037697079,0), (269200379,26648274417454,1), (269268300,41538601358633,1), (274787640,31110384759833,0), (274813679,25046884126954,1), 
  (282442140,15278458024208,1), (284577300,9874747887383,0), (288931860,41783662600058,1), (293062979,32396988263329,1), (296586360,25951735864433,0), (297751140,25651099678583,0), 
  (297921240,14089547050958,0), (298165979,27119679351454,0), (299818379,37020916071829,0), (302709960,30100792526183,1), (305431679,35419525781329,0), (305650379,24984492297454,1), 
  (307472879,8086705141204,0), (313060140,36023741332958,1), (315127379,21188989336204,0), (318018960,40473434180558,0), (320884740,8630261969708,0), (320959379,9152565561829,1), 
  (322849800,14788104460508,0), (328613879,22254849756829,0), (328783979,37492321005829,0), (330436379,5357062600579,0), (330504300,40992672850508,1), (333327960,8809580709308,1), 
  (334492740,8508944523458,1), (336268379,35357133951829,1), (342513360,15033165701933,1), (343922879,6422923021204,1), (344092979,21660394270204,0), (346644479,40039987377079,0), 
  (349801740,18881586177833,0), (353467800,35533387769258,0), (356461679,24682931788204,1), (358987140,25105171170458,1), (359231879,32627491411204,1), (361054379,15729704254954,1), 
  (361953479,24208060641454,1), (363945960,29554864018058,1), (366811740,39748186932833,1), (366886379,3693280480579,0), (368708879,28831988449954,1), (376363379,41934272644954,0), 
  (376824960,915281171183,0), (379254960,39927505672433,0), (382120740,8084333461583,0), (384357960,29372887848683,1), (384479460,27119849561183,0), (387079679,35055573442579,0), 
  (391672379,26102345909329,0), (392133960,11287922825558,1), (394734179,6121362511954,1), (397504379,14065922134954,1), (399394800,24614817606758,0), (399788460,37492491215558,1), 
  (402218460,34468220591183,1), (403383240,34167584405333,0), (403870860,12234198906308,0), (405158879,27168206329954,1), (406981379,10270419173704,1), (407442960,21660564479933,0), 
  (407880479,18748775560204,1), (409872960,18636293855558,0), (410043179,32325930901954,0), (412738740,28829616770333,1), (412813379,40270490524954,1), (414635879,23372703368704,1), 
  (417527460,2804367119933,1), (417697679,3391719971329,1), (419179860,22606840560683,0), (422290379,36474987563704,1), (428122379,24438563789329,1), (428652000,11743036559633,1), 
  (430284960,18454317686183,0), (434488860,32979482215058,1), (435776879,37540847984329,0), (437599379,20643060828079,0), (438060960,369352663058,0), (440661179,662077430704,0), 
  (443961000,22115678214008,1), (445593960,28826959340558,0), (449310240,23249014242833,1), (449797860,1315628743808,1), (453248460,12995032604933,0), (457452360,27520197133808,1), 
  (458521679,3209743801954,1), (466394879,5876994513079,0), (468217379,31015702482454,1), (469116479,39494058868954,0), (471279179,11034719085079,1), (472761360,37892838788183,1), 
  (474579000,824466397133,1), (475871879,2081491551829,1), (480294360,24313950340058,1), (482233500,27029034787133,0), (483526379,15183775746829,1), (483866460,33740315913683,0), 
  (497542500,37401676441508,0), (498835379,41388344136829,0), (499175460,2076462442433,1), (503257860,18854665258808,1), (503379360,16601626971308,0), (504448679,39786953846329,0), 
  (514144379,25556417401204,1), (515043479,34034773787704,1), (518566860,29227306913183,1), (520146479,28757464875829,0), (526221360,13395380177558,0), (527412179,37057311305704,1), 
  (529453379,9724490665579,1), (530352479,18202847052079,1), (535040640,39299312381708,0), (535066679,8123100375079,1), (535815000,278537889008,1), (537107879,22826774860579,1), 
  (543469500,26483106279008,1), (544762379,35929059055579,0), (545661479,2370920316454,0), (550764479,39130106530204,0), (552484800,2231748773633,0), (553315979,15473204511454,0), 
  (560970479,28575488706454,0), (565658640,18008100564833,0), (566073479,23298179794579,1), (567725879,33199416514954,0), (570617460,22457793412433,1), (573339179,31598026224454,1), 
  (574087500,5191894462133,0), (579802860,28681378405058,0), (583034879,17367489779329,0), (583102800,22977032082383,1), (585926460,32830435066808,0), (588622140,12548815483583,0), 
  (588648179,15766099488829,1), (588792240,987262855958,1), (589396500,15564536116508,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 17882850612916, [
  (4354679,15962604130733,0), (8789040,11321760188566,0), (19663679,18104323662608,1), (21024479,13408405281608,0), (24604560,54864416593891,1), (34227479,38523560779733,1), 
  (35324640,48064148602066,1), (37629479,26783764827233,1), (41436479,52911232202858,0), (44838479,41171436250358,0), (46153800,47491462116541,1), (56133000,15265193407291,0), 
  (56359800,32023487719666,0), (67291560,48193734595141,0), (77497560,32725760198266,1), (80645879,24929370631733,1), (80737560,52246759388266,0), (91105679,46422615250733,1), 
  (100566479,29480744978483,1), (101991960,28585102436641,1), (107775479,43868416401608,0), (117500879,7689850449233,1), (120978479,14012770581608,1), (122603879,45050957838608,1), 
  (130795679,19399931774483,1), (133630560,30108102992641,1), (145322640,40158295021441,0), (146984879,15886554830483,0), (147918960,41435419627891,1), (152341679,18692060108,0), 
  (152859960,49216622865391,0), (153316800,22504734244666,0), (168399000,10029878996041,1), (174114479,34825600600358,0), (178605000,49532705917291,1), (182214479,22579648709108,1), 
  (182959560,19478828278891,0), (187317479,4969954780358,1), (192825479,25227524179733,0), (203723640,40211176985191,0), (204051960,38817762422266,1), (208992960,46598965659766,0), 
  (212443679,12498835505108,0), (219655800,4419102642166,1), (228218040,36070519223566,0), (228886560,32329145470141,0), (230587560,20589349517641,1), (235350479,43392478727858,1), 
  (239092560,16861171073266,1), (244033560,24642374310766,1), (244875960,31916666152891,0), (248553479,13536832907858,0), (255762479,27924504330983,1), (268965479,53039659829108,0), 
  (271071479,30066223862858,1), (275562000,40013952442291,0), (276514560,33439666708891,1), (278782679,3456019703858,1), (279662879,52771724546108,0), (289960560,37492691502016,0), 
  (294971879,54913444077983,1), (298412640,28021884340816,0), (300166560,22024717105141,0), (301008960,29299008947266,0), (321258960,41363651248516,0), (321489000,52864269633541,1), 
  (336929879,20064229966733,0), (337410479,21023408061608,0), (338706479,32257048075358,0), (342513479,3413714132858,0), (345121679,49384005220733,0), (346093560,34875034296391,1), 
  (352238879,22205949498608,1), (356813640,28074766304566,0), (361310879,45870628276733,0), (367347960,11213377344766,0), (376619879,48012347808608,1), (377622000,50246612427916,1), 
  (381308040,23934108542941,0), (387079679,14534791109483,1), (388440479,9838872728483,0), (392182560,4724760392641,0), (403749479,11980592260358,0), (407151479,240796307858,1), 
  (418577879,13163133697358,0), (420884640,7318595532691,0), (425457479,7746257877233,1), (428421960,16376923376641,0), (428878800,44635836074041,0), (431872679,24873215022608,0), 
  (437441040,21316451337316,1), (448315560,2107103187016,1), (448315679,23101669236983,0), (453418679,5491975308233,0), (470088479,2937776459108,1), (484554960,13759266171016,1), 
  (484785000,25259884556041,1), (485011800,42018178868416,1), (485397479,5079495990983,1), (486693479,16313136004733,0), (491796479,53674243394108,1), (493988879,27784996674233,0), 
  (495943560,3217624425766,1), (506149560,42720451347016,1), (519757679,51419960825108,1), (520437960,54047767982266,0), (529709879,14458741809233,1), (530481960,26609583362266,1), 
  (535066679,53561680356983,0), (541144800,39400521662791,1), (551124000,7174252953541,1), (552076560,599967220141,1), (556839479,33397787579108,1), (559447679,24397277348858,0), 
  (560241479,21657991626608,0), (562282560,40102794141391,0), (566364960,11927283855391,1), (566564879,52190022944858,1), (573974640,50152986170191,0), (575636879,20883900404858,1), 
  (579859679,8929302951983,0), (596048879,5415926007983,0), (601405679,44518864555733,0), (602766479,39822946174733,0), (611611560,29473519427641,0), (615969479,9967300354733,1), 
  (619901640,8032502043316,1), (632703960,48812453571016,1), (636381479,49470127275983,1), (638487479,26496691309733,0), (639783479,37730331323483,1), (641889479,14756895357233,1), 
  (656870040,46065210372316,1), (657284879,13982804135483,0), (659239560,30584040666391,0), (662641679,53085742683233,0), (684414479,32921849905358,1), (686240640,44917671758941,1), 
  (688508640,47588210928316,0), (694234800,27264110982166,1), (699242879,34104391342358,1), (699723479,35063569437233,1), (701019479,46297209450983,0), (705166560,43434357857641,1), 
  (707434679,8453365278233,1), (708228479,5714079555983,1), (713671560,39706179413266,0), (719654879,18636416945483,0), (728726879,42301095723608,1), (728818560,32019408253891,0), 
  (744035879,44442815255483,1), (749392679,28574952485108,0), (749910960,51358342397266,0), (750753479,23879034104108,1), (754495679,10965258556358,1), (763956479,48994189602233,1), 
  (766062479,26020753635983,0), (771165479,8411059707233,0), (771505560,25348726255141,1), (774567479,51642065072858,1), (774745560,44869725445141,0), (780890879,27203295072983,1), 
  (783197640,35398918283941,0), (784951560,29401751048266,0), (785465640,38069457453316,0), (785793960,36676042890391,0), (787770479,21786419252858,0), (794979479,36174090675983,0), 
  (799754040,49396774088566,1), (806043960,48740685191641,1), (806500800,22028796570916,1), (816480000,44773329179791,1), (825683879,37541718986108,0), (827638560,22731069049516,1), 
  (832401479,16977937834733,1), (839330640,32781261078316,1), (841598640,35451800247691,0), (841926960,34058385684766,1), (850707479,24483399404108,0), (852132960,18590411287891,1), 
  (855421679,47480254525733,1), (855887040,46779116882941,0), (860524679,29870560596983,1), (866093040,31311142486066,1), (867641879,2692504874858,1), (872613000,42155671974166,0), 
  (882070679,10489320882608,1), (895463640,30163603872691,0), (897125879,10889209256108,0), (898740479,7935122033483,0), (903843479,45296229422858,0), (912020040,44161459677316,0), 
  (913206960,23753957319766,0), (919152479,47437948954733,1), (922226040,28693485280441,0), (924595560,13212315574516,0), (933100560,9484137130141,1), (933980879,48620490391733,0), 
  (938041560,17265340367641,1), (940860479,43203614571608,1), (951596640,27545946667066,1), (959133960,36604274511016,1), (959590800,9892385890291,1), (968153040,41543802471691,1), 
  (978359040,26075828074816,0), (980728560,10594658368891,0), (985491479,38395133153483,1), (989233560,6866479924516,1), (994174560,14647683162016,0), (995016960,21921975004141,0), 
  (998694479,8539487333483,1), (1000319879,39577674590483,0), (1000800479,40536852685358,1), (1002096479,51770492699108,0), (1009305479,11187362804108,0), (1015266960,33986617305391,1), 
  (1015723800,7274728684666,1), (1025703000,30019261293541,0), (1030057679,49516210130108,0), (1035909000,14551286896666,0), (1036861560,7977001163266,1), (1040101560,27498000353266,0), 
  (1045112879,49916098503608,1), (1046727479,46962011280983,0), (1048553640,18027193192066,1), (1051830479,29352317352233,0), (1061027640,5229757964566,1), (1065033479,54467472850358,1), 
  (1067139479,31494036884108,0), (1070541479,19754240931608,0), (1071630000,42869578484791,1), (1081836000,27401604087916,1), (1086190560,52318527767641,0), (1088847479,27259702500983,0), 
  (1091039879,1370455781108,1), (1104686640,15409535986441,0), (1106348879,3512175312983,0), (1107282960,16686660592891,1), (1111451879,40873282702358,1), (1117160640,2612100758941,0), 
  (1117488960,1218686196016,1), (1118169479,20309501550983,0), (1122429960,8999889433516,0), (1131449040,13939417394191,1), (1133478479,22451221082858,1), (1137969000,24783946882291,1), 
  (1142323560,49700870562016,1), (1144024560,37961074609516,0), (1148306879,23633762519858,1), (1151784479,29956682652233,1), (1155186479,18216886699733,0), (1156498679,52953537773858,1), 
  (1157292479,50214252051608,0), (1157378879,47298441297983,0), (1168356960,21850206624766,0), (1171025640,52294705702066,1), (1178044679,33572298059483,1), (1178562960,6382232227891,1), 
  (1178793000,17882850612916,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 67514165922829, [
  (272160,57367174718479,0), (780840,13825072314679,0), (952679,4508862997952,1), (1195679,76545429474827,0), (2459160,4186805601604,1), (2481840,69509780143429,0), 
  (2653679,32351216912327,0), (2896679,24985514818577,0), (4354679,60193570826702,0), (4597679,52827868732952,1), (4694760,11581970503729,1), (5203440,47442136670554,1), 
  (6804000,52046191525954,1), (6904440,23724575928679,0), (7076160,41899200321604,0), (7756679,36476010084827,1), (7999679,29110307991077,1), (8605440,7015186804,0), 
  (8777160,18181639579729,0), (9263160,68121099775354,1), (9285840,54041805746554,0), (9457679,64318363999202,1), (9700679,56952661905452,0), (9797760,19831556848729,0), 
  (11401679,5392747249202,0), (11907000,60295777870954,0), (12179160,50148786666604,0), (12665160,20685978291604,0), (13199760,51798703935604,0), (13608000,36578217129079,1), 
  (13880160,26431225924729,0), (14560679,68443157171702,1), (14803679,61077455077952,0), (14900760,28081143193729,0), (15309000,12860656387204,1), (15386760,78020603389354,1), 
  (15581160,2713665182854,0), (16261679,16883242515452,1), (17010000,68545364215954,1), (17087760,54303042647479,1), (17962679,44725596429827,0), (18205679,37359894336077,0), 
  (18711000,44827803474079,1), (18788760,30585481905604,0), (19663679,72567950344202,1), (19906679,65202248250452,0), (20003760,36330729538729,1), (20489760,6867921163729,0), 
  (21170160,60902711723479,1), (21607679,13642333594202,0), (23065679,48850389602327,0), (23814000,53077389819079,1), (26467679,25132828860452,1), (26710679,17767126766702,0), 
  (26875800,58027141626079,1), (28168679,52975182774827,1), (28411679,45609480681077,1), (28576800,34309580884204,1), (29869679,1415268118577,1), (30112679,73451834595452,1), 
  (30718440,9287799824929,0), (31570679,29257622032952,1), (31813679,21891919939202,1), (31978800,66276727971079,1), (33099840,39605029642804,0), (33271679,57099975947327,1), 
  (33514679,49734273853577,0), (33611760,5394780744979,1), (34972679,5540061291077,1), (35312760,61079488573729,0), (35993160,35712010562854,1), (36916679,26016713111702,0), 
  (38714760,13644367089979,1), (39223440,49504533256804,1), (40318679,2299152369827,1), (40924440,25786972514929,1), (42797160,20244036165979,1), (43477679,65349562292327,1), 
  (44498160,75928743994729,0), (45178679,13789647636077,0), (45518760,77578661263729,0), (45927000,62358174457204,1), (46027440,34036558859929,1), (46879679,41632001550452,0), 
  (47122679,34266299456702,1), (47728440,10318998118054,0), (48408840,64353788677804,1), (48580679,69474355464827,1), (48823679,62108653371077,0), (49429440,66003705946804,0), 
  (50281679,17914440808577,1), (50621760,6425979038104,0), (51788160,30997961222854,1), (51810840,16918667194054,1), (52322760,62110686866854,0), (52831440,18568584463054,1), 
  (53003160,36743208855979,1), (53683679,73599148637327,1), (54432000,23172639318454,0), (54509760,8930317749979,0), (55190160,62965108309729,0), (55627679,14673531887327,0), 
  (56210760,64615025578729,1), (56891160,39247547567854,0), (56913840,25168253539054,1), (57085679,49881587895452,1), (57425760,70360273211854,0), (57834000,55139786405329,1), 
  (57911760,40897464836854,1), (59029679,70358239716077,0), (59126760,46642712469979,1), (59194800,4404830383579,0), (59535000,31422225663454,0), (60293160,71214694654729,1), 
  (60487679,26164027153577,1), (60827760,22925151728104,0), (62188679,54006381067952,1), (62431679,46640678974202,1), (63014760,49147051181854,1), (65998800,68339124557329,1), 
  (67097160,55746720257854,1), (67291679,58131174240452,0), (67534679,50765472146702,0), (67631760,7457177331229,1), (67699800,44621563815454,0), (68992679,6571259584202,1), 
  (69235679,78607826061077,0), (69400800,20904003073579,0), (70693679,34413613498577,0), (70936679,27047911404827,0), (71101800,76588710902329,1), (72394679,62255967412952,0), 
  (74095679,10696052756702,1), (74338679,3330350662952,0), (74944440,27849369101179,1), (75796679,38538406671077,0), (76204800,5436028676704,0), (77740679,59015058491702,1), 
  (78346440,59816516188054,0), (79198679,14820845929202,1), (79538760,238789279354,1), (81239760,55923497108104,0), (81748440,12381394704304,0), (82843679,63139851664202,1), 
  (82940760,32205936366229,1), (83449440,68066102533054,1), (83621160,6838458355354,0), (84544679,11579937007952,1), (85150440,44348541791179,0), (85830840,18981063780304,0), 
  (86002679,46787993016077,0), (86245679,39422290922327,0), (88043760,40455522711229,1), (89232840,50948210867179,1), (89404679,23070432274202,0), (89744760,16737961969354,0), 
  (91105679,50912786188577,0), (91445760,72422669798104,0), (92634840,3513089383429,0), (93555000,33484622249704,1), (94313160,73277091240979,1), (94335840,59197797212179,0), 
  (94507679,27195225446702,1), (95256000,9767061507829,0), (95356440,60847714481179,1), (95528160,79022338874104,0), (96014160,49559530499104,0), (96036840,35480236470304,1), 
  (96208679,55037579361077,1), (96451679,47671877267327,0), (96548760,1269987572479,0), (97229160,55304778132229,0), (97909679,3477664704827,1), (98249760,56954695401229,1), 
  (98930160,31587217390354,1), (99853679,23954316525452,1), (100436760,3774326284354,0), (101311679,59162372533577,1), (102818160,34091556102229,0), (103012679,7602457877327,1), 
  (103255679,236755783577,0), (103838760,35741473371229,0), (104519160,10373995360354,0), (104713679,35444811791702,0), (104956679,28079109697952,0), (105053760,41486721004354,0), 
  (105539760,12023912629354,0), (106220160,66058703189104,0), (106657679,55921463612327,0), (108115679,11727251049827,1), (108864000,58233381284704,0), (108941760,43991059716229,1), 
  (109816679,39569604964202,1), (110565000,34515820542829,0), (111517679,67411958878577,1), (113461679,8486342128577,1), (114919679,43694398136702,0), (116620679,71536752051077,1), 
  (116863679,64171049957327,1), (118321679,19976837394827,0), (118564679,12611135301077,1), (120022679,47819191309202,0), (120265679,40453489215452,1), (120871440,22693377635554,0), 
  (121723679,75661545223577,0), (121966679,68295843129827,0), (122063760,42517919297479,1), (122131800,280037211079,1), (122572440,78378085464304,0), (123424679,24101630567327,0), 
  (123667679,16735928473577,1), (123832800,55964745039829,1), (125974440,30942963980554,1), (126654840,5575485969679,0), (126826679,384069825452,1), (127069679,72420636302327,1), 
  (128770679,20860721646077,1), (128867760,27049944900604,0), (129376440,62910111067429,1), (129548160,1682466889729,0), (130228679,56068777654202,0), (130568760,3332384158729,1), 
  (130977000,67514165922829,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 107079622508977, [
  (19663679,8451535509476,1), (20276039,107220921199451,1), (24711480,74374980889327,0), (26146919,109332538006751,0), (32353020,118660585928002,1), (42510539,51328240605701,1), 
  (48240479,119784555933101,1), (61623180,57220693989577,0), (65474039,34950385361951,1), (66203039,74465210711951,1), (72326639,53283184596701,1), (81536220,86670908458252,0), 
  (95037419,60198972275501,0), (103284720,90345093973252,0), (105836220,114729900669502,0), (107163000,122365620736477,0), (111401039,2194674874451,0), (112130039,41709500224451,0), 
  (117524639,107122134136076,0), (125422020,77317333352377,0), (125908139,57104684153576,0), (128799720,81974190182002,1), (140488139,90744278892326,1), (148385520,44561622864877,0), 
  (157444679,36293889423851,0), (162492480,3950203341202,0), (196076819,89023997504501,1), (225756720,125830447001377,0), (228308220,24105768320752,0), (228321180,52974583370827,0), 
  (240725639,101324893311701,0), (244944000,51940843188352,1), (247894020,112802686380502,0), (267907500,19185132700852,1), (272262179,80514098581976,1), (287639100,22800392599102,1), 
  (292606020,83721161408002,0), (307915020,103920516208627,1), (321876180,22281269469577,0), (341765039,4040433163826,0), (347888639,108967892425451,0), (363537720,55405669453252,0), 
  (366102180,108659291199577,1), (369729479,16604067897476,1), (373743720,26835410861377,1), (386963039,57879382703201,1), (387147600,91041456114727,0), (389052720,47034765662002,0), 
  (393086639,36697356587951,1), (408638520,9622198344877,0), (409926539,41501527459451,1), (415656479,109957842786851,1), (425420100,78485100427852,1), (430387020,13296383859877,1), 
  (433619039,64638497565701,1), (438619979,93579987543101,0), (439013639,3941646100451,0), (448675319,34977075200126,1), (452247419,1602645736751,1), (467311680,25010912010202,0), 
  (470360639,63655826251076,1), (479570220,107416191767002,0), (482620680,45210266810827,0), (484546979,60824277055601,1), (488574180,18035158850827,0), (501897179,42845031521351,0), 
  (502533720,74660481279502,1), (505197000,17001418668352,1), (524282220,78334666794502,0), (543469500,4445062981477,1), (547892100,113970453455977,1), (552859020,48781736888002,0), 
  (567064919,45822854894876,0), (568168020,68981091688627,1), (568180980,97849906738702,0), (583489980,118049261539327,0), (591131520,36225381201127,1), (593751179,103443095923226,0), 
  (600487139,54920970121076,1), (605092680,80695619838952,0), (609419819,46441573870751,1), (616598039,20210315642576,1), (633996720,118005471718252,1), (640290539,43347285748826,0), 
  (642978000,72686126497102,1), (646414139,22165259633576,1), (646754220,113820019822627,0), (649318680,40964156192077,0), (665941500,39930416009602,1), (668254979,55910920482476,1), 
  (669377639,5787404389826,0), (670364100,23346321107227,0), (672269220,105449116031377,0), (690640020,104466444716752,0), (690652980,7225774389952,1), (691218479,39533065238726,0), 
  (691612139,76004209172951,1), (709181039,120323205394451,1), (714575639,59626353929201,1), (715304639,99141179279201,0), (727564680,116180972867077,0), (728912520,91910089029877,1), 
  (739823220,72476767247002,0), (742873680,10270842290827,0), (745922639,119340534079826,1), (755108039,87567494906951,1), (762786720,39721056759502,0), (770164319,57906072541376,0), 
  (771777720,47580694170127,0), (777459179,98529739350101,0), (787099680,96648864020827,0), (791363520,10168126853002,1), (791849639,86584823592326,1), (794741220,14824983682627,1), 
  (800422679,82151884106351,1), (806672520,30367481653627,1), (807498720,10639531787002,1), (808145100,79031028935977,1), (814813139,70206968348576,0), (816091319,25150362053876,1), 
  (819663419,117885417967376,1), (823386179,65774028862601,1), (829636020,123721256543002,1), (851384520,1285956681127,0), (851397480,30154771731202,0), (852832919,24167690739251,1), 
  (862018319,118504136943251,1), (892889039,115409848821326,1), (909558720,103265401998877,0), (915852539,99031993577576,0), (921976139,77849967462326,0), (929144520,65852834681752,0), 
  (932522220,70509691511377,1), (938087039,43139312983826,0), (938816039,82654138333826,1), (943816979,111595628311226,1), (952108020,33097124194252,0), (967174139,5579431624826,1), 
  (967903139,45094256974826,0), (973856520,36771309709252,0), (987817680,81241548347077,0), (989178480,85839479559952,1), (990137639,115311061757951,0), (990866639,28716401731076,1), 
  (996820020,4015599221752,1), (998521139,65293611775451,1), (1006977539,120115232629451,0), (1007706539,33520572602576,0), (1023039720,4781632239502,1), (1026334919,96594206150501,1), 
  (1032043680,41510084700202,1), (1044448139,32537901287951,1), (1053021179,28104961801976,0), (1054994220,105995044539502,1), (1068398100,44091604415977,0), (1068689819,97212925126376,1), 
  (1072261919,63838495663001,0), (1088686980,27971057698702,0), (1089889020,88781832023002,1), (1090375139,125891676177326,1), (1091653319,80835069882626,1), (1111650480,121324832588077,0), 
  (1113338639,109513820933576,1), (1114616819,64457214638876,0), (1118188919,31082785175501,0), (1137580319,48079359395126,0), (1144875179,88703026203851,0), (1177466220,15370912190752,0), 
  (1183784220,27710629580752,0), (1186447500,96161052346477,0), (1190223720,11185460295127,1), (1190685539,115201876056326,0), (1192775220,35570266991377,0), (1212361020,124267185051127,0), 
  (1213833600,46821246956602,0), (1214378039,12229360785701,1), (1220248919,14340977593001,0), (1236612539,82446165568826,0), (1237341539,121960990918826,1), (1257073020,95185660078627,1), 
  (1259576039,66068310325076,0), (1271034180,13546413339577,1), (1283292720,95951693096377,0), (1288269479,118146770408726,1), (1289392139,68023254316076,1), (1306256220,63195982608877,1), 
  (1311232979,101768915164976,0), (1311626639,12130573722326,1), (1315247220,71055620019502,0), (1320010139,88222609116701,0), (1324860419,9791573358626,0), (1328004720,66870168123877,1), 
  (1331883000,98890694887102,1), (1334590139,121862203855451,0), (1347192000,119090049687727,0), (1347823919,119523203491751,0), (1365937139,55466898629201,0), (1367215319,10410292334501,0), 
  (1371903480,86385408068077,1), (1373105520,21086697015502,0), (1374578100,69750244297852,0), (1390178819,120141922467626,0), (1393750919,86767493004251,0), (1397473679,34656103899476,1), 
  (1408815180,69231121168327,0), (1411864139,22711188141701,1), (1420437179,18278248655726,0), (1426920419,119159251153001,1), (1439677919,54011782516751,0), (1444037220,118880690437627,0), 
  (1472614020,89327760531127,1), (1474086600,11881822436602,0), (1492627500,121819692228352,1), (1495810919,70025685421751,0), (1509684480,15960630519952,1), (1510886520,76771404844252,0), 
  (1517326020,60246235558627,1), (1532635020,80445590359252,1), (1532647980,109314405409327,1), (1541737919,37269974934251,1), (1541990639,13976332011701,1), (1546596180,124915828997077,1), 
  (1558101539,105375162910076,0), (1564225139,84193136794826,1), (1569559680,92160118509577,0), (1572608639,34175686812326,1), (1581065039,88997307666326,1), (1581794039,2402647639451,1), 
  (1586794979,31344137616851,0), (1587188639,67815281551076,1), (1588257720,31930743603877,1), (1590822180,85184365350202,1), (1592136000,63951270367102,0), (1598463720,3360485012002,1), 
  (1607445000,84150625167727,0), (1611221220,125284518493252,1), (1618535639,1419976324826,1), (1626992039,56241597178826,0), (1627108679,123096522215726,1), (1630408500,51394914680227,0), 
  (1634831100,34810819777852,1), (1641499139,111151606457951,1), (1655119980,18690273060577,0), (1673035679,90340811728226,0), (1687426139,78395895970451,0), (1692276419,126074345589251,1), 
  (1695999179,73962956484476,1), (1704290220,83941265917627,0), (1707340680,21735340961452,0), (1711667819,16961434432001,0), (1715239919,109696490345501,1), (1727253720,51185555430127,0), 
  (1736244720,59045192840752,1), (1741926179,41207245996976,0), (1748409419,15978763117376,0), (1749002220,54859740945127,0), (1751566680,108113362691452,1), (1752880500,86880267708352,0), 
  (1761166919,76940779858001,1), (1768189500,107079622508977,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 80842789689139, [
  (4354679,80001048620732,0), (7562160,73647278641414,1), (17768160,8499810005164,1), (19663679,94195189831982,1), (20820240,18563265482239,1), (31546260,34049264185414,0), 
  (42167099,107186324138132,0), (45927000,39898151579764,1), (49821599,114283394743757,0), (65119259,43459887188957,0), (78387059,13724981113082,1), (84351899,90250408641632,0), 
  (88554179,31959339905732,1), (96208679,39056410511357,1), (99416160,117867487799539,1), (123400260,78269473343539,0), (131215259,54699082030832,1), (137781000,84118360737889,1), 
  (138869759,61796152636457,1), (153242399,28014558715382,0), (154932059,84695687169332,0), (157444679,95832975356357,1), (160744500,591298994764,0), (191270160,35978211580789,0), 
  (202911599,4005836102507,0), (231477059,29556907848707,0), (233989679,40694196035732,1), (237197160,121143058848289,1), (241644179,47791266641357,1), (249298679,54888337246982,1), 
  (267209399,63621229189757,0), (275562000,87393931786639,0), (290360700,30762947877139,1), (299614259,84725149977707,1), (315676559,107624684510582,1), (321489000,46449293677264,1), 
  (336099899,1385379263507,1), (343754399,8482449869132,1), (344452500,89031717311014,0), (359251200,32400733401514,0), (360850259,15392229445832,0), (368504759,22489300051457,1), 
  (376159259,29586370657082,1), (382214700,74983157035264,0), (402160140,29097086029489,0), (412644899,72356085319757,0), (420385140,2840524448239,0), (427953899,86550226531007,0), 
  (434163240,28389978628489,0), (435694140,31228806870739,1), (436306500,7142441092264,1), (445049759,93460006107707,1), (448087140,114261933296989,1), (451105200,76620942559639,0), 
  (452704259,100557076713332,0), (460358759,107654147318957,1), (466312140,88005371715739,0), (468766559,123456611246207,0), (471050640,30734871553864,1), (477038160,103491370418914,0), 
  (478933679,15581484661982,0), (481621140,116393654138239,0), (482233500,92307288359764,0), (489275640,4478309972614,1), (494014140,73317295187614,0), (516977640,115899718821364,1), 
  (521594759,38321226787082,1), (542959200,120841151717764,1), (545311559,68317831925582,0), (552966059,75414902531207,0), (555478679,86552190718232,1), (562904640,74955080711989,1), 
  (571944240,31665549677239,1), (573389399,95285082661007,0), (573475140,34504377919489,0), (579122579,38413428046232,0), (581129640,48698519130739,0), (588698399,109479223872257,1), 
  (594907740,74247973310989,1), (596438640,77086801553239,0), (598139759,109291932843332,0), (604093140,91280942764489,1), (621856559,13179052604957,0), (627056640,7753881021364,0), 
  (629511059,20276123210582,0), (637782660,23239879724539,0), (642365640,36142163443864,1), (651560760,48789333904789,1), (653227740,116336461627864,1), (657588899,47243373946007,0), 
  (670092059,49894911159332,1), (672983640,92918728288864,0), (683709660,108404726992039,0), (689993759,68347294733957,1), (706056059,91246829266832,1), (732212579,54245354781857,0), 
  (732688740,77523544359739,0), (745081740,34447185409114,0), (755652240,120105967993489,1), (758884259,6111444807707,0), (764837640,11029452070114,1), (765357660,91662919409539,0), 
  (778615740,36578906250364,0), (780146640,39417734492614,1), (789341760,52064904953539,1), (791008740,119612032676614,0), (810764640,96194299337614,0), (813972240,36084970933489,1), 
  (816412079,6203646066857,1), (821490660,111680298040789,0), (823182059,65726837894957,0), (824542740,121743753517864,0), (830836559,72823908500582,0), (835268760,11120266844164,1), 
  (835429259,77082150863957,1), (848697059,47347244788082,1), (857211660,9773643190789,1), (859899240,121249818200989,1), (870469740,80799115408489,0), (881195760,96285114111664,1), 
  (885302579,70077281517482,0), (899727059,10588058574332,0), (903138660,94938490458289,1), (904159260,12758052368539,1), (905826240,80305180091614,0), (925242059,118317950844332,1), 
  (927122760,55340476002289,1), (951753240,39360541982239,0), (976272059,81558764630582,0), (983926559,88655835236207,0), (996173759,100011148205207,1), (1002229200,89723226754639,1), 
  (1010394000,62827148921014,0), (1040919660,98214061507039,0), (1046047079,93006278858732,0), (1053701579,100103349464357,0), (1060471559,33517055915582,0), (1061356079,107200420069982,0), 
  (1085986559,15137462808707,0), (1102248000,107047358079139,1), (1109810160,99851847031414,0), (1121440259,13979747750207,1), (1122592079,37867499538107,0), (1125211500,23520296336014,1), 
  (1129094759,21076818355832,0), (1129362059,97390691366207,1), (1140010200,92998797803389,0), (1144671059,111584832577457,1), (1154877059,79011098259332,0), (1162531559,86108168864957,0), 
  (1170186059,93205239470582,1), (1171138500,108685143603514,0), (1182687599,29664475984382,0), (1194102000,25158081860389,0), (1197985259,84950453806457,1), (1205907059,42251912045582,0), 
  (1206791579,115935276199982,1), (1208900700,94636583327764,0), (1213561559,49348982651207,0), (1221216059,56446053256832,1), (1231864200,11109521584639,0), (1239076559,30969389544332,1), 
  (1246731059,38066460149957,1), (1262992500,26795867384764,0), (1266887099,107732252646257,1), (1270034640,65076374374489,1), (1274530259,29811674485832,1), (1282184759,36908745091457,1), 
  (1290106559,120319688707457,0), (1290991079,67893567484982,1), (1292998140,107658798008239,0), (1301417399,83699266544132,1), (1305619679,25408197808232,0), (1315621559,101940095600582,1), 
  (1315961640,24131736265114,0), (1320700140,92970721480114,1), (1346681700,97912154376514,1), (1351075259,100782380542082,1), (1351086599,59690543931257,0), (1354846500,71016076542889,1), 
  (1366651559,65180909386832,0), (1377197640,11575380578239,1), (1377962399,28560487223507,0), (1381960559,79375050598082,1), (1382164679,96378903864482,1), (1384852140,25769521789489,1), 
  (1392608700,56967516267139,1), (1398630240,51318975969739,1), (1399821059,53898386885582,0), (1409356260,66804974672914,0), (1411023240,8242617019114,0), (1412554140,11081445261364,0), 
  (1430779140,110934369056989,1), (1435274759,52740671827082,0), (1435286099,11648835216257,0), (1435517640,53663868895114,0), (1441505160,310882383289,1), (1442929259,59837742432707,0), 
  (1444081079,83725494220607,0), (1444557240,10374337860364,1), (1446088140,13213166102614,1), (1446852899,92434122674132,1), (1450851059,17139200671832,1), (1458481140,96246292528864,0), 
  (1458505559,24236271277457,0), (1462161899,106628263885382,1), (1466364179,48337195149482,0), (1481444640,12719230785739,0), (1490484240,95539185127864,1), (1492015140,98378013370114,1), 
  (1496522099,68425400061257,1), (1502877240,52462826177239,1), (1504408140,55301654419489,0), (1522633140,29045092838239,0), (1525840740,95045249810989,0), (1527128759,11796033717707,0), 
  (1531052399,44392413959132,0), (1535254679,112210830600107,1), (1537942140,57433375260739,1), (1548804240,11518188067864,1), (1560565559,76827384226832,0), (1568560140,114209940105739,1), 
  (1569080160,68733922068289,1), (1579286160,3586453432039,0), (1580721599,20383691346257,1), (1583869140,16488737151364,0), (1593064260,29135907612289,0), (1594731240,96683035335364,0), 
  (1596019259,75669669168332,1), (1614487140,73265301996364,0), (1615007160,27789283958914,1), (1615251899,122460190621007,1), (1617694740,13155973592239,1), (1622906399,3447775849757,1), 
  (1638991260,114300754879789,0), (1649612099,84257326796882,0), (1651228740,15287694433489,0), (1657266599,91354397402507,1), (1661954760,30773693136664,0), (1672564259,20530889847707,0), 
  (1674192240,57870118067239,1), (1680218759,27627960453332,0), (1684142399,60224340694757,0), (1685832059,116905469148707,1), (1688344679,1933271958857,0), (1691796899,67321411300382,1), 
  (1699451399,74418481906007,1), (1703653679,16127413170107,0), (1706861160,72009493117039,1), (1709548740,57376182750364,1), (1720119240,16925479957864,0), (1729824660,114591916750789,1), 
  (1730845260,32411478661039,0), (1733811599,36215618081882,0), (1740030660,49444448114539,0), (1741466099,43312688687507,1), (1756763759,98598666509582,1), (1760687399,5085561374132,1), 
  (1762377059,61766689828082,1), (1768189500,80842789689139,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 86922625680692, [
  (5103000,63811652170067,0), (10206000,40700678659442,1), (15309000,17589705148817,0), (19663679,63911636534146,0), (20412000,120588217015067,1), (25515000,97477243504442,1), 
  (35721000,51255296483192,0), (44671500,63765436000067,0), (45927000,5033349461942,1), (49771379,52483533097396,0), (55292339,24127833074746,1), (64477739,116826493754371,0), 
  (65590679,22966998424771,1), (66339000,38698940796317,0), (71442000,15587967285692,1), (72734879,95065956731146,1), (73993500,67087223218817,0), (81648000,95475505641317,0), 
  (86410919,106974477255046,0), (90598500,107985645158192,0), (91854000,49253558620067,1), (100189019,56858240209171,0), (101719919,9253274300671,1), (105907500,38652724626317,0), 
  (107163000,106030123465067,1), (110404739,75881855644996,1), (119920500,111307432376942,0), (121216500,95429289471317,1), (124182839,25765618599121,1), (132337919,66029839145671,0), 
  (136080000,59140930489442,1), (136525500,26096368939442,0), (147646919,94418121568171,0), (155301419,108612262779421,0), (157444679,67187207582896,1), (166698000,46584574802567,0), 
  (177633000,15076700905067,0), (180408179,109769631216646,1), (181156500,86194721003192,1), (187552379,55759104146146,0), (192942000,71853265750067,1), (216036839,69985827757246,1), 
  (233479379,14814466036771,1), (237970019,60133811257921,0), (239500919,12528845349421,1), (247155419,26722986560671,0), (260933519,102716234891671,0), (262464419,55111268983171,1), 
  (268597739,32935479672496,1), (270118919,69305410194421,1), (276007500,66980348325692,0), (287347500,85683454622567,1), (293082419,111887833828171,0), (295225679,70462778631646,0), 
  (308391419,14166630873796,1), (313129919,125042111214421,1), (317965500,73127098935692,0), (333274500,3794178403817,0), (336798000,74912198501942,0), (339009419,70943195718796,0), 
  (341152679,29518140522271,0), (348583500,60570743248817,0), (360451739,77155688830621,1), (364116179,72100564156021,1), (367416000,62355842815067,1), (381469500,51755008821317,1), 
  (395482500,124409716571942,1), (398034000,49799487128192,1), (398714519,105991805940421,1), (403453019,90757800904171,1), (404983919,43152834995671,0), (406378739,36211050721246,0), 
  (410791500,55076796040067,0), (421678019,22464744197296,1), (426100500,111853360885067,1), (427396500,95975217979442,0), (427947419,85735258629421,0), (430863419,115163404876921,0), 
  (442260000,59686858997567,1), (444641519,65047167831046,0), (446172419,17442201922546,1), (450910919,2208196886296,1), (455970179,116320773314146,1), (458014500,83418862292567,1), 
  (473874419,44790620520046,0), (476790419,74218766767546,1), (487336500,86740649511317,0), (488187000,103907068155692,1), (490568519,24102529721671,1), (495307019,8868524685421,1), 
  (496837919,87373044153796,0), (501897179,75376135204771,1), (502645500,17407728979442,1), (503496000,34574147623817,1), (518270519,51450948319171,1), (536495519,109267376989171,1), 
  (541234019,94033371952921,0), (544159739,39486621769996,0), (569674739,44763930681871,0), (587161019,53088733843546,1), (610124519,95671157477296,1), (613050239,41124407294371,0), 
  (624145500,73673027443817,1), (642978000,75458127010067,0), (654763500,61116671756942,1), (670072500,117893236601942,0), (701978519,13781881258546,1), (704214000,50345415636317,0), 
  (716971500,55622724548192,1), (718267500,39744581642567,1), (730419239,90621925364371,1), (734832000,37789059949442,0), (744197339,40505688318496,0), (748440000,60232787505692,0), 
  (750141000,94565624794442,1), (762898500,99842933706317,1), (776346239,49677287254996,0), (778207500,30510013174442,1), (779058000,47676431818817,1), (779503500,14631870268817,0), 
  (793516500,87286578019442,1), (808825500,17953657487567,0), (809676000,35120076131942,1), (824134500,74730222332567,0), (825430500,58852079426942,0), (839443500,5397301800692,1), 
  (859855500,39062893135067,1), (881978339,43781259367246,1), (899420879,114719383023646,1), (914127239,52952858303746,1), (915016500,17442391106942,0), (927905339,2836621257871,0), 
  (936060419,43100841804421,0), (945634500,4886035420067,1), (959023919,85683265438171,1), (964467000,6671134986317,0), (968311379,116357168548021,1), (973832339,88001468525371,1), 
  (976252500,118439165110067,1), (979776000,63447699831317,0), (981987419,2156203695046,0), (991274879,32830106804896,0), (996795839,4474406782246,1), (1010394000,50891344144442,1), 
  (1011973500,82771835912567,0), (1018494000,46235065016942,0), (1019759339,47056830415996,1), (1027282500,13438915380692,1), (1030057679,45895995766021,1), (1033803000,103011629861942,1), 
  (1041012000,38334988457567,0), (1042591500,70215480225692,1), (1043223419,115709333385046,0), (1050877919,3793989219421,0), (1060165379,34467892329271,0), (1064421000,90455274175067,0), 
  (1064656019,79787237550421,1), (1069078500,100388862214442,0), (1072320239,10006482331246,0), (1096804919,88958836486921,1), (1100992500,71954363621942,0), (1110583019,38842599441046,0), 
  (1112113919,117347118909421,1), (1115005500,18499585995692,0), (1116301500,2621443090067,1), (1118247239,95171329598746,1), (1121911679,90116204924146,1), (1130314500,75276150840692,1), 
  (1135417500,52165177330067,1), (1144875179,6589143181021,1), (1145623500,5943230308817,0), (1150726500,108941742175067,1), (1152019379,78688101487396,1), (1156510019,124007446708546,0), 
  (1158040919,76402480800046,1), (1162228500,46841652248192,0), (1162779419,61168475763796,0), (1181344500,96385386488192,0), (1188658919,7069560268171,0), (1190802179,91753990448521,1), 
  (1191550500,50163439466942,1), (1203967919,35457842690671,0), (1208706419,20223837654421,0), (1210101239,13282053379996,1), (1213765679,8226928705396,1), (1231669919,62806261288171,1), 
  (1233064739,55864477013746,1), (1234585919,92234407535671,1), (1249894919,120622689958171,1), (1254633419,105388684921921,1), (1267123500,62208528773192,0), (1277596919,21861623178796,1), 
  (1278991739,14919838904371,0), (1280512919,51289769426296,1), (1282432500,118985093618192,0), (1282656179,9864714229771,1), (1297741500,49652173086317,1), (1313050500,106428737931317,0), 
  (1317254519,43755956014171,0), (1318153500,83317764420692,1), (1323523919,107026470446296,0), (1339983000,103557558370067,1), (1340218019,86338379647921,1), (1348771500,70761408733817,0), 
  (1364080500,1428488201942,0), (1370601000,91001202683192,0), (1370845739,59140048062496,1), (1374510179,54084923387896,1), (1379389500,58205053046942,0), (1385910000,21668282151317,1), 
  (1386145019,45393741538546,1), (1413847019,72742160136046,0), (1421185500,19045514503817,1), (1431837000,65888491309442,0), (1451803500,6489158816942,1), (1455035519,47031527062921,1), 
  (1462699739,103360257220621,0), (1467112500,63265723661942,1), (1468408500,47387580756317,1), (1472215500,40154750151317,1), (1476063000,75775863178817,0), (1483717500,104164145601317,0), 
  (1487524500,96931314996317,0), (1497730500,50709367975067,0), (1501992839,58521329086621,1), (1502833500,27598394464442,0), (1505701019,116962369294171,1), (1508626739,62415619111246,1), 
  (1513039500,107485932820067,1), (1518142500,84374959309442,0), (1528348500,38153012288192,1), (1534141739,67692928023121,1), (1537299000,50663151805067,0), (1551628019,76017731184796,1), 
  (1552162500,14374792823192,1), (1552608000,107439716650067,0), (1574591519,118600154818546,0), (1583226000,94883360963192,1), (1598089500,58595001981317,0), (1611289379,47570176524271,1), 
  (1620518519,77655516709171,1), (1624333500,83863692928817,1), (1628707500,46038646294442,0), (1639642500,14530772396942,1), (1654951500,71307337241942,1), (1661472000,34770566346317,0), 
  (1666445519,36710878599796,0), (1671922739,70968499071871,0), (1676781000,91547131191317,1), (1685700839,20852262025996,1), (1707399000,78990775504442,0), (1712372519,121875725867296,1), 
  (1731627839,106017109293496,1), (1738017000,66434419817567,1), (1742674500,76368007856942,0), (1749070379,50845747573021,1), (1753326000,123210984662567,1), (1754591339,22490047550371,0), 
  (1768189500,86922625680692,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 163297816682708, [
  (317639,139764414640204,0), (360720,1133209928558,0), (998039,45306650989954,0), (1451639,61737077127079,0), (7391520,34062808755683,1), (7756679,28092514150054,0), 
  (8167680,84997893631358,1), (8242319,47384979317029,0), (10863720,211874130944183,1), (12930480,191830036799108,1), (13698720,59944249090433,1), (15896520,54686774618183,1), 
  (18008039,65930616852454,0), (18033480,204204416316608,0), (18461639,82361042989579,0), (19663679,42529290253804,1), (22203720,80568214952933,0), (23138039,98617965921829,0), 
  (24401520,75310740480683,1), (24471720,6665670612308,1), (24812039,74180203197454,1), (25749479,203419139498929,1), (26538480,224828382179108,0), (27306720,92942594470433,0), 
  (27450479,205481536085179,1), (27873720,14915256957308,0), (29504520,87685119998183,1), (29940480,233077968524108,1), (30978720,75379487033558,0), (35155919,69429707272279,1), 
  (36038639,183074742951454,1), (36719039,88616979301204,1), (37159319,82445721283279,0), (38009520,108309085860683,1), (41481720,47913602337308,0), (42842520,146496159160058,0), 
  (43963319,90695307628279,1), (44316720,134190526195433,1), (44460479,226105501947679,1), (46244520,154745745505058,0), (46514520,128933051723183,1), (51347520,167120125022558,0), 
  (52508639,150109134025204,0), (53683679,83777221978804,1), (53866919,92116069721029,1), (54182639,125671371300829,1), (54749639,205761105400204,0), (55189919,199589847382279,1), 
  (55870319,105132083732029,1), (58476600,151587987176333,1), (60533039,117490531508704,1), (61470479,8522662098304,1), (66981600,172211953038833,1), (68080680,97945161089483,1), 
  (69518639,170733099887704,0), (70876919,112740035583529,0), (71759639,226385071262704,1), (72440039,131927307612454,1), (81688680,130943506469483,1), (86075039,174926639613079,0), 
  (87886919,133364001446029,1), (89450039,152551273474954,0), (89903639,168981699612079,0), (93915720,227996834416058,1), (96619680,61280332889483,1), (97191479,51832990409554,0), 
  (100109639,181356079129579,0), (103761000,176703394493333,0), (105239639,214043428198954,1), (106414679,147711516152554,1), (106460039,173175239337454,0), (106597919,156050363894779,0), 
  (110227680,94278678269483,0), (111588480,192861235092233,0), (112266000,197327360355833,1), (112923720,221154915582308,1), (114554520,55717972911308,1), (115445639,226417807716454,0), 
  (116028720,43412339946683,1), (117686639,43862973379579,0), (118026720,233529295099808,1), (120093480,213485200954733,0), (120771000,217951326218333,1), (120861720,81599413246058,0), 
  (124533720,64036305809183,1), (125611319,189690343768279,0), (127892520,114529012073183,1), (129366720,102223379108558,0), (135036720,36570421112933,1), (135331679,182772258118804,1), 
  (136667520,109340284153808,1), (136837919,60378077810404,0), (138806039,654128074954,1), (140507039,2716524661204,0), (142206480,28900706485358,0), (143526600,119620840089458,0), 
  (143541720,57194386975433,1), (144902520,155776943798183,1), (145172520,129964250016308,0), (150005520,168151323315683,0), (151166639,31521330315829,1), (152031600,140244805951958,0), 
  (152524919,211735071723529,1), (153407520,176400909660683,0), (153407639,87173301690829,1), (159191039,237109533511204,0), (161332319,233000672079529,0), (165639600,173243151331958,1), 
  (166698000,91113936163958,1), (166738680,98976359382608,1), (170140680,107225945727608,0), (171551639,29769930040204,1), (172558919,103688406121654,1), (175243680,119600325245108,0), 
  (177856679,234332172775054,0), (178342319,15417832230154,0), (178839479,150828026549554,0), (183708000,132361867888958,1), (183748680,140224291107608,1), (186887639,74831658627079,0), 
  (188062679,8499746580679,0), (188245919,16838594322904,1), (188561639,50393895902704,1), (188811000,144736247406458,1), (189128639,130483630002079,0), (192213000,152985833751458,0), 
  (192573720,229028032709183,0), (193238039,66650818834954,1), (194912039,42213056110579,1), (196638480,160894088005358,0), (197316000,165360213268958,0), (201078720,11445192859808,1), 
  (203782680,82935497045108,0), (205143480,181518053867858,0), (205571639,71017861765204,0), (206138639,151107595864579,1), (206578919,144936337846654,1), (206773679,31186109029429,1), 
  (208109520,44374791686933,1), (208279919,146998734432904,1), (208885680,95309876562608,1), (209583720,32069158722308,0), (210248039,87274784697454,1), (212942520,82561864986308,1), 
  (214326000,206608144993958,0), (220086720,4603274026058,0), (222265919,58086526047904,0), (222921720,90880197884183,1), (223148639,171731561727079,0), (223966919,60148922634154,0), 
  (224269319,71102540058904,0), (224849639,173793958313329,0), (225189720,16977653543558,1), (229952520,123809796711308,0), (231696720,85691469964808,1), (233694720,37601619406058,0), 
  (235055520,136184176228808,1), (235055639,186168337830829,0), (235761480,17557525260983,1), (236529720,123878543264183,1), (239165039,122335526663704,0), (239618639,138765952800829,0), 
  (240793679,72434040754429,0), (240976919,80772888496654,0), (241292639,114328190076454,1), (242199720,58225585268558,1), (242299919,188246666157904,1), (242494679,74496437340679,1), 
  (242980319,93788902507654,1), (243560520,156808142091308,1), (245969039,130585113008704,1), (250704720,78849551131058,1), (251788680,67009212295733,0), (256175039,142959492526204,0), 
  (258869639,215041890038329,0), (259504679,95120403203179,0), (259550039,120584126388079,1), (260570520,198056073816308,0), (268798680,108257144020733,1), (270776639,229478666142079,1), 
  (272802600,194898315487583,1), (275339639,182076281112079,1), (276560039,141208092250579,1), (277303680,128881109883233,1), (281307600,215522281350083,0), (282366000,133393066182083,0), 
  (284301479,40489809185179,0), (285545639,194450660629579,1), (286128720,217684851484808,1), (287786639,11895826292704,0), (289812600,236146247212583,1), (290871000,154017032044583,0), 
  (291896039,186269820837454,1), (292349639,202700246974579,0), (293570039,161832058113079,0), (293935680,63342729475733,1), (294633720,102011635433,1), (295225679,138430731514429,1), 
  (299376000,174640997907083,1), (299466720,38289084934808,1), (303012479,63176171633929,1), (303801480,182549252160983,0), (305136720,210842932651058,1), (305431679,150805111031929,0), 
  (308906039,206893786699954,1), (310239720,223217312168558,0), (310717919,165331148532904,0), (310945680,104590661200733,0), (312235679,159054697376929,1), (312306480,203173218023483,0), 
  (312721319,178347162543904,0), (313074720,71287430314808,1), (313218479,75550551151429,0), (315272520,66029955842558,1), (316746720,53724322877933,1), (318744720,5634472319183,1), 
  (320105520,104217029141933,0), (321266639,237760988940829,1), (321489000,228263309149583,1), (321579720,91911396177308,0), (322940639,213323226216454,0), (323507639,55206154603954,0), 
  (323777520,86653921705058,0), (327249720,26258438181683,0), (327617039,229580149148704,1), (328880520,99028301222558,0), (329245679,179678663239429,1), (329291039,205142386424329,0), 
  (329316480,6214344036608,1), (337385520,119652267085058,1), (340517639,75830120466454,0), (341152679,194115439343179,1), (344627039,11997309299329,0), (345620520,166088926729433,0), 
  (346438919,208641476844154,1), (348002039,227828748873079,0), (348442319,221657490855154,1), (353848680,76289996933858,0), (355743479,127110465807679,1), (357852600,162931168400708,1), 
  (358661639,18426748815829,1), (358951680,88664376451358,0), (359228520,199087272109433,1), (359228639,98516482915204,0), (359668919,92345224897279,1), (361254600,171180754745708,1), 
  (362353680,96913962796358,1), (365452319,4074651005779,1), (365949479,139484845325179,1), (367416000,101425919095208,1), (373997639,63488477402704,1), (374862600,204179100125708,1), 
  (375355919,5495413098529,0), (376678919,112969190759779,1), (380348039,55307637610579,0), (381024000,134424264475208,0), (384163319,26761013454529,1), (384466680,150536274038858,1), 
  (387490680,51999548251358,0), (392931000,163297816682708,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1208435389921106, [
  (19663679,1682745958548328,0), (30618000,1115627543539856,0), (61712399,104022619705678,1), (80520480,169435345138406,1), (80899679,1589938112167078,1), (87227399,1851903726552553,0), 
  (91854000,930011850777356,1), (105598199,537744621794053,0), (111138480,76627498757156,1), (118049400,1231740471345731,1), (122948399,11214773324428,1), (141756480,2127680903782781,0), 
  (148463399,1759095880171303,0), (177176279,896147900552578,1), (183708000,651588311633606,1), (184184399,2062268178350053,1), (185898359,1542648340537978,1), (203371679,1404322419404578,0), 
  (208617120,263920607409806,0), (209699399,1666288033790053,0), (209903400,953316932201981,1), (214326000,558780465252356,1), (222565320,174000116249306,0), (231326399,1310229994578178,1), 
  (245420399,1969460331968803,1), (269853120,78304914647306,1), (271139400,767701239439481,0), (289306199,259321082650303,1), (300471120,2129358319672931,0), (312196680,610581974937281,1), 
  (327408480,101670885875906,0), (332171399,1480672341027553,0), (341152679,123574139343328,1), (350542199,166513236269053,0), (353798399,1124614301815678,0), (358026480,8863039494656,0), 
  (360884279,617724361408828,1), (373432680,424966282174781,0), (387079679,1125898880260828,1), (392325120,1850934780529181,1), (393407399,1387864494646303,1), (402388679,30766292962078,1), 
  (409335120,1322961254449181,1), (411778199,73705389887803,0), (415034399,1031806455434428,0), (434668680,239350589412281,0), (448315679,1033091033879578,1), (449880480,1874300751757781,0), 
  (473014199,2124758794913428,0), (476270399,938998609053178,1), (483356279,432108668646328,1), (498665279,1480837332754453,0), (520156199,1372720611141553,1), (520995359,915679778317978,1), 
  (524860679,1989011851606453,0), (621137279,1295221639991953,1), (642628199,1187104918379053,1), (647332679,1803396158843953,1), (673596000,1310524020940481,1), (703864199,1094297071997803,0), 
  (723498480,364331822539031,1), (734832000,1124908328177981,0), (743609279,1109605947229453,0), (754116480,271523976157781,1), (796068000,939292635415481,1), (822263400,1241021255983856,0), 
  (851595120,458817084810431,0), (882213120,366009238429181,0), (883499400,1055405563221356,0), (905421359,1524086771261728,0), (909150480,482183056039031,1), (922091159,93402259380103,0), 
  (943449120,180393545666681,1), (965283480,1741276171944656,0), (970386480,296567363276531,1), (1001004480,203759516895281,1), (1004685120,2138639104311056,0), (1016410680,619862759575406,0), 
  (1026192359,1221945671376103,0), (1027893359,1338471078499228,1), (1035303120,2045831257929806,0), (1043869680,502600782242906,0), (1047028680,527054913194156,0), (1051694399,1462110771751303,1), 
  (1052313120,1517857731849806,0), (1062240480,18143824132781,0), (1070065199,147951666992803,1), (1077646680,434247066812906,0), (1087428359,1129137824994853,0), (1089129359,1245663232117978,0), 
  (1092858480,2069197229158406,1), (1105799159,1958839971643228,0), (1108264680,341439220431656,1), (1112930399,1369302925370053,1), (1123476480,1976389382777156,1), (1135723680,224177243099156,1), 
  (1144167120,1239434192706056,1), (1148651399,1672475223548803,1), (1228271159,1773224278880728,1), (1253773199,2013389379255928,1), (1258195680,1996807108981031,1), (1272837359,967239692974228,1), 
  (1285956000,1598228344722356,1), (1286432399,391726943487553,0), (1296638399,1090879386226303,0), (1347668399,298919097106303,1), (1366855679,1784834589567703,0), (1408428000,1226996959197356,0), 
  (1434623400,1528725579765731,1), (1456046399,1597934318360053,1), (1469664000,1041381266434856,1), (1489327679,1599218896805203,0), (1498717199,1642157993730928,0), (1500282000,948573420053606,0), 
  (1514026199,547025406432178,0), (1516407480,70734937082156,1), (1517282399,1505126471978803,0), (1526477400,1250302040621981,1), (1531376399,20495557962553,1), (1547025480,2121788342107781,0), 
  (1552128480,677079533439656,0), (1557095400,1157494194240731,1), (1578518399,1412318625597553,0), (1585604279,905428685190703,1), (1608261480,1936172649345281,0), (1611799679,1413603204042703,1), 
  (1613364480,491463840677156,1), (1617045120,282482176686056,1), (1643982480,398655994295906,0), (1674600480,305848147914656,1), (1683640199,1753232781304678,0), (1686847680,697497259643531,0), 
  (1695291120,1712754209250431,1), (1697734199,268601867288428,1), (1708076279,719812992428203,0), (1717465680,604689413262281,1), (1725909120,1619946362869181,1), (1735836480,120232455152156,1), 
  (1738156320,2011595474598056,1), (1748083680,511881566881031,0), (1764086159,2033086248748228,0), (1766454480,27424608770906,0), (1806112199,1567617088542178,0), (1806951359,1110576255718603,1), 
  (1817763120,1341522823725431,1), (1860628320,1640364089073056,0), (1870555680,140650181356031,0), (1891246320,1547556242691806,0), (1901173680,47842334974781,0), (1928584199,1382001395779678,1), 
  (1928934000,1793124822122981,0), (1952482320,1361940549929306,0), (1959552000,1700316975741731,1), (1990659359,832152716574853,0), (2009030159,1661854863223228,0), (2020788000,1514701282979231,0), 
  (2046983400,1816429903547606,0), (2070266159,1569047016841978,1), (2082024000,1329085590216731,1), (2108219400,1630814210785106,0), (2169455400,1445198518022606,0), (2190003480,172823568101531,1), 
  (2191377359,1718983248662353,1), (2192738159,1383431324079478,0), (2215178399,1842622941914428,0), (2220621480,80015721720281,0), (2250899399,1933988686303,1), (2251239480,2131069126745906,1), 
  (2252613359,1626175402281103,1), (2269283159,195490890399478,0), (2281857480,2038261280364656,0), (2312135399,2052987393711928,0), (2329825680,892393737044156,0), (2337650399,1657007249151928,0), 
  (2356021199,342848144393428,1), (2375085359,1440559709518603,0), (2392179480,1737887948981531,0), (2398886399,1564199402770678,0), (2411752320,2113684105617431,0), (2417257199,250040298012178,0), 
  (2421679680,613970197900406,0), (2422797480,1645080102600281,0), (2430123120,1629227147507306,1), (2434607399,1867371700949428,1), (2452297680,521162351519156,0), (2453415480,1552272256219031,1), 
  (2460741120,1536419301126056,1), (2478493199,157232451630928,1), (2482915680,428354505137906,0), (2497557359,1254944016756103,0), (2503606320,1835260566473681,0), (2513533680,335546658756656,0), 
  (2521358399,1378583710008178,1), (2534224320,1742452720092431,0), (2542985399,1022525670796303,0), (2558793359,1162136170374853,0), (2564842320,1649644873711181,0), (2582594399,1285775863626928,1), 
  (2591575679,2072538913349578,1), (2593237680,127981173754781,0), (2595460320,1556837027329931,0), (2604221399,929717824415053,0), (2643830399,1192968017245678,0), (2654473680,2086226732399156,1), 
  (2665457399,836909978033803,1), (2685091680,1993418886017906,0), (2709343199,1270631980122178,0), (2715709680,1900611039636656,0), (2723437199,1929862317512803,0), (2742002399,1792830795760678,0), 
  (2784673199,1837054471131553,0), (2802363480,460527891883406,1), (2803238399,1700022949379428,0), (2810324279,1193133008972578,1), (2831815199,1085016287359678,0), (2832981480,367720045502156,0), 
  (2836519679,1701307527824578,1), (2893051199,992208440978428,1), (2924835480,89296506358406,1), (2954287199,899400594597178,0), (2958991679,1515691835062078,0), (2994032279,914709469828828,1), 
  (3004539480,2025592272763406,1), (3020227679,1422883988680828,0), (3034039680,901674521682281,1), (3055268279,821901623447578,1), (3065775480,1839976580000906,0), (3085348320,71911485229931,1), 
  (3092068199,1762513565942803,1), (3092907359,1305472733119228,0), (3096393480,1747168733619656,0), (3102018120,69024130009181,1), (3111278159,2135174879767603,0), (3125893680,623250982538531,1), 
  (3127011480,1654360887238406,1), (3132636120,2120077535034806,0), (3153304199,1669705719561553,0), (3154143359,1212664886737978,0), (3155844359,1329190293861103,1), (3177202320,1937349197493056,0), 
  (3193872120,1934461842272306,0), (3214540199,1576897873180303,0), (3217080359,1236382447479853,0), (3238438320,1751733504730556,0), (3251427480,1957827813500906,1), (3266833680,230069804774156,1), 
  (3275776199,1484090026799053,1), (3282045480,1865019967119656,1), (3294986159,1856751340623853,0), (3328069680,44454112011656,0), (3337851359,934241347594228,1), (3339552359,1050766754717353,0), 
  (3356222159,1763943494242603,0), (3358687680,2095507517037281,1), (3363353399,1174406447969428,1), (3417458159,1671135647861353,1), (3424589399,1081598601588178,1), (3478694159,1578327801480103,1), 
  (3501134399,2037519419315053,0), (3536379000,1208435389921106,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (19663679,1509699626897963,1), (25929839,62826283907888,1), (26195519,1318391719557413,0), (50281679,1416891780516713,1), (53826239,1121660691288638,0), (59126879,1961776958603963,0), 
  (84444239,1028852844907388,1), (111517679,1231276087754213,1), (111660239,231736564321763,1), (111925919,1487301999971288,1), (116105519,637506218011163,0), (118049519,1039968180413663,1), 
  (142543919,1394494153590038,0), (145680239,843237152144888,1), (148401839,1835456149789763,0), (150805919,961096242393788,0), (150980879,1683353419460213,0), (177341519,451890525248663,1), 
  (179019839,1742648303408513,0), (181423919,868288396012538,0), (183367919,1270750358415038,0), (203371679,952852548610463,0), (207959519,359082678867413,0), (212041919,775480549631288,1), 
  (212216879,1497737726697713,1), (233989679,860044702229213,0), (238577519,266274832486163,0), (240255839,1557032610646013,0), (240521519,668736794888663,0), (669173519,1513288196958038,1), 
  (693259679,1611788257917338,1), (696804239,1316557168689263,1), (699525839,164914914927263,1), (699791519,1420480350576788,1), (724285919,1775006323753163,0), (730409519,1327672504195538,0), 
  (734491919,1744070374959413,1), (754495679,1426172565154838,1), (754638239,426633041722388,0), (754903919,1682198477371913,1), (758040239,1130941475926763,0), (763165919,1248800566175663,1), 
  (763340879,1971057743242088,0), (765109919,1651262528578163,0), (788658239,1038133629545513,1), (789701519,739594849030538,1), (791379839,2030352627190388,0), (815731679,1240556872392338,0), 
  (821997839,1937544780809138,1), (824401919,1063184873413163,0), (824576879,1785442050479588,1), (826345919,1465646835815663,0), (846492239,148209502578638,0), (846757919,1403774938228163,0), 
  (850937519,553979156268038,1), (852615839,1844736934427888,0), (852881519,956441118670538,0), (855019919,970377027031913,1), (880512239,759710090401763,1), (881555519,461171309886788,1), 
  (883233839,1751929088046638,1), (883499519,863633272289288,0), (885637919,877569180650663,1), (1305619679,1899492581699213,0), (1306027919,11657242509413,1), (1312151519,1708184674358663,0), 
  (1339782239,1511453646089888,1), (1367263919,1969902801153788,0), (1370400239,1418645799708638,0), (1371443519,1120107019193663,1), (1373121839,267003545946638,1), (1375525919,1536504889957538,1), 
  (1375700879,114900815617088,0), (1397616239,621529519123013,1), (1397881919,1877094954772538,0), (1404005519,1429761135214913,1), (1406143919,1443697043576288,1), (1408087919,1846159005978788,1), 
  (1428091679,1528261196174213,0), (1428234239,528721672741763,0), (1431636239,1233030106946138,0), (1432679519,934491326431163,1), (1434623519,1336953288833663,1), (1436761919,1350889197195038,0), 
  (1438705919,1753351159597538,1), (1459117919,1691479262010038,1), (1464975839,2132441258209763,1), (1465241519,1244145442452413,0), (1467554879,1980338527880213,1), (1469323919,1660543313216288,0), 
  (1489327679,1342645503411713,0), (1489735919,1598671415628788,0), (1492872239,1047414414183638,1), (1493915519,748875633668663,0), (1495859519,1151337596071163,1), (1498172879,1887530681498963,0), 
  (1499941919,1567735466835038,0), (1519945679,1249837657030463,0), (1520088239,250298133598013,0), (1520353919,1505863569247538,1), (1523490239,954606567802388,1), (1526211839,1946825565447263,1), 
  (1948597679,2094389059099838,1), (1949005919,206553719910038,1), (1979215679,2001581212718588,0), (1988060879,402605139398963,0), (2010241919,20938027147538,0), (2016365519,1717465458996788,1), 
  (2018503919,1731401367358163,1), (2020447919,2133863329760663,0), (2040451679,1815965519956088,1), (2040859919,2071991432173163,0), (2046717839,369092176966013,1), (2049121919,1638593520976913,1), 
  (2049296879,216989446636463,0), (2051065919,2041055483379413,1), (2071477919,1979183585791913,1), (2075657519,1129387803831788,0), (2101687679,1630349827193588,1), (2105232239,1335118737965513,1), 
  (2106275519,1036579957450538,1), (2108219519,1439041919853038,1), (2110532879,31373753873963,0), (2132448239,538002457379888,0), (2132713919,1793567893029413,1), (2136893519,943772111069288,1), 
  (2142919919,1762631944235663,1), (2163066239,445194610998638,0), (2163331919,1700760046648163,1), (2167511519,850964264688038,1), (3536379000,1,1)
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

private def list22_0 : List ℕ := [6069, 8003, 8085, 15519, 16613, 18249, 26063, 34419, 34463, 34545, 35835, 36435, 43995, 44963, 45803, 46545, 46599, 54735, 55253, 55995, 56595, 62769, 64185, 65445, 65499, 72219, 73635, 74153, 74235, 206535, 213969, 215063, 215903, 215985, 223545, 225435, 226695, 232869, 232913, 232995]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,7),(2,0,16),(7,0,29),(18,0,45),(8,0,21),(16,0,4),(19,0,1),(13,0,4),(3,0,47),(4,0,66),(9,0,8),(10,0,11),(20,0,4),(21,0,4),(11,0,26),(12,0,26),(17,0,3),(22,0,16),(23,0,1),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,2,28),(7,63,45),(18,65,110),(8,164,197),(16,41,59),(19,76,81),(14,0,7),(5,0,30),(6,0,30),(9,243,1),(10,161,177),(20,190,195),(21,221,225),(11,218,252),(12,13,46),(17,169,173),(22,28,49),(23,139,141),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,30,31),(7,38,39),(18,71,117),(8,188,229),(16,147,161),(19,102,106),(15,0,8),(3,138,27),(4,187,73),(9,233,247),(10,163,178),(20,49,56),(21,17,22),(11,239,15),(12,151,192),(17,51,55),(22,40,58),(23,82,87),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,10),(7,96,75),(18,82,169),(8,18,82),(16,247,14),(19,70,78),(13,26,30),(3,104,59),(4,150,110),(9,215,234),(10,119,140),(20,8,14),(21,3,13),(11,30,96),(12,247,57),(17,97,109),(22,126,168),(23,2,5),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,5,13),(7,54,34),(18,135,217),(8,84,149),(16,64,87),(19,249,259),(14,25,31),(5,60,48),(6,25,13),(9,109,138),(10,217,237),(20,223,234),(21,146,159),(11,54,127),(12,230,44),(17,62,73),(22,111,150),(23,232,239),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,30,31),(7,58,39),(18,112,200),(8,226,50),(16,173,205),(19,53,64),(13,3,11),(3,146,123),(4,188,177),(9,153,178),(10,214,235),(20,132,138),(21,235,240),(11,116,193),(12,14,89),(17,32,43),(22,246,25),(23,10,14),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,26,7),(7,35,80),(18,204,134),(8,100,212),(16,55,95),(19,63,73),(14,56,3),(5,35,54),(6,9,31),(9,74,107),(10,82,115),(20,231,247),(21,150,166),(11,91,202),(12,211,74),(17,163,185),(22,247,45),(23,236,243),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,30,31),(7,58,39),(18,13,200),(8,56,192),(16,235,26),(19,240,254),(13,17,35),(3,150,84),(4,77,30),(9,142,185),(10,101,149),(20,18,30),(21,9,35),(11,89,232),(12,218,98),(17,56,80),(22,118,198),(23,7,18),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,31),(7,30,22),(18,61,25),(8,120,13),(16,76,124),(19,257,13),(14,62,15),(5,46,29),(6,6,54),(9,37,91),(10,240,34),(20,60,78),(21,84,99),(11,138,33),(12,240,110),(17,7,28),(22,65,140),(23,43,54),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,3,1),(7,6,18),(18,68,32),(8,142,43),(16,187,229),(19,22,31),(15,115,24),(3,68,25),(4,9,144),(9,26,80),(10,242,36),(20,166,184),(21,124,133),(11,162,50),(12,122,29),(17,135,158),(22,76,152),(23,245,255),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,11,16),(7,76,10),(18,5,201),(8,101,5),(16,109,160),(19,216,238),(15,66,120),(3,115,67),(4,45,190),(9,195,244),(10,181,231),(20,191,216),(21,52,70),(11,118,13),(12,175,81),(17,31,54),(22,19,94),(23,200,207),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,27,13),(7,98,52),(18,77,59),(8,2,144),(16,125,186),(19,77,98),(15,41,91),(3,93,55),(4,74,38),(9,128,171),(10,9,60),(20,73,94),(21,27,44),(11,63,224),(12,116,34),(17,106,130),(22,154,236),(23,96,100),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,28),(7,106,62),(18,141,157),(8,160,94),(16,175,236),(19,93,119),(15,35,95),(3,5,34),(4,158,2),(9,239,50),(10,102,164),(20,175,205),(21,126,141),(11,194,121),(12,108,58),(17,248,21),(22,203,47),(23,248,257),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,2,28),(7,113,45),(18,143,170),(8,139,81),(16,38,107),(19,225,251),(14,46,9),(5,47,61),(6,48,64),(9,245,59),(10,58,121),(20,249,12),(21,156,184),(11,142,80),(12,186,114),(17,119,148),(22,238,72),(23,241,252),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,20,4),(7,101,99),(18,150,181),(8,252,183),(16,17,84),(19,142,166),(14,58,17),(5,32,44),(6,15,35),(9,96,155),(10,128,187),(20,227,256),(21,233,250),(11,71,10),(12,223,143),(17,79,107),(22,10,107),(23,146,155),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,26,7),(7,35,80),(18,100,134),(8,27,221),(16,68,132),(19,169,194),(15,87,10),(3,52,111),(4,58,109),(9,52,119),(10,141,208),(20,45,70),(21,145,177),(11,167,112),(12,87,33),(17,199,234),(22,197,43),(23,177,195),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,27,13),(7,115,52),(18,120,151),(8,34,227),(16,152,222),(19,36,56),(13,20,46),(3,100,169),(4,75,139),(9,39,103),(10,55,120),(20,147,170),(21,239,256),(11,210,140),(12,239,161),(17,89,121),(22,102,201),(23,21,37),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,20,4),(7,33,99),(18,161,23),(8,140,115),(16,98,172),(19,123,147),(15,59,132),(3,158,94),(4,157,104),(9,125,194),(10,159,234),(20,212,242),(21,57,90),(11,178,149),(12,149,126),(17,243,23),(22,12,128),(23,204,215),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,31),(7,81,22),(18,2,89),(8,15,246),(16,13,91),(19,219,250),(14,18,53),(5,2,51),(6,1,51),(9,55,137),(10,246,67),(20,235,9),(21,236,253),(11,107,82),(12,201,177),(17,184,223),(22,134,257),(23,148,158),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,1),(7,12,3),(18,177,46),(8,49,29),(16,62,138),(19,252,23),(15,15,82),(3,178,130),(4,20,161),(9,12,95),(10,8,87),(20,53,85),(21,148,183),(11,201,179),(12,77,62),(17,50,87),(22,64,182),(23,182,202),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,30,31),(7,38,39),(18,24,117),(8,188,169),(16,80,161),(19,117,144),(15,127,53),(3,152,109),(4,46,10),(9,190,17),(10,93,170),(20,182,221),(21,127,153),(11,143,128),(12,28,9),(17,125,168),(22,200,63),(23,74,98),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,27,13),(7,115,52),(18,30,151),(8,111,119),(16,217,44),(19,213,247),(13,36,12),(3,105,134),(4,153,181),(9,25,115),(10,202,37),(20,32,61),(21,21,54),(11,171,183),(12,176,187),(17,111,155),(22,250,115),(23,15,39),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,31),(7,11,22),(18,20,152),(8,158,174),(16,89,185),(19,200,227),(15,126,63),(3,71,110),(4,122,152),(9,87,170),(10,26,113),(20,220,257),(21,58,97),(11,213,223),(12,135,154),(17,88,129),(22,139,18),(23,206,218),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,2,28),(7,113,45),(18,36,170),(8,69,85),(16,51,146),(19,67,99),(15,70,22),(3,89,142),(4,172,29),(9,225,68),(10,124,219),(20,65,95),(21,152,190),(11,229,249),(12,68,86),(17,150,200),(22,189,69),(23,186,205),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,3,1),(7,78,18),(18,55,190),(8,73,88),(16,139,232),(19,201,229),(13,14,49),(3,147,6),(4,189,47),(9,214,56),(10,42,132),(20,161,199),(21,243,16),(11,5,25),(12,205,234),(17,44,90),(22,96,239),(23,27,51),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,15,7),(7,94,92),(18,113,62),(8,128,178),(16,214,53),(19,34,66),(13,7,43),(3,36,149),(4,117,36),(9,237,94),(10,66,165),(20,36,71),(21,25,61),(11,208,253),(12,163,227),(17,220,18),(22,109,6),(23,22,47),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,29,25),(7,112,67),(18,101,63),(8,181,240),(16,81,191),(19,24,46),(15,43,5),(3,11,128),(4,83,21),(9,42,147),(10,139,248),(20,228,10),(21,62,100),(11,234,35),(12,127,188),(17,193,250),(22,5,171),(23,208,220),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,17,19),(7,40,110),(18,159,130),(8,54,106),(16,252,104),(19,125,161),(14,12,60),(5,15,59),(6,40,21),(9,226,86),(10,227,76),(20,253,25),(21,238,11),(11,158,221),(12,178,253),(17,133,189),(22,130,37),(23,152,164),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,22),(7,17,105),(18,166,133),(8,80,129),(16,103,212),(19,145,179),(15,19,110),(3,183,107),(4,114,54),(9,218,75),(10,228,77),(20,99,131),(21,39,74),(11,186,242),(12,88,130),(17,20,70),(22,144,51),(23,101,113),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,4),(7,91,116),(18,147,173),(8,96,199),(16,5,39),(19,218,55),(15,57,40),(3,58,101),(4,151,7),(9,188,222),(10,94,131),(20,188,34),(21,67,157),(11,73,180),(12,179,39),(17,210,99),(22,104,32),(23,132,175),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,16),(7,32,29),(18,160,3),(8,172,60),(16,112,153),(19,195,35),(13,50,47),(3,38,155),(4,119,40),(9,169,212),(10,51,95),(20,133,248),(21,59,149),(11,120,1),(12,12,129),(17,12,152),(22,199,138),(23,59,107),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,17,19),(7,108,110),(18,209,67),(8,249,126),(16,184,226),(19,104,209),(14,57,54),(5,37,11),(6,12,56),(9,66,111),(10,143,190),(20,102,206),(21,202,49),(11,150,39),(12,256,123),(17,225,118),(22,184,122),(23,19,70),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,2,28),(7,95,45),(18,214,75),(8,95,239),(16,154,208),(19,26,127),(14,65,64),(5,16,62),(6,41,23),(9,161,205),(10,215,4),(20,88,179),(21,8,113),(11,83,226),(12,25,152),(17,182,77),(22,229,169),(23,179,233),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,30,31),(7,77,39),(18,220,78),(8,114,10),(16,1,47),(19,38,148),(15,123,119),(3,187,120),(4,116,65),(9,152,199),(10,216,6),(20,200,43),(21,73,162),(11,108,250),(12,165,67),(17,64,213),(22,234,177),(23,136,180),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,27,13),(7,82,52),(18,70,184),(8,42,205),(16,43,108),(19,48,163),(15,116,128),(3,72,83),(4,13,28),(9,20,83),(10,52,111),(20,47,148),(21,168,19),(11,231,145),(12,157,90),(17,196,95),(22,26,244),(23,31,84),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,25),(7,53,84),(18,79,202),(8,133,72),(16,248,56),(19,124,228),(15,42,52),(3,97,137),(4,78,108),(9,117,172),(10,80,136),(20,209,55),(21,75,174),(11,132,56),(12,153,94),(17,166,68),(22,98,62),(23,140,188),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,22),(7,36,105),(18,92,221),(8,46,231),(16,219,23),(19,256,100),(15,1,9),(3,118,163),(4,127,168),(9,5,72),(10,179,239),(20,50,151),(21,169,23),(11,153,90),(12,79,18),(17,233,132),(22,148,112),(23,116,167),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,4),(7,111,116),(18,99,51),(8,217,170),(16,100,168),(19,89,207),(13,42,53),(3,70,186),(4,44,147),(9,97,164),(10,35,103),(20,140,13),(21,65,167),(11,181,136),(12,248,193),(17,218,123),(22,192,176),(23,62,112),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,20,4),(7,85,99),(18,139,85),(8,35,244),(16,201,11),(19,111,220),(14,24,28),(5,22,57),(6,59,29),(9,241,65),(10,171,243),(20,197,48),(21,120,232),(11,235,195),(12,4,215),(17,165,75),(22,133,113),(23,85,144),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,15,7),(7,61,92),(18,142,91),(8,55,14),(16,37,113),(19,133,245),(15,36,56),(3,12,99),(4,166,71),(9,232,54),(10,172,244),(20,57,160),(21,171,30),(11,4,220),(12,141,104),(17,47,207),(22,146,125),(23,36,94),(24,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [233963, 235545, 235599, 236145, 243413, 243735, 244253, 251769, 253703, 254445, 254499, 255045, 261263, 261345, 262635, 263153, 263235, 263895, 271763, 272085, 272603, 272685, 273345, 402969, 403095, 404985, 413513, 421995, 422963, 423285, 423803, 424545, 424599, 431363, 431445, 433335, 433995, 434595, 440769, 440813]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,3,7),(2,26,7),(7,70,80),(18,146,102),(8,37,1),(16,165,238),(19,8,121),(14,47,61),(5,50,20),(6,49,24),(9,236,61),(10,129,199),(20,117,232),(21,206,63),(11,215,173),(12,233,183),(17,176,85),(22,179,164),(23,26,80),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,17,19),(7,108,110),(18,103,67),(8,161,132),(16,197,7),(19,210,57),(15,89,111),(3,57,2),(4,64,184),(9,44,123),(10,211,32),(20,176,35),(21,200,56),(11,233,211),(12,106,93),(17,5,167),(22,142,120),(23,223,24),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,25),(7,73,84),(18,125,80),(8,166,136),(16,20,99),(19,71,187),(13,21,29),(3,108,43),(4,79,17),(9,29,106),(10,123,198),(20,33,136),(21,31,129),(11,9,238),(12,17,245),(17,140,58),(22,53,39),(23,66,124),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,16),(7,13,29),(18,171,136),(8,64,41),(16,216,29),(19,69,185),(15,61,81),(3,41,180),(4,90,32),(9,220,46),(10,47,117),(20,62,163),(21,172,33),(11,185,155),(12,71,45),(17,82,253),(22,17,4),(23,120,172),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,1),(7,49,3),(18,219,4),(8,53,58),(16,159,243),(19,80,203),(14,11,27),(5,23,27),(6,37,39),(9,200,32),(10,247,79),(20,123,246),(21,210,72),(11,240,245),(12,214,219),(17,27,198),(22,54,56),(23,29,90),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,11,16),(7,107,10),(18,167,176),(8,38,44),(16,221,46),(19,159,17),(15,60,92),(3,166,182),(4,165,180),(9,114,197),(10,229,59),(20,89,198),(21,103,212),(11,243,248),(12,189,194),(17,42,211),(22,223,225),(23,246,53),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,32,10),(7,37,56),(18,6,17),(8,150,156),(16,134,224),(19,3,120),(14,20,30),(5,5,8),(6,5,8),(9,47,139),(10,57,142),(20,105,225),(21,20,128),(11,164,175),(12,251,257),(17,244,151),(22,82,86),(23,191,249),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,25),(7,73,84),(18,35,80),(8,6,45),(16,82,188),(19,258,115),(13,37,1),(3,116,24),(4,155,60),(9,16,118),(10,13,112),(20,154,29),(21,68,185),(11,236,20),(12,220,6),(17,172,94),(22,186,209),(23,65,126),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,20,4),(7,14,99),(18,87,148),(8,171,224),(16,126,230),(19,75,202),(14,49,2),(5,42,13),(6,57,27),(9,4,108),(10,175,19),(20,114,238),(21,24,132),(11,196,246),(12,237,31),(17,91,16),(22,210,237),(23,194,253),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,26,7),(7,70,80),(18,40,102),(8,204,7),(16,180,22),(19,107,230),(15,72,124),(3,96,29),(4,176,97),(9,217,70),(10,189,45),(20,192,58),(21,204,71),(11,37,87),(12,97,134),(17,209,131),(22,132,162),(23,227,35),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,27,13),(7,31,52),(18,58,122),(8,207,8),(16,3,110),(19,241,96),(13,15,34),(3,153,66),(4,4,115),(9,206,58),(10,104,205),(20,44,157),(21,36,142),(11,65,117),(12,254,42),(17,98,25),(22,50,66),(23,69,135),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,4),(7,91,116),(18,107,173),(8,96,146),(16,203,39),(19,236,91),(15,45,93),(3,74,17),(4,15,134),(9,148,246),(10,21,122),(20,75,189),(21,178,45),(11,241,40),(12,50,96),(17,37,215),(22,11,46),(23,125,184),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,17,19),(7,23,110),(18,149,33),(8,89,162),(16,176,30),(19,88,214),(14,44,5),(5,7,6),(6,20,14),(9,135,235),(10,14,126),(20,224,90),(21,125,248),(11,61,141),(12,228,55),(17,227,149),(22,259,48),(23,97,154),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,22),(7,2,105),(18,153,41),(8,110,186),(16,21,133),(19,114,242),(15,85,7),(3,162,148),(4,51,35),(9,126,227),(10,15,127),(20,82,203),(21,181,50),(11,92,165),(12,111,195),(17,104,34),(22,9,57),(23,48,105),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,20,4),(7,68,99),(18,104,206),(8,77,152),(16,210,65),(19,50,181),(15,44,101),(3,19,18),(4,91,85),(9,34,150),(10,210,68),(20,98,229),(21,105,227),(11,43,125),(12,164,8),(17,258,179),(22,214,255),(23,250,57),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,31),(7,114,22),(18,162,60),(8,190,32),(16,121,237),(19,162,27),(14,13,36),(5,17,18),(6,42,44),(9,219,88),(10,44,150),(20,120,254),(21,28,138),(11,227,52),(12,226,59),(17,195,122),(22,74,116),(23,197,256),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,3,1),(7,90,18),(18,172,66),(8,219,52),(16,225,83),(19,180,40),(15,20,67),(3,188,191),(4,118,124),(9,210,77),(10,46,151),(20,241,100),(21,87,203),(11,251,79),(12,107,200),(17,76,9),(22,87,129),(23,147,209),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,1),(7,49,3),(18,119,4),(8,230,65),(16,170,28),(19,186,49),(15,4,55),(3,31,37),(4,138,146),(9,180,43),(10,54,169),(20,204,69),(21,205,82),(11,59,154),(12,91,167),(17,63,251),(22,2,55),(23,231,45),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,11,16),(7,107,10),(18,12,176),(8,109,235),(16,137,8),(19,60,196),(14,32,67),(5,9,39),(6,63,28),(9,92,207),(10,91,218),(20,134,20),(21,214,98),(11,66,192),(12,173,56),(17,86,24),(22,173,235),(23,40,102),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,31),(7,47,22),(18,179,123),(8,90,216),(16,204,69),(19,137,9),(15,106,34),(3,125,28),(4,50,140),(9,249,129),(10,74,197),(20,106,240),(21,106,234),(11,69,197),(12,150,36),(17,96,38),(22,77,143),(23,254,60),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,29,25),(7,93,67),(18,21,189),(8,214,87),(16,115,241),(19,243,108),(14,42,8),(5,58,24),(6,33,62),(9,182,60),(10,154,29),(20,127,7),(21,32,147),(11,256,123),(12,204,84),(17,45,239),(22,202,8),(23,201,258),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,28),(7,74,62),(18,27,193),(8,238,108),(16,220,90),(19,5,130),(15,77,11),(3,98,16),(4,80,178),(9,174,48),(10,156,30),(20,251,115),(21,93,211),(11,21,144),(12,100,243),(17,180,113),(22,217,21),(23,149,211),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,2,28),(7,27,45),(18,192,138),(8,250,118),(16,163,34),(19,12,138),(15,62,136),(3,143,46),(4,102,5),(9,145,18),(10,173,49),(20,213,83),(21,209,91),(11,95,225),(12,78,198),(17,164,101),(22,127,194),(23,235,50),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,28),(7,106,62),(18,164,157),(8,68,232),(16,233,31),(19,235,167),(13,52,31),(3,44,35),(4,126,113),(9,163,216),(10,118,174),(20,23,207),(21,104,38),(11,187,98),(12,47,199),(17,66,93),(22,145,232),(23,103,199),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,30,31),(7,58,39),(18,207,200),(8,151,70),(16,182,234),(19,15,206),(15,51,13),(3,167,154),(4,53,39),(9,51,105),(10,252,56),(20,171,113),(21,213,135),(11,7,174),(12,208,109),(17,144,175),(22,97,180),(23,71,165),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,10),(7,28,75),(18,1,7),(8,9,175),(16,123,190),(19,74,18),(15,125,80),(3,1,9),(4,120,131),(9,146,201),(10,27,86),(20,79,19),(21,109,47),(11,166,88),(12,206,115),(17,117,142),(22,178,3),(23,173,8),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,29,25),(7,44,67),(18,74,127),(8,147,103),(16,36,111),(19,222,165),(14,19,4),(5,10,41),(6,65,32),(9,15,93),(10,78,144),(20,252,172),(21,246,187),(11,247,204),(12,22,231),(17,127,162),(22,258,103),(23,67,163),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,19),(7,15,7),(18,145,22),(8,191,182),(16,164,244),(19,173,113),(15,38,25),(3,20,185),(4,169,145),(9,224,57),(10,236,65),(20,186,130),(21,215,154),(11,62,51),(12,182,172),(17,103,137),(22,89,222),(23,75,174),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,17,19),(7,23,110),(18,149,33),(8,167,162),(16,32,116),(19,39,246),(14,48,39),(5,52,45),(6,53,45),(9,228,63),(10,193,23),(20,2,183),(21,249,193),(11,17,11),(12,10,2),(17,236,22),(22,119,253),(23,68,169),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,1),(7,83,3),(18,93,196),(8,148,143),(16,93,178),(19,116,51),(15,2,121),(3,49,42),(4,16,1),(9,143,223),(10,180,5),(20,215,145),(21,131,95),(11,22,14),(12,249,244),(17,255,36),(22,41,161),(23,30,131),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,2,28),(7,9,45),(18,154,50),(8,25,23),(16,6,97),(19,215,164),(14,59,45),(5,34,33),(6,18,16),(9,82,159),(10,7,92),(20,239,165),(21,66,258),(11,209,206),(12,38,35),(17,192,237),(22,159,33),(23,228,72),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,31),(7,65,22),(18,109,211),(8,57,59),(16,58,140),(19,248,188),(15,90,68),(3,62,64),(4,67,69),(9,36,127),(10,24,110),(20,59,11),(21,242,186),(11,41,42),(12,138,140),(17,60,100),(22,85,218),(23,4,110),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,4),(7,25,116),(18,128,9),(8,62,63),(16,143,228),(19,118,52),(13,22,13),(3,119,121),(4,81,84),(9,24,110),(10,188,22),(20,158,109),(21,79,10),(11,74,76),(12,52,53),(17,203,252),(22,252,117),(23,109,214),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,32,10),(7,19,56),(18,213,144),(8,187,220),(16,54,150),(19,232,177),(14,55,51),(5,63,21),(6,46,4),(9,196,38),(10,99,194),(20,86,31),(21,161,111),(11,70,104),(12,32,60),(17,74,120),(22,208,92),(23,133,230),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,27,13),(7,115,52),(18,218,151),(8,215,245),(16,158,249),(19,253,197),(15,100,96),(3,127,8),(4,133,3),(9,187,28),(10,100,195),(20,193,137),(21,218,160),(11,99,122),(12,171,202),(17,206,4),(22,224,105),(23,76,178),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,25),(7,87,84),(18,15,178),(8,71,99),(16,105,207),(19,54,10),(15,29,27),(3,151,40),(4,8,96),(9,27,132),(10,125,223),(20,97,42),(21,116,69),(11,257,38),(12,166,212),(17,178,229),(22,42,183),(23,181,28),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,29,25),(7,44,67),(18,182,127),(8,78,112),(16,49,148),(19,62,19),(15,16,12),(3,190,77),(4,27,112),(9,250,98),(10,138,238),(20,66,21),(21,244,192),(11,67,113),(12,131,174),(17,161,214),(22,215,101),(23,9,117),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,22),(7,71,105),(18,29,195),(8,223,11),(16,70,169),(19,192,139),(15,130,122),(3,170,61),(4,55,148),(9,176,21),(10,226,69),(20,201,139),(21,220,163),(11,19,57),(12,92,124),(17,247,39),(22,88,241),(23,162,3),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,4),(7,25,116),(18,39,9),(8,138,209),(16,211,60),(19,32,244),(13,38,40),(3,124,80),(4,163,130),(9,7,121),(10,84,186),(20,39,1),(21,108,64),(11,44,115),(12,1,70),(17,232,30),(22,131,44),(23,108,217),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,20,4),(7,1,99),(18,76,57),(8,210,28),(16,45,157),(19,43,4),(14,16,21),(5,38,28),(6,36,22),(9,157,11),(10,220,73),(20,93,38),(21,165,117),(11,103,168),(12,20,85),(17,177,235),(22,73,245),(23,137,238),(24,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [441863, 442185, 442785, 443445, 444045, 450345, 452153, 452235, 452949, 453495, 459669, 459795, 460763, 461085, 461685, 462399, 462945, 469119, 469163, 469245, 470213, 471053, 601419, 601545, 610869, 613599, 620445, 622335, 622995, 623595, 629769, 629895, 631703, 632445, 632499, 633045, 639345, 640635, 648669, 649763]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,3,7),(2,26,7),(7,103,80),(18,83,72),(8,211,39),(16,18,128),(19,205,157),(14,40,43),(5,65,56),(6,26,17),(9,154,10),(10,176,31),(20,15,217),(21,251,207),(11,75,147),(12,246,63),(17,188,249),(22,114,30),(23,73,176),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,23,22),(7,42,88),(18,28,10),(8,189,17),(16,77,195),(19,20,223),(15,129,134),(3,86,63),(4,132,105),(9,67,173),(10,157,12),(20,233,168),(21,134,101),(11,78,152),(12,222,41),(17,202,6),(22,34,193),(23,38,143),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,19),(7,69,7),(18,97,84),(8,86,157),(16,101,215),(19,140,84),(15,94,99),(3,65,50),(4,156,143),(9,242,101),(10,245,97),(20,103,52),(21,118,80),(11,29,109),(12,155,252),(17,29,83),(22,170,71),(23,185,34),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,17,19),(7,23,110),(18,44,33),(8,92,168),(16,40,155),(19,149,97),(15,74,84),(3,102,92),(4,179,164),(9,208,73),(10,3,116),(20,72,26),(21,245,201),(11,100,182),(12,121,209),(17,17,69),(22,79,251),(23,12,123),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,16),(7,50,29),(18,111,106),(8,243,75),(16,66,179),(19,14,221),(15,46,54),(3,81,76),(4,18,11),(9,141,248),(10,89,201),(20,210,150),(21,223,175),(11,46,130),(12,80,148),(17,92,146),(22,220,123),(23,166,11),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,3,1),(7,78,18),(18,156,190),(8,4,104),(16,144,9),(19,154,105),(15,86,105),(3,172,32),(4,57,106),(9,116,229),(10,85,203),(20,214,159),(21,224,179),(11,151,6),(12,142,16),(17,159,226),(22,216,136),(23,86,193),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,32,10),(7,72,56),(18,168,203),(8,83,193),(16,242,114),(19,199,156),(14,14,23),(5,19,43),(6,43,2),(9,211,90),(10,105,230),(20,6,211),(21,76,29),(11,34,148),(12,3,105),(17,2,61),(22,23,211),(23,240,92),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,27,13),(7,48,52),(18,175,210),(8,102,225),(16,92,218),(19,217,176),(15,21,33),(3,3,60),(4,121,191),(9,203,79),(10,106,232),(20,112,67),(21,121,89),(11,53,172),(12,139,23),(17,128,194),(22,36,228),(23,189,44),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,19),(7,86,7),(18,137,180),(8,113,237),(16,122,246),(19,92,44),(13,41,51),(3,75,164),(4,159,48),(9,162,31),(10,38,158),(20,177,135),(21,88,40),(11,159,27),(12,19,119),(17,13,71),(22,108,52),(23,118,222),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,10),(7,28,75),(18,186,7),(8,9,123),(16,57,190),(19,87,41),(15,108,135),(3,21,90),(4,170,68),(9,100,221),(10,204,81),(20,219,162),(21,226,182),(11,77,205),(12,73,184),(17,197,10),(22,84,15),(23,168,16),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,25),(7,104,84),(18,191,53),(8,180,79),(16,199,71),(19,193,153),(13,32,45),(3,168,112),(4,86,37),(9,184,69),(10,62,196),(20,51,22),(21,112,83),(11,106,254),(12,235,112),(17,186,1),(22,124,70),(23,111,221),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,28),(7,55,62),(18,11,98),(8,22,163),(16,136,15),(19,234,190),(15,14,39),(3,82,39),(4,19,154),(9,78,204),(10,200,83),(20,222,169),(21,229,188),(11,184,72),(12,133,43),(17,15,81),(22,81,31),(23,91,198),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,2,28),(7,63,45),(18,14,110),(8,3,145),(16,2,141),(19,101,59),(14,34,52),(5,12,64),(6,66,52),(9,84,209),(10,155,41),(20,24,243),(21,254,217),(11,133,31),(12,216,103),(17,138,212),(22,110,61),(23,77,190),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,32,10),(7,4,56),(18,183,54),(8,234,127),(16,67,206),(19,174,134),(15,107,6),(3,135,91),(4,56,22),(9,238,131),(10,137,20),(20,250,194),(21,139,107),(11,135,36),(12,191,95),(17,153,228),(22,27,233),(23,46,150),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,15,7),(7,26,92),(18,31,126),(8,122,33),(16,85,223),(19,37,2),(15,78,112),(3,106,73),(4,82,59),(9,165,49),(10,225,108),(20,119,81),(21,122,96),(11,86,244),(12,132,51),(17,241,53),(22,157,106),(23,192,49),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,27,13),(7,66,52),(18,208,88),(8,131,47),(16,118,253),(19,175,136),(13,9,25),(3,15,181),(4,123,103),(9,130,6),(10,152,40),(20,187,143),(21,94,43),(11,191,97),(12,5,146),(17,110,183),(22,240,187),(23,122,226),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,4),(7,8,116),(18,47,140),(8,31,184),(16,48,196),(19,171,131),(15,31,64),(3,129,103),(4,135,111),(9,64,198),(10,70,209),(20,226,174),(21,230,189),(11,110,12),(12,65,221),(17,49,115),(22,212,165),(23,171,25),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,19),(7,86,7),(18,52,180),(8,198,130),(16,192,75),(19,16,239),(13,5,18),(3,78,132),(4,49,93),(9,149,41),(10,182,75),(20,63,27),(21,115,92),(11,131,60),(12,224,137),(17,35,105),(22,256,227),(23,114,224),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,17,19),(7,59,110),(18,86,216),(8,19,200),(16,27,181),(19,30,255),(14,37,63),(5,26,40),(6,60,7),(9,45,189),(10,63,212),(20,110,74),(21,176,130),(11,188,119),(12,241,159),(17,240,59),(22,196,167),(23,145,251),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,22),(7,36,105),(18,92,221),(8,46,231),(16,130,23),(19,45,21),(15,69,117),(3,23,48),(4,171,26),(9,35,181),(10,64,213),(20,230,181),(21,231,194),(11,216,139),(12,125,72),(17,116,191),(22,206,175),(23,95,203),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,23,22),(7,42,88),(18,96,10),(8,20,208),(16,254,149),(19,182,150),(14,66,22),(5,53,3),(6,55,3),(9,40,186),(10,18,168),(20,28,258),(21,257,228),(11,160,101),(12,197,128),(17,256,67),(22,242,207),(23,81,196),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,31),(7,30,22),(18,105,25),(8,120,67),(16,231,124),(19,95,58),(14,6,26),(5,36,55),(6,19,38),(9,140,33),(10,88,233),(20,16,236),(21,84,42),(11,94,33),(12,240,162),(17,205,28),(22,14,248),(23,244,99),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,3,1),(7,41,18),(18,26,215),(8,228,202),(16,96,171),(19,85,122),(13,19,48),(3,173,122),(4,94,43),(9,122,193),(10,50,130),(20,144,173),(21,136,170),(11,23,3),(12,69,48),(17,231,136),(22,219,204),(23,151,33),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,4),(7,111,116),(18,73,51),(8,66,48),(16,35,117),(19,129,160),(15,118,50),(3,87,45),(4,23,162),(9,2,89),(10,184,10),(20,64,91),(21,255,34),(11,105,84),(12,242,213),(17,57,224),(22,172,158),(23,121,259),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,28),(7,21,62),(18,108,132),(8,248,12),(16,88,183),(19,170,204),(13,44,24),(3,85,140),(4,52,98),(9,85,168),(10,166,2),(20,152,185),(21,140,180),(11,49,68),(12,61,75),(17,78,257),(22,83,90),(23,153,42),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,16),(7,100,29),(18,131,163),(8,195,233),(16,10,106),(19,155,184),(13,23,2),(3,126,10),(4,87,149),(9,14,112),(10,1,98),(20,40,76),(21,114,137),(11,137,169),(12,82,101),(17,11,181),(22,191,213),(23,157,52),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,25),(7,73,84),(18,222,80),(8,98,155),(16,24,129),(19,29,61),(15,102,58),(3,136,69),(4,136,72),(9,179,30),(10,167,16),(20,77,111),(21,1,46),(11,157,222),(12,210,24),(17,14,190),(22,166,190),(23,127,6),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,4),(7,43,116),(18,19,115),(8,206,24),(16,227,79),(19,94,135),(15,30,133),(3,157,114),(4,12,160),(9,22,134),(10,191,48),(20,237,17),(21,158,199),(11,58,129),(12,207,30),(17,238,157),(22,243,13),(23,225,115),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,20,4),(7,1,99),(18,187,57),(8,218,40),(16,174,25),(19,103,143),(15,17,113),(3,7,161),(4,31,185),(9,240,99),(10,207,61),(20,196,244),(21,37,77),(11,134,212),(12,168,255),(17,222,143),(22,155,188),(23,61,210),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,3,1),(7,24,18),(18,34,129),(8,105,177),(16,200,42),(19,231,11),(15,131,83),(3,177,145),(4,61,33),(9,167,23),(10,43,145),(20,80,116),(21,2,48),(11,85,156),(12,113,190),(17,46,230),(22,38,67),(23,212,104),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,16),(7,100,29),(18,43,163),(8,36,124),(16,73,198),(19,68,110),(13,39,27),(3,133,165),(4,167,6),(9,0,124),(10,146,11),(20,164,218),(21,144,196),(11,111,214),(12,37,117),(17,33,219),(22,75,121),(23,156,55),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,19),(7,51,7),(18,81,205),(8,121,222),(16,16,135),(19,109,152),(15,26,137),(3,53,79),(4,100,128),(9,144,3),(10,33,147),(20,84,122),(21,5,53),(11,189,32),(12,196,54),(17,112,48),(22,35,80),(23,129,13),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,2,28),(7,46,45),(18,94,8),(8,203,61),(16,119,240),(19,158,198),(14,50,33),(5,49,67),(6,58,10),(9,243,113),(10,53,177),(20,124,153),(21,110,143),(11,64,177),(12,49,136),(17,204,134),(22,95,151),(23,23,170),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,31),(7,97,22),(18,48,185),(8,236,91),(16,167,33),(19,183,224),(15,75,49),(3,113,175),(4,183,42),(9,202,76),(10,72,192),(20,208,259),(21,41,85),(11,161,16),(12,156,27),(17,72,8),(22,29,78),(23,64,213),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,4),(7,60,116),(18,64,198),(8,241,93),(16,250,120),(19,47,90),(13,16,6),(3,171,33),(4,14,70),(9,192,62),(10,241,109),(20,54,96),(21,119,155),(11,198,48),(12,66,158),(17,217,145),(22,185,249),(23,160,56),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,28),(7,5,62),(18,116,38),(8,125,242),(16,193,50),(19,42,86),(15,48,23),(3,88,159),(4,24,76),(9,136,252),(10,153,25),(20,87,126),(21,6,55),(11,114,228),(12,102,232),(17,147,84),(22,160,221),(23,216,106),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,27,13),(7,31,52),(18,158,122),(8,137,30),(16,12,142),(19,189,237),(15,88,65),(3,179,95),(4,63,182),(9,104,231),(10,148,28),(20,92,129),(21,7,60),(11,219,102),(12,185,76),(17,221,154),(22,156,231),(23,130,20),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,2,28),(7,95,45),(18,114,75),(8,97,247),(16,202,72),(19,132,178),(15,47,28),(3,30,160),(4,99,34),(9,19,151),(10,90,222),(20,108,142),(21,191,237),(11,170,55),(12,250,118),(17,108,52),(22,99,174),(23,78,229),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,4),(7,60,116),(18,194,198),(8,76,251),(16,61,209),(19,233,25),(13,33,28),(3,176,4),(4,95,107),(9,177,71),(10,133,17),(20,180,245),(21,151,208),(11,163,93),(12,15,180),(17,246,187),(22,68,163),(23,159,58),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,26,7),(7,16,80),(18,18,42),(8,134,74),(16,127,19),(19,141,191),(14,35,29),(5,14,25),(6,67,11),(9,74,213),(10,224,115),(20,141,202),(21,51,102),(11,200,124),(12,258,170),(17,201,141),(22,59,147),(23,128,17),(24,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [650085, 650685, 651399, 658163, 658245, 659535, 661395, 667613, 667695, 668985]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,10,7),(2,23,22),(7,79,88),(18,188,199),(8,116,51),(16,194,78),(19,211,6),(15,109,103),(3,141,174),(4,62,89),(9,230,133),(10,206,96),(20,118,155),(21,195,241),(11,207,126),(12,236,145),(17,216,156),(22,230,60),(23,83,237),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,19),(7,102,7),(18,37,56),(8,16,194),(16,213,102),(19,72,128),(15,79,73),(3,117,156),(4,88,125),(9,160,53),(10,39,183),(20,5,41),(21,164,216),(11,146,81),(12,169,99),(17,41,245),(22,100,195),(23,234,134),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,25),(7,20,84),(18,212,16),(8,26,213),(16,239,131),(19,212,7),(13,10,8),(3,22,51),(4,129,173),(9,120,9),(10,221,114),(20,68,121),(21,123,173),(11,258,190),(12,40,229),(17,171,114),(22,181,22),(23,161,63),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,8,31),(7,11,22),(18,90,152),(8,153,117),(16,151,52),(19,65,126),(14,38,41),(5,31,66),(6,61,34),(9,37,191),(10,134,34),(20,255,37),(21,219,12),(11,255,217),(12,21,238),(17,40,254),(22,141,254),(23,183,79),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,3,1),(7,109,18),(18,95,155),(8,179,141),(16,251,156),(19,83,146),(15,71,76),(3,26,131),(4,175,92),(9,26,183),(10,135,36),(20,101,146),(21,14,78),(11,18,237),(12,160,120),(17,174,124),(22,153,1),(23,138,32),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,11,16),(7,57,10),(18,49,118),(8,135,107),(16,189,86),(19,33,82),(15,32,37),(3,56,189),(4,25,141),(9,195,102),(10,71,231),(20,125,167),(21,197,247),(11,230,199),(12,225,181),(17,65,19),(22,91,205),(23,88,242),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,10),(7,64,75),(18,124,197),(8,185,159),(16,166,74),(19,28,79),(15,98,104),(3,54,13),(4,101,41),(9,13,175),(10,251,160),(20,104,149),(21,15,81),(11,203,176),(12,83,64),(17,208,160),(22,24,135),(23,219,119),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,29,25),(7,112,67),(18,165,63),(8,173,176),(16,145,63),(19,151,208),(14,1,10),(5,1,4),(6,47,50),(9,251,166),(10,249,162),(20,3,46),(21,222,26),(11,24,28),(12,7,11),(17,139,102),(22,7,137),(23,187,89),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,28),(7,89,62),(18,174,69),(8,196,201),(16,245,162),(19,168,226),(15,3,18),(3,139,144),(4,137,142),(9,239,158),(10,250,164),(20,107,156),(21,18,86),(11,45,47),(12,144,147),(17,26,242),(22,20,149),(23,142,41),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,32,10),(7,37,56),(18,121,17),(8,154,165),(16,177,94),(19,112,172),(15,97,114),(3,184,14),(4,174,186),(9,156,81),(10,185,107),(20,128,178),(21,198,252),(11,2,8),(12,203,217),(17,170,126),(22,226,93),(23,93,247),(24,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [799869, 799995, 801803, 801885, 809319, 810413, 811335, 812049, 819863, 820785, 828219, 830153, 830235, 830895, 831495, 837669, 837713, 839085, 839603, 840345, 840399, 840945, 847245, 848213, 848535, 849849, 850395, 856613, 859245, 859845, 866063, 866145, 867113, 868695, 998319, 998445, 1000253, 1007769, 1008863, 1009785, 1017345, 1018635, 1019895, 1020495, 1026669, 1026795, 1027763, 1029945, 1036119, 1036245, 1037213, 1037535, 1038053, 1038849, 1045613, 1045695, 1046663, 1047585, 1048245, 1055019, 1055145, 1056113, 1056953, 1057035, 1057749, 1058295, 1064469, 1065563, 1066485, 1198703, 1198785, 1206219, 1208153, 1208235, 1217603, 1217685, 1218345, 1218399, 1218945, 1225163, 1225245, 1226213, 1227053, 1227135, 1227795, 1228395, 1234569, 1235985, 1236503, 1237299, 1237845, 1244019, 1245953, 1253469, 1253513, 1255403, 1256145, 1256745, 1264013, 1264935, 1395219, 1395345, 1397153, 1397235, 1404669, 1406603, 1406685, 1407399, 1415213, 1416053, 1416135, 1416849, 1423613, 1424663, 1424985, 1425503, 1426245, 1426845, 1433145]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1434113, 1434435, 1434953, 1442513, 1442595, 1443885, 1445199, 1445745, 1451919, 1453853, 1454595, 1454649, 1461369, 1461495, 1462463, 1463303, 1593669, 1603119, 1604213, 1605135, 1612695, 1614585, 1615245, 1615299, 1622019, 1622063, 1622145, 1623435, 1623953, 1624035, 1625295, 1633485, 1634145, 1634199, 1641045, 1642013, 1643595, 1643649, 1650369, 1650495, 1653099, 1653645, 1659819, 1659945, 1660913, 1661235, 1661753, 1662495, 1792119, 1792245, 1794053, 1803503, 1804299, 1811145, 1812435, 1813035, 1813695, 1821563, 1822485, 1823199, 1823745, 1829919, 1830045, 1831853, 1831935, 1832595, 1833195, 1839369, 1839413, 1839495, 1840463, 1840785, 1841385, 1842099, 1848863, 1848945, 1849913, 1850835, 1851495, 1858269, 1858395, 1859363, 1859685, 1860285, 1860945, 1990569, 1990695, 1992585, 2001113, 2002035, 2002749, 2009595, 2010563, 2010885, 2012145, 2012199, 2012745, 2019045, 2020853, 2020935, 2022195, 2028369, 2028413, 2029463, 2031099, 2031645, 2037819, 2039753, 2039835, 2047269, 2047313, 2047395, 2049999, 2056719, 2056763, 2056845, 2057813, 2058135, 2058653, 2059395]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [6195, 17535, 26903, 27699, 28245, 35513, 37695, 43913, 45285, 53363, 53445, 54413, 55335, 56049, 62813, 62895, 63863, 72345, 206453, 224835, 225353, 226095, 234285, 234803, 242319, 242363, 242445, 244995, 245049, 261219, 262313, 263949, 264495, 270713, 412419, 414435, 425145, 432735, 433253, 434049, 450263, 451635, 461603, 470535, 471135, 603435, 612885, 621413, 623049, 629813, 631185, 631785, 639219, 641153, 642495, 650603, 651345, 660053, 660795, 660849, 668663, 669503, 669585, 820185, 821445, 821499, 828263, 828345, 830949, 838763, 839685, 847119, 847163, 849053, 849135, 849795, 856569, 857985, 858503, 859299, 867953, 1018313, 1019153, 1019949, 1026713, 1028085, 1038795, 1039395, 1045569, 1047503, 1056435, 1057695, 1064513, 1064595, 1065885, 1066403, 1067145, 1196769, 1196895, 1207313, 1216763, 1226535, 1235663, 1237245, 1244145, 1245435, 1246035, 1246695, 1246749, 1247295, 1253595, 1255485, 1256199, 1262963, 1263045, 1264335, 1405763, 1416795, 1425585, 1433019, 1433063, 1435695, 1451963, 1452045, 1455195, 1461413, 1462785, 1464045, 1593795, 1595603, 1595685, 1605849, 1615845, 1623113, 1624749, 1631469, 1631595, 1632563, 1632885, 1633403, 1642335, 1642853, 1650413, 1652303, 1659863, 1801569, 1814295, 1820469, 1823145, 1831013, 1831335, 1850235, 1852095, 1992503, 2018919, 2018963, 2021595, 2030303, 2037945, 2038913, 2039235, 2040495, 2048685, 2049203, 2049945]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [17453, 25095, 26385, 26985, 27645, 36353, 37095, 37149, 43869, 45885, 47145, 53319, 64703, 64785, 66045, 72263, 73313, 74895, 204519, 204645, 216699, 224513, 226149, 234885, 244335, 245595, 251813, 251895, 252863, 253185, 253785, 270669, 270795, 404903, 414353, 415149, 423885, 431319, 432413, 440895, 442703, 443499, 450219, 451313, 452895, 459713, 462345, 471795, 603353, 611963, 612803, 621735, 622253, 630863, 639263, 640313, 641235, 641895, 641949, 648713, 648795, 651945, 658119, 659213, 660135, 667569, 670245, 811253, 818895, 820703, 822045, 829313, 829635, 837795, 856695, 857663, 858585, 866019, 867435, 868035, 1000335, 1009703, 1010499, 1019235, 1028603, 1028685, 1029345, 1029399, 1036163, 1038135, 1046985, 1048299, 1048845, 1055063, 1208949, 1215795, 1217085, 1225119, 1227849, 1234613, 1234695, 1236585, 1244063, 1245113, 1254563, 1254885, 1262919, 1264853, 1265595, 1414245, 1415535, 1417395, 1423569, 1423695, 1426299, 1435035, 1435749, 1436295, 1442469, 1443563, 1444403, 1444485, 1445145, 1453013, 1453335, 1453935, 1463385, 1605053, 1613663, 1613985, 1614503, 1624695, 1631513, 1634745, 1640919, 1640963, 1642935, 1644195, 1651463, 1651785, 1652385, 1653045, 1661835, 1794135, 1802663, 1803585, 1812113, 1812953, 1813749, 1820513, 1820595, 1821885, 1822403, 1829963, 1832649, 1841303, 1842045, 1842645, 1848819, 1850753, 1851549, 1858313, 1860203, 2000019, 2001953, 2011403, 2011485, 2020013, 2020335, 2021649, 2028495, 2029785, 2030385, 2031045, 2037863, 2040549, 2041095, 2048363, 2049285, 2050545, 2058735]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([6069, 6195, 8003, 8085, 15519, 16613, 17453, 17535, 18249, 25095, 26063, 26385, 26903, 26985, 27645, 27699, 28245, 34419, 34463, 34545, 35513, 35835, 36353, 36435, 37095, 37149, 37695, 43869, 43913, 43995, 44963, 45285, 45803, 45885, 46545, 46599, 47145, 53319, 53363, 53445, 54413, 54735, 55253, 55335, 55995, 56049, 56595, 62769, 62813, 62895, 63863, 64185, 64703, 64785, 65445, 65499, 66045, 72219, 72263, 72345, 73313, 73635, 74153, 74235, 74895] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([6069, 6195, 8003, 8085, 15519, 16613, 17453, 17535, 18249, 25095, 26063, 26385, 26903, 26985, 27645, 27699, 28245, 34419, 34463, 34545, 35513, 35835, 36353, 36435, 37095, 37149, 37695, 43869, 43913, 43995, 44963, 45285, 45803, 45885, 46545, 46599, 47145, 53319, 53363, 53445, 54413, 54735, 55253, 55335, 55995, 56049, 56595, 62769, 62813, 62895, 63863, 64185, 64703, 64785, 65445, 65499, 66045, 72219, 72263, 72345, 73313, 73635, 74153, 74235, 74895] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([799869, 799995, 801803, 801885, 809319, 810413, 811335, 812049, 819863, 820785, 828219, 830153, 830235, 830895, 831495, 837669, 837713, 839085, 839603, 840345, 840399, 840945, 847245, 848213, 848535, 849849, 850395, 856613, 859245, 859845, 866063, 866145, 867113, 868695, 998319, 998445, 1000253, 1007769, 1008863, 1009785, 1017345, 1018635, 1019895, 1020495, 1026669, 1026795, 1027763, 1029945, 1036119, 1036245, 1037213, 1037535, 1038053, 1038849, 1045613, 1045695, 1046663, 1047585, 1048245, 1055019, 1055145, 1056113, 1056953, 1057035, 1057749, 1058295, 1064469, 1065563, 1066485, 1198703, 1198785, 1206219, 1208153, 1208235, 1217603, 1217685, 1218345, 1218399, 1218945, 1225163, 1225245, 1226213, 1227053, 1227135, 1227795, 1228395, 1234569, 1235985, 1236503, 1237299, 1237845, 1244019, 1245953, 1253469, 1253513, 1255403, 1256145, 1256745, 1264013, 1264935, 1395219, 1395345, 1397153, 1397235, 1404669, 1406603, 1406685, 1407399, 1415213, 1416053, 1416135, 1416849, 1423613, 1424663, 1424985, 1425503, 1426245, 1426845, 1433145] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1434113, 1434435, 1434953, 1442513, 1442595, 1443885, 1445199, 1445745, 1451919, 1453853, 1454595, 1454649, 1461369, 1461495, 1462463, 1463303, 1593669, 1603119, 1604213, 1605135, 1612695, 1614585, 1615245, 1615299, 1622019, 1622063, 1622145, 1623435, 1623953, 1624035, 1625295, 1633485, 1634145, 1634199, 1641045, 1642013, 1643595, 1643649, 1650369, 1650495, 1653099, 1653645, 1659819, 1659945, 1660913, 1661235, 1661753, 1662495, 1792119, 1792245, 1794053, 1803503, 1804299, 1811145, 1812435, 1813035, 1813695, 1821563, 1822485, 1823199, 1823745, 1829919, 1830045, 1831853, 1831935, 1832595, 1833195, 1839369, 1839413, 1839495, 1840463, 1840785, 1841385, 1842099, 1848863, 1848945, 1849913, 1850835, 1851495, 1858269, 1858395, 1859363, 1859685, 1860285, 1860945, 1990569, 1990695, 1992585, 2001113, 2002035, 2002749, 2009595, 2010563, 2010885, 2012145, 2012199, 2012745, 2019045, 2020853, 2020935, 2022195, 2028369, 2028413, 2029463, 2031099, 2031645, 2037819, 2039753, 2039835, 2047269, 2047313, 2047395, 2049999, 2056719, 2056763, 2056845, 2057813, 2058135, 2058653, 2059395] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([6195, 17535, 26903, 27699, 28245, 35513, 37695, 43913, 45285, 53363, 53445, 54413, 55335, 56049, 62813, 62895, 63863, 72345, 206453, 224835, 225353, 226095, 234285, 234803, 242319, 242363, 242445, 244995, 245049, 261219, 262313, 263949, 264495, 270713, 412419, 414435, 425145, 432735, 433253, 434049, 450263, 451635, 461603, 470535, 471135, 603435, 612885, 621413, 623049, 629813, 631185, 631785, 639219, 641153, 642495, 650603, 651345, 660053, 660795, 660849, 668663, 669503, 669585, 820185, 821445, 821499, 828263, 828345, 830949, 838763, 839685, 847119, 847163, 849053, 849135, 849795, 856569, 857985, 858503, 859299, 867953, 1018313, 1019153, 1019949, 1026713, 1028085, 1038795, 1039395, 1045569, 1047503, 1056435, 1057695, 1064513, 1064595, 1065885, 1066403, 1067145, 1196769, 1196895, 1207313, 1216763, 1226535, 1235663, 1237245, 1244145, 1245435, 1246035, 1246695, 1246749, 1247295, 1253595, 1255485, 1256199, 1262963, 1263045, 1264335, 1405763, 1416795, 1425585, 1433019, 1433063, 1435695, 1451963, 1452045, 1455195, 1461413, 1462785, 1464045, 1593795, 1595603, 1595685, 1605849, 1615845, 1623113, 1624749, 1631469, 1631595, 1632563, 1632885, 1633403, 1642335, 1642853, 1650413, 1652303, 1659863, 1801569, 1814295, 1820469, 1823145, 1831013, 1831335, 1850235, 1852095, 1992503, 2018919, 2018963, 2021595, 2030303, 2037945, 2038913, 2039235, 2040495, 2048685, 2049203, 2049945] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([17453, 25095, 26385, 26985, 27645, 36353, 37095, 37149, 43869, 45885, 47145, 53319, 64703, 64785, 66045, 72263, 73313, 74895, 204519, 204645, 216699, 224513, 226149, 234885, 244335, 245595, 251813, 251895, 252863, 253185, 253785, 270669, 270795, 404903, 414353, 415149, 423885, 431319, 432413, 440895, 442703, 443499, 450219, 451313, 452895, 459713, 462345, 471795, 603353, 611963, 612803, 621735, 622253, 630863, 639263, 640313, 641235, 641895, 641949, 648713, 648795, 651945, 658119, 659213, 660135, 667569, 670245, 811253, 818895, 820703, 822045, 829313, 829635, 837795, 856695, 857663, 858585, 866019, 867435, 868035, 1000335, 1009703, 1010499, 1019235, 1028603, 1028685, 1029345, 1029399, 1036163, 1038135, 1046985, 1048299, 1048845, 1055063, 1208949, 1215795, 1217085, 1225119, 1227849, 1234613, 1234695, 1236585, 1244063, 1245113, 1254563, 1254885, 1262919, 1264853, 1265595, 1414245, 1415535, 1417395, 1423569, 1423695, 1426299, 1435035, 1435749, 1436295, 1442469, 1443563, 1444403, 1444485, 1445145, 1453013, 1453335, 1453935, 1463385, 1605053, 1613663, 1613985, 1614503, 1624695, 1631513, 1634745, 1640919, 1640963, 1642935, 1644195, 1651463, 1651785, 1652385, 1653045, 1661835, 1794135, 1802663, 1803585, 1812113, 1812953, 1813749, 1820513, 1820595, 1821885, 1822403, 1829963, 1832649, 1841303, 1842045, 1842645, 1848819, 1850753, 1851549, 1858313, 1860203, 2000019, 2001953, 2011403, 2011485, 2020013, 2020335, 2021649, 2028495, 2029785, 2030385, 2031045, 2037863, 2040549, 2041095, 2048363, 2049285, 2050545, 2058735] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([6069, 6195, 8003, 8085, 15519, 16613, 17453, 17535, 18249, 25095, 26063, 26385, 26903, 26985, 27645, 27699, 28245, 34419, 34463, 34545, 35513, 35835, 36353, 36435, 37095, 37149, 37695, 43869, 43913, 43995, 44963, 45285, 45803, 45885, 46545, 46599, 47145, 53319, 53363, 53445, 54413, 54735, 55253, 55335, 55995, 56049, 56595, 62769, 62813, 62895, 63863, 64185, 64703, 64785, 65445, 65499, 66045, 72219, 72263, 72345, 73313, 73635, 74153, 74235, 74895] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
