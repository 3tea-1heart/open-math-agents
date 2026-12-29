import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 545 on 44 classes mod 198450.
   Unconditionally proves 130/484 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (108 col-22 checks), H2 (129 col-23 checks), and H3 (117 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
private def orb1 : Orbit := (3556553, 1288829, [
  (360,1612152,1), (720,1935475,0), (1080,2258798,0), (1175,35670,0), (1440,2582121,0), (1800,2905444,1), 
  (2160,3228767,0), (2520,3552090,0), (2880,318860,0), (3240,642183,0), (3600,965506,0), (3960,1288829,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 9292184966, [
  (6935,1474433083,1), (7560,125977916,1), (14495,557812378,1), (15120,1042598621,0), (22055,9724019428,0), (22680,1959219326,1), 
  (29615,8807398723,0), (30240,2875840031,1), (37175,7890778018,0), (37800,3792460736,1), (44735,6974157313,1), (45360,4709081441,1), 
  (52295,6057536608,0), (52920,5625702146,1), (59855,5140915903,0), (60480,6542322851,0), (67415,4224295198,1), (68040,7458943556,1), 
  (74975,3307674493,0), (75600,8375564261,0), (82535,2391053788,0), (83160,9292184966,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 112708263284, [
  (22680,1033912071809,0), (45360,896418966059,0), (68040,758925860309,1), (90720,621432754559,0), (113400,483939648809,1), (120335,213434670712,0), 
  (136080,346446543059,0), (158760,208953437309,1), (181440,71460331559,1), (226800,855171034334,0), (249480,717677928584,1), (272160,580184822834,1), 
  (279095,117189496687,1), (294840,442691717084,1), (317520,305198611334,0), (340200,167705505584,0), (362880,30212399834,0), (408240,813923102609,1), 
  (430920,676429996859,0), (437855,20944322662,1), (453600,538936891109,0), (476280,401443785359,1), (498960,263950679609,0), (521640,126457573859,1), 
  (544320,1047661382384,1), (567000,910168276634,1), (589680,772675170884,0), (596615,983396062912,0), (612360,635182065134,1), (635040,497688959384,0), 
  (657720,360195853634,0), (680400,222702747884,0), (703080,85209642134,1), (725760,1006413450659,1), (748440,868920344909,1), (755375,887150888887,0), 
  (771120,731427239159,0), (793800,593934133409,1), (816480,456441027659,1), (839160,318947921909,0), (861840,181454816159,0), (884520,43961710409,1), 
  (914135,790905714862,0), (929880,827672413184,0), (952560,690179307434,0), (975240,552686201684,0), (1020600,277699990184,0), (1043280,140206884434,0), 
  (1065960,2713778684,1), (1072895,694660540837,0), (1088640,923917587209,0), (1111320,786424481459,0), (1134000,648931375709,0), (1156680,511438269959,0), 
  (1202040,236452058459,1), (1224720,98958952709,0), (1231655,598415366812,0), (1247400,1020162761234,0), (1270080,882669655484,1), (1292760,745176549734,1), 
  (1338120,470190338234,1), (1360800,332697232484,0), (1383480,195204126734,0), (1390415,502170192787,1), (1406160,57711020984,1), (1428840,978914829509,0), 
  (1451520,841421723759,1), (1474200,703928618009,1), (1496880,566435512259,1), (1519560,428942406509,0), (1542240,291449300759,0), (1549175,405925018762,1), 
  (1564920,153956195009,1), (1587600,16463089259,1), (1610280,937666897784,1), (1655640,662680686284,0), (1678320,525187580534,0), (1707935,309679844737,0), 
  (1723680,250201369034,0), (1746360,112708263284,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 348082978699, [
  (1701000,422739868699,1), (1991435,191169989357,1), (2551500,460068313699,0), (3012035,115579888232,0), (6804000,646710538699,1), (8115035,815488231982,1), 
  (9355500,758695873699,0), (11907000,870681208699,0), (12757500,908009653699,0), (14238635,361947625232,1), (15259235,286357524107,1), (15309000,1019994988699,0), 
  (16790135,711901797107,1), (17860500,54121474324,0), (19341635,1061855968982,1), (19851935,485131493732,0), (20412000,166106809324,1), (20872535,409541392607,1), 
  (22963500,278092144324,1), (25515000,390077479324,0), (25975535,31590886982,1), (27216000,464734369324,0), (28066500,502062814324,0), (30057935,807089331857,0), 
  (30618000,614048149324,1), (31588835,154774755482,0), (32099135,655909129607,1), (32319000,688705039324,0), (32609435,79184654357,0), (33119735,580319028482,0), 
  (33169500,726033484324,1), (34870500,800690374324,1), (35671235,930273200357,0), (35721000,838018819324,1), (36181535,353548725107,0), (37202135,277958623982,0), 
  (37422000,912675709324,1), (37712435,779092998107,1), (38272500,950004154324,0), (38733035,703502896982,1), (39973500,1024661044324,1), (40263935,51188320607,1), 
  (40824000,1061989489324,1), (42815435,401142492482,1), (43375500,96115974949,0), (43836035,325552391357,0), (44856635,249962290232,1), (45076500,170772864949,1), 
  (45366935,751096664357,0), (48428735,524326360982,0), (49959635,949870633982,1), (50179500,394743534949,0), (50469935,373146158732,0), (50980235,874280532857,0), 
  (53021435,723100330607,0), (53581500,544057314949,0), (54042035,647510229482,0), (55282500,618714204949,1), (56133000,656042649949,0), (60385500,842684874949,0), 
  (60675935,695103996857,0), (61186235,118379521607,0), (61236000,880013319949,1), (61696535,619513895732,0), (62717135,543923794607,1), (62937000,954670209949,0), 
  (63787500,991998654949,1), (65488500,1066655544949,0), (65778935,317153491232,1), (66289235,818287865357,0), (66799535,241563390107,0), (67309835,742697764232,0), 
  (68040000,100782030574,1), (68840735,90383187857,1), (68890500,138110475574,0), (70591500,212767365574,0), (71392235,440337359732,0), (71902535,941471733857,0), 
  (73143000,324752700574,1), (73943735,790291531607,0), (74454035,213567056357,0), (78026135,487931127107,0), (78536435,989065501232,1), (79096500,586051815574,1), 
  (79557035,913475400107,1), (80797500,660708705574,1), (81087935,261160823732,0), (81648000,698037150574,1), (83349000,772694040574,0), (83639435,611114995607,0), 
  (84149735,34390520357,0), (84660035,535524894482,1), (85900500,884679375574,1), (86190935,961069167482,1), (86701235,384344692232,1), (86751000,922007820574,0), 
  (88452000,996664710574,0), (89302500,1033993155574,0), (90783635,81984287732,1), (91293935,583118661857,1), (91804235,6394186607,0), (91854000,68119641199,1), 
  (92314535,507528560732,1), (93845435,933072833732,0), (94405500,180104976199,1), (94866035,857482732607,0), (95886635,781892631482,1), (96907235,706302530357,0), 
  (96957000,292090311199,0), (98658000,366747201199,0), (98948435,555122328107,0), (99508500,404075646199,1), (102060000,516060981199,1), (102520535,829486398857,0), 
  (103030835,252761923607,1), (103761000,590717871199,0), (104051435,177171822482,1), (104561735,678306196607,1), (104611500,628046316199,0), (107163000,740031651199,0), 
  (107623535,451535893232,1), (108864000,814688541199,0), (109664735,300355690982,1), (111415500,926673876199,1), (112726535,73585387607,0), (113747135,1075854135857,1), 
  (113967000,1038659211199,1), (114767735,1000264034732,1), (114817500,1075987656199,0), (116518500,72785696824,1), (116808935,849083832482,1), (119920500,222099476824,0), 
  (120381035,45589053857,0), (120891335,546723427982,1), (121621500,296756366824,1), (121911935,471133326857,1), (122422235,972267700982,1), (125023500,446070146824,0), 
  (126724500,520727036824,0), (127525235,594317195357,1), (127575000,558055481824,1), (128035535,17592720107,0), (129276000,632712371824,0), (129566435,443136993107,1), 
  (130076735,944271367232,1), (130587035,367546891982,1), (132628235,216366689732,1), (136200335,490730760482,0), (136930500,968668376824,1), (137781000,1005996821824,0), 
  (138241535,339550558232,0), (138751835,840684932357,0), (139482000,2794862449,1), (142033500,114780197449,0), (142323935,37190153732,1), (142884000,152108642449,1), 
  (145435500,264093977449,0), (145896035,311554224482,1), (146406335,812688598607,0), (147136500,338750867449,1), (147987000,376079312449,1), (148447535,661508396357,1), 
  (150488735,510328194107,0), (150538500,488064647449,0), (151509335,434738092982,1), (152239500,562721537449,1), (153090000,600049982449,1), (153550535,283557890732,0), 
  (154060835,784692264857,0), (157632935,1059056335607,1), (158143235,482331860357,0), (158193000,824020652449,0), (159674135,907876133357,0), (159894000,898677542449,1), 
  (160744500,936005987449,0), (162445500,1010662877449,0), (162735935,681105829982,0), (163246235,104381354732,1), (163296000,1047991322449,0), (163756535,605515728857,0), 
  (164997000,44789363074,1), (165847500,82117808074,0), (166308035,955469900732,1), (169880135,151975122107,1), (170950500,306088478074,1), (171411035,577519395107,1), 
  (171921335,794919857,1), (173962535,927473566982,0), (174472835,350749091732,0), (174983135,851883465857,0), (175203000,492730703074,1), (175493435,275158990607,1), 
  (176053500,530059148074,0), (177754500,604716038074,0), (178555235,48388687232,0), (178605000,642044483074,0), (179065535,549523061357,1), (180306000,716701373074,0), 
  (180596435,975067334357,0), (181156500,754029818074,1), (181617035,899477233232,1), (182857500,828686708074,0), (183658235,748297030982,0), (184168535,171572555732,0), 
  (186259500,978000488074,1), (186720035,521526727607,1), (187960500,1052657378074,1), (188811000,12126973699,0), (189271535,871480899482,1), (189781835,294756424232,0), 
  (191362500,124112308699,1), (191823035,143576221982,1), (192843635,67986120857,1), (193063500,198769198699,1), (193914000,236097643699,0), (195615000,310754533699,0), 
  (196465500,348082978699,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 558493561433, [
  (290435,763312939219,0), (415800,629210226683,1), (680400,968173245308,1), (1140935,982617553594,1), (1190700,467038871183,1), (2381400,375584180933,1), 
  (2917535,578433446344,0), (4592700,359719591808,1), (5563535,182855619469,0), (6539400,4891984058,1), (6754235,921025619344,1), (7340135,856530361594,0), 
  (7510235,38104204969,0), (7604735,62471384344,1), (7730100,991296143183,1), (8965535,1060074076969,0), (10111500,808386762683,1), (10156235,720385227469,1), 
  (11592635,875194584094,0), (11642400,382842489683,1), (13343400,868112274683,1), (14534100,776657584433,1), (14578835,998482142719,1), (16015235,75432649969,1), 
  (16329600,690076330058,0), (17350200,765666431183,0), (17860500,264532057058,0), (18540900,674211740933,1), (18831335,1017146365219,1), (20362235,118464051844,0), 
  (20487600,319384133183,0), (20607935,612962257969,0), (21432600,1068026835683,1), (22963500,642482562683,0), (23159435,193017251719,1), (24614735,137128274344,0), 
  (24664500,49893498308,1), (27411935,211681474219,1), (27972000,514425258308,1), (28262435,430986088594,1), (28482300,13290884183,1), (29037335,415225189594,0), 
  (29087100,18164320058,0), (30228035,75536340094,0), (30813935,11041082344,1), (30984035,270473775094,0), (31203900,574150770308,1), (31298400,2299730933,1), 
  (32394600,482696080058,0), (32439335,214584797719,1), (32489100,988703890058,0), (35066435,29705304844,0), (35236535,289137997594,1), (35380800,304660135433,0), 
  (35406635,548570690344,1), (35721000,1048429402058,0), (36306900,952101275933,0), (36861935,492681712969,0), (37617935,687619147969,0), (38102400,865520021558,1), 
  (38612700,364385647433,0), (39293100,774065331308,1), (39489035,307802220094,0), (41284535,770778628219,0), (43451100,403373134433,0), (45152100,888642919433,0), 
  (45246600,316791880058,1), (45416700,149747088683,0), (45756900,893516355308,1), (45832500,220463753933,0), (47313635,385258743469,1), (49064400,280189265933,1), 
  (51736235,663355658719,0), (51956100,674004360683,1), (52050600,102153321308,0), (53241300,10698631058,1), (53267135,842532194719,0), (53701835,307905910219,1), 
  (53997300,825184562933,1), (54552335,527210524594,1), (56083235,706387060594,0), (56208600,809319973808,0), (56763635,666258982219,1), (57569400,550820492183,0), 
  (60385500,539829338933,1), (61821900,686136105308,1), (63132935,799604482969,0), (63277200,933644433683,1), (63522900,93547040933,1), (64588235,743715505594,1), 
  (64808100,508100160683,0), (64928435,184722041719,0), (65904300,988496509808,1), (66534935,598964091094,0), (67189500,325190780183,1), (69351035,462818956969,0), 
  (69816600,380042856308,1), (69936935,398323699219,1), (70326900,956767331558,0), (70787435,617628313594,0), (70957535,877061006344,0), (71347500,1032357432683,0), 
  (71732435,861300107344,1), (71857800,531223058558,0), (72582935,2745872344,0), (73338935,197683307344,1), (74189435,416987921719,1), (74333700,854321488058,1), 
  (75429900,256858987808,1), (78612035,695084836969,1), (81137700,639682929308,0), (81383400,877444385933,1), (82838700,47093864933,0), (83084400,284855321558,0), 
  (83764800,694535005433,0), (84369600,699408441308,1), (84565535,74499438844,1), (84660035,98866618219,1), (84879900,198274067183,0), (86070600,106819376933,1), 
  (86751000,516499060808,1), (87457235,173419818094,1), (88187400,662805827183,1), (90008735,831333661219,0), (90859235,1050638275594,1), (91804235,216451219969,0), 
  (92484635,176323141594,1), (93290400,1040756332808,1), (93895200,1045629768683,1), (94405500,544495394558,0), (96812735,430052877469,1), (96907235,454420056844,1), 
  (97032600,599347470683,0), (98853935,309668642344,0), (99458735,34475050594,1), (99704435,528973256719,1), (100309235,253779664969,1), (100649435,772645050469,1), 
  (100944900,1068752666558,1), (101625300,400573501058,1), (102255935,109028250469,1), (103666500,551753703308,0), (103931100,890716721933,0), (106047900,368844322808,1), 
  (106652700,373717758683,0), (107453435,371364266719,1), (107748900,854114107808,0), (107843400,282263068433,0), (108133835,331236188344,1), (109059935,785606316094,1), 
  (109910435,1004910930469,1), (110080535,186484773844,1), (110685335,989150031469,1), (110735100,676078163183,0), (110931035,405789388219,1), (112266000,250533890183,1), 
  (113967000,735803675183,1), (114333035,205148996344,0), (114987600,811393776308,0), (115573500,715065650183,0), (116128535,668125404469,1), (117274500,122476585808,0), 
  (118509935,1066606554844,0), (118755635,483245911594,0), (119530535,467485012594,1), (120506400,182202097808,1), (120600900,688209907808,0), (122932535,266844620719,0), 
  (124929000,150472919558,0), (125023500,656480729558,0), (125609400,560152603433,1), (126214200,565026039308,0), (126334535,66204228844,0), (127915200,1050295824308,1), 
  (128205635,764246150344,1), (132533735,1017975886219,0), (132753600,11424461933,0), (134454600,496694246933,1), (134549100,1002702056933,1), (135179735,622398059344,1), 
  (136030235,841702673719,1), (136200335,23276517094,1), (137976935,696951259219,1), (139557600,874644752558,1), (140622935,301373432344,1), (141038735,1055304331219,0), 
  (141353100,788063498183,0), (141378935,496310867344,0), (142229435,715615481719,1), (142543800,696608807933,1), (142789500,934370264558,1), (142884000,362519225183,0), 
  (143004335,699854582719,0), (143469900,266191099058,0), (143854835,919159197094,1), (144024935,100733040469,1), (145265400,179609844683,0), (145631435,514975089844,0), 
  (145801535,774407782594,1), (146406335,499214190844,0), (147597035,159525341344,0), (148447535,378829955719,0), (151124400,294187432808,0), (152315100,202732742558,1), 
  (152435435,113694306094,1), (152579700,541695761183,1), (152825400,779457217808,0), (152919900,207606178433,1), (153285935,332998920469,1), (154230935,576670714219,1), 
  (155811600,601421273183,1), (156102035,196853786344,1), (156492000,1011100957058,1), (158193000,418511892683,0), (158483435,595334936719,0), (159213600,494101993808,1), 
  (160404300,402647303558,1), (160430135,450583522219,0), (161450735,929320829344,0), (162055535,654127237594,1), (163246235,314438388094,0), (163662035,1068369286969,0), 
  (163926635,274310309719,1), (165337200,947642600558,1), (165457535,453486845719,1), (166263300,517224891683,0), (166308035,672791460094,0), (167498735,333102610594,1), 
  (168569100,1007368112558,1), (168984900,225928433,0), (170440200,247734256808,1), (170780400,991503523433,0), (172337135,287271575344,1), (174352500,717139452683,0), 
  (175108500,453766535183,1), (175323335,410559133969,0), (176173835,629863748344,0), (177099935,6375026719,0), (179285400,184275900308,1), (179311235,145423484344,0), 
  (179575835,429223356469,0), (180161735,364728098719,0), (181106735,608399892469,0), (182127335,9278350219,0), (185775035,303136164469,0), (187015500,617078482058,1), 
  (187570535,766112572594,1), (189781835,905161030219,0), (190247400,676803994058,1), (190927800,8624828558,0), (191823035,784776795094,1), (192042900,590222739683,0), 
  (192969000,159805030808,0), (193599635,380592687844,0), (194204435,105399096094,1), (195350400,1054754499683,1), (195810935,519641145469,0), (195955200,1059627935558,0), 
  (195981035,779073838219,0), (196465500,558493561433,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 837597263509, [
  (252635,190400907812,0), (850500,440982535384,1), (1663200,157804804009,0), (1953635,675670692812,1), (2161535,543362093312,0), (2501735,424844280437,1), 
  (2721600,215145443134,0), (3061800,272071321759,0), (3144335,799787772437,0), (4044600,556285954384,0), (4422600,499774836259,1), (4883135,673078439687,1), 
  (5393435,1034231145062,0), (6073835,797195519312,0), (9097835,342514321187,1), (11566800,617359438009,0), (11736900,106892952634,1), (12027335,339922068062,0), 
  (12197435,819592586312,0), (12537635,701074773437,1), (15989400,279537010759,1), (16461900,1017292250134,0), (16582235,968698986062,0), (16802100,1074218128759,0), 
  (17092535,251992842062,0), (17860500,53699918509,0), (18831335,125283509312,0), (19353600,962232793759,1), (19523700,451766308384,0), (19814135,381709188437,0), 
  (20022035,249400588937,0), (20922300,566032826134,1), (21004835,505826268062,1), (21905100,850247458759,1), (22793400,340195733884,1), (23606100,57018002509,0), 
  (24917135,759659694062,0), (26157600,1022891516884,1), (27166235,994103066687,0), (27386100,569765670634,1), (28368900,853980303259,0), (28539000,343513817884,0), 
  (30057935,525631081937,0), (31298400,685483850134,0), (31588835,531230348687,1), (32061335,426503322437,1), (33679800,6106151134,0), (33762335,911773107437,1), 
  (33970235,779464507937,0), (34360200,119957908384,0), (34442735,674737481687,1), (35891100,915053786884,0), (36873900,121409570134,1), (37674635,87747684062,1), 
  (38915100,462964841884,1), (39595500,576816599134,1), (40566335,697134548687,0), (41114435,446308136312,0), (42607535,1063886520812,0), (43375500,11705417884,1), 
  (43677900,182068293259,1), (44818835,832450161812,1), (45076500,296334811009,0), (45246600,863727175009,1), (45549000,1034090050384,0), (46179635,358378910312,1), 
  (47457900,694815961384,1), (47918435,231669577562,0), (48440700,979030594009,0), (49619435,716939362562,1), (50009400,582830626384,0), (50432135,493694523437,1), 
  (51150335,722538629312,0), (51660635,5832485312,0), (51710400,867460019509,1), (52133135,978964308437,1), (52851335,129949564937,1), (53531735,970772788562,1), 
  (53751600,131156441884,1), (54432000,245008199134,1), (54514535,149339618312,1), (54734400,415371074509,1), (56133000,529637592259,1), (56643300,76096985509,0), 
  (58426835,403173044312,1), (58514400,928118742634,1), (58937135,764325749687,1), (59957735,408772311062,1), (60468035,769925016437,1), (60675935,637616416937,0), 
  (61186235,998769122312,1), (61198200,419103919009,0), (61878600,532955676259,0), (62937000,590296315384,0), (64040135,64417405937,1), (65148300,421385101759,1), 
  (65318400,988777465759,1), (69993635,685002804062,1), (70081200,707880917134,0), (70383600,878243792509,0), (70711835,913846909937,1), (71442000,935584431634,1), 
  (71694635,92413739687,0), (72375035,933236963312,1), (72935100,766258457509,0), (73433435,1043563256312,0), (73823400,256206732634,1), (74624135,89821486562,0), 
  (75316500,86880758509,0), (76204800,654687883009,0), (76797635,470364245312,0), (77017500,371510151634,1), (77515835,699208351187,0), (79046735,704807617937,0), 
  (79096500,599628426634,0), (79739100,826917180634,0), (80747735,112218553562,1), (81440100,33687724384,1), (81768335,834523964312,0), (81900635,848314750937,0), 
  (83008800,715346606134,1), (85642835,622477658687,1), (87261300,887990664259,1), (87381635,495768325937,0), (88754400,718664690134,1), (89472600,719079450634,1), 
  (89555135,876311084687,0), (90235535,639275458937,0), (90455400,1003294083259,1), (91804235,32895607937,0), (92024100,607094115634,0), (92276735,1006027431062,1), 
  (92496600,266990505634,0), (92994935,157012687562,1), (94658135,176402740937,1), (94695935,642282472562,1), (96359135,661672525937,0), (97259400,1063952806384,1), 
  (98828100,667752838759,0), (99130500,838115714134,0), (101329835,1025832244937,1), (104183735,91480528562,0), (105884735,576750313562,0), (107163000,445648591009,0), 
  (107333100,1013040955009,1), (108133835,811193686187,1), (108315900,219396738259,1), (108656100,276322616884,0), (108826200,843714980884,0), (109116635,1067619365312,1), 
  (109324535,935310765812,0), (109664735,816792952937,1), (109714500,333663256009,1), (110224800,957981498634,1), (111207600,164337281884,0), (111585600,107826163759,1), 
  (111925800,164752042384,0), (112046135,1065027112187,0), (112908600,448966675009,1), (113539235,604746647312,1), (114219635,367711021562,0), (117161100,621610733134,1), 
  (117331200,111144247759,1), (117841500,735462490384,0), (118899900,792803129509,0), (119360435,133682409437,0), (119700635,15164596562,0), (121363835,34554649937,1), 
  (122592335,624551461187,0), (123064835,519824434937,0), (123272735,387515835437,0), (123662700,511906580884,0), (123965100,682269456259,0), (124973735,872785620437,1), 
  (125533800,286069488634,0), (125994335,517232181812,1), (126516600,570284121259,0), (127185035,641349261437,0), (127404900,60232396384,0), (128167835,897774940562,0), 
  (130769100,742928179384,1), (131399735,310785142937,1), (132080135,73749517187,0), (132117935,539629248812,0), (132640200,517091087134,1), (134851500,348179873509,0), 
  (135349835,1030498300562,0), (135531900,462031630759,1), (135702000,1029423994759,1), (137220935,917579754437,1), (137561135,799061941562,1), (139734635,101745850937,0), 
  (140925335,225862930562,0), (141133235,93554331062,0), (141435635,587015635937,0), (143734500,636956871634,0), (145435500,921586264759,1), (145605600,411119779384,1), 
  (146066135,1069693167812,1), (147306600,695749172509,1), (147816900,242208565759,0), (148459500,469497319759,1), (152069400,414852623884,1), (152749800,528704381134,1), 
  (154873535,755926849562,0), (156321900,587496682009,0), (157172400,190881953884,0), (157595135,885643195937,1), (158823635,397781157812,1), (160744500,249674254759,1), 
  (161254800,873992497384,0), (162407700,647740644634,0), (162735935,651614583812,0), (163246235,1012767289187,1), (163718735,908040262937,1), (163806300,762007162384,1), 
  (163926635,775731663437,0), (164436935,59025519437,1), (165627635,183142599062,1), (166490100,252992338759,1), (167838935,1029565089437,1), (168361200,27155246509,1), 
  (169041600,141007003759,0), (169929900,708814128259,0), (170742600,425636396884,0), (171423000,539488154134,0), (174995100,598280455009,0), (175625735,1071352209812,1), 
  (176563800,202080487384,1), (177244200,315932244634,0), (177546600,486295120009,1), (178056900,32754513259,0), (178857635,484362412187,1), (179115300,90095152384,0), 
  (179538035,247326786437,0), (179575835,713206518062,0), (180596435,357653079437,1), (181106735,718805784812,0), (181326600,999042788134,1), (181579235,614078758562,1), 
  (181787135,481770159062,0), (181799100,658939178134,0), (183960635,862312917812,1), (184180500,1057420328509,1), (184678835,13298174312,1), (185491535,867912184562,0), 
  (186209735,18897441062,0), (186561900,378042629509,1), (187910735,504167226062,0), (187960500,492309147259,0), (189113400,266057294509,1), (191615135,890309251562,0), 
  (192333335,41294508062,0), (192805835,1014426331187,0), (192893400,778804962634,1), (194544635,887716998437,1), (195066900,723330745759,1), (195187235,184801641062,0), 
  (195735335,1011834078062,1), (196465500,837597263509,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 1841573390686, [
  (793800,707099733061,0), (4656335,2395327176323,0), (5166635,2524110311573,0), (7094435,1573479245573,0), (10779935,707148251198,1), (11510100,3176376369811,1), 
  (14288400,822506842186,0), (18654300,2666843095561,0), (22913735,2332179890198,1), (25578635,1208282625323,0), (25798500,2157309821311,0), (28576800,3037016841811,1), 
  (28640435,1980981436823,0), (32148900,2782250204686,1), (35721000,2527483567561,0), (41284535,501219662948,1), (42305135,758785933448,1), (42865200,2017950293311,0), 
  (46897835,1917834150698,0), (50009400,1508417019061,1), (53134835,1695418832573,0), (53581500,1253650381936,0), (54375300,119176724311,1), (58237835,2983250185073,1), 
  (63851135,1166288124698,0), (67869900,234583833436,0), (68443835,2325336341948,1), (68663700,2333686723936,0), (71392235,1632271546448,1), (78586200,2703860470186,1), 
  (82952100,1314620175436,1), (85730400,2194327195936,1), (86524200,1059853538311,1), (91804235,316443860198,0), (94866035,1089142671698,1), (96446700,1430027284561,0), 
  (100989635,2634540294698,0), (103590900,920494010311,0), (107956800,2764830263686,0), (115788335,3135674668823,0), (117432635,1754211133448,0), (123953135,1962628284698,0), 
  (124973735,2220194555198,0), (125023500,2625470735686,1), (125817300,1490997078061,0), (130076735,274449359573,1), (132167700,2115937461436,0), (135739800,1861170824311,1), 
  (135803435,3156827454323,1), (139311900,1606404187186,0), (142884000,1351637550061,1), (143344535,389234327948,0), (145385735,904366868948,0), (146456100,1096870912936,0), 
  (148447535,1677065680448,0), (148957835,1805848815698,0), (150028200,842104275811,0), (150822000,2941207166311,0), (151622735,681951550823,1), (154060835,3093680168198,1), 
  (157966200,2431673892061,1), (160744500,77804364436,1), (161538300,2176907254936,0), (161828735,24037707698,0), (163756535,2306983189823,0), (165400835,925519654448,0), 
  (167888700,2801847638311,0), (168682500,1667373980686,0), (169369835,490021129448,0), (175606835,267605811323,1), (175826700,1157840706436,1), (179398800,903074069311,0), 
  (180709835,1555437163823,0), (189321300,1273247815561,0), (190915835,897523320698,1), (198967235,1492289877698,0), (202029035,2264988689198,0), (203609700,254181267061,0), 
  (204403500,2353284157561,0), (207181800,3232991178061,1), (211724735,1478291710823,0), (214326000,2723457903811,0), (215119800,1588984246186,0), (215410235,611960716448,0), 
  (217338035,2894906198573,1), (218358635,3152472469073,1), (222441035,949161002948,1), (225836100,824684334811,1), (228167735,597962549573,1), (229188335,855528820073,0), 
  (231116135,3138474302198,1), (232186500,1449624718186,1), (232980300,315151060561,0), (233157335,420030295073,1), (234291335,2143360172573,1), (239394335,197614976948,0), 
  (239904635,326398112198,0), (243696600,2784427697311,1), (244497335,1485446329448,0), (246425135,534815263448,1), (246474900,430558169686,0), (248069435,2386928276198,0), 
  (250840800,2274894423061,1), (252548735,2080212886448,0), (252662135,312399945323,1), (253619100,3154601443561,1), (255610535,2852911697948,1), (257191200,2899834806436,0), 
  (257985000,1765361148811,0), (258785735,1857797568323,1), (260203235,778383367073,1), (260763300,2645068169311,0), (263378435,3016845785573,1), (265129200,1255827874561,0), 
  (265306235,2066214719573,0), (267907500,2135534895061,0), (268701300,1001061237436,0), (275845500,491527963186,0), (279417600,236761326061,1), (282769835,1443451828823,1), 
  (282989700,3215571237061,0), (284697635,492820762823,1), (285768000,861701709436,0), (286561800,2960804599936,1), (286852235,2473716910823,0), (287872835,2731283181323,0), 
  (298078835,2073369338198,0), (300006635,1122738272198,1), (300850200,1941738051436,0), (305109635,2410569624698,0), (311346635,2188154306573,1), (318710700,667904865811,0), 
  (318887735,2654137728323,1), (322282800,413138228686,1), (322573235,1787806733948,1), (330114335,2253790155698,0), (332268935,1001109755573,1), (335330735,1773808567073,0), 
  (339810035,1467093177323,0), (340143300,2372881591186,1), (340320335,1595876312573,1), (341454335,85629641948,0), (346557335,1373460994448,1), (347287500,1863348316936,0), 
  (350065800,2743055337436,1), (350859600,1608581679811,0), (353588135,1710661280948,1), (353637900,2488288700311,0), (359711735,22482355823,0), (359825135,1488245962823,0), 
  (360782100,1978755426061,1), (364417835,2647294180073,0), (364928135,2776077315323,0), (365148000,589515131311,0), (367926300,1469222151811,0), (371498400,1214455514686,0), 
  (375070500,959688877561,0), (375864300,3058791768061,1), (378082535,1425098676698,1), (383695835,2841713164448,1), (388288535,767184833573,1), (388912235,2361731575823,0), 
  (393391535,2055016186073,1), (393724800,1784958582436,1), (393901835,2183799321323,0), (400075200,2409898965811,0), (400138835,1961384003198,0), (407219400,1900365691561,0), 
  (417935700,1136065780186,0), (418729500,1592122561,1), (420947735,2542152393323,1), (421507800,881299143061,0), (425873700,2725635396436,1), (428205335,2577303345698,0), 
  (435746435,3043286767448,0), (435796200,3095809142686,0), (436767035,67276489823,1), (438921635,2048172637823,1), (442493735,2949654584573,0), (443734200,1451802210811,0), 
  (446462735,2514156059573,1), (446973035,2642939194823,1), (447596735,1003909388948,1), (453656700,1821975957061,1), (457228800,1567209319936,0), (458022600,432735662311,0), 
  (460800900,1312442682811,1), (463926335,1891393168823,1), (465166800,3156778936186,0), (465854135,940762102823,0), (467945100,802909408561,0), (470446835,2099810320073,1), 
  (470957135,2228593455323,1), (471517200,548142771436,0), (471580835,589563649448,1), (472091135,718346784698,1), (472311000,2647245661936,1), (476060135,282848259698,0), 
  (481163135,1570679612198,1), (481786835,3165226354448,0), (482233500,3017419408186,0), (483027300,1882945750561,0), (487400135,1348264294073,0), (489327935,397633228073,1), 
  (489377700,2507886133936,0), (490171500,1373412476311,1), (490348535,655199498573,0), (492503135,2636095646573,0), (493013435,2764878781823,0), (496521900,1998352859686,0), 
  (497315700,863879202061,0), (507238200,1234052948311,0), (510873935,805135419323,1), (514332635,240853759073,0), (514382400,724519674061,0), (517954500,469753036936,1), 
  (524028335,2687733328823,1), (525892500,2059322653186,1), (528670800,2939029673686,0), (529131335,741988133198,0), (534744635,2158602620948,1), (535368335,519572815073,1), 
  (536608800,1295022741811,1), (539847635,212857425323,0), (540471335,1807404167573,0), (540981635,1936187302823,0), (542909435,985556236823,0), (549033035,2530953859823,0), 
  (550897200,275956193311,0), (554469300,21189556186,0), (558728735,1744256881448,0), (564391800,391363302436,0), (564455435,1393058428073,0), (567963900,136596665311,1), 
  (572329800,1980932918686,0), (573017135,2116608120323,0), (578680200,2605873302061,0), (578743835,1765409666948,1), (580274735,2151759072698,1), (582712835,1329911141948,0), 
  (586618200,961866370186,1), (589396500,1841573390686,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 215271000289, [
  (2501735,1176140249852,1), (2898635,2393358627227,1), (5670000,2433202774039,1), (6470735,414017831102,1), (8731800,3113513684164,1), (9185400,2256203730664,0), 
  (10042835,1668253583102,0), (12247200,2936514640789,0), (13834800,3169506351664,1), (20759135,2197384290977,1), (22453200,3048499975789,0), (23473800,1119552580414,1), 
  (23934335,2234401665602,1), (27903335,1472279246852,0), (28123200,2032855201414,0), (31078535,1509296621477,0), (31475435,2726514998852,1), (36288000,2769158779039,0), 
  (38222735,784191577352,0), (39349800,215893141039,0), (39803400,2592159735664,1), (41794835,2038427329352,1), (42191735,22069158602,1), (45763835,1276304910602,1), 
  (45983700,2228829537664,0), (48939035,1313322285227,0), (52107300,355874809789,0), (57210300,411867477289,1), (63227435,3096688745102,1), (63624335,1080330574352,1), 
  (65828700,290861101414,1), (68890500,971172011539,0), (70371635,2371583700977,0), (77622300,635838147289,1), (78075900,3012104741914,0), (81137700,458839103914,0), 
  (81484835,884356238102,1), (85787100,1372141724914,0), (99508500,1307128016539,0), (100585800,887805151039,1), (102520535,725399276477,1), (103647600,1568116061164,0), 
  (107163000,1391117017789,1), (109204200,766798775164,0), (109664735,294232352,0), (110061635,1217512609727,1), (112833000,375472243414,1), (113633735,2471748361727,0), 
  (120997800,1111775821039,0), (123953135,1783660692227,1), (131203800,1223761156039,1), (135066335,296433229352,1), (135739800,2351391265414,1), (138638435,1550668981352,1), 
  (140389200,31117338289,0), (145385735,2841922107977,1), (148957835,862581311852,0), (149007600,3143687510539,0), (156102035,137476267727,1), (158703300,2603358269164,0), 
  (167215235,1883825352977,0), (167888700,1410714451414,0), (169476300,1643706162289,0), (170390435,1920842727602,0), (172538100,2324017072414,0), (174579300,1699698829789,0), 
  (175032900,842388876289,1), (176053500,2147018029039,1), (181503635,433615264727,1), (184218300,2883321606664,0), (188647835,2942086768727,0), (189888300,1867676832289,0), 
  (191929500,1243358589664,1), (200547900,1122352213789,1), (201568500,2426981366539,0), (203609700,1802663123914,0), (206671500,2482974034039,1), (209683535,2783129807102,1), 
  (209790000,1439332925914,1), (210080435,766771636352,1), (210810600,2743962078664,0), (213255635,803789010977,1), (217954800,2175636503539,1), (220796735,1295902344227,1), 
  (222037200,927000018289,0), (222490800,69690064789,1), (224368835,2550138096227,0), (227140200,982992685789,1), (227544035,2587155470852,1), (231116135,607814674727,0), 
  (233717400,1486304552539,1), (238366800,2399607173539,1), (241882200,2222608130164,1), (242229335,2354163759977,0), (243469800,2455599841039,1), (245801435,374822963852,0), 
  (248976635,411840338477,0), (252548735,1666076090477,1), (256120835,2920311842477,0), (256170600,1085956979914,1), (263265035,2195206798352,1), (263661935,178848627602,0), 
  (265866300,545627738539,1), (267907500,3154886044039,1), (270806135,2687320131602,0), (274378235,707979335477,1), (275618700,1514923027039,0), (276072300,657613073539,1), 
  (277092900,1962242226289,1), (277553435,744996710102,0), (277950335,1962215087477,1), (282195900,2018234893789,1), (284697635,19891665977,1), (287298900,2074227561289,0), 
  (288269735,1274127417977,0), (288319500,145280165914,0), (288666635,2491345795352,1), (290360700,2754538471414,0), (291841835,2528363169977,0), (292238735,512004999227,0), 
  (295010100,434264544289,1), (295463700,2810531138914,0), (296484300,881583743539,1), (298986035,1803258125852,1), (299092500,2419204607164,1), (302558135,3057493877852,0), 
  (304195500,2475197274664,1), (306527135,2295371459102,0), (307257300,3155508184789,0), (307710900,2298198231289,0), (309702335,2332388833727,1), (310099235,316030662977,1), 
  (313671335,1570266414977,0), (316953000,2615178943414,0), (320014800,61913305414,0), (324387635,2099397122852,1), (325117800,117905972914,0), (327159000,2727164278414,0), 
  (328633200,3174483477664,1), (330220800,173898640414,1), (334707035,1411309453352,0), (336798000,677210507164,0), (338279135,2665545205352,0), (338839200,52892264539,1), 
  (341901000,733203174664,0), (342248135,1903422786602,1), (345423335,1940440161227,1), (349392335,1178317742477,0), (349612200,2326816705789,1), (350065800,1469506752289,1), 
  (350632800,397869310414,0), (353694600,1078180220539,1), (356139635,2469570869102,1), (359711735,490230072977,1), (360838800,509854645414,1), (361292400,2886121240039,0), 
  (362313000,957173844664,0), (364354200,332855602039,1), (370428035,1019360780852,0), (375070500,1097155513414,0), (377969135,1511474114102,0), (382781700,2690769044539,0), 
  (383235300,1833459091039,0), (385113335,786369069977,0), (387884700,2746761712039,1), (388288535,823386444602,1), (391860635,2077622196602,1), (395432735,98281400477,1), 
  (397523700,696807940789,1), (399111300,929799651664,1), (402626700,752800608289,1), (402973835,590394733727,1), (407276100,1666103229289,0), (413293235,3135883612352,0), 
  (416865335,1156542816227,1), (416915100,2849726006164,1), (417262235,2373761193602,0), (425136600,1862077565539,1), (436363200,45115505164,1), (436816800,2421382099789,1), 
  (437837400,492434704414,1), (438694835,198446061227,0), (442486800,1405737325414,1), (445442135,1489699187852,0), (446002200,1228738282039,1), (448043400,604420039414,0), 
  (449014235,2743934939852,0), (449411135,727576769102,0), (452125800,2589360102289,0), (452586335,764594143727,1), (456555335,2471724977,1), (456775200,269086175164,0), 
  (460127435,1256707476977,0), (461878200,325078842664,0), (464940000,1005389752789,0), (468455400,828390709414,1), (470446835,568619807477,1), (471517200,1508701619539,0), 
  (473558400,884383376914,1), (477591035,3077091311477,0), (477697500,1145371421539,0), (480759300,1825682331664,1), (481163135,1097750515352,0), (484274700,1648683288289,0), 
  (484735235,2351986267352,0), (485132135,335628096602,0), (488704235,1589863848602,0), (490965300,1937667666664,0), (492276335,2844099600602,0), (499023635,901776179102,0), 
  (502645500,2496972200914,1), (505707300,3177283111039,0), (506167835,176671134977,1), (506727900,1248335715664,0), (510136835,2648125264352,0), (511377300,2161638336664,1), 
  (514439100,2841949246789,0), (516884135,705801842852,0), (520456235,1960037594852,1), (520853135,3177255972227,0), (523057500,2720942870914,1), (527997335,2452150928102,0), 
  (531172535,2489168302727,0), (534744635,509827506602,1), (535815000,2860924539664,0), (542285735,1001940839852,0), (545460935,1038958214477,1), (545857835,2256176591852,0), 
  (548629200,1276954190164,0), (560146235,805966503602,1), (560309400,1836258724414,1), (563718335,2060202255602,0), (566893535,2097219630227,1), (570465635,117878834102,1), 
  (572103000,2181235770289,0), (574037735,1372114586102,1), (577659600,1379918484289,1), (581798700,1640906528914,0), (584754035,1901245293977,0), (585150935,3118463671352,0), 
  (587355300,839589242914,0), (589396500,215271000289,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 7190361490709, [
  (718200,9849909506834,0), (1020600,5807342603459,1), (1360800,10017057988334,0), (2501735,7119753525037,1), (2551500,3732814272584,0), (2589300,11985096560834,1), 
  (2891700,7942529657459,1), (4252500,10769226155084,0), (4580735,521432420662,0), (5053235,8575562880037,0), (5481000,12737264727584,1), (5821200,2934815070584,1), 
  (5903735,9060832665037,1), (8712900,3686983237334,0), (9525600,12965071932209,0), (9683735,3433051130662,1), (11226600,5989318772834,1), (11857235,12457721160037,0), 
  (12707735,12942990945037,1), (13475700,6574338458084,0), (13986000,5882829014459,1), (15637235,6829939625662,0), (16877700,6634997181209,1), (17180100,2592430277834,0), 
  (17338235,7800479195662,0), (17520300,6802145662709,0), (17860500,11011861047584,0), (18188735,8285748980662,0), (19051200,4727617331834,1), (19511735,2812984183162,1), 
  (19889735,9256288550662,0), (20362235,3298253968162,1), (20412000,7554313829459,0), (20449800,1794431075834,0), (20752200,11764029214334,0), (21212735,3783523753162,1), 
  (21640500,9522352401959,1), (21980700,13732067786834,0), (23341500,2546599242584,0), (24992735,12167907260662,0), (25552800,8891501681459,1), (25843235,12653177045662,0), 
  (25855200,4848934778084,0), (26693735,13138446830662,1), (27083700,6816973350584,0), (27386100,2774406447209,0), (27544235,13623716615662,1), (28274400,532729634834,0), 
  (28867235,8150951818162,0), (28917000,699878116334,1), (29257200,4909593501209,1), (29717735,8636221603162,0), (30568235,9121491388162,0), (31506300,5494613186459,0), 
  (33497735,3008440068787,1), (34738200,10456496738084,0), (35380800,10623645219584,0), (35671235,12033110098162,0), (36521735,12518379883162,1), (36609300,12591683792084,1), 
  (37372235,13003649668162,0), (38480400,714705804209,1), (38600735,5920058778787,1), (42002735,7861137918787,1), (42853235,8346407703787,0), (43325735,2388373121287,1), 
  (43703735,8831677488787,1), (44176235,2873642906287,1), (45877235,3844182476287,0), (46727735,4329452261287,0), (47117700,8731093058084,1), (47665800,2279700860834,0), 
  (48428735,5299991831287,1), (49657235,12228565983787,0), (50129735,6270531401287,0), (50507735,12713835768787,1), (50980235,6755801186287,1), (51358235,13199105553787,1), 
  (51540300,7408732893959,0), (53109000,13586486851334,1), (53531735,8211610541287,1), (53909735,642749866912,1), (54299700,7302243135584,1), (54382235,8696880326287,1), 
  (54602100,3259676232209,1), (56340900,4536205361084,0), (58162235,3069098791912,0), (59402700,387148699334,0), (59705100,10356746837834,1), (59863235,4039638361912,1), 
  (61065900,13183443335459,0), (61406100,3380993678459,1), (61576200,12491933891834,0), (62036735,13064308391287,1), (63737735,22682919412,1), (67057200,4026672086834,0), 
  (67990235,2449031844412,0), (71101800,4254479291459,1), (71770235,10833415351912,0), (72160200,11123742692459,1), (72462600,7081175789084,1), (73093235,5360650554412,1), 
  (73471235,11803954921912,1), (73943735,5845920339412,1), (74794235,6331190124412,0), (75562200,11184401415584,0), (75694500,12043059340709,1), (76495235,7301729694412,0), 
  (77345735,7786999479412,1), (77565600,166081352834,0), (77905800,4375796737709,1), (80154900,4960816422959,0), (80275235,1673948160037,0), (82448735,10698618189412,1), 
  (82668600,7263151958459,1), (84199500,5188623627584,0), (85087800,2946946815209,1), (86228735,5070836655037,1), (87079235,5556106440037,1), (87929735,6041376225037,1), 
  (89302500,12285694233209,0), (89630735,7011915795037,0), (90190800,10044017420834,0), (90953735,1539150997537,0), (91891800,3068264261459,1), (92061900,12179204474834,0), 
  (92194200,13037862399959,1), (92364300,8136637571459,1), (92654735,2509690567537,0), (93082500,10796185587584,0), (94065300,1160884412084,0), (94355735,3480230137537,0), 
  (96434735,10894074075037,0), (96824700,1054394653709,0), (97127100,11023992792209,0), (97285235,11379343860037,0), (98525700,8090806536209,1), (98986235,12349883430037,1), 
  (100018800,11776160958959,1), (100309235,6877118632537,1), (100699200,6183426686834,1), (102948300,6768446372084,1), (103238735,764067313162,0), (104089235,1249337098162,1), 
  (104939735,1734606883162,0), (105790235,2219876668162,0), (106180200,11730329923709,1), (106640735,2705146453162,0), (106690500,11038820480084,1), (107113235,10759276912537,0), 
  (108353700,9822950074334,1), (108814235,11729816482537,1), (109192235,4160955808162,1), (109664735,12215086267537,1), (110042735,4646225593162,1), (110515235,12700356052537,0), 
  (110943000,605520102584,0), (111743735,5616765163162,0), (113066735,144000365662,0), (113444735,6587304733162,0), (113626800,12018795851459,1), (114647400,10635776964209,0), 
  (114685200,4875894210584,1), (117319235,2570349290662,1), (117697235,9013653658162,0), (117879300,1585495473959,1), (118219500,5795210858834,0), (120638700,1479005715584,1), 
  (121099235,10954732798162,1), (121571735,4996698215662,0), (122422235,5481968000662,1), (122982300,8682566079584,0), (124551000,848154995084,0), (126044100,4533509417834,0), 
  (127052735,339456251287,1), (127612800,10711263375209,1), (128375735,8878856495662,0), (129276000,9495392969459,1), (130076735,9849396065662,1), (130844700,1660981884959,1), 
  (132507900,445111479209,0), (132628235,11305205420662,0), (132715800,3796168938959,1), (133018200,13765767077459,1), (133736400,2413150051709,1), (135557735,5192154101287,1), 
  (136250100,4715485587209,1), (137731235,204659088787,1), (137781000,2640957256334,0), (142884000,9738027861959,1), (143212235,9559582166287,0), (143602200,12397575878084,1), 
  (143904600,8355008974709,1), (145385735,4572087153787,0), (145775700,10490196028709,0), (146236235,5057356938787,0), (147004200,12458234601209,0), (149007600,1439914538459,0), 
  (150866735,13927010231287,1), (150878700,3575101592459,1), (151717235,400114974412,0), (152567735,885384759412,0), (153940500,13438209972584,0), (155641500,6462456813209,0), 
  (156870000,8430495385709,1), (157292735,11365864143787,1), (158521235,4282273254412,0), (158703300,2313400151459,1), (159761700,9182663552459,0), (160222235,5252812824412,1), 
  (160744500,13559527418834,1), (161072735,5738082609412,0), (161632800,11317850606459,0), (162395735,265317811912,1), (162773735,6708622179412,0), (163246235,750587596912,1), 
  (164096735,1235857381912,0), (164524500,12070018773209,0), (164864700,2267569116209,1), (165507300,2434717597709,1), (167876735,9620240889412,1), (168266700,2328227839334,0), 
  (168569100,12297825977834,1), (169967700,9364639721834,1), (170900735,5118015661912,1), (171460800,13049994144584,0), (171751235,5603285446912,0), (172601735,6088555231912,1), 
  (174730500,12251994942584,0), (176003735,8029634371912,0), (176261400,10177466611709,0), (176381735,460773697537,1), (176563800,6134899708334,1), (179795700,11096783259959,0), 
  (179965800,6195558431459,1), (180256235,10455983296912,0), (181106735,10941253081912,1), (181484735,3372392407537,1), (181666800,13231970313959,1), (183185735,4342931977537,1), 
  (184426200,13125480555584,1), (184508735,12882332221912,1), (186089400,11909610149834,0), (187317900,13877648722334,1), (188761235,1296516105037,0), (189139235,7739820472537,1), 
  (189529200,6210386119334,1), (190549800,4827367232084,1), (193013735,3722865030037,0), (193391735,10166169397537,1), (196465500,7190361490709,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 445120409128, [
  (5103000,13365428434753,1), (5393435,470906422229,0), (6331500,1166285228503,1), (6792035,11549885208104,1), (7654500,12819499926628,1), (8505000,3296080396003,0), 
  (8965535,9642505358729,0), (11895035,4634790771854,0), (11907000,7238897399128,0), (12575435,13054221541604,0), (13986000,13540664746003,0), (14238635,11838351135854,1), 
  (17678435,6139127105354,1), (19089000,12448807729753,1), (19379435,13175538987854,0), (19549535,8274314159354,0), (19851935,4231747255979,0), (19889735,12484029544229,1), 
  (21552935,11268159138479,1), (22951535,8334972882479,1), (24192000,11356950713503,1), (24444635,12020327305229,0), (25125035,6427593033104,0), (25162835,667710279479,1), 
  (25515000,8998000369753,1), (26826035,13464004915604,0), (27216000,3963326350378,1), (27506435,7871270643479,0), (28054535,1419878446229,0), (28066500,8452071861628,1), 
  (30435935,2863556056604,1), (30618000,7906143353503,0), (31468500,12394888864753,0), (31846500,9719165189128,0), (31929035,6548910479354,1), (32099135,1647685650854,0), 
  (33157535,8516949051854,1), (33547500,4684491169753,1), (34990835,2399853817604,1), (35331035,6609569202479,1), (35721000,6814286337253,1), (36219335,4367892390104,1), 
  (36571500,11303031848503,0), (36949500,8627308172878,0), (37202135,8744756256479,1), (37800000,13116053684128,0), (38272500,6268357829128,0), (40812035,12156472439354,1), 
  (41114435,8113905535979,0), (41674500,10211174832253,0), (42052500,7535451156628,1), (42475235,10940602033604,0), (43375500,5176500812878,1), (44226000,9665246324128,1), 
  (44604000,6989522648503,1), (45366935,11692770200354,0), (45927000,4630572304753,1), (48478500,4084643796628,1), (48856500,1408920121003,0), (49329000,8573389307878,1), 
  (49707000,5897665632253,0), (50469935,4777675764104,1), (50980235,4086166320479,0), (51030000,3538715288503,0), (51880500,8027460799753,0), (53191535,10431068759354,1), 
  (53581500,2992786780378,1), (54079835,8189391946979,1), (54810000,4805808616003,1), (55100435,6806373059729,0), (56083235,11183236926104,0), (56133000,2446858272253,0), 
  (56763635,5590502653979,1), (59863235,9693728280479,0), (59913000,3713951599753,0), (60203435,13903443665354,1), (60373535,9002218836854,0), (62086500,5843746767253,1), 
  (65476535,2087124400604,0), (67189500,4751889751003,1), (67567500,2076166075378,0), (67650035,179744551229,0), (68418000,6564911586628,0), (69741000,4205961242878,0), 
  (71442000,13183452265378,1), (73131035,5726647788104,1), (73471235,9936363172979,1), (73521000,5473054570378,1), (73641335,5035138344479,1), (73993500,12637523757253,1), 
  (75222000,438380551003,0), (77723735,13515227837354,0), (77773500,13904617084753,1), (78234035,12823718393729,1), (78624000,4381197554128,0), (79947000,2022247210378,1), 
  (80325000,13358688576628,1), (81175500,3835269046003,0), (81636035,12884377116854,0), (83349000,5965064213503,0), (83847335,5217114513854,1), (84577500,7778086049128,1), 
  (85000235,4692753551729,1), (85050000,930390194128,0), (85680635,13112184321479,0), (86190935,12420674877854,1), (89120435,7412960290979,0), (89302500,9361952708503,0), 
  (90153000,13850698219753,0), (91331735,13757862729854,0), (91381500,1651555013503,0), (92994935,12541992324104,0), (93082500,10629046036003,1), (93555000,3781350181003,1), 
  (94185635,6257748608354,0), (95256000,12758841203503,0), (95634000,10083117527878,0), (95886635,13294160490854,1), (96056735,8392935662354,1), (96484500,559697997253,0), 
  (97807500,12212912695378,1), (98185500,9537189019753,1), (98268035,725673059354,1), (98658000,2689493164753,1), (98948435,9145103829104,0), (99036000,13769489128,0), 
  (101707835,9038614070729,0), (101840135,9897271995854,1), (102898535,2754370354979,1), (104051435,2230009392854,1), (104561735,1538499949229,1), (104599535,9790782237479,0), 
  (104989500,3410657984128,1), (106432835,3673687003229,0), (106773035,7883402388104,1), (107453435,2290668115979,0), (107541000,2864729476003,1), (109154435,9327079998479,1), 
  (109664735,8635570554854,1), (110092500,2318800967878,0), (110943000,6807546479128,1), (112046135,10079248165229,0), (112254035,13430305624979,1), (112644000,1772872459753,1), 
  (114427535,11522925775604,0), (115668000,8391413138503,0), (116518500,12880158649753,0), (116896500,10204434974128,1), (118037435,922476916604,1), (119920500,2810810611003,0), 
  (120298500,135086935378,0), (120721235,12335752665479,0), (120759035,6575869911854,0), (120771000,7299556122253,1), (121149000,4623832446628,0), (121999500,9112577957878,0), 
  (122422235,5359999506104,1), (123322500,6753627614128,1), (123650735,7328038078604,0), (125313935,6112167672854,1), (125401500,13055394961003,1), (125521835,9463225132604,0), 
  (126542435,8080206245354,1), (126712535,3178981416854,1), (127525235,12457070111729,1), (129276000,10150516109128,0), (130126500,627096578503,0), (131305235,10967561466104,1), 
  (132205500,6928863925378,0), (134379000,9058659092878,0), (135607500,10871680928503,1), (136918535,3360957586229,0), (137428835,2669448142604,0), (139092035,1453577736854,0), 
  (139262135,10564517950229,1), (140710500,9779823912253,1), (141183000,2932128057253,0), (141473435,2897255347229,0), (141511235,11149537635479,0), (142884000,11909619079753,1), 
  (143262000,9233895404128,0), (144365135,3649423513979,0), (144402935,11901705802229,1), (145813500,8687966896003,1), (146066135,10685835396479,0), (147987000,10817762063503,0), 
  (148365000,8142038387878,1), (149505935,4986611365979,0), (149676035,85386537479,0), (150538500,10271833555378,0), (151389000,748414024753,1), (151849535,12190171729979,0), 
  (152239500,5237159536003,0), (153078035,146045260604,1), (153468000,7050181371628,0), (154791000,4691231027878,0), (155459435,1589722870979,0), (156019500,6504252863503,1), 
  (156952535,5275077293729,0), (157122635,373852465229,1), (159333935,6718754904104,0), (160014335,1126020631979,1), (160562435,8686793476604,0), (160744500,8088119522878,1), 
  (162225635,7470923070854,0), (163246235,6087904183604,0), (163674000,4866467339128,1), (165797735,2630356965479,1), (165835535,10882639253729,1), (165847500,6996262506628,1), 
  (167328635,555828634604,1), (167498735,9666768847979,1), (168727235,11634807420479,1), (170100000,1415659979128,0), (170938535,3967544817479,1), (171328500,3228681814753,0), 
  (171618935,12386975587229,1), (172651500,869731471003,0), (173502000,5358476982253,1), (174340535,4028203540604,0), (175493435,3503842578479,0), (176041535,11064615423104,0), 
  (176053500,4812548474128,0), (176431500,2136824798503,0), (177232235,4780371707354,1), (177874835,4947520188854,1), (178983000,1590896290378,1), (179103335,6915558761354,1), 
  (179833500,6079641801628,0), (181106735,9909403740479,1), (181534500,1044967782253,1), (181787135,4316669468354,1), (182857500,12698182480378,0), (183658235,6451856522354,1), 
  (183708000,3174762949753,0), (184086000,499039274128,1), (184886735,8419895094854,1), (184936500,4987784785378,1), (185869535,12796758961229,1), (186587735,1444141935479,1), 
  (187960500,11606325464128,0), (188811000,2082905933503,1), (189189000,13419347299753,1), (190500035,813291214979,0), (190512000,11060396956003,1), (191740500,12873418791628,1), 
  (192163235,13609585851104,0), (192591000,3349999261003,0), (195054935,349588975979,1), (195603035,7910361820604,0), (196465500,445120409128,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 2440312539988, [
  (442260,1083983490913,1), (2399675,23229311685059,0), (4849115,14887524080909,0), (6073835,10716630278834,0), (7910915,17071238113409,1), (8217095,22333988931734,0), 
  (12571655,18713876335634,0), (18082895,12555802763984,1), (18370800,21766181727613,0), (19595520,18010193591713,0), (20158115,584197168034,1), (21450875,20002267614809,1), 
  (22487220,9141888270838,0), (23594135,6397729192334,0), (25363175,14385269853434,0), (26025300,23513152953613,0), (26281715,4951625233034,0), (27998460,17461838734663,1), 
  (28474740,16001176681813,0), (29393280,13184185579888,0), (29529360,12766853564788,1), (32591160,3376883225038,0), (32761260,2855218206163,0), (38222735,8423730544709,0), 
  (40365995,20041089197609,0), (41046395,3711760932359,1), (41964935,19500013387334,0), (45877235,13883015625959,1), (46795775,4449371005559,1), (47169995,8079188997359,1), 
  (50537975,15525653848184,0), (52492860,18007767242788,0), (52613195,3554048252234,0), (53599775,17709367880684,1), (53905955,22972118699009,1), (54329940,12373785038938,0), 
  (54636120,11434788004963,0), (55743035,4104829458209,1), (58124435,22617871755959,1), (58480380,24867055653763,1), (58736795,7921476317234,0), (59417195,16814045127359,1), 
  (59705100,21111067517863,1), (61542180,15477085314013,0), (61848360,14538088280038,1), (62478995,18997759159859,1), (63209160,10364768129038,1), (63685440,8904106076188,1), 
  (64622255,5393220737384,1), (64910160,5148117940288,0), (65540795,21181473192359,0), (72208715,12485438645159,1), (73195295,1418861198234,1), (82006475,4340185303934,0), 
  (83587140,23534990093938,0), (83843555,10694793138509,0), (84641760,20300666976913,1), (84762095,1261148518109,0), (86478840,14666684773063,1), (87703560,10910696637163,1), 
  (88009740,9971699603188,1), (88179840,9450034584313,1), (88315920,9032702569213,1), (89710740,4755049414438,0), (90323100,2877055346488,1), (92160180,22464970218013,0), 
  (92908620,20169644134963,0), (94745700,14535661931113,1), (96446700,9319011742363,1), (97807500,5145691591363,1), (98846375,16350612482684,1), (102588575,2204998249934,0), 
  (104357615,10192538911034,0), (107725595,17639003761859,1), (108031775,22901754580184,1), (111467795,3493389529109,0), (112386335,19281641984084,1), (114529595,5677103561609,1), 
  (116604815,18927395041034,1), (116654580,23010898726138,1), (116790660,22593566711038,0), (117709200,19776575609113,1), (119666615,21111109073534,1), (120022560,12681931352413,1), 
  (120040835,24740927065334,0), (120158640,12264599337313,0), (121383360,8508611201413,0), (121553460,7986946182538,1), (122728415,23294823106034,1), (123034595,3335676848984,1), 
  (124751340,23401540903063,0), (126282240,18706555733188,0), (126776795,14411959691609,0), (126894600,16828561665238,1), (128595600,11611911476488,0), (134057075,16241426781059,1), 
  (134669435,1545031342334,0), (136812695,13162389995234,0), (140180675,20608854846059,1), (142323935,7004316423584,0), (143616695,1200489794984,1), (146966400,5715883588738,1), 
  (147272580,4776886554763,0), (148497300,1020898418863,0), (148753715,16634495306909,1), (148803480,81901384888,0), (149858100,22069475343238,1), (152477640,14035834052563,1), 
  (152802095,7751631892484,1), (153396180,11218842950638,0), (153702360,10279845916663,1), (154571135,15739172553584,0), (155863895,9935345924984,0), (156900240,472543561813,1), 
  (157632935,17922886586084,1), (158601240,20477790448438,1), (159231875,17381810775809,1), (160132140,15782805278563,0), (161068955,23736418610384,1), (161799120,10670488093588,0), 
  (163023840,6914499957688,1), (168655415,5606739442784,0), (169948175,25024809889559,1), (178827395,1091304093359,0), (180290255,3816093936134,1), (180340020,4252795186963,0), 
  (180952380,2374801119013,0), (182007000,24362375077363,1), (183231720,20606386941463,0), (183537900,19667389907488,1), (183964415,16525309605284,1), (184320360,17267730820663,1), 
  (184950995,5458732158359,1), (185851260,12572745650788,0), (186720035,13446272819459,1), (187688340,6938763446938,1), (188742960,3704440329913,0), (190273860,24231352235413,1), 
  (190443960,23709687216538,1), (190580040,23292355201438,0), (191380775,15088911041684,1), (191804760,19536367065538,1), (193335660,14841381895663,0), (193948020,12963387827713,0), 
  (197198195,14193588288359,0), (198967235,22181128949459,0), (202709435,8035514716709,0), (204172295,10760304559484,0), (208833035,12402942781709,0), (210602075,20390483442809,1), 
  (210976295,24020301434609,1), (211282475,4061155177559,0), (212182740,7484691955063,0), (212488920,6545694921088,1), (214650455,11507620028384,1), (216487535,17862227862959,1), 
  (217693980,15804642418888,1), (218256575,627871448684,1), (219481295,21678874721984,1), (219549335,20045941895459,1), (220755780,6414672079138,1), (222286680,1719686909263,0), 
  (222422760,1302354894163,0), (223223495,7533260489234,0), (223341300,23707260867613,0), (223953660,21829266799663,1), (225366755,19150619142134,0), (226285295,9716974521734,0), 
  (227321640,11500299425938,0), (233565575,11546441611184,0), (233939795,15176259602984,1), (235708835,23163800264084,0), (238770635,125617221209,0), (242138615,7572082072034,1), 
  (244331640,9777591689188,1), (248448060,22375195307788,1), (248754240,21436198273813,1), (248924340,20914533254938,1), (249248795,872932690109,1), (251373780,13402556983138,0), 
  (252310595,3056646722609,1), (252598500,9646568847238,0), (254079635,11044187383709,0), (254741760,3073589609413,0), (257515655,16857719408009,1), (257803560,18905516345038,1), 
  (259164360,14732196194038,1), (259590875,4886113812059,1), (262652675,7069827844559,0), (263333075,15962396654684,0), (265102115,23949937315784,1), (266394875,18146110687184,0), 
  (268470095,6174505091234,0), (273130835,7817143313459,0), (276736955,22159291809134,1), (278642075,1659069741809,1), (280596960,24668095041913,0), (280767060,24146430023038,1), 
  (281073240,23207432989063,1), (282127860,19973109872038,0), (282554375,21263969055809,1), (283216500,16634453751238,0), (283472915,11830324435409,1), (283847135,15460142427209,1), 
  (284747400,11939468581363,0), (287026740,4949157328438,1), (289340100,23076410147113,1), (290394720,19842087030088,1), (290700900,18903089996113,1), (292726355,16748533706384,0), 
  (295413935,15302429747084,1), (297863375,6960642142934,0), (300006635,18578000795834,1), (300618995,3881605357109,0), (303986975,11328070207934,0), (304361195,14957888199734,0), 
  (306436415,2986282603784,1), (307729175,22404353050559,0), (309241800,12485397089488,0), (309547980,11546400055513,1), (309804395,10432747454609,1), (310790975,24588067083059,1), 
  (312133500,3617091768613,1), (312745860,1739097700663,1), (314276760,22266009606163,0), (314446860,21744344587288,0), (314753040,20805347553313,1), (316283940,16110362383438,1), 
  (316608395,23692744329734,1), (317338560,12876039266413,1), (317644740,11937042232438,1), (317814840,11415377213563,0), (318377435,6458387915459,1), (319345740,6720392043688,0), 
  (321489000,147412805863,1), (322731995,2838275319359,1), (322849800,21195989730238,0), (323888675,300314343809,0), (326950475,2484028376309,0), (330692675,13560311218934,1), 
  (331305035,24085812855584,0), (338585315,693382869659,1), (341034755,17573492340884,0), (341084520,15717293857588,1), (341390700,14778296823613,1), (341696880,13839299789638,1), 
  (341953295,8139847720484,0), (342751500,10604976672613,1), (343246055,2336021091884,1), (343976220,6848988536713,1), (345695495,19216130563109,0), (346289580,24976241355388,0), 
  (346425660,24558909340288,0), (346901940,23098247287438,1), (347820480,20281256185513,1), (349487460,15168939000538,1), (351018360,10473953830663,0), (351188460,9952288811788,1), 
  (351324540,9534956796688,1), (353637900,2440312539988,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 19576203423428, [
  (1190700,41825823065678,0), (5053235,30837777660379,1), (5783400,31562367112928,0), (7314300,116885044928,0), (7604735,7180875641629,1), (12707735,1903566729754,1), 
  (14968800,11035455207428,1), (16499700,21626468265053,0), (19561500,771999254678,1), (22913735,33385444031629,1), (28016735,28108135119754,0), (30568235,4451233101004,0), 
  (38272500,32132559110303,1), (42525000,33527709742178,0), (42865200,21869103157553,0), (43325735,12276208384129,0), (45586800,12673240731803,1), (45877235,30655801491004,0), 
  (47117700,23264253789428,1), (53241300,23591810894303,1), (53531735,1721590560379,0), (58174200,1669748356928,0), (59364900,23919367999178,1), (59705100,12260761414553,0), 
  (60895800,34510381056803,1), (61186235,14823874755379,0), (66289235,9546565843504,1), (68840735,27926158950379,1), (75014100,34097901739553,1), (76545000,2652419671553,0), 
  (81598235,35751134233504,0), (89252735,6816923302879,0), (91804235,25196516409754,1), (91854000,24489559996553,1), (96106500,25884710628428,0), (96907235,19919207497879,0), 
  (99508500,35408130159053,0), (104101200,25144674206303,1), (104561735,33021491692879,1), (106822800,15948811780553,1), (112946400,16276368885428,1), (114767735,22466873869129,1), 
  (117879300,36390801473678,0), (122131800,37785952105553,0), (123662700,6340470037553,0), (130076735,6634947133504,1), (135179735,1357638221629,0), (137731235,19737231328504,1), 
  (142834235,14459922416629,1), (145385735,32839515523504,1), (150028200,6583104930053,1), (153040235,3905304592879,1), (154280700,7978255561928,0), (158143235,40664490806629,0), 
  (160694735,17007588787879,1), (160744500,38683701207803,1), (163806300,17829232197428,1), (164997000,40078851839678,0), (165797735,11730279876004,1), (166527900,8633369771678,0), 
  (168058800,19224382829303,0), (168399000,7565776244678,1), (169589700,29815395886928,0), (171460800,28747802359928,1), (174182400,19551939934178,1), (176003735,1175662052254,0), 
  (177244200,40733966049428,1), (180306000,19879497039053,0), (181106735,37934848266004,0), (183658235,14277946247254,1), (188300700,19139460616928,0), (191312735,27380230442254,1), 
  (196415735,22102921530379,1), (198967235,40482514637254,0), (200207700,31453181411303,0), (205140600,9531118873928,1), (206621735,11548303706629,0), (206671500,20122131931553,1), 
  (209733300,41304158046803,0), (211264200,9858675978803,1), (211724735,6270994794754,0), (212795100,20449689036428,0), (214326000,31040702094053,1), (218578500,32435852725928,1), 
  (219379235,19373278989754,0), (220449600,31368259198928,0), (221980500,41959272256553,0), (223171200,22172396773178,1), (225042300,21104803246178,1), (227033735,32475563184754,1), 
  (230825700,33090966935678,1), (232696800,32023373408678,1), (234688235,3541352254129,1), (238820400,32350930513553,1), (244894235,35023229556004,1), (246134700,12891612135053,0), 
  (249997235,29745920644129,1), (251067600,33006044723303,0), (252548735,6089018625379,1), (253789200,23810182297553,1), (256851000,2955713287178,0), (257651735,811709713504,0), 
  (260203235,19191302820379,0), (266376600,12806689922678,1), (267857735,32293587015379,1), (269098200,3610827496928,0), (270969300,2543233969928,0), (272160000,24792853612178,1), 
  (272960735,27016278103504,1), (276752700,14529397659428,0), (280615235,40118562298504,0), (283166735,16461660279754,0), (286278300,24380374294928,1), (289340100,3525905284553,1), 
  (290821235,29563944474754,0), (292401900,24707931399803,1), (295924235,24286635562879,1), (301587300,4181019494303,0), (303578735,37388919757879,1), (304649100,25363045609553,0), 
  (306130235,13732017739129,1), (307370700,16167183183803,0), (310772700,25690602714428,1), (312303600,36281615772053,0), (313784735,26834301934129,1), (316896300,26018159819303,0), 
  (321439235,39936586129129,1), (322679700,38004323508803,0), (326081700,5491247913803,1), (326542235,34659277217254,0), (327612600,16082260971428,1), (328803300,38331880613678,0), 
  (329093735,11002375198504,0), (334196735,5725066286629,0), (336457800,7213955650553,0), (337988700,17804968708178,0), (341050500,38986994823428,1), (344402735,37206943588504,1), 
  (347514300,27655945343678,1), (349505735,31929634676629,1), (352057235,8272732657879,1), (357160235,2995423746004,1), (359711735,21375016852879,1), (359761500,28311059553428,0), 
  (364814735,16097707941004,1), (372008700,28966173763178,0), (374730300,19770311337428,0), (375020735,5543090117254,1), (379663200,39884743925678,1), (380123735,265781205379,0), 
  (380853900,20097868442303,1), (382384800,30688881499928,1), (382675235,18645374312254,1), (390329735,31747658507254,1), (394632000,31343995709678,1), (397984235,2813447576629,1), 
  (402626700,30603959287553,0), (403087235,39572633790379,0), (410741735,10638422859754,0), (413293235,29018015966629,0), (420947735,83805036004,0), (422188200,11799755118803,0), 
  (428602235,13186089231004,1), (431713800,21650731754303,0), (433244700,32241744811928,0), (433705235,7908780319129,1), (436306500,11387275801553,1), (441359735,21011064514129,1), 
  (443620800,33964452548678,0), (447022800,1451376953678,0), (451565735,10456446690379,0), (451615500,33224416126553,1), (456208200,22960960173803,0), (456668735,5179137778504,0), 
  (459220235,23558730885379,0), (466874735,36661015080379,0), (471977735,31383706168504,0), (474529235,7726804149754,1), (475769700,4156756005053,0), (479171700,13680175535678,1), 
  (480702600,24271188593303,1), (482233500,34862201650928,0), (485295300,14007732640553,1), (487286735,15551779432879,1), (491078700,25993896330053,0), (492949800,24926302803053,0), 
  (497492735,4997161609129,1), (502595735,41756347822879,0), (503325900,26649010539803,1), (505147235,18099445804129,1), (506727900,36172430070428,1), (508258800,4726948002428,1), 
  (512801735,31201729999129,0), (514042200,16713111691928,1), (515913300,15645518164928,1), (517904735,25924421087254,1), (520456235,2267519068504,0), (525559235,39026705282254,0), 
  (526629600,5709619317053,1), (528160500,16300632374678,1), (529351200,38550252016928,0), (534284100,16628189479553,1), (535765235,28472087458504,1), (535815000,27219202537178,0), 
  (537005700,7432327053803,1), (540067500,28614353169053,0), (540868235,23194778546629,1), (541598400,39205366226678,0), (551074235,12640160722879,1), (552314700,29269467378803,1), 
  (555376500,8414998368428,1), (556177235,7362851811004,0), (558728735,25742444917879,1), (560309400,28529430956678,0), (563831735,20465136006004,1), (567623700,9070112578178,0), 
  (571486235,33567420201004,1), (572556600,29184545166428,1), (574037735,9910518182254,1), (575278200,19988682740678,1), (579140735,4633209270379,1), (581401800,20316239845553,0), 
  (581692235,23012802377254,1), (587865600,8985190365803,0), (589346735,36115086572254,1), (589396500,19576203423428,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 20627715466906, [
  (3061800,29480156198656,1), (4876200,53049647442031,0), (22913735,19257724760408,1), (31411800,19829197814281,0), (33453000,25730824968781,0), (38222735,6407407569158,1), 
  (49562735,47787544203533,1), (52050600,6206803952281,0), (61009200,50431990236406,1), (63737735,3313812689783,1), (68380200,53419821188281,1), (73256400,30870951845281,0), 
  (73943735,13070535001658,1), (89252735,220217810408,1), (94355735,32583979625408,1), (95489735,9236592629783,1), (95936400,23150185137781,1), (100592735,41600354444783,1), 
  (101833200,3552129372031,0), (110798735,51357076756658,0), (112039200,33060265144531,0), (114767735,52097424249158,0), (115901735,28750037253533,0), (121004735,6142997750408,0), 
  (131210735,15899720062283,0), (143904600,51896820632281,1), (151622735,35413164686033,1), (155591735,36153512178533,0), (156151800,32335782241156,0), (157966200,934472166406,0), 
  (168172200,30442607938906,0), (168399000,12774743850031,1), (170440200,18676371004531,0), (181106735,33059917299158,0), (182240735,9712530303533,0), (189604800,37438891743031,0), 
  (191312735,42816639611033,1), (196415735,20209600107908,1), (202652735,29225974927283,1), (206621735,29966322419783,1), (214326000,35619752190031,1), (227033735,49479767043533,1), 
  (233270735,3525340544783,0), (234738000,39665222416906,0), (236779200,45566849571406,1), (237239735,4265688037283,0), (252548735,46386172164158,0), (252882000,506128260031,0), 
  (253682735,23038785168533,0), (260026200,21161823300781,1), (263888735,32795507480408,1), (268991735,10188467977283,0), (278063735,43292577284783,0), (282706200,13441056593281,1), 
  (283166735,20685537781658,0), (284300735,52308952104158,1), (288269735,53049299596658,1), (292912200,42949192365781,0), (294506735,7094873097908,0), (307200600,29289781129156,0), 
  (308681735,17591942902283,1), (309815735,49215357224783,0), (311056200,3790098208906,0), (313784735,49955704717283,1), (321262200,33298233981406,0), (321489000,15630369892531,0), 
  (323303400,39199861135906,0), (323990735,4741625711033,0), (325124735,36365040033533,0), (329093735,37105387526033,0), (330227735,13758000530408,1), (331695000,45138505665031,1), 
  (352900800,14831852239906,0), (354942000,20733479394406,0), (359711735,11404753143533,0), (369917735,21161475455408,1), (373539600,1209458377906,0), (375354000,24778949621281,1), 
  (385786800,36619221304906,1), (387601200,5217911230156,1), (390329735,40674920079158,0), (394745400,25873606270906,1), (396566735,49691294898533,0), (405638735,27824602887908,0), 
  (410741735,5217563384783,0), (411875735,36840977707283,1), (414363600,9300398831656,0), (416978735,14233938204158,1), (417425400,18152839563406,1), (419466600,24054466717906,1), 
  (421507800,29956093872406,0), (423322200,53525585115781,1), (431713800,4493428326781,0), (433528200,28062919570156,1), (447596735,43504105139783,0), (449857800,20305135488031,1), 
  (452699735,20897065636658,0), (461771735,54001174944158,0), (467208000,15498164983156,0), (470496600,6682741626031,0), (477080735,41150857752908,1), (478214735,17803470757283,0), 
  (480702600,36190877398531,1), (482743800,42092504553031,0), (489661200,25445262364531,1), (491702400,31346889519031,0), (491929200,13679025430156,0), (492389735,28300540561658,0), 
  (498626735,37316915381033,1), (502595735,38057262873533,0), (508832735,47073637692908,0), (517904735,25206945682283,1), (523007735,2599906179158,0), (524588400,53134258584031,0), 
  (529244735,11616280998533,0), (530485200,33536202818281,0), (533547000,42388643550031,1), (536835600,33573220192906,1), (537629400,54191897859031,1), (543419735,22113350802908,1), 
  (549656735,31129725622283,1), (556227000,34667876842531,0), (558268200,40569503997031,0), (572556600,26910092760406,1), (574371000,50479584003781,1), (575171735,28036130742908,0), 
  (586618200,30918545612656,0), (590480735,15185813551658,0), (599092200,48660444450781,1), (604655735,25682883356033,1), (618256800,12452163871156,0), (625067735,45196327979783,1), 
  (628462800,41960299643656,1), (630170735,22589288476658,0), (631304735,54212702799158,0), (640710000,22399261252531,1), (642751200,28300888407031,0), (642978000,10633024318156,1), 
  (644792400,34202515561531,0), (651716735,18755346104783,1), (661922735,28512068416658,0), (667025735,5905028913533,0), (682334735,48025513040408,1), (688678200,51145896747031,1), 
  (691406735,26158821029783,1), (691966800,42330473389906,1), (696843000,19781604046906,1), (697069800,2113739958031,1), (697643735,35175195849158,0), (706715735,13308503838533,1), 
  (707275800,31621875730531,1), (709090200,220565655781,0), (711358200,43425130039531,1), (712952735,22324878657908,1), (719523000,12060837339406,1), (725419800,47433582891781,0), 
  (735625800,21970917346156,1), (737333735,42578670774158,1), (755017200,23065573995781,1), (757745735,7121314079783,0), (760347000,20151777793156,1), (763982735,16137688899158,0), 
  (781552800,44815925686156,0), (788363735,36391481015408,1), (791758800,19353260140531,1), (794600735,45407855834783,0), (799703735,22800816331658,0), (802191600,31193531824156,1), 
  (803672735,23541163824158,1), (804232800,37095158978656,1), (811150200,20447916790156,0), (814438800,11632493433031,0), (818521200,23435747742031,0), (823397400,886878399031,1), 
  (826686000,47042256360031,1), (828727200,52943883514531,1), (839393735,30204291256658,1), (845630735,39220666076033,1), (846077400,48136913009656,0), (848118600,54038540164156,1), 
  (850159800,4969366000531,0), (850733735,16613626572908,0), (859805735,49717735880408,1), (860365800,34477501773031,0), (870011735,4503656874158,1), (874427400,38485954625281,0), 
  (881351735,45883793508533,0), (895526735,1410061994783,0), (899148600,36666815072281,0), (901189800,42568442226781,0), (908107200,25921200038281,0), (918540000,37761471721906,0), 
  (926144735,30680228930408,1), (927278735,7332841934783,1), (930560400,35868297419656,0), (941453735,17829911739158,0), (947690735,26846286558533,0), (955281600,34049157866656,0), 
  (956762735,4979594547908,0), (964240200,23303542832656,1), (967528800,14488119475531,0), (974673000,35143814516281,0), (977174735,24493039171658,1), (983411735,33509413991033,0), 
  (984879000,9681148970656,1), (986920200,15582776125156,1), (987380735,34249761483533,0), (1001208600,1923364888531,0), (1002689735,21399444292283,1), (1014029735,7808779608533,0), 
  (1015270200,5931817740781,0), (1018332000,14784258472531,0), (1019132735,40172541423533,0), (1025703000,17772089424406,0), (1030579200,50194021399531,1), (1038410735,28062571724783,1), 
  (1043053200,12965118919531,1), (1044647735,37078946544158,1), (1053719735,15212254533533,0), (1057114800,16973571771781,1), (1058822735,47576016348533,1), (1059956735,24228629352908,1), 
  (1069588800,34715470609906,0), (1071403200,3314160535156,0), (1071630000,40617097764406,0), (1075265735,11378312161658,1), (1079234735,12118659654158,0), (1080368735,43742073976658,1), 
  (1092835800,10310444339281,0), (1094083200,50564195145781,1), (1104749735,9025064774783,1), (1105083000,45720207266281,0), (1109852735,41388826589783,1), (1110986735,18041439594158,0), 
  (1113247800,14355914566156,0), (1113474600,51658851795406,1), (1115515800,2589677631781,1), (1117330200,26159168875156,1), (1121192735,27798161906033,0), (1123680600,26196186249781,1), 
  (1125161735,28538509398533,1), (1125495000,49765677493156,0), (1126295735,5191122402908,0), (1135367735,38295231710408,0), (1146707735,24704567026658,1), (1154071800,22446855019906,0), 
  (1162016735,11854249835408,0), (1165985735,12594597327908,0), (1171088735,44958359142908,1), (1176751800,14726088312406,0), (1178793000,20627715466906,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 8318875212364, [
  (340200,6462718284739,0), (800735,8287083114077,0), (2041200,76584202217239,1), (2501735,28911048976577,0), (3402000,69159574506739,0), (4202735,49535014839077,0), 
  (5903735,70158980701577,0), (6123600,54310319085739,0), (6804000,50598005230489,1), (7604735,11380677993452,0), (8845200,39461063664739,0), (9305735,32004643855952,1), 
  (9525600,35748749809489,0), (11006735,52628609718452,1), (11226600,26467965171364,0), (11907000,22755651316114,0), (12707735,73252575580952,0), (12927600,17187180533239,0), 
  (14408735,14474272872827,1), (15309000,4194082039864,0), (16109735,35098238735327,0), (17010000,74315565972364,0), (18030600,68747095189489,1), (18370800,66890938261864,1), 
  (18711000,65034781334239,1), (19511735,76346170460327,0), (19731600,59466310551364,0), (20071800,57610153623739,0), (20412000,55753996696114,0), (20752200,53897839768489,1), 
  (21212735,17567867752202,0), (22913735,38191833614702,0), (24834600,31623956636989,1), (25174800,29767799709364,0), (26315735,37496769077,0), (26875800,20487015071239,1), 
  (27896400,14918544288364,1), (28016735,20661462631577,1), (28917000,9350073505489,1), (29257200,7493916577864,1), (29717735,41285428494077,0), (30958200,77615400510364,0), 
  (31418735,61909394356577,1), (32319000,70190772799864,0), (32659200,68334615872239,0), (33119735,3131091648452,0), (33679800,62766145089364,1), (34020000,60909988161739,1), 
  (34360200,59053831234114,0), (34820735,23755057510952,0), (35380800,53485360451239,0), (36061200,49773046595989,1), (37081800,44204575813114,1), (37762200,40492261957864,0), 
  (38222735,65002989235952,0), (38782800,34923791174989,1), (39123000,33067634247364,0), (39923735,6224686527827,0), (40483800,25643006536864,0), (41164200,21930692681614,1), 
  (41624735,26848652390327,1), (43205400,10793751115864,0), (43325735,47472618252827,0), (43545600,8937594188239,1), (44566200,3369123405364,1), (45026735,68096584115327,0), 
  (45586800,77202921193114,0), (46727735,9318281407202,0), (47287800,67922136554989,1), (47968200,64209822699739,1), (49669200,54929038061614,0), (50129735,50566213132202,0), 
  (51710400,43792096495864,1), (51830735,71190178994702,1), (52390800,40079782640614,1), (52731000,38223625712989,0), (54432000,28942841074864,0), (54772200,27086684147239,1), 
  (55232735,33035842149077,0), (56473200,17805899509114,1), (56933735,53659808011577,0), (57493800,12237428726239,0), (58634735,74283773874077,0), (58854600,4812801015739,1), 
  (59535000,1100487160489,1), (60555600,74934284948239,1), (62036735,36129437028452,0), (63617400,58228872599614,0), (64638000,52660401816739,0), (65438735,77377368753452,0), 
  (65658600,47091931033864,0), (66339000,43379617178614,1), (66679200,41523460250989,1), (67139735,18599066045327,0), (67699800,35954989468114,0), (68380200,32242675612864,1), 
  (68840735,39223031907827,0), (70541735,59846997770327,1), (71101800,17393420191864,0), (72242735,1068695062202,0), (72802800,8112635553739,0), (73483200,4400321698489,1), 
  (73943735,21692660924702,0), (74503800,78234119486239,0), (75524400,72665648703364,1), (75644735,42316626787202,0), (76885200,65241020992864,1), (77345735,62940592649702,1), 
  (78586200,55960236354739,0), (78926400,54104079427114,0), (79046735,4162289941577,0), (80287200,46679451716614,0), (80747735,24786255804077,1), (81648000,39254824006114,1), 
  (81988200,37398667078489,0), (82448735,45410221666577,1), (84149735,66034187529077,0), (85390200,18837097802239,0), (85850735,7255884820952,0), (87431400,7700156236489,0), 
  (87551735,27879850683452,0), (88111800,3987842381239,0), (88792200,275528525989,1), (89252735,48503816545952,0), (90153000,72253169386114,0), (90833400,68540855530864,0), 
  (90953735,69127782408452,0), (91173600,66684698603239,1), (92194200,61116227820364,0), (92654735,10349479700327,1), (93214800,55547757037489,0), (94355735,30973445562827,0), 
  (94575600,48123129326989,0), (95256000,44410815471739,1), (95596200,42554658544114,1), (96056735,51597411425327,0), (96276600,38842344688864,1), (97757735,72221377287827,0), 
  (98317800,27705403123114,0), (100359000,16568461557364,0), (101039400,12856147702114,1), (101159735,34067040442202,0), (102060000,7287676919239,0), (102400200,5431519991614,0), 
  (102860735,54691006304702,1), (104561735,75314972167202,1), (105121800,69984533141239,1), (106142400,64416062358364,0), (106262735,16536669459077,0), (107163000,58847591575489,0), 
  (107503200,56991434647864,1), (107963735,37160635321577,0), (108183600,53279120792614,1), (109664735,57784601184077,0), (110224800,42142179226864,1), (111365735,78408567046577,1), 
  (112606200,29149080733489,1), (113066735,19630264338452,1), (113967000,21724453022989,1), (114307200,19868296095364,0), (114767735,40254230200952,0), (115327800,14299825312489,1), 
  (116468735,60878196063452,0), (117028800,5019040674364,0), (117369000,3162883746739,1), (117709200,1306726819114,1), (118169735,2099893355327,1), (119870735,22723859217827,0), 
  (121111200,62147426113489,1), (121571735,43347825080327,0), (122131800,56578955330614,1), (123152400,51010484547739,0), (123272735,63971790942827,0), (123832800,47298170692489,0), 
  (124513200,43585856837239,1), (124973735,5193488234702,1), (125533800,38017386054364,0), (125874000,36161229126739,1), (126214200,34305072199114,1), (126554400,32448915271489,1), 
  (126674735,25817454097202,0), (127915200,25024287560989,1), (128375735,46441419959702,1), (128595600,21311973705739,1), (128935800,19455816778114,0), (130076735,67065385822202,0), 
  (130977000,8318875212364,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 76920149281666, [
  (113400,62414626625041,0), (3276000,28415636975416,1), (3729600,49795814919541,0), (3862535,3599760316088,0), (4202735,72071326979588,1), (4303535,51187651917338,0), 
  (4523400,27659424893791,1), (4643735,40256950010213,0), (4649400,38009600354416,0), (4757135,36613382707838,0), (4863600,63545125494541,0), (5223335,39279221258213,0), 
  (5550935,11108411591213,1), (5563535,28348519351088,0), (5676935,24704952048713,1), (6004535,75936410952338,1), (6684935,54075007138088,1), (7604735,42166576478963,1), 
  (8272535,3065064904838,0), (8385935,78823766173088,1), (9059400,3254398623166,0), (9626400,10129053910666,0), (10659600,63239585259541,1), (10760400,23878364485666,1), 
  (11327400,30753019773166,1), (11453400,41103195233791,0), (11907000,62483373177916,0), (15429335,28967238326963,1), (15649200,60214736933041,0), (15863400,6347993502541,0), 
  (16329600,52583869563916,1), (16770600,49108349390791,0), (16783200,73964047508041,0), (16890935,43763024206838,0), (16997400,20097304077541,0), (17350200,1436434224916,0), 
  (17451000,41477482021666,0), (17470535,42785295454838,1), (17911535,10970918485463,1), (18024935,7327351183088,0), (18831335,78464756396963,0), (19058135,71177621792213,1), 
  (19171535,67534054489838,1), (20519735,6571139101463,0), (20633135,2927571799088,0), (21306600,24703323120166,0), (21432600,35053498580791,1), (21546000,20547975924166,0), 
  (23020200,70182987099916,0), (23347800,1810721012791,0), (23927400,33541074417541,0), (26315735,76196120152088,1), (27090000,78944353338541,0), (27216000,9892260228541,1), 
  (27543600,20922262712041,0), (28236600,38147093460166,1), (28337400,78188141256916,0), (28583735,3324774104588,1), (28791000,20166050630416,1), (28810535,75439908070463,1), 
  (28917000,30516226091041,1), (28923935,71796340768088,0), (29037335,68152773465713,0), (30385535,7189858077338,0), (31418735,71040128686463,1), (31632935,46512886321838,1), 
  (32993735,2790078693338,0), (33440400,60657770273791,0), (34360200,48871555708666,0), (34574400,74407080848791,1), (35141400,1879467565666,0), (35721000,33609820970416,0), 
  (38449535,3943493080463,1), (39016535,65127925139213,0), (39223800,35496531921541,0), (39463200,31341184725541,0), (39677400,56876709865666,0), (40137935,11452144355588,1), 
  (40364735,4165009750838,0), (40370400,74101540613791,1), (40584600,20234797183291,1), (40597200,45090495300541,1), (40710600,30584972643916,1), (41164200,51965150588041,0), 
  (41271935,54418739902463,0), (41284535,71658847662338,1), (41397935,68015280359963,0), (41498735,47131605297713,1), (41725535,39844470692963,1), (42645335,27936040033838,0), 
  (42758735,24292472731463,0), (43993535,46375393216088,1), (44106935,42731825913713,1), (44333735,35444691308963,1), (44780400,39346338882541,1), (45234000,60726516826666,1), 
  (45240935,6296152889963,1), (45246600,6179946373291,0), (45360000,71076692287291,0), (45460800,31715471513416,0), (46040400,63445824918166,0), (46494000,5423734291666,1), 
  (49902935,32954538393713,0), (50129735,25667403788963,0), (51150335,72277566638213,0), (51256800,31409931278416,0), (52050600,9273541252666,1), (52057535,43129028219213,1), 
  (52151400,49314589049416,1), (52264800,34809066392791,0), (52385135,14958218552213,0), (52504200,30653719196791,1), (52624535,24911191707338,0), (53304935,3049787893088,1), 
  (53632535,54281246796713,1), (53745935,50637679494338,1), (54552335,42372816137588,0), (54779135,35085681532838,0), (56467535,42594332807963,0), (57947400,49009048814416,0), 
  (58955400,52408183928791,0), (59295600,8891615958916,0), (59421600,19241791419541,0), (59535000,4736268762916,0), (62811000,35634025027291,1), (63277200,2467632518041,1), 
  (64184400,45227988406291,0), (64978200,23091598380541,1), (65085935,3890023539338,1), (65312735,76005157505213,1), (66106535,50500186388588,1), (66219935,46856619086213,1), 
  (67026335,38591755729463,1), (68714735,46100407004588,0), (68934600,46358487275791,1), (69174000,42203140079791,0), (70081200,5561227397416,0), (70308000,55952450654791,1), 
  (70975800,23465885168416,1), (71328600,4805015315791,0), (74737535,29035984879838,0), (74850935,25392417577463,0), (74944800,71588472180916,0), (75070800,2536379070916,0), 
  (75171600,42577426867666,1), (75531335,3531013763213,1), (75644735,79289715031463,0), (75864600,59802257615791,1), (75871535,72002580426713,1), (76098335,64715445821963,0), 
  (76419000,41821214786041,0), (76425935,36544636154963,0), (76532400,27315692129416,1), (76986000,48695870073541,0), (78366335,71246368345088,1), (78479735,67602801042713,1), 
  (78593135,63959233740338,0), (79601135,13927020259088,0), (80168135,75111452317838,1), (81068400,2910665858791,0), (81761400,20135496606916,0), (81975600,45671021747041,0), 
  (82101600,56021197207666,1), (82215000,41515674551041,0), (82555200,77401375151791,1), (82882800,9029109064666,1), (82895400,33884807181916,0), (83349000,55264985126041,0), 
  (83462400,40759462469416,1), (85623935,76264866704963,1), (85850735,68977732100213,0), (86751000,17110648280416,1), (86757935,39829193681213,0), (87091200,52996348881166,0), 
  (87305400,78531874021291,0), (87872400,6004260738166,1), (87998400,16354436198791,0), (88005335,79152221925713,1), (88326000,27384438682291,1), (88452000,37734614142916,0), 
  (88458935,64577952716213,0), (88905600,59114792087041,1), (89006400,19753571313166,1), (89466935,14545739234963,1), (89807135,3615037327838,1), (90613535,74752442541713,0), 
  (91167935,39294498269963,0), (92075135,10145959850963,0), (92408400,61001503038166,1), (92528735,74973959212088,1), (93895200,56089943760541,1), (94109400,2223200330041,0), 
  (94575600,48459076391416,0), (95016600,44983556218291,1), (97757735,4012239633338,1), (98758800,42714919973416,1), (98884800,53065095434041,1), (99345335,32404565970713,0), 
  (99458735,28760998668338,0), (100252535,3256027551713,1), (100365935,79014728819963,0), (100800000,19822317866041,1), (100819535,64440459610463,1), (101940935,10764678826838,1), 
  (103074935,53731274373713,0), (103641935,35513437861838,0), (104435735,10008466745213,0), (104668200,27903857081791,1), (104775935,78480033408713,0), (104781600,13398334425166,1), 
  (105789600,16797469539541,1), (106709400,5011254974416,0), (109437935,25736150341838,1), (110439000,57289189182916,1), (110571935,68702745888713,0), (110685335,65059178586338,0), 
  (110905200,24122796673666,0), (111806735,11383397802713,0), (111920135,7739830500338,0), (111932735,24979938260213,1), (112026600,13016409131416,1), (112146935,452695895588,0), 
  (112152600,23366584592041,0), (112266000,8861061935416,1), (112719600,30241239879541,0), (112940735,54349993349588,0), (113280935,43419291442463,1), (114087335,35154428085713,0), 
  (114200735,31510860783338,0), (114314135,27867293480963,1), (115435535,53593781267963,1), (115548935,49950213965588,1), (115889135,39019512058463,0), (116676000,53508128774791,1), 
  (116682935,13514540941838,0), (116789400,39002606118166,1), (117923400,52751916693166,1), (118616400,69976747441291,0), (121571735,32885791840838,1), (121798535,25598657236088,0), 
  (122478935,3737253421838,0), (122572800,13841367765916,1), (122698800,24191543226541,1), (122932535,68565252782963,1), (123026400,35221545710041,0), (123373535,36750875813588,0), 
  (123726335,43060281666338,1), (123839735,39416714363963,0), (124160400,48970856285041,1), (124179935,28486012456838,0), (124293335,24842445154463,1), (125641535,43281798336713,0), 
  (125754935,39638231034338,0), (126334535,38660502282338,0), (126888935,3202558010588,1), (127909535,49812720859838,0), (129603600,67326185902666,0), (129729600,77676361363291,0), 
  (130296600,5148748080166,1), (130977000,76920149281666,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 18463662017737, [
  (8115035,86751582381341,0), (14968800,27004410233737,0), (27556200,91508896404862,0), (36401400,27768710145112,1), (37932300,108893686452487,1), (42865200,19992261840487,0), 
  (44396100,101117238147862,0), (56593535,112046269924466,0), (67820135,115249050505466,0), (74964335,14106695566841,1), (81598235,73321741081466,0), (97927835,112373827029341,1), 
  (105632100,67269670644112,0), (117539100,39669951622237,0), (130076735,98616428624591,0), (132117935,87734253695966,1), (135909900,4293784295737,0), (148497300,68798270466862,1), 
  (155081435,59891899781591,1), (157342500,5058084207112,1), (158873400,86183060514487,1), (162275400,42266144971987,1), (165337200,78406612209862,0), (173452235,88061810800841,1), 
  (178044935,32049545867216,1), (182177100,88014953952862,0), (188300700,34186403051737,1), (203559935,85186587324716,0), (217338035,43259277900716,0), (221930735,113356498343966,0), 
  (223971935,102474323415341,1), (226523435,57344233410341,0), (229635000,80699511943987,1), (237750035,60547013991341,0), (242342735,4534749057716,0), (243413100,54167386449112,0), 
  (246474900,90307853686987,1), (249486935,29501879495966,0), (255320100,26567667427237,0), (263265035,113684055448841,1), (277043135,71756746024841,0), (281345400,18487925506987,1), 
  (282876300,99612901814362,0), (283677035,4862306162591,1), (286228535,85841701534466,0), (303118200,65304328014862,0), (304599335,114011612553716,0), (319617900,28860567161362,1), 
  (349045200,102973395075487,1), (359711735,72411860234591,0), (362483100,30389166984112,1), (364014000,111514143291487,1), (405688500,77969869403362,0), (419126400,5385641311987,1), 
  (419416835,100909328358716,1), (425590200,123718678384237,1), (430643435,104112108939716,1), (443620800,42290408461237,1), (451565735,87151929953966,0), (453606935,76269755025341,0), 
  (476570435,48427401110966,1), (482233500,98715152712112,0), (489888000,126011578118362,1), (500264100,17286882789112,1), (505197000,54494943553987,1), (506727900,9510434484487,1), 
  (517104000,26895224532112,1), (520456235,3624868210841,0), (524758500,54191649938362,1), (536275535,76924869235091,1), (548012435,45879734739716,1), (550053635,34997559811091,1), 
  (566383235,74049645758966,1), (567963900,101772352357612,0), (570975935,18037380825341,1), (579870900,74172633335737,0), (580161335,32122336334966,0), (584754035,102219556778216,0), 
  (586795235,91337381849591,0), (587865600,21411675961612,0), (598532135,60292247354216,1), (604365300,111077400484987,0), (614351435,7482763001591,1), (626088335,102547113883091,1), 
  (630681035,46534848949466,1), (639576000,85309574901487,1), (642978000,41392659358987,0), (644508900,122517635666362,0), (649051835,74704759968716,0), (655685735,7810320106466,1), 
  (660278435,77907540549716,1), (661008600,86073874812862,0), (664070400,122214342050737,0), (664871135,21895275616091,1), (665941500,123281935577737,1), (667472400,78297426508237,0), 
  (672015335,46862406054341,0), (676608035,116959626497591,1), (682781400,6780791943862,1), (685503000,122978641962112,0), (685793435,4935096630341,0), (717651900,61070349140737,0), 
  (731720435,75359874178466,1), (747079200,9073691677987,1), (747539735,22550389825841,0), (748610100,90198667985362,1), (760517100,62598948963487,0), (771573600,45978458827237,0), 
  (786882600,100571309639737,1), (791425535,103857342302591,1), (796018235,47845077368966,0), (798059435,36962902440341,1), (824814900,64891848697612,1), (828216900,20974933155112,0), 
  (841945235,118269854917091,1), (871542635,23533061140466,1), (885320735,107715237093341,0), (887872235,62585147088341,1), (887922000,32111874720862,0), (905952600,76793090174737,1), 
  (912876935,23860618245341,0), (920021135,48827748683591,0), (924663600,87469025444737,1), (939632400,96009773660737,1), (945756000,42181222759612,1), (947286900,123306199066987,1), 
  (947577335,91082615212466,0), (952219800,34404774454987,0), (965997900,7872648960112,1), (969059700,44013116197987,1), (981767435,66443041879091,0), (985559400,7569355344487,1), 
  (992023200,125902392416737,0), (1000868400,62162206156987,0), (1004730935,38600687964716,0), (1007282435,119580083336591,1), (1025362800,99066973306237,1), (1025653235,21640508978966,0), 
  (1027694435,10758334050341,1), (1032287135,80855554493591,0), (1046065235,38928245069591,1), (1048616735,119907640441466,0), (1050197400,55914357675112,0), (1053209435,63895375507841,0), 
  (1066697100,19470596821612,0), (1066987535,21968066083841,1), (1082006100,74063447634112,1), (1085067900,110203914871987,0), (1087399535,39255802174466,0), (1096584935,53340757684091,0), 
  (1099136435,8210667679091,1), (1100376900,38687280307612,1), (1106840700,30910832002987,0), (1108031400,65983705713862,0), (1112914535,92392843631966,1), (1112964300,103191766478737,1), 
  (1117507235,36380578698341,0), (1123340400,120576556526362,0), (1133326535,109680579722591,0), (1140180300,4075412892487,0), (1146644100,122408449964737,0), (1152767700,68579899063612,0), 
  (1154248835,92720400736841,1), (1158841535,36708135803216,0), (1163434235,106805356246466,0), (1168076700,123172749876112,0), (1169607600,78188240806612,1), (1181805035,8865781888841,0), 
  (1193031635,12068562469841,0), (1200175835,37035692908091,1), (1202217035,26153517979466,0), (1209411000,43576373391487,1), (1234365935,12396119574716,1), (1241510135,37363250012966,1), 
  (1245812400,52881421518862,1), (1247343300,7896912449362,0), (1248144035,96578295527591,0), (1250695535,51448205522591,0), (1257329435,110663251037216,0), (1259880935,65533161032216,0), 
  (1267585200,99697824026737,1), (1268775900,8661212360737,1), (1280292935,82820897122841,1), (1290548700,55477614868612,1), (1293610500,91618082106487,1), (1296622535,121872983070716,1), 
  (1298663735,110990808142091,1), (1300924800,72862404916237,0), (1303256435,54978543208466,0), (1308919500,20101447542112,1), (1325759400,29709789285112,1), (1326219935,27136189294091,1), 
  (1326950100,64782662995987,1), (1328771435,108115584665966,0), (1330352100,20865747453487,0), (1349183435,125403320756591,1), (1351734935,80273230751591,1), (1354846500,57770514602737,1), 
  (1383593400,39779137323862,0), (1406556900,121668413542612,0), (1406897100,41611030762237,1), (1408888535,27791303503841,0), (1414551600,68907456168487,1), (1418073935,41876259013466,1), 
  (1429810835,10831124518091,1), (1429860600,123500306980987,0), (1434403535,80928344961341,1), (1446700500,6999163347112,1), (1454355000,34295588753362,0), (1454815535,98216081051966,1), 
  (1457367035,53085991046966,0), (1464731100,51680378800987,0), (1471194900,43903930496362,0), (1475737835,81255902066216,1), (1481571000,61288720543987,1), (1484923235,95340857575841,1), 
  (1486503900,98496781308862,1), (1487694600,7460169642862,0), (1489225500,88585145950237,1), (1521664835,25571194237466,0), (1523706035,14689019308841,1), (1544337900,108566129347612,1), 
  (1552332600,55805171973487,0), (1555854935,931620904091,1), (1564239600,28205452951612,1), (1575296100,11584962815362,0), (1576777235,110080927295216,0), (1581369935,54068662361591,0), 
  (1583411135,43186487432966,1), (1588734000,65110220100862,0), (1607445000,75786155370862,1), (1608975900,30801646301362,1), (1613518835,40311263956841,0), (1620152735,99526309471466,1), 
  (1628537400,30498352685737,0), (1642315500,3966227190862,1), (1643846400,85091203498237,0), (1647708935,15671690623466,1), (1661487035,99853866576341,1), (1670672435,113938822085966,0), 
  (1675265135,57926557152341,0), (1684450535,72011512661966,1), (1689043235,15999247728341,0), (1690113600,42702887778487,0), (1696237200,114983822254237,1), (1702020600,15103168756612,0), 
  (1709965535,125148554119466,0), (1711546200,43467187689862,0), (1712006735,114266379190841,1), (1716599435,58254114257216,1), (1730377535,16326804833216,0), (1751299835,125476111224341,0), 
  (1755942300,11278443112,0), (1760485235,13451581357091,0), (1764787500,62380577560237,1), (1766318400,17396068490737,1), (1768189500,18463662017737,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 97197465336904, [
  (8164800,24443392820779,0), (16790135,89006229427172,1), (17350200,52940860944904,0), (38222735,5697539087297,1), (41334300,36271843830154,0), (42645335,106609390878047,0), 
  (50299835,67848466801172,0), (54091800,40821248064529,1), (63277200,69318716188654,0), (64077935,23300700538172,0), (65608835,116436104024297,1), (73483200,72958239576154,0), 
  (77055300,49010175686404,0), (78075900,24152230949779,1), (104611500,8393094681904,0), (107113235,35177678526047,1), (113066735,103115448426047,1), (114597635,70141366535297,0), 
  (119410200,89336094819904,0), (124002900,40530086193529,1), (128545835,77978473563047,1), (134499335,19806758086172,1), (142153835,107155319386172,0), (145945800,73576958552029,0), 
  (146966400,48719013815404,1), (148277435,101368477200047,1), (149808335,68394395309297,1), (160744500,28410473313154,0), (168349235,103418742041672,1), (177534635,31683736074047,1), 
  (179115300,85405409561404,1), (183708000,36599400935029,1), (189611735,93834663787922,0), (192893400,65096869059154,1), (197436335,107458613001797,0), (212575235,103661376934172,0), 
  (214836300,98143741417654,1), (220229735,64900452857297,1), (225042300,101783264805154,0), (226353335,59113610671172,0), (237799800,106332669039529,1), (246425135,61163875512797,0), 
  (254079635,22402951435922,0), (261783900,89663651924779,1), (265356000,65715588035029,0), (275342135,12818873182172,0), (283726800,122710524283279,1), (302898335,49832826033047,1), 
  (307710900,106041507168529,1), (321489000,85732966666279,1), (322970135,51883090874672,0), (329093735,46096248688547,1), (334246500,90282370900654,0), (359711735,17162037757922,1), 
  (364134335,118073889548672,1), (371788835,79312965471797,0), (372008700,53304813283654,0), (375580800,29356749393904,0), (399564900,12687732279154,0), (401046035,9628224345797,1), 
  (413343000,118488677153779,0), (422528400,20876659901029,1), (428602235,46642177196672,1), (434725835,40855335010547,0), (445491900,29065587522904,0), (455988335,31271256756797,1), 
  (459270000,8757047020654,0), (463862700,86060523771154,1), (476620200,90609928005529,0), (483714635,120670082898422,0), (489838235,114883240712297,0), (491369135,81909158821547,0), 
  (494991000,21495378876904,1), (505147235,37361392558547,0), (509789700,102438379014904,0), (511100735,105299162458547,1), (512631635,72325080567797,1), (527940635,120912717790922,1), 
  (534064235,115125875604797,1), (540918000,37873234120654,0), (554136035,117176140446422,1), (555716700,118816234258654,0), (561790535,78415216369547,1), (566383235,105602456074172,1), 
  (577659600,25753621240279,0), (595300235,57257453743547,1), (600623100,33942548862154,0), (601643700,9084604125529,0), (605215800,111246025612654,1), (630681035,107895355808297,1), 
  (644459135,63347589545297,0), (653474435,65337195663797,1), (660328200,30011863603654,0), (665891735,106148384582297,1), (671845235,47976669105422,0), (673376135,15002587214672,0), 
  (683291700,38200791225529,0), (684312300,13342846488904,0), (685623335,3428902842422,1), (688905000,90646323239404,0), (697069800,17892250723279,0), (713349635,92827728984047,0), 
  (716461200,50029242234904,0), (722535035,21092723016422,0), (728658635,15305880830297,0), (739424700,58218169856779,1), (742266635,44482726653422,0), (742996800,34270105967029,1), 
  (743967635,63893518053422,0), (753202800,37909629354529,0), (757575635,93070363876547,0), (761367600,91265042215279,1), (785351700,74596025100529,1), (788923800,50647961210779,1), 
  (791425535,50572862455172,1), (794537100,103093493224654,1), (798109200,79145429334904,0), (799080035,11811938378297,1), (811887300,58836888832654,1), (818811635,35201942015297,1), 
  (821072700,87334356956779,1), (822093300,62476412220154,0), (832589735,116763661129172,1), (834120635,83789579238422,0), (835871400,42167871717904,0), (857814300,75214744076404,1), 
  (881798400,58545726961654,1), (897057635,45331948777172,1), (900169200,115540663209904,1), (903011135,113269718677172,0), (903741300,91592599320154,0), (913947300,95232122707654,1), 
  (918320135,35747870523422,0), (922112100,22478050191529,1), (923132700,123729590831779,0), (926704800,99781526942029,0), (939922835,4824053474297,0), (955281600,34306501200904,1), 
  (972631800,116159382185779,1), (973602635,36051164139047,1), (977224500,67353373559404,0), (982837800,119798905573279,0), (1005801300,1878347818279,1), (1021060535,22730508540797,0), 
  (1034838635,104292227654672,0), (1037730335,112068675959297,0), (1041522300,14616679674529,1), (1048616735,59744461391672,0), (1050147635,26770379500922,1), (1060913700,46753671186154,1), 
  (1065506400,124057147936654,1), (1082856600,79800543544654,0), (1087449300,30994534918279,0), (1093012835,112371969574922,0), (1102248000,111937535056279,0), (1111433400,14325517803529,0), 
  (1125211500,120126462678154,0), (1126692635,17489594862797,0), (1135707935,19479200981297,1), (1137969000,124675866912529,1), (1140300635,46666440685922,1), (1143582300,51011913549529,0), 
  (1148175000,2205904923154,1), (1181805035,91517500564547,1), (1189289435,371703196922,1), (1189509300,67389768793279,1), (1195583135,46969734301547,0), (1197114035,13995652410797,1), 
  (1198474835,54746182606172,0), (1204598435,48959340420047,1), (1224500135,124734217347797,1), (1226250900,55270155912904,1), (1243601100,11013551520904,0), (1244571935,674996812547,1), 
  (1248193800,88317028271404,0), (1249214400,63459083534779,0), (1253757335,55049476221797,0), (1261411835,16288552144922,0), (1262992500,43150543032529,1), (1273659035,4714867772672,0), 
  (1281313535,92063429072672,0), (1285956000,51339470654404,1), (1303306200,7082866262404,0), (1322647835,84529615660547,0), (1324178735,51555533769797,1), (1342549535,34195007211422,0), 
  (1344640500,72266730132529,0), (1350033935,69158695220672,0), (1357858535,82782644434547,1), (1358418600,51958189630279,1), (1359219335,123533174629922,1), (1386995400,112592649266029,0), 
  (1390567500,88644585376279,1), (1399192835,75248831022422,1), (1405316435,69461988836297,0), (1422156335,85075544168672,0), (1428109835,26903828691797,1), (1435764335,114252389991797,0), 
  (1441087200,56216431993654,0), (1457196935,30943699651922,1), (1469664000,116850891629404,0), (1483392335,27207122307422,1), (1484923235,120342525793547,0), (1487014200,72594287237404,1), 
  (1488034800,47736342500779,0), (1492627500,125039819251279,1), (1497000335,56383968130547,0), (1498531235,23409886239797,1), (1500792300,52285746735154,0), (1503294035,102981999235172,0), 
  (1505385000,3479738108779,1), (1506185735,110758447539797,1), (1510778435,11836201867547,1), (1512309335,104971605353672,1), (1538554500,15308189118154,1), (1546719300,68663601978904,1), 
  (1556925300,72303125366404,1), (1559937335,17926337669297,1), (1566060935,12139495483172,0), (1579839035,93701214597047,1), (1581199835,8342259415547,1), (1592646300,85041457222654,0), 
  (1598259600,11377503859654,1), (1604163335,18168972561797,1), (1620202500,44424376218154,1), (1624795200,121727852968654,0), (1630358735,14432395217297,1), (1635001200,125367376356154,1), 
  (1644136835,95994114331172,1), (1645667735,63020032440422,1), (1647758700,3807295213654,0), (1653152135,97983720449672,1), (1653372000,56252827227529,0), (1657744835,125170960154297,1), 
  (1657964700,7446818601154,0), (1664038535,45659505882047,1), (1666129500,60802231461904,0), (1666930235,53435954186672,0), (1670722200,11996222835529,1), (1671742800,113247763475779,1), 
  (1673053835,47649112000547,0), (1684500300,117797167710154,1), (1703891700,23824673844904,1), (1707463800,125986095332029,1), (1708434635,98287014065297,0), (1714558235,92500171879172,0), 
  (1725834600,56871546203404,0), (1726805435,80926487506922,1), (1726855200,32013601466779,0), (1735990835,9191481539297,1), (1741944335,77129251439297,1), (1749598835,38368327362422,1), 
  (1753390800,16254465198904,0), (1757253335,125716888662422,0), (1759004100,68699997212779,0), (1762576200,44751933323029,1), (1768189500,97197465336904,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 52399474126892, [
  (8115035,35277920954131,1), (22963500,80241828041267,1), (34870500,75995717422517,1), (35671235,95548428251131,1), (38272500,56766902191892,1), (50179500,52520791573142,1), 
  (54042035,51655776197881,1), (61186235,20574246468631,0), (61236000,84609256106267,0), (65488500,29045865723767,1), (79557035,102791079792256,0), (80797500,5570939874392,0), 
  (84149735,28763174090506,1), (88452000,56888219638142,1), (103761000,33413293788767,0), (104561735,120115211116756,1), (111415500,84730573552517,0), (126724500,61255647703142,1), 
  (130076735,45141029334256,0), (137781000,93344112236267,0), (142033500,37780721853767,1), (145896035,84411486685381,1), (148447535,1248377281006,0), (164997000,65623075768142,0), 
  (180306000,42148149918767,1), (189781835,91654138226506,1), (199017000,125553894215642,1), (203269500,69990503833142,0), (214326000,102078968366267,1), (226523435,3868834120006,1), 
  (244894235,86085667443631,0), (246935435,95220871146256,0), (249486935,12057761741881,1), (252598500,106446396431267,0), (260253000,31654190818142,0), (263265035,42193015390381,1), 
  (265306235,51328219093006,0), (275562000,8179264968767,1), (283216500,59496544732517,1), (295413935,28435616985631,0), (298525500,36021618883142,0), (311233235,67706074336756,1), 
  (318087000,83092788028142,1), (318377435,36624544607506,0), (344452500,91706326711892,1), (347974835,106030255607131,0), (350526335,22867146202756,0), (356359500,87460216093142,1), 
  (359711735,920820176131,0), (359761500,68231400862517,1), (367416000,119548680626267,0), (370938335,114219183229006,0), (375531035,40191277527256,0), (379323000,115302570007517,0), 
  (382725000,96073754776892,1), (390379500,21281549163767,0), (401046035,91326581121631,0), (402286500,17035438545017,0), (405688500,123916108691267,0), (420997500,100441182841892,0), 
  (425250000,44877792459392,0), (430643435,34622806744381,0), (432904500,96195072223142,1), (433194935,77569182716881,1), (436306500,76966256992517,1), (437787635,3541277015131,0), 
  (448213500,72720146373767,0), (453606935,42811734366256,0), (463522500,49245220524392,1), (467385035,72946988014756,1), (478831500,25770294675017,0), (479121935,93947037960631,0), 
  (483714635,19919132258881,1), (501795000,53612648589392,1), (506678135,28108059880756,0), (509449500,104929928353142,1), (513312035,89324843258506,1), (520456235,58243313529256,1), 
  (531682835,45432191205256,1), (538827035,14350661476006,0), (543419735,66432241151131,0), (552605135,44485915124506,0), (559239035,105702698502256,1), (568424435,83756372475631,0), 
  (570685500,11030224955642,0), (574087500,117910895101892,0), (582202535,113891626124131,1), (584754035,30728516719756,1), (591387935,91945300097506,0), (604705500,70961043403142,1), 
  (620014500,47486117553767,1), (621495635,69052697990131,0), (628129535,4159995991006,1), (642978000,75328471468142,1), (667422635,85430553233881,0), (674056535,20537851234756,1), 
  (677848500,98924714763767,0), (681200735,115565806882381,0), (681250500,79695899533142,1), (692427335,102754684558381,0), (697020035,28726778856631,1), (700812000,657583301267,1), 
  (704214000,107538253447517,0), (731720435,57915756424381,1), (742947035,45104634100381,0), (747539735,97186213775506,0), (750141000,37113475899392,1), (759276635,118186263721381,0), 
  (765450000,13638550050017,1), (769702500,84184645044392,1), (773054735,22212031993006,0), (782240135,265705966381,0), (785011500,60709719195017,1), (803722500,18005978115017,0), 
  (805203635,8454633588256,1), (811837535,69671416966006,0), (818981735,38589887236756,0), (823574435,90671466911881,1), (826686000,45848332029392,1), (830938500,116394427023767,1), 
  (846247500,92919501174392,1), (853171835,33967692534631,1), (853902000,18127295561267,1), (857764535,86049272209756,0), (869211000,120761855088767,1), (869501435,107049322155631,1), 
  (884520000,97286929239392,1), (907483500,125129283153767,1), (908284235,28399221751756,1), (915138000,50337077540642,0), (915428435,123427177399381,0), (956812500,35475690375017,1), 
  (961065000,106021785369392,1), (961355435,13695547266256,1), (964467000,86792970138767,0), (1002739500,91160398203767,1), (1010394000,16368192590642,1), (1013916335,91290185887756,0), 
  (1018048500,67685472354392,0), (1018509035,17262280186006,1), (1025703000,119002752118142,1), (1044024035,68397583780381,1), (1048616735,120479163455506,0), (1052919000,91281715650017,1), 
  (1063975500,123370180183142,0), (1073621435,11693809403131,1), (1076172935,54640185375631,1), (1086939000,25103048720642,0), (1091191500,95649143715017,0), (1099136435,62829112997506,0), 
  (1102248000,1628122871267,0), (1112914535,92964366646006,1), (1114955735,102099570348631,0), (1121809500,48699292016267,1), (1125211500,29470476785642,1), (1128733835,6125338620256,1), 
  (1129464000,100016571780017,0), (1144773000,76541645930642,1), (1145063435,79206968241256,1), (1148175000,57312830700017,1), (1154248835,57260642214631,0), (1160882735,118477425592381,1), 
  (1163484000,33837904850642,0), (1175391000,29591794231892,0), (1181805035,117531149511631,1), (1190700000,6116868382517,1), (1195583135,21556917783256,0), (1206009000,108751427910017,0), 
  (1211402435,60827375134381,1), (1213663500,33959222296892,1), (1241510135,37934773027006,0), (1247683500,93890040744392,0), (1251936000,38326650361892,0), (1257329435,77205230378131,1), 
  (1259880935,120151606350631,0), (1271107535,107340484026631,1), (1273659035,24177374622256,0), (1275700235,33312578324881,0), (1278301500,46940189045642,0), (1282844435,2231048595631,0), 
  (1285956000,98257468809392,1), (1314993335,114583135567756,0), (1317034535,123718339270381,0), (1324228500,102624896874392,1), (1331883000,27832691261267,1), (1339537500,79149971025017,0), 
  (1342549535,48744157487881,0), (1362961535,13986709137256,0), (1365513035,56933085109756,0), (1366753500,51428934556892,1), (1370155500,32200119326267,1), (1390517735,74257216434256,1), 
  (1395110435,229310732506,1), (1400773500,111359753004392,1), (1408428000,36567547391267,0), (1412680500,107113642385642,1), (1418073935,8418238354381,1), (1420625435,51364614326881,0), 
  (1425218135,103446194002006,1), (1436444735,90635071678006,1), (1439046000,115727181069392,0), (1441037435,16607165976256,1), (1454815535,46742419624756,1), (1461959735,15660889895506,1), 
  (1469664000,68777329370642,1), (1471145135,119824049245756,1), (1477779035,54931347246631,0), (1484923235,23849817517381,0), (1489225500,115848498515642,1), (1496149835,11038695193381,1), 
  (1500282000,21827477671892,1), (1503294035,106066650841006,1), (1504534500,92373572666267,0), (1507886735,32038745139256,0), (1512189000,17581367053142,1), (1523706035,71309202490381,1), 
  (1527498000,120215926580642,1), (1532891435,49362876463756,0), (1546669535,79498130112256,0), (1549221035,122444506084756,1), (1550461500,21948795118142,0), (1555854935,57551804085631,1), 
  (1558116000,73266074881892,0), (1573425000,49791149032517,0), (1585962635,34659201978256,0), (1592596535,95875985356006,0), (1601781935,73929659329381,0), (1604043000,2841297333767,1), 
  (1607445000,109721967480017,0), (1608926135,42848129600131,1), (1615560035,104064912977881,0), (1622704235,72983383248631,0), (1627006500,30683651248142,1), (1634661000,82000931011892,1), 
  (1643116235,38225934898006,0), (1645667735,81172310870506,0), (1661026500,90614469695642,0), (1668681000,15822264082517,1), (1676335500,67139543846267,1), (1684450535,2522210466631,1), 
  (1699299000,94981897760642,1), (1714608000,71506971911267,1), (1722262500,122824251675017,0), (1729917000,48032046061892,0), (1746707135,91981695331381,0), (1753341035,27088993332256,0), 
  (1760535000,1082194363142,1), (1768189500,52399474126892,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 1584842744885201, [
  (19511735,1181088238101718,0), (58174200,1447487132240951,1), (78026135,1629453255952468,0), (110224800,1211755202432576,1), (116688600,1434700273406201,1), (122472000,1408507836760826,1), 
  (147306600,1926581859226826,0), (182127335,1978410758345968,0), (187910735,1997797286256718,0), (192893400,1467904858444826,0), (206281535,293845226696968,0), (206621735,421095096068593,1), 
  (208542600,766483779461201,0), (217728000,1985978880910826,1), (275562000,1724054514457076,1), (300396600,98267285516201,1), (304599335,623416201179718,0), (321829200,1514515021294076,0), 
  (344062535,377372288440093,1), (347464535,1649870982156343,0), (359711735,1943143776721093,1), (373539600,1154214337676201,0), (380804135,1257190672134343,0), (399515135,1824349733353093,0), 
  (434775600,2137977509317451,1), (463812935,148240027707718,1), (484905335,1606148174527843,0), (503276135,2046057366374968,1), (521987135,469355176186843,0), (525048935,1614604000531468,1), 
  (526629600,1469761015372451,0), (533093400,1692706086346076,1), (557247600,1961642601193076,0), (561450335,223311263447218,1), (564512135,1368560087791843,0), (569494800,14533984114451,1), 
  (589006535,1955105676921343,0), (600112800,506415569935076,1), (604655735,1377015913795468,1), (615762000,1948855742358326,1), (624947400,1024489592401076,0), (625748135,691062809208718,1), 
  (662829935,1698131062274593,0), (668613335,1717517590185343,0), (681200735,2138040254121718,1), (698430600,61144146963701,0), (701152200,1057694177439701,0), (705695135,580724591844343,0), 
  (708756935,1725973416188968,1), (713399400,1254446811767951,0), (729048600,553025732784326,0), (734832000,526833296138951,0), (745158335,334680679104718,1), (750481200,1969273468562201,1), 
  (753202800,821962247631326,0), (756264600,1943081031916826,1), (759666600,1044907318604951,1), (763529135,774589870951843,1), (765450000,1018714881959576,1), (766931135,2047088564668093,0), 
  (769992935,1048476137605843,0), (809456135,802432224866218,0), (835871400,1078111903643576,0), (846537935,1809500477932093,1), (851520600,376690824659951,1), (864908735,105548418372343,0), 
  (878736600,1766746123792451,1), (882138600,868572410480576,1), (910835735,133390772286718,0), (946436400,829593115000451,1), (947237135,885959286609343,0), (1030245935,1920869893589593,1), 
  (1068908400,653258206876076,1), (1069709135,1674825980849968,0), (1106450735,410783113137343,0), (1130945135,997328702266843,1), (1164965135,859148130988093,0), (1171088735,1005784528270468,1), 
  (1212472800,1768602280720076,0), (1232324735,328287249687343,1), (1253417135,1786195396507468,1), (1285956000,805256835282701,0), (1304326800,1100385786775076,0), (1311931535,90699162951343,1), 
  (1319976000,398964707791451,0), (1325759400,372772271146076,1), (1341408600,1815212443569326,1), (1344130200,667901222638451,0), (1345611335,1969129973707843,1), (1363982135,265177914148093,0), 
  (1386995400,1356535442787326,0), (1388136335,724473633905968,0), (1396180800,432169292830076,0), (1399242600,1553288077115576,0), (1406847335,1291632695124718,0), (1409909135,293020268062468,0), 
  (1412630735,1311019223035468,1), (1427939735,605679590537968,1), (1433262600,1146995949624326,0), (1452774335,1319475049039093,1), (1473066000,714511385487701,1), (1473866735,633521944452343,1), 
  (1485313200,911264019815951,1), (1491096600,885071583170576,1), (1494498600,2130759121265576,1), (1497560400,1108016654144201,1), (1503684000,1206392971308326,0), (1525116600,478779455679326,1), 
  (1553473535,395933857716343,0), (1586352600,1462542627320576,0), (1589414400,439800160199201,1), (1590555335,1403002110782218,1), (1607785200,734929111691576,0), (1620032400,931681746019826,1), 
  (1633080335,158345770980343,1), (1633420535,285595640351968,0), (1641465000,204068230390826,1), (1670162135,1165414024046218,0), (1734119735,1505915700436093,0), (1742504400,755346837895451,1), 
  (1770861335,241872832723468,0), (1774263335,1514371526439718,1), (1795355735,828418421852968,1), (1829375735,690237850574218,1), (1850468135,4284745987468,1), (1855450800,1378809325918826,1), 
  (1874962535,590830335116968,0), (1890611735,12740571991093,0), (1907501400,1143077396110451,0), (1911704135,1470648718811218,0), (1916686800,218711246153201,1), (1928934000,415463880481451,1), 
  (1938119400,1634958981931076,1), (1947304800,710592831973826,1), (1948785935,333855720470218,1), (1954569335,353242248380968,0), (1967156735,773764912317343,0), (1980984600,179731950673076,1), 
  (1984386600,1425419488768076,1), (1994712935,361698074384593,0), (2015805335,1819606221204718,1), (2020788000,1891108637943326,1), (2029973400,966742487986076,0), (2034176135,115654161644968,0), 
  (2049485135,1554175780554343,1), (2070917735,995472545339218,0), (2071257935,1122722414710843,0), (2121827400,298525994041076,1), (2132493935,445225136127718,1), (2150864735,885134327974843,1), 
  (2168094600,88986500878076,0), (2173878000,62794064232701,0), (2204496000,554675650053326,0), (2207557800,1675794434338826,1), (2217884135,227023577302468,1), (2223207000,974373355355201,0), 
  (2238175800,23814768752576,0), (2250763200,345136156890326,1), (2263010400,541888791218576,0), (2269934735,401502328499218,1), (2336493600,1722404597188076,1), (2354864400,2017533548680451,0), 
  (2360647800,1991341112035076,0), (2367111600,70424931601826,0), (2397729600,562306517422451,0), (2410777535,1630278214586968,1), (2416901135,1776914611869343,0), (2450921135,1638734040590593,0), 
  (2457044735,1785370437872968,1), (2458965600,1546069689063701,1), (2468151000,621703539106451,0), (2490384335,1392690127850968,0), (2493786335,521327570160343,1), (2519861400,261402855488576,1), 
  (2550479400,753284441309201,1), (2550819600,877853195118701,0), (2570331335,1282351910486593,0), (2571912000,25670925680201,1), (2597887535,870285072553843,0), (2623962600,1933800247278701,1), 
  (2631567335,604854631903468,1), (2634629135,1750103456248093,0), (2642333400,85067947364201,1), (2652999935,46151396688343,1), (2663766000,1501315683142076,1), (2672951400,576949533184826,1), 
  (2674092335,1504059543508468,1), (2679415200,799894604158451,0), (2714235935,1512515369512093,0), (2732266535,1825174691987593,0), (2735328335,826562264925343,0), (2738730335,2099060958641593,0), 
  (2753699135,1266471456772468,1), (2759822735,1413107854054843,1), (2772410135,1833630517991218,1), (2777052600,105485673568076,1), (2814935135,588974178189343,0), (2815275335,716224047560968,0), 
  (2816856000,1816862360838326,1), (2841350400,66506378087951,0), (2876171135,2055338151013093,0), (2876511335,38726768977843,1), (2881153800,1777883065358201,0), (2893741200,2099204453495951,1), 
  (2902586400,1050269549729201,0), (2905988400,152095836417326,1), (2911771800,125903399771951,1), (2913252935,918545152672093,0), (2918235600,348848470745576,0), (2927421000,1568343572195201,1), 
  (2931623735,1358454344519218,1), (2933204400,1542151135549826,0), (2951575200,1837280087042201,0), (2956118135,1944999933648718,0), (2959179935,946387506586468,1), (2963822400,2034032721370451,0), 
  (2974488935,241047874088968,1), (2979471600,1332611642386826,1), (2980272335,260434401999718,1), (2994440400,382053055784201,1), (2995581335,1698956020909093,1), (2997842400,1627740593879201,1), 
  (2998643135,700343593846843,0), (3000904200,604998126757826,0), (3003625800,1601548157233826,1), (3010089600,1824493228207451,1), (3013952135,2138865212756218,0), (3017354135,1267502655065593,1), 
  (3028460400,2119622179699826,0), (3034243800,2093429743054451,1), (3040707600,172513562621201,1), (3075188135,1461367934173093,1), (3080511000,1883890249891451,0), (3111129000,231910584305201,1), 
  (3132561600,1648158320083076,0), (3136424135,783870655589968,1), (3160918535,1370416244719468,0), (3182351135,811713009504343,0), (3184612200,1412426390274701,0), (3213309335,1672144865287843,1), 
  (3214890000,1779739222285826,0), (3234401735,986191760701093,0), (3253112735,1553350821919843,1), (3280668935,1141283983987093,1), (3320132135,895240071247468,1), (3328176600,383909212711826,0), 
  (3335781335,317150308121593,0), (3337362000,1603404314161451,0), (3375244535,71106395381968,1), (3381368135,217742792664343,1), (3397017335,1783514280945343,1), (3420030600,1859553970173701,0), 
  (3450648600,207574304587451,0), (3458253335,1106017002362218,0), (3459834000,1427069406037076,0), (3498056735,987222958994218,1), (3509163000,194787445752701,1), (3518348400,1414282547202326,0), 
  (3519489335,428519723779093,0), (3536379000,1584842744885201,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (25975535,1355985813470243,0), (28356935,608160811295993,1), (38222735,266421696954368,0), (50469935,1320718831845368,0), (52851335,572893829671118,1), (65098535,1627190964562118,1), 
  (81087935,1812600417665993,1), (87211535,195887733704618,0), (93335135,723036301150118,1), (107963735,1029508433866868,0), (120210935,2083805568757868,0), (154571135,1706799472791368,1), 
  (160694735,90086788829993,1), (172941935,1144383923720993,0), (179065535,1671532491166493,0), (185189135,54819807205118,1), (203559935,1636265509541618,1), (209683535,19552825580243,1), 
  (248806535,290757976672118,1), (261053735,1345055111563118,1), (267177335,1872203679008618,1), (283166735,2057613132112493,0), (289290335,440900448151118,0), (291671735,1836936697383743,0), 
  (359711735,71525219553743,1), (371958935,1125822354444743,0), (374340335,377997352270493,1), (408700535,991256303993,0), (417205535,1924176072982118,0), (429452735,834611956466243,0), 
  (433194935,2109585526085993,1), (441699935,1888909091357243,0), (445442135,1020021409570118,1), (447823535,272196407395868,1), (463812935,457605860499743,1), (476060135,1511902995390743,1), 
  (478441535,764077993216493,1), (482183735,2039051562836243,0), (494430935,949487446320368,1), (525048935,1441369032140993,0), (531172535,1968517599586493,0), (539677535,1747841164857743,1), 
  (558048335,1185425615787368,0), (564171935,1712574183232868,0), (598532135,1335568087266368,0), (631531535,1079624670912743,0), (635273735,210736989125618,0), (992823935,23471379094118,1), 
  (998947535,550619946539618,0), (1011194735,1604917081430618,0), (1051678535,1755059552909618,1), (1060183535,1534383118180868,0), (1084677935,1499116136555993,0), (1090801535,2026264704001493,1), 
  (1094543735,1157377022214368,1), (1115295935,1990997722376618,1), (1119038135,1122110040589493,0), (1121419535,374285038415243,1), (1125161735,1649258608034993,0), (1143532535,1086843058964618,0), 
  (1149656135,1613991626410118,1), (1213273535,1849929795877118,1), (1231644335,1287514246806743,1), (1237767935,1814662814252243,1), (1241510135,945775132465118,0), (1256138735,1252247265181868,1), 
  (1259880935,383359583394743,0), (1272128135,1437656718285743,0), (1633420535,381503426467118,0), (1645667735,1435800561358118,0), (1660296335,1742272694074868,0), (1715408735,55026046863743,0), 
  (1733779535,1636471749200243,1), (1758273935,1601204767575368,1), (1764397535,2128353335020868,1), (1780386935,169901536717868,0), (1825633535,968255255255243,1), (1850127935,932988273630368,1), 
  (1868498735,370572724559993,1), (1884488135,555982177663868,1), (1896735335,1610279312554868,0), (1899116735,862454310380618,1), (1902858935,2137427880000368,1), (1917487535,300038761310243,0), 
  (2276398535,2135571723072743,0), (2288645735,1046007606556868,1), (2297150735,825331171828118,1), (2315521535,262915622757743,1), (2343758135,1502622210752618,0), (2346139535,754797208578368,1), 
  (2374376135,1994503796573243,0), (2376757535,1246678794398993,0), (2380499735,377791112611868,0), (2392746935,1432088247502868,0), (2395128335,684263245328618,1), (2401251935,1211411812774118,0), 
  (2429488535,307257149362118,0), (2453982935,271990167737243,1), (2468611535,578462300453993,0), (2493105935,543195318829118,1), (2499229535,1070343886274618,1), (2517600335,507928337204243,0), 
  (2523723935,1035076904649743,1), (2527466135,166189222862618,0), (2533589735,693337790308118,0), (2539713335,1220486357753618,1), (2542094735,472661355579368,0), (2564207735,1185219376128743,0), 
  (2931623735,656214651755618,0), (2940128735,435538217026868,0), (2958499535,2016983919363368,1), (2974488935,58532121060368,1), (2980612535,585680688505868,1), (2986736135,1112829255951368,1), 
  (3005106935,550413706880993,1), (3013611935,329737272152243,1), (3023477735,2131859409217493,0), (3050353535,1348767425418368,1), (3072466535,2061325445967743,1), (3078590135,444612762006368,1), 
  (3096960935,2026058464342868,0), (3103084535,409345780381493,0), (3111589535,188669345652743,0), (3142207535,680550931473368,0), (3160578335,118135382402993,0), (3170444135,1920257519468243,1), 
  (3176567735,303544835506868,1), (3182691335,830693402952368,1), (3188814935,1357841970397868,0), (3203443535,1664314103114618,1), (3536379000,1,1)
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

private def list22_0 : List ℕ := [111022, 114802, 115537, 126142, 128767, 132547, 133702, 136327, 137482, 138217, 143152, 146932, 147667, 148822, 152602, 162052, 163942, 166567, 172237, 174127, 184732, 194917, 196072, 306427, 308317, 312097, 324592, 327217, 334777, 336667, 337822, 344227, 345382, 346117, 347272, 352942, 354832, 374467, 380137, 382027]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,11),(3,0,78),(14,0,138),(4,0,178),(12,0,143),(16,0,50),(11,0,4),(5,0,221),(6,0,214),(7,0,149),(8,0,154),(17,0,54),(18,0,49),(9,0,216),(10,0,206),(13,0,75),(15,0,195),(19,0,21),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,5),(3,44,43),(14,24,183),(4,179,155),(12,139,46),(16,123,186),(11,48,54),(5,229,201),(6,206,187),(7,176,86),(8,44,203),(17,57,109),(18,50,104),(9,161,129),(10,78,49),(13,190,15),(15,123,73),(19,200,240),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,37,64),(14,120,97),(4,93,72),(12,3,150),(16,188,241),(11,144,155),(5,79,55),(6,92,59),(7,88,5),(8,178,80),(17,152,200),(18,71,122),(9,126,103),(10,198,173),(13,67,149),(15,139,111),(19,224,249),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,10,13),(14,102,124),(4,67,85),(12,80,12),(16,22,75),(11,184,221),(5,119,138),(6,52,74),(7,232,160),(8,180,99),(17,205,21),(18,201,11),(9,93,109),(10,65,82),(13,11,101),(15,212,241),(19,56,77),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,65,57),(14,30,66),(4,73,103),(12,136,59),(16,134,204),(11,47,93),(5,207,238),(6,162,195),(7,235,167),(8,83,24),(17,209,27),(18,123,176),(9,134,169),(10,95,129),(13,116,197),(15,35,85),(19,161,193),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,27,20),(14,57,106),(4,32,77),(12,35,198),(16,20,79),(11,94,147),(5,169,219),(6,112,160),(7,170,110),(8,138,61),(17,15,79),(18,170,235),(9,21,76),(10,176,225),(13,48,143),(15,151,226),(19,117,146),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,16,20),(14,155,26),(4,215,38),(12,126,55),(16,36,98),(11,19,75),(5,43,96),(6,203,253),(7,108,37),(8,31,210),(17,68,128),(18,56,118),(9,128,182),(10,223,17),(13,146,241),(15,193,4),(19,205,247),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,70,64),(14,82,149),(4,1,53),(12,169,117),(16,147,221),(11,140,196),(5,133,199),(6,53,122),(7,114,41),(8,179,117),(17,69,133),(18,224,32),(9,176,232),(10,3,70),(13,246,88),(15,11,115),(19,70,92),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,59,64),(14,184,72),(4,175,13),(12,29,197),(16,166,233),(11,66,131),(5,5,78),(6,157,218),(7,38,228),(8,67,16),(17,125,181),(18,107,167),(9,15,94),(10,50,115),(13,87,183),(15,49,146),(19,154,184),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,52,6),(14,93,170),(4,89,151),(12,128,69),(16,222,31),(11,163,229),(5,114,183),(6,24,103),(7,202,142),(8,208,148),(17,216,40),(18,125,183),(9,241,65),(10,171,244),(13,211,56),(15,70,184),(19,164,197),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,15),(3,2,50),(14,34,136),(4,9,90),(12,118,66),(16,109,178),(11,136,212),(5,211,44),(6,75,169),(7,67,17),(8,144,82),(17,75,140),(18,59,126),(9,235,84),(10,43,136),(13,250,98),(15,223,108),(19,212,251),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,46,13),(14,64,181),(4,193,65),(12,24,203),(16,248,55),(11,180,11),(5,174,23),(6,16,136),(7,7,207),(8,186,141),(17,127,189),(18,109,171),(9,135,236),(10,124,232),(13,189,38),(15,82,247),(19,157,189),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,39,36),(14,157,94),(4,110,204),(12,122,73),(16,48,112),(11,18,109),(5,21,134),(6,159,4),(7,164,120),(8,66,30),(17,222,48),(18,127,188),(9,106,212),(10,248,99),(13,65,167),(15,109,17),(19,165,201),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,26,36),(14,76,14),(4,63,163),(12,200,161),(16,53,118),(11,202,39),(5,157,11),(6,250,117),(7,92,43),(8,211,168),(17,32,94),(18,9,81),(9,203,70),(10,33,152),(13,161,10),(15,138,58),(19,6,39),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,11),(3,69,78),(14,99,61),(4,23,144),(12,113,72),(16,195,8),(11,254,96),(5,120,247),(6,201,77),(7,30,236),(8,11,218),(17,82,149),(18,60,131),(9,98,228),(10,114,249),(13,104,203),(15,258,200),(19,216,254),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,55,28),(14,164,167),(4,45,192),(12,107,77),(16,13,85),(11,108,238),(5,25,202),(6,67,236),(7,237,214),(8,122,90),(17,88,158),(18,65,134),(9,208,132),(10,190,106),(13,201,64),(15,31,38),(19,220,259),(20,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,15),(3,38,50),(14,179,4),(4,138,71),(12,51,33),(16,74,151),(11,132,6),(5,6,185),(6,40,219),(7,80,56),(8,150,119),(17,240,64),(18,211,36),(9,29,206),(10,100,23),(13,176,34),(15,101,114),(19,67,96),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,10,13),(14,102,124),(4,143,85),(12,110,90),(16,200,25),(11,253,124),(5,99,32),(6,148,87),(7,83,66),(8,51,37),(17,242,66),(18,130,203),(9,83,9),(10,140,77),(13,21,140),(15,175,205),(19,170,223),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,11),(3,35,78),(14,141,6),(4,194,159),(12,189,177),(16,137,229),(11,63,210),(5,41,254),(6,69,25),(7,119,102),(8,121,102),(17,190,26),(18,85,156),(9,48,250),(10,133,89),(13,186,49),(15,100,158),(19,239,11),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,16,20),(14,155,26),(4,66,38),(12,152,142),(16,218,44),(11,86,240),(5,22,245),(6,41,9),(7,211,196),(8,149,136),(17,93,171),(18,234,62),(9,117,90),(10,46,10),(13,157,24),(15,145,231),(19,73,115),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,15),(3,71,50),(14,137,58),(4,43,51),(12,224,5),(16,49,127),(11,127,52),(5,68,80),(6,8,19),(7,101,107),(8,156,159),(17,151,236),(18,119,199),(9,85,95),(10,167,175),(13,103,227),(15,217,117),(19,163,215),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,51,20),(14,112,81),(4,191,18),(12,91,109),(16,182,16),(11,81,26),(5,84,136),(6,10,66),(7,223,238),(8,155,172),(17,8,99),(18,133,226),(9,168,215),(10,102,164),(13,80,213),(15,21,235),(19,176,238),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,40,20),(14,29,2),(4,150,203),(12,172,187),(16,198,30),(11,9,213),(5,214,14),(6,115,174),(7,157,171),(8,39,56),(17,61,148),(18,20,111),(9,5,73),(10,150,208),(13,175,55),(15,54,18),(19,15,69),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,67,28),(14,139,63),(4,86,100),(12,61,217),(16,39,177),(11,169,117),(5,31,46),(6,257,15),(7,173,97),(8,25,188),(17,183,78),(18,12,146),(9,183,191),(10,61,76),(13,96,51),(15,122,6),(19,106,172),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,15),(3,48,50),(14,151,83),(4,176,197),(12,19,174),(16,102,250),(11,187,145),(5,10,35),(6,227,252),(7,23,188),(8,40,215),(17,89,224),(18,158,53),(9,247,16),(10,227,250),(13,63,25),(15,183,78),(19,209,23),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,10,13),(14,178,124),(4,143,171),(12,155,90),(16,236,117),(11,237,194),(5,235,13),(6,186,215),(7,206,135),(8,79,23),(17,141,38),(18,213,106),(9,149,186),(10,55,87),(13,5,218),(15,37,218),(19,156,242),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,47,64),(14,169,176),(4,208,64),(12,180,141),(16,129,38),(11,45,33),(5,252,92),(6,126,209),(7,185,136),(8,108,57),(17,98,250),(18,247,142),(9,184,13),(10,84,174),(13,173,145),(15,167,173),(19,94,168),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,21,28),(14,96,113),(4,214,81),(12,8,184),(16,4,150),(11,166,164),(5,89,188),(6,225,76),(7,189,143),(8,28,222),(17,101,254),(18,164,70),(9,222,74),(10,120,220),(13,19,247),(15,249,13),(19,218,28),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,26,36),(14,147,14),(4,139,29),(12,44,11),(16,14,171),(11,259,12),(5,15,152),(6,129,254),(7,61,25),(8,107,69),(17,199,111),(18,18,169),(9,6,145),(10,21,163),(13,156,135),(15,221,39),(19,111,187),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,8,57),(14,160,35),(4,8,133),(12,1,188),(16,76,240),(11,21,42),(5,249,141),(6,100,233),(7,158,126),(8,140,94),(17,108,11),(18,166,77),(9,88,221),(10,195,79),(13,127,109),(15,24,116),(19,226,35),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,76,57),(14,77,142),(4,185,95),(12,87,48),(16,95,254),(11,205,233),(5,130,18),(6,197,91),(7,82,46),(8,32,236),(17,155,63),(18,51,204),(9,189,81),(10,242,131),(13,214,196),(15,61,147),(19,52,124),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,12,64),(14,28,121),(4,154,83),(12,40,16),(16,92,1),(11,114,152),(5,178,101),(6,248,170),(7,28,3),(8,229,206),(17,204,124),(18,21,174),(9,123,44),(10,98,13),(13,4,245),(15,257,131),(19,114,191),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,1,64),(14,128,43),(4,119,47),(12,131,105),(16,104,12),(11,40,79),(5,61,236),(6,96,13),(7,210,177),(8,114,89),(17,14,168),(18,148,66),(9,223,152),(10,147,73),(13,100,85),(15,33,178),(19,203,26),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,75,6),(14,40,145),(4,22,183),(12,220,196),(16,158,61),(11,137,179),(5,166,87),(6,220,150),(7,124,90),(8,9,228),(17,114,23),(18,168,83),(9,197,122),(10,11,194),(13,224,210),(15,57,204),(19,231,42),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,62,6),(14,140,68),(4,205,147),(12,78,52),(16,172,73),(11,65,112),(5,37,228),(6,63,249),(7,44,29),(8,145,115),(17,163,74),(18,55,214),(9,50,227),(10,60,247),(13,72,53),(15,102,248),(19,59,128),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,1),(3,7,72),(14,182,130),(4,39,4),(12,165,156),(16,114,28),(11,134,193),(5,239,196),(6,239,199),(7,74,60),(8,212,197),(17,122,35),(18,5,165),(9,7,217),(10,54,7),(13,230,221),(15,9,201),(19,104,182),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,68,13),(14,8,152),(4,132,99),(12,124,112),(16,184,97),(11,157,217),(5,224,182),(6,211,184),(7,168,159),(8,231,223),(17,20,180),(18,151,73),(9,89,53),(10,219,182),(13,198,193),(15,69,12),(19,207,30),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,34,13),(14,52,98),(4,79,121),(12,201,215),(16,132,57),(11,224,76),(5,147,189),(6,93,137),(7,8,21),(8,95,111),(17,136,56),(18,173,101),(9,23,78),(10,238,20),(13,31,39),(15,160,232),(19,235,62),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,11),(3,58,78),(14,88,163),(4,135,189),(12,60,85),(16,82,9),(11,37,167),(5,93,164),(6,3,81),(7,31,49),(8,173,193),(17,87,10),(18,128,52),(9,244,67),(10,229,42),(13,195,204),(15,75,188),(19,18,109),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,40,20),(14,101,2),(4,5,69),(12,17,39),(16,145,70),(11,59,190),(5,74,155),(6,232,57),(7,129,150),(8,194,220),(17,239,161),(18,28,202),(9,72,148),(10,144,217),(13,165,182),(15,135,256),(19,120,219),(20,0,64),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [383182, 387697, 388852, 392632, 504142, 507922, 512437, 529447, 535117, 542677, 544567, 549502, 563467, 571027, 576697, 581632, 585412, 586147, 587302, 591817, 702592, 706372, 708997, 714667, 723382, 724117, 732832, 733567, 734722, 738502, 739237, 741127, 749842, 757402, 761917, 769477, 771367, 777037, 778927, 780082]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,27,20),(14,18,106),(4,182,27),(12,104,133),(16,162,84),(11,246,122),(5,206,29),(6,84,166),(7,50,77),(8,74,101),(17,44,210),(18,160,92),(9,174,245),(10,186,12),(13,8,22),(15,174,41),(19,225,49),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,62,6),(14,140,68),(4,58,147),(12,108,140),(16,100,24),(11,128,14),(5,17,122),(6,164,258),(7,154,179),(8,18,48),(17,187,123),(18,233,153),(9,37,138),(10,137,237),(13,78,97),(15,53,207),(19,171,9),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,52,6),(14,59,170),(4,14,111),(12,186,219),(16,108,40),(11,55,201),(5,154,251),(6,255,113),(7,78,122),(8,158,184),(17,243,167),(18,114,40),(9,139,237),(10,180,28),(13,172,188),(15,98,254),(19,10,100),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,15),(3,14,50),(14,84,31),(4,200,82),(12,98,138),(16,245,170),(11,103,3),(5,113,237),(6,204,70),(7,20,52),(8,199,233),(17,49,220),(18,163,95),(9,24,156),(10,6,128),(13,118,134),(15,208,133),(19,230,61),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,31,57),(14,107,10),(4,96,162),(12,71,21),(16,99,71),(11,186,90),(5,69,146),(6,200,20),(7,219,165),(8,60,13),(17,217,196),(18,39,23),(9,51,124),(10,214,40),(13,129,219),(15,51,170),(19,138,3),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,74,20),(14,134,55),(4,56,140),(12,204,160),(16,231,216),(11,235,146),(5,27,126),(6,144,238),(7,157,104),(8,104,56),(17,28,4),(18,94,78),(9,190,32),(10,41,139),(13,66,164),(15,168,52),(19,82,211),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,29,6),(14,73,12),(4,153,26),(12,208,166),(16,160,140),(11,120,35),(5,104,218),(6,222,89),(7,6,209),(8,42,240),(17,173,159),(18,154,138),(9,62,175),(10,246,101),(13,139,243),(15,50,219),(19,54,166),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,5),(3,19,43),(14,5,21),(4,97,33),(12,14,221),(16,255,249),(11,68,27),(5,191,124),(6,244,182),(7,79,59),(8,3,226),(17,45,36),(18,14,4),(9,205,144),(10,224,159),(13,125,234),(15,59,88),(19,210,75),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,45,28),(14,42,87),(4,149,114),(12,106,93),(16,199,196),(11,138,113),(5,139,94),(6,173,127),(7,117,95),(8,63,52),(17,244,241),(18,215,207),(9,180,133),(10,216,172),(13,30,154),(15,237,40),(19,5,125),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,49,36),(14,95,173),(4,76,61),(12,147,145),(16,212,210),(11,231,218),(5,66,53),(6,61,48),(7,229,226),(8,165,161),(17,97,96),(18,69,68),(9,213,201),(10,126,107),(13,163,35),(15,211,64),(19,159,27),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,31,57),(14,107,10),(4,166,162),(12,100,97),(16,21,19),(11,256,251),(5,47,38),(6,36,30),(7,72,70),(8,183,182),(17,253,252),(18,217,216),(9,38,28),(10,34,29),(13,137,7),(15,7,132),(19,7,130),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,61,20),(14,51,158),(4,88,104),(12,92,95),(16,167,168),(11,227,239),(5,143,161),(6,86,101),(7,184,190),(8,118,126),(17,103,105),(18,145,147),(9,26,52),(10,166,178),(13,170,42),(15,163,60),(19,50,173),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,3,36),(14,54,41),(4,202,46),(12,88,111),(16,175,189),(11,225,8),(5,123,198),(6,28,111),(7,1,24),(8,170,191),(17,13,22),(18,223,231),(9,1,87),(10,184,4),(13,94,228),(15,77,66),(19,13,144),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,5),(3,9,43),(14,104,127),(4,130,2),(12,132,159),(16,193,202),(11,61,123),(5,49,158),(6,188,33),(7,121,153),(8,15,46),(17,121,130),(18,76,89),(9,54,160),(10,88,197),(13,220,121),(15,55,92),(19,162,44),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,33,28),(14,143,7),(4,181,74),(12,211,27),(16,125,141),(11,130,204),(5,246,125),(6,109,228),(7,144,183),(8,73,120),(17,73,86),(18,24,37),(9,11,146),(10,83,213),(13,136,27),(15,234,44),(19,233,97),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,1),(3,63,72),(14,86,156),(4,105,10),(12,202,26),(16,27,47),(11,106,191),(5,88,241),(6,154,43),(7,14,55),(8,21,59),(17,172,186),(18,205,225),(9,2,164),(10,210,105),(13,168,70),(15,126,228),(19,4,140),(20,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,26,36),(14,110,14),(4,63,210),(12,116,161),(16,156,174),(11,154,243),(5,54,223),(6,99,5),(7,191,4),(8,58,110),(17,223,248),(18,9,26),(9,162,70),(10,33,202),(13,114,10),(15,243,118),(19,213,84),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,18,57),(14,22,116),(4,198,128),(12,206,31),(16,219,234),(11,248,85),(5,162,73),(6,226,143),(7,109,162),(8,195,4),(17,80,95),(18,25,42),(9,130,47),(10,161,74),(13,242,142),(15,2,134),(19,234,102),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,8,57),(14,122,35),(4,156,87),(12,64,121),(16,226,247),(11,175,15),(5,33,212),(6,71,245),(7,36,91),(8,76,143),(17,129,145),(18,155,175),(9,226,154),(10,204,125),(13,79,233),(15,47,186),(19,63,192),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,5),(3,44,43),(14,65,183),(4,28,201),(12,67,130),(16,154,179),(11,57,171),(5,109,40),(6,155,95),(7,134,195),(8,20,71),(17,37,55),(18,228,246),(9,96,31),(10,151,86),(13,152,52),(15,189,97),(19,16,155),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,67,28),(14,175,63),(4,12,146),(12,173,148),(16,217,32),(11,50,159),(5,208,103),(6,11,167),(7,172,141),(8,241,213),(17,110,178),(18,90,152),(9,141,30),(10,241,135),(13,33,14),(15,1,103),(19,180,90),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,1),(3,30,72),(14,16,103),(4,196,123),(12,83,50),(16,87,165),(11,95,211),(5,170,81),(6,210,130),(7,116,76),(8,43,19),(17,157,230),(18,135,208),(9,27,194),(10,67,230),(13,225,209),(15,124,239),(19,132,45),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,3,36),(14,125,41),(4,202,137),(12,137,111),(16,215,35),(11,209,77),(5,253,176),(6,65,240),(7,118,84),(8,201,177),(17,160,238),(18,54,129),(9,80,246),(10,97,18),(13,74,59),(15,202,79),(19,257,160),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,27,20),(14,166,106),(4,32,209),(12,216,198),(16,152,238),(11,22,168),(5,203,150),(6,242,192),(7,140,127),(8,27,7),(17,119,191),(18,3,87),(9,45,238),(10,91,37),(13,238,226),(15,121,34),(19,46,227),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,21,28),(14,133,113),(4,141,126),(12,120,115),(16,181,10),(11,44,203),(5,258,244),(6,229,213),(7,187,182),(8,6,239),(17,25,104),(18,241,75),(9,187,171),(10,47,22),(13,208,207),(15,128,105),(19,36,208),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,15),(3,14,50),(14,45,31),(4,52,40),(12,210,207),(16,237,60),(11,142,46),(5,112,98),(6,118,98),(7,103,96),(8,137,133),(17,126,198),(18,6,93),(9,163,143),(10,169,153),(13,92,86),(15,153,129),(19,51,232),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,8,57),(14,13,35),(4,156,173),(12,114,121),(16,6,89),(11,161,83),(5,172,193),(6,110,134),(7,156,161),(8,112,124),(17,34,118),(18,242,82),(9,46,68),(10,116,142),(13,60,68),(15,165,198),(19,38,217),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,11),(3,0,78),(14,109,138),(4,68,92),(12,205,212),(16,54,139),(11,257,181),(5,20,45),(6,231,1),(7,63,73),(8,5,14),(17,131,214),(18,10,96),(9,12,40),(10,243,8),(13,191,194),(15,192,227),(19,57,236),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,11),(3,69,78),(14,25,61),(4,23,54),(12,62,72),(16,65,157),(11,182,115),(5,156,180),(6,83,114),(7,0,9),(8,142,154),(17,179,16),(18,137,232),(9,116,150),(10,30,63),(13,32,37),(15,224,5),(19,142,66),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,5),(3,32,43),(14,53,100),(4,211,24),(12,195,209),(16,206,45),(11,228,170),(5,116,165),(6,21,73),(7,176,193),(8,185,203),(17,228,72),(18,191,30),(9,3,59),(10,109,160),(13,223,231),(15,83,149),(19,86,8),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,24,64),(14,148,17),(4,127,165),(12,65,81),(16,5,94),(11,67,7),(5,226,12),(6,163,205),(7,88,113),(8,65,80),(17,85,170),(18,209,46),(9,231,25),(10,236,24),(13,106,115),(15,110,185),(19,103,19),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,5,6),(14,162,38),(4,216,44),(12,20,36),(16,64,159),(11,91,31),(5,204,259),(6,138,193),(7,180,203),(8,88,105),(17,231,77),(18,113,197),(9,60,113),(10,148,203),(13,73,83),(15,162,252),(19,206,121),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,79,13),(14,129,46),(4,102,180),(12,149,171),(16,96,194),(11,111,74),(5,3,105),(6,131,217),(7,232,19),(8,70,99),(17,142,229),(18,99,187),(9,195,36),(10,96,192),(13,45,61),(15,177,62),(19,196,118),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,4,20),(14,185,132),(4,20,136),(12,183,223),(16,106,207),(11,199,188),(5,187,64),(6,17,146),(7,108,147),(8,171,210),(17,249,91),(18,194,44),(9,233,108),(10,5,130),(13,184,199),(15,148,86),(19,91,17),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,41,6),(14,118,90),(4,124,21),(12,185,6),(16,42,131),(11,87,78),(5,256,151),(6,105,243),(7,202,2),(8,92,148),(17,147,251),(18,17,116),(9,100,240),(10,207,94),(13,2,23),(15,30,255),(19,65,245),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,46,13),(14,171,181),(4,48,199),(12,4,49),(16,51,149),(11,177,192),(5,184,110),(6,251,180),(7,71,131),(8,192,2),(17,3,107),(18,120,222),(9,142,64),(10,111,31),(13,133,162),(15,3,19),(19,222,136),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,26,36),(14,1,14),(4,139,78),(12,179,11),(16,113,224),(11,197,216),(5,171,100),(6,223,161),(7,164,222),(8,216,30),(17,153,7),(18,18,124),(9,209,145),(10,21,209),(13,105,135),(15,68,93),(19,68,250),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,51,20),(14,37,81),(4,191,152),(12,41,109),(16,58,169),(11,13,49),(5,115,71),(6,149,104),(7,186,13),(8,38,96),(17,112,213),(18,221,79),(9,185,136),(10,14,228),(13,12,43),(15,242,45),(19,113,37),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,5),(3,32,43),(14,53,100),(4,60,24),(12,222,54),(16,120,239),(11,36,72),(5,97,63),(6,125,85),(7,33,105),(8,55,128),(17,9,120),(18,121,227),(9,248,210),(10,187,149),(13,235,18),(15,46,119),(19,229,141),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,5),(3,19,43),(14,153,21),(4,19,213),(12,82,153),(16,133,252),(11,220,5),(5,231,195),(6,216,190),(7,215,35),(8,196,26),(17,62,164),(18,2,112),(9,101,69),(10,235,200),(13,77,120),(15,76,155),(19,55,244),(20,0,104),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [781972, 783862, 784597, 791422, 904822, 907447, 913117, 918052, 919942, 921832, 927502, 930127, 933172, 941467, 948292, 950182, 955852, 957742, 960367, 969817, 975487, 978532, 980422, 982312, 984202, 988717, 1099492, 1100227, 1103272, 1107052, 1107787, 1111567, 1116502, 1118392, 1120282, 1124797, 1128577, 1139182, 1141072, 1144852]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,1,64),(14,165,43),(4,119,91),(12,34,105),(16,209,59),(11,245,28),(5,213,181),(6,196,171),(7,51,133),(8,221,45),(17,206,71),(18,148,13),(9,178,152),(10,147,119),(13,44,85),(15,136,229),(19,152,78),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,62,6),(14,180,68),(4,205,187),(12,214,52),(16,18,122),(11,10,56),(5,190,175),(6,172,151),(7,151,227),(8,237,64),(17,116,219),(18,55,161),(9,243,227),(10,60,39),(13,17,53),(15,197,42),(19,2,179),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,55,28),(14,89,167),(4,122,108),(12,84,158),(16,69,187),(11,107,156),(5,39,24),(6,42,23),(7,58,138),(8,127,207),(17,211,76),(18,74,178),(9,218,202),(10,181,168),(13,147,187),(15,214,67),(19,14,194),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,68,13),(14,44,152),(4,132,145),(12,30,112),(16,33,138),(11,102,172),(5,121,132),(6,60,78),(7,22,111),(8,77,174),(17,215,84),(18,151,19),(9,33,53),(10,219,234),(13,155,193),(15,172,65),(19,153,80),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,5),(3,66,43),(14,85,154),(4,120,101),(12,182,176),(16,208,115),(11,207,24),(5,56,30),(6,26,6),(7,62,53),(8,225,219),(17,50,203),(18,181,98),(9,121,104),(10,85,71),(13,138,6),(15,72,171),(19,178,137),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,41,6),(14,9,90),(4,124,118),(12,9,6),(16,67,243),(11,70,149),(5,142,131),(6,140,132),(7,68,64),(8,134,132),(17,53,212),(18,102,16),(9,173,165),(10,122,110),(13,232,111),(15,154,8),(19,40,1),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,1),(3,63,72),(14,49,156),(4,174,186),(12,96,102),(16,17,192),(11,143,236),(5,86,106),(6,55,72),(7,93,99),(8,202,209),(17,1,169),(18,48,219),(9,137,155),(10,113,132),(13,144,20),(15,71,222),(19,87,58),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,15,36),(14,174,119),(4,98,131),(12,89,99),(16,161,78),(11,116,215),(5,179,220),(6,107,141),(7,212,221),(8,139,153),(17,106,30),(18,237,150),(9,131,170),(10,245,19),(13,181,57),(15,225,141),(19,129,89),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,76,57),(14,3,142),(4,185,6),(12,38,48),(16,232,144),(11,139,247),(5,167,210),(6,79,124),(7,48,69),(8,163,175),(17,5,177),(18,132,57),(9,200,242),(10,158,199),(13,153,28),(15,26,215),(19,246,195),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,11),(3,58,78),(14,15,163),(4,59,107),(12,218,10),(16,46,220),(11,162,17),(5,145,200),(6,47,106),(7,148,163),(8,181,200),(17,156,83),(18,34,206),(9,17,77),(10,72,118),(13,124,3),(15,84,28),(19,79,43),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,1,64),(14,56,43),(4,119,177),(12,79,105),(16,244,164),(11,232,99),(5,91,168),(6,224,45),(7,169,198),(8,8,33),(17,113,43),(18,239,159),(9,239,66),(10,64,138),(13,29,169),(15,259,244),(19,133,95),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,55,28),(14,164,167),(4,122,192),(12,135,158),(16,107,34),(11,92,222),(5,177,7),(6,82,168),(7,173,208),(8,162,188),(17,117,46),(18,149,84),(9,34,119),(10,93,183),(13,131,16),(15,81,89),(19,258,221),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,15),(3,25,50),(14,92,108),(4,167,30),(12,167,193),(16,190,111),(11,43,183),(5,34,135),(6,153,247),(7,201,231),(8,68,98),(17,67,246),(18,185,117),(9,204,58),(10,57,157),(13,192,84),(15,180,199),(19,185,150),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,11),(3,23,78),(14,60,111),(4,7,125),(12,75,119),(16,256,183),(11,230,133),(5,72,205),(6,181,54),(7,230,27),(8,49,87),(17,24,197),(18,58,240),(9,219,99),(10,81,215),(13,200,102),(15,176,253),(19,99,71),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,37,64),(14,11,97),(4,17,158),(12,22,70),(16,213,136),(11,226,148),(5,148,58),(6,198,108),(7,185,240),(8,12,57),(17,31,202),(18,136,80),(9,35,196),(10,121,26),(13,206,113),(15,127,250),(19,252,214),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,17,6),(14,23,117),(4,113,36),(12,199,28),(16,23,214),(11,252,174),(5,129,42),(6,175,90),(7,32,85),(8,35,78),(17,176,115),(18,41,230),(9,110,19),(10,32,205),(13,180,81),(15,191,63),(19,83,64),(20,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,1),(3,42,72),(14,67,186),(4,164,117),(12,57,125),(16,223,155),(11,62,2),(5,75,9),(6,97,27),(7,57,128),(8,93,167),(17,135,70),(18,243,180),(9,79,10),(10,25,221),(13,93,249),(15,107,14),(19,143,112),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,22,13),(14,78,19),(4,34,212),(12,15,74),(16,37,228),(11,84,25),(5,60,255),(6,64,12),(7,155,217),(8,123,190),(17,39,218),(18,139,88),(9,151,97),(10,196,145),(13,58,216),(15,161,87),(19,253,228),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,76,57),(14,3,142),(4,41,6),(12,63,134),(16,148,91),(11,200,151),(5,144,107),(6,177,135),(7,158,225),(8,34,94),(17,41,221),(18,63,1),(9,192,158),(10,231,189),(13,159,71),(15,245,187),(19,105,74),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,62,6),(14,70,68),(4,58,57),(12,53,140),(16,235,173),(11,60,30),(5,57,52),(6,38,37),(7,124,200),(8,151,228),(17,47,234),(18,67,7),(9,56,55),(10,51,48),(13,9,178),(15,22,20),(19,108,76),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,1),(3,7,72),(14,105,130),(4,116,134),(12,151,2),(16,176,116),(11,129,119),(5,250,19),(6,212,235),(7,146,233),(8,217,54),(17,247,188),(18,15,210),(9,14,42),(10,44,68),(13,174,95),(15,196,233),(19,158,127),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,56,13),(14,33,74),(4,161,190),(12,181,42),(16,3,205),(11,80,73),(5,111,149),(6,32,68),(7,168,16),(8,130,223),(17,192,144),(18,45,245),(9,193,225),(10,1,36),(13,240,160),(15,29,90),(19,93,72),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,39,36),(14,48,94),(4,31,70),(12,144,225),(16,63,15),(11,104,100),(5,95,137),(6,2,49),(7,15,115),(8,157,1),(17,100,52),(18,195,143),(9,8,61),(10,170,212),(13,205,132),(15,99,156),(19,199,169),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,18,57),(14,62,116),(4,129,169),(12,94,178),(16,128,81),(11,126,125),(5,76,127),(6,230,31),(7,106,204),(8,176,29),(17,255,195),(18,103,47),(9,91,140),(10,80,134),(13,179,108),(15,144,230),(19,47,20),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,11),(3,0,78),(14,75,138),(4,0,49),(12,43,143),(16,203,146),(11,153,158),(5,62,118),(6,207,14),(7,194,42),(8,198,50),(17,150,102),(18,0,198),(9,166,216),(10,0,56),(13,151,75),(15,210,43),(19,148,122),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,37,64),(14,11,97),(4,93,158),(12,45,150),(16,126,83),(11,32,53),(5,128,209),(6,34,120),(7,39,152),(8,129,232),(17,58,6),(18,71,22),(9,20,103),(10,198,16),(13,215,149),(15,95,209),(19,110,81),(20,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,15),(3,60,50),(14,123,161),(4,75,106),(12,157,163),(16,191,197),(11,23,41),(5,232,1),(6,156,191),(7,80,94),(8,103,119),(17,132,137),(18,172,177),(9,71,102),(10,27,66),(13,107,112),(15,169,213),(19,22,24),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,1),(3,53,72),(14,36,79),(4,207,16),(12,25,32),(16,246,251),(11,121,141),(5,82,117),(6,22,62),(7,241,10),(8,238,10),(17,226,232),(18,190,193),(9,41,82),(10,155,188),(13,229,239),(15,194,246),(19,32,34),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,22,13),(14,150,19),(4,34,80),(12,56,74),(16,62,68),(11,69,97),(5,192,243),(6,102,152),(7,22,34),(8,160,174),(17,182,185),(18,229,236),(9,211,4),(10,108,165),(13,41,47),(15,27,104),(19,241,243),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,65,57),(14,177,66),(4,3,55),(12,192,213),(16,201,211),(11,118,150),(5,159,225),(6,44,119),(7,205,224),(8,204,224),(17,235,245),(18,27,33),(9,111,177),(10,191,2),(13,237,248),(15,140,240),(19,174,177),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,11),(3,58,78),(14,88,163),(4,135,189),(12,60,85),(16,2,9),(11,208,249),(5,2,77),(6,185,246),(7,119,137),(8,81,102),(17,87,92),(18,43,52),(9,86,153),(10,59,127),(13,119,128),(15,166,10),(19,188,190),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,5),(3,19,43),(14,115,21),(4,97,168),(12,194,221),(16,124,135),(11,1,51),(5,230,59),(6,133,208),(7,45,75),(8,135,164),(17,139,146),(18,97,105),(9,224,63),(10,141,222),(13,50,69),(15,25,152),(19,139,145),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,52,6),(14,59,170),(4,14,111),(12,186,219),(16,26,40),(11,234,29),(5,67,173),(6,179,18),(7,166,199),(8,62,97),(17,243,2),(18,29,40),(9,220,75),(10,9,112),(13,91,110),(15,182,74),(19,175,181),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,33,28),(14,71,7),(4,112,206),(12,146,175),(16,88,103),(11,258,58),(5,48,163),(6,145,256),(7,12,40),(8,86,131),(17,143,154),(18,179,189),(9,43,159),(10,177,35),(13,54,76),(15,238,142),(19,25,29),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,15),(3,14,50),(14,84,31),(4,200,82),(12,98,138),(16,153,170),(11,20,89),(5,26,153),(6,123,237),(7,101,139),(8,109,159),(17,49,60),(18,86,95),(9,115,230),(10,90,211),(13,26,46),(15,36,216),(19,126,135),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,49,36),(14,20,173),(4,76,195),(12,101,145),(16,86,105),(11,165,241),(5,102,240),(6,202,88),(7,197,239),(8,47,84),(17,193,208),(18,144,162),(9,229,118),(10,38,179),(13,99,126),(15,179,130),(19,85,98),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,11),(3,11,78),(14,47,32),(4,37,170),(12,7,47),(16,225,242),(11,206,34),(5,65,222),(6,147,46),(7,132,178),(8,85,146),(17,256,18),(18,196,218),(9,125,22),(10,117,15),(13,36,62),(15,32,16),(19,41,53),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,67,28),(14,27,63),(4,12,184),(12,86,148),(16,56,77),(11,255,105),(5,108,50),(6,121,58),(7,26,87),(8,91,166),(17,59,81),(18,90,108),(9,92,30),(10,241,185),(13,236,14),(15,112,150),(19,131,147),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,15),(3,48,50),(14,39,83),(4,109,62),(12,37,103),(16,119,142),(11,16,135),(5,85,36),(6,94,39),(7,123,181),(8,116,187),(17,201,227),(18,238,8),(9,167,114),(10,154,103),(13,202,244),(15,164,220),(19,248,256),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,9),(3,10,13),(14,69,124),(4,67,42),(12,170,12),(16,7,29),(11,64,189),(5,51,16),(6,35,259),(7,47,130),(8,169,234),(17,12,42),(18,35,64),(9,57,18),(10,233,201),(13,148,185),(15,23,113),(19,183,198),(20,0,14),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [1146742, 1148632, 1154302, 1156192, 1168267, 1172047, 1173937, 1178872, 1180762, 1181497]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,9,4),(2,12,17),(3,73,36),(14,80,146),(4,157,142),(12,129,190),(16,66,101),(11,88,214),(5,28,4),(6,7,241),(7,145,220),(8,189,22),(17,162,184),(18,184,212),(9,127,105),(10,146,123),(13,123,158),(15,80,181),(19,31,48),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,54,57),(14,91,168),(4,25,15),(12,76,154),(16,130,163),(11,110,242),(5,8,248),(6,234,221),(7,234,65),(8,214,41),(17,65,90),(18,91,115),(9,198,188),(10,58,45),(13,90,130),(15,137,251),(19,134,149),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,5),(3,77,43),(14,131,50),(4,84,94),(12,164,18),(16,80,110),(11,178,71),(5,216,227),(6,165,176),(7,18,100),(8,36,113),(17,19,51),(18,38,72),(9,172,179),(10,53,62),(13,1,40),(15,56,203),(19,186,202),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,13),(3,59,64),(14,144,72),(4,175,188),(12,123,197),(16,143,180),(11,198,98),(5,197,215),(6,139,158),(7,112,192),(8,53,147),(17,166,194),(18,186,220),(9,234,249),(10,218,239),(13,217,13),(15,120,15),(19,33,60),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,3),(3,18,57),(14,135,116),(4,198,35),(12,162,31),(16,93,121),(11,176,101),(5,194,257),(6,116,183),(7,72,174),(8,72,182),(17,175,207),(18,110,140),(9,147,207),(10,75,143),(13,171,222),(15,236,206),(19,151,167),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,19),(3,61,20),(14,159,158),(4,160,11),(12,68,168),(16,230,11),(11,223,160),(5,160,242),(6,56,142),(7,11,125),(8,125,230),(17,225,17),(18,157,192),(9,39,120),(10,156,240),(13,117,166),(15,96,94),(19,101,119),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,5),(3,44,43),(14,172,183),(4,28,115),(12,23,130),(16,43,72),(11,250,185),(5,140,233),(6,29,128),(7,98,213),(8,152,17),(17,134,165),(18,61,100),(9,112,199),(10,69,162),(13,82,141),(15,143,159),(19,204,237),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,21),(3,75,6),(14,114,145),(4,172,50),(12,13,127),(16,185,227),(11,219,173),(5,234,90),(6,80,194),(7,216,81),(8,75,205),(17,233,29),(18,244,31),(9,107,214),(10,193,52),(13,122,177),(15,48,91),(19,255,12),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,7),(3,55,28),(14,126,167),(4,45,148),(12,191,77),(16,253,41),(11,244,195),(5,217,83),(6,50,178),(7,54,175),(8,100,227),(17,138,174),(18,141,182),(9,181,49),(10,104,226),(13,89,150),(15,106,157),(19,88,116),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,15),(3,48,50),(14,39,83),(4,176,62),(12,58,174),(16,52,90),(11,82,38),(5,70,186),(6,189,51),(7,218,89),(8,235,106),(17,237,33),(18,158,200),(9,157,16),(10,227,92),(13,212,25),(15,125,190),(19,107,123),(20,0,24),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [1187167, 1298677, 1300567, 1301722, 1310017, 1314952, 1318732, 1319467, 1323247, 1324402, 1327027, 1328917, 1330072, 1333852, 1336477, 1337632, 1338367, 1343302, 1364827, 1370497, 1372387, 1374277, 1377322, 1379212, 1379947, 1385617, 1386772, 1496392, 1499017, 1500172, 1502797, 1504687, 1513402, 1515292, 1517182, 1517917, 1521697, 1526632, 1528522, 1536082, 1536817, 1537972, 1543642, 1553092, 1561387, 1572727, 1573882, 1575772, 1578397, 1583332, 1584067, 1585222, 1695577, 1702402, 1703137, 1706917, 1713742, 1725082, 1731487, 1733377, 1740202, 1742092, 1749652, 1759837, 1761727, 1772332, 1778002, 1781782, 1783672, 1893292, 1899697, 1901587, 1905367, 1914082, 1914817, 1919752, 1929202, 1931827, 1934872, 1948102, 1949992, 1952617, 1965847, 1969627, 1974562, 1975297, 1976452, 1980967, 1982122, 2092477, 2094367, 2098147, 2112532, 2121982, 2127652, 2130277, 2131432, 2133322, 2137102, 2140882, 2146552, 2158627, 2160517, 2166187, 2168077, 2173012, 2174902, 2179417]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [107242, 119317, 124252, 128032, 143887, 145777, 154492, 156382, 189247, 190402, 305692, 309472, 313252, 313987, 326482, 330997, 341602, 342337, 351052, 362392, 378247, 393367, 394522, 504877, 511702, 516217, 530602, 533227, 540787, 551392, 553282, 558952, 560842, 569137, 572917, 578587, 580477, 710152, 710887, 719602, 729052, 731677, 742282, 743017, 751732, 759292, 767587, 901042, 901777, 908602, 922567, 926347, 931282, 932017, 936952, 939577, 942622, 966037, 973597, 977377, 983047, 987982, 1135402, 1136137, 1138027, 1158817, 1175827, 1176982, 1182652, 1186432, 1304347, 1305502, 1316842, 1345192, 1347082, 1352752, 1357267, 1362937, 1381102, 1384882, 1503952, 1508467, 1527367, 1534927, 1568947, 1570837, 1698622, 1711852, 1715632, 1720147, 1721302, 1723927, 1726972, 1730752, 1734532, 1736422, 1743982, 1751542, 1767397, 1771177, 1776112, 1782517, 1895917, 1897072, 1910302, 1918597, 1922377, 1923532, 1924267, 1925422, 1929937, 1932982, 1933717, 1938652, 2099302, 2100037, 2103817, 2117047, 2120827, 2122717, 2123872, 2128387, 2132167, 2148442, 2164297, 2169232, 2171122, 2178682, 2180572]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [107977, 109867, 113647, 139372, 176017, 179797, 181687, 183577, 186622, 188512, 194182, 317767, 322702, 332152, 335932, 360502, 365017, 370687, 372577, 385072, 386962, 506767, 510547, 521152, 523042, 524932, 525667, 534382, 536272, 540052, 543832, 545722, 583522, 591082, 592972, 703327, 705217, 721492, 727897, 744172, 747952, 775147, 785752, 789532, 790267, 903667, 909337, 937687, 940732, 946402, 967927, 989872, 1102117, 1105897, 1121017, 1125952, 1129732, 1130467, 1131622, 1139917, 1164487, 1166377, 1188322, 1297942, 1306237, 1328182, 1334587, 1339522, 1354642, 1366717, 1375432, 1497127, 1522852, 1525477, 1532302, 1533037, 1541752, 1545532, 1551202, 1555717, 1563277, 1565167, 1577662, 1579552, 1694842, 1697467, 1701247, 1716367, 1725817, 1735267, 1754167, 1763617, 1769287, 1774222, 1776847, 1894027, 1900852, 1912192, 1940542, 1942432, 1958287, 1960177, 1962067, 1967737, 1970782, 1972672, 1980232, 2091742, 2095522, 2108752, 2110642, 2113267, 2118202, 2138992, 2151067, 2156737, 2173747]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([107242, 107977, 109867, 111022, 113647, 114802, 115537, 119317, 124252, 126142, 128032, 128767, 132547, 133702, 136327, 137482, 138217, 139372, 143152, 143887, 145777, 146932, 147667, 148822, 152602, 154492, 156382, 162052, 163942, 166567, 172237, 174127, 176017, 179797, 181687, 183577, 184732, 186622, 188512, 189247, 190402, 194182, 194917, 196072] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([107242, 107977, 109867, 111022, 113647, 114802, 115537, 119317, 124252, 126142, 128032, 128767, 132547, 133702, 136327, 137482, 138217, 139372, 143152, 143887, 145777, 146932, 147667, 148822, 152602, 154492, 156382, 162052, 163942, 166567, 172237, 174127, 176017, 179797, 181687, 183577, 184732, 186622, 188512, 189247, 190402, 194182, 194917, 196072] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([1187167, 1298677, 1300567, 1301722, 1310017, 1314952, 1318732, 1319467, 1323247, 1324402, 1327027, 1328917, 1330072, 1333852, 1336477, 1337632, 1338367, 1343302, 1364827, 1370497, 1372387, 1374277, 1377322, 1379212, 1379947, 1385617, 1386772, 1496392, 1499017, 1500172, 1502797, 1504687, 1513402, 1515292, 1517182, 1517917, 1521697, 1526632, 1528522, 1536082, 1536817, 1537972, 1543642, 1553092, 1561387, 1572727, 1573882, 1575772, 1578397, 1583332, 1584067, 1585222, 1695577, 1702402, 1703137, 1706917, 1713742, 1725082, 1731487, 1733377, 1740202, 1742092, 1749652, 1759837, 1761727, 1772332, 1778002, 1781782, 1783672, 1893292, 1899697, 1901587, 1905367, 1914082, 1914817, 1919752, 1929202, 1931827, 1934872, 1948102, 1949992, 1952617, 1965847, 1969627, 1974562, 1975297, 1976452, 1980967, 1982122, 2092477, 2094367, 2098147, 2112532, 2121982, 2127652, 2130277, 2131432, 2133322, 2137102, 2140882, 2146552, 2158627, 2160517, 2166187, 2168077, 2173012, 2174902, 2179417] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([107242, 119317, 124252, 128032, 143887, 145777, 154492, 156382, 189247, 190402, 305692, 309472, 313252, 313987, 326482, 330997, 341602, 342337, 351052, 362392, 378247, 393367, 394522, 504877, 511702, 516217, 530602, 533227, 540787, 551392, 553282, 558952, 560842, 569137, 572917, 578587, 580477, 710152, 710887, 719602, 729052, 731677, 742282, 743017, 751732, 759292, 767587, 901042, 901777, 908602, 922567, 926347, 931282, 932017, 936952, 939577, 942622, 966037, 973597, 977377, 983047, 987982, 1135402, 1136137, 1138027, 1158817, 1175827, 1176982, 1182652, 1186432, 1304347, 1305502, 1316842, 1345192, 1347082, 1352752, 1357267, 1362937, 1381102, 1384882, 1503952, 1508467, 1527367, 1534927, 1568947, 1570837, 1698622, 1711852, 1715632, 1720147, 1721302, 1723927, 1726972, 1730752, 1734532, 1736422, 1743982, 1751542, 1767397, 1771177, 1776112, 1782517, 1895917, 1897072, 1910302, 1918597, 1922377, 1923532, 1924267, 1925422, 1929937, 1932982, 1933717, 1938652, 2099302, 2100037, 2103817, 2117047, 2120827, 2122717, 2123872, 2128387, 2132167, 2148442, 2164297, 2169232, 2171122, 2178682, 2180572] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([107977, 109867, 113647, 139372, 176017, 179797, 181687, 183577, 186622, 188512, 194182, 317767, 322702, 332152, 335932, 360502, 365017, 370687, 372577, 385072, 386962, 506767, 510547, 521152, 523042, 524932, 525667, 534382, 536272, 540052, 543832, 545722, 583522, 591082, 592972, 703327, 705217, 721492, 727897, 744172, 747952, 775147, 785752, 789532, 790267, 903667, 909337, 937687, 940732, 946402, 967927, 989872, 1102117, 1105897, 1121017, 1125952, 1129732, 1130467, 1131622, 1139917, 1164487, 1166377, 1188322, 1297942, 1306237, 1328182, 1334587, 1339522, 1354642, 1366717, 1375432, 1497127, 1522852, 1525477, 1532302, 1533037, 1541752, 1545532, 1551202, 1555717, 1563277, 1565167, 1577662, 1579552, 1694842, 1697467, 1701247, 1716367, 1725817, 1735267, 1754167, 1763617, 1769287, 1774222, 1776847, 1894027, 1900852, 1912192, 1940542, 1942432, 1958287, 1960177, 1962067, 1967737, 1970782, 1972672, 1980232, 2091742, 2095522, 2108752, 2110642, 2113267, 2118202, 2138992, 2151067, 2156737, 2173747] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h22d h23 hrem q hq
  have hq' : q % 198450 ∈ ([107242, 107977, 109867, 111022, 113647, 114802, 115537, 119317, 124252, 126142, 128032, 128767, 132547, 133702, 136327, 137482, 138217, 139372, 143152, 143887, 145777, 146932, 147667, 148822, 152602, 154492, 156382, 162052, 163942, 166567, 172237, 174127, 176017, 179797, 181687, 183577, 184732, 186622, 188512, 189247, 190402, 194182, 194917, 196072] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 545) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22d _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
