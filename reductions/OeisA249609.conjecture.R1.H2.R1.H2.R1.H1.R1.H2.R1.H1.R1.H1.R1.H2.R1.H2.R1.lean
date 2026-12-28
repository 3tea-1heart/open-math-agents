import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 545 on 63 classes mod 198450.
   Unconditionally proves 130/693 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (206 col-22 checks), H2 (187 col-23 checks), and H3 (170 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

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
private def orb1 : Orbit := (3556553, 2905444, [
  (360,3228767,1), (720,3552090,1), (1080,318860,1), (1440,642183,1), (1800,965506,1), (2160,1288829,1), 
  (2520,1612152,0), (2880,1935475,1), (3240,2258798,1), (3335,35670,1), (3600,2582121,1), (3960,2905444,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 125977916, [
  (6935,557812378,0), (7560,1042598621,1), (14495,9724019428,1), (15120,1959219326,0), (22055,8807398723,1), (22680,2875840031,0), 
  (29615,7890778018,1), (30240,3792460736,0), (37175,6974157313,0), (37800,4709081441,0), (44735,6057536608,1), (45360,5625702146,0), 
  (52295,5140915903,1), (52920,6542322851,1), (59855,4224295198,0), (60480,7458943556,0), (67415,3307674493,1), (68040,8375564261,1), 
  (74975,2391053788,1), (75600,9292184966,1), (82535,1474433083,0), (83160,125977916,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 195204126734, [
  (6935,502170192787,1), (22680,57711020984,1), (45360,978914829509,0), (68040,841421723759,1), (90720,703928618009,1), (113400,566435512259,1), 
  (136080,428942406509,0), (165695,405925018762,1), (181440,153956195009,1), (204120,16463089259,1), (226800,937666897784,1), (249480,800173792034,0), 
  (272160,662680686284,0), (294840,525187580534,0), (317520,387694474784,1), (324455,309679844737,0), (340200,250201369034,0), (362880,112708263284,1), 
  (385560,1033912071809,1), (408240,896418966059,1), (430920,758925860309,0), (453600,621432754559,1), (476280,483939648809,0), (483215,213434670712,1), 
  (498960,346446543059,1), (521640,208953437309,0), (544320,71460331559,0), (567000,992664140084,1), (589680,855171034334,1), (612360,717677928584,0), 
  (635040,580184822834,0), (641975,117189496687,0), (657720,442691717084,0), (725760,30212399834,1), (748440,951416208359,1), (771120,813923102609,0), 
  (793800,676429996859,1), (800735,20944322662,0), (816480,538936891109,1), (839160,401443785359,0), (861840,263950679609,1), (884520,126457573859,0), 
  (907200,1047661382384,0), (929880,910168276634,0), (959495,983396062912,1), (997920,497688959384,1), (1020600,360195853634,1), (1043280,222702747884,1), 
  (1065960,85209642134,0), (1088640,1006413450659,0), (1111320,868920344909,0), (1118255,887150888887,1), (1156680,593934133409,0), (1202040,318947921909,1), 
  (1224720,181454816159,1), (1247400,43961710409,0), (1270080,965165518934,0), (1277015,790905714862,1), (1292760,827672413184,1), (1338120,552686201684,1), 
  (1360800,415193095934,0), (1383480,277699990184,1), (1406160,140206884434,1), (1428840,2713778684,0), (1435775,694660540837,1), (1451520,923917587209,1), 
  (1474200,786424481459,1), (1496880,648931375709,1), (1519560,511438269959,1), (1542240,373945164209,0), (1564920,236452058459,0), (1587600,98958952709,1), 
  (1594535,598415366812,1), (1610280,1020162761234,1), (1632960,882669655484,0), (1678320,607683443984,0), (1701000,470190338234,0), (1723680,332697232484,1), 
  (1746360,195204126734,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 204057395074, [
  (539915,671960360957,1), (1050215,95235885707,0), (1701000,278714285074,1), (3601715,445190057582,1), (5103000,428028065074,1), (5642915,294009855332,0), 
  (6663515,218419754207,0), (6804000,502684955074,1), (9725315,1069508300207,1), (10745915,993918199082,0), (11766515,918328097957,1), (13297415,266013521582,1), 
  (13807715,767147895707,1), (14458500,838640960074,1), (15309000,875969405074,1), (16359215,39243218207,1), (16869515,540377592332,1), (17010000,950626295074,0), 
  (17379815,1041511966457,1), (19561500,1062611630074,0), (20412000,22081225699,0), (21462215,739151561957,1), (22482815,663561460832,0), (22963500,134066560699,0), 
  (23503415,587971359707,0), (24664500,208723450699,1), (26565215,361201056332,1), (27216000,320708785699,1), (28066500,358037230699,1), (28606415,210020854082,0), 
  (29627015,134430752957,0), (29767500,432694120699,1), (31157915,559975025957,0), (31668215,1061109400082,0), (32178515,484384924832,0), (32319000,544679455699,1), 
  (33709415,909929197832,1), (34730015,834339096707,0), (34870500,656664790699,1), (35721000,693993235699,0), (37281515,106434419207,1), (37422000,768650125699,0), 
  (38272500,805978570699,0), (39322715,1033113066332,1), (41363915,881932864082,0), (43375500,1029949240699,1), (45446315,579572459582,1), (46466915,503982358457,1), 
  (47487515,428392257332,0), (47628000,138732616324,1), (50179500,250717951324,1), (50549315,201621953957,1), (51030000,288046396324,1), (52731000,362703286324,1), 
  (53581500,400031731324,0), (55142015,400395923582,0), (55282500,474688621324,1), (57183215,249215721332,1), (57834000,586673956324,0), (59224415,98035519082,1), 
  (61236000,735987736324,0), (62286215,949124065082,1), (62796515,372399589832,0), (62937000,810644626324,0), (63306815,873533963957,0), (64327415,797943862832,1), 
  (65858315,145629286457,1), (67389215,571173559457,0), (68040000,1034615296324,1), (68409815,495583458332,0), (69430415,419993357207,0), (70451015,344403256082,0), 
  (70591500,68741781949,0), (73143000,180727116949,0), (74533415,42042851582,0), (75694500,292712451949,1), (76545000,330040896949,1), (77084915,391997023457,1), 
  (77595215,893131397582,0), (78246000,404697786949,1), (78615815,817541296457,1), (80797500,516683121949,1), (81648000,554011566949,1), (82187915,14046517832,1), 
  (83349000,628668456949,0), (83718815,439590790832,1), (85900500,740653791949,0), (86751000,777982236949,0), (91003500,964624461949,0), (94405500,36079392574,0), 
  (96106500,110736282574,1), (98007215,459188224457,1), (98517515,960322598582,0), (98658000,222721617574,0), (99027815,383598123332,0), (101209500,334706952574,1), 
  (102599915,657962194082,0), (103110215,81237718832,1), (103761000,446692287574,0), (104611500,484020732574,1), (105151415,1007916365957,1), (105661715,431191890707,0), 
  (106312500,558677622574,0), (108864000,670662957574,1), (110254415,629965860332,1), (111275015,554375759207,1), (111415500,782648292574,1), (112805915,979920032207,1), 
  (113316215,403195556957,1), (113967000,894633627574,1), (114336815,327605455832,1), (114817500,931962072574,1), (115357415,252015354707,0), (119439815,1027513799582,1), 
  (120460415,951923698457,0), (120970715,375199223207,0), (121481015,876333597332,1), (121621500,152730783199,0), (123522215,725153395082,0), (124032515,148428919832,0), 
  (124173000,264716118199,1), (125023500,302044563199,1), (126724500,376701453199,1), (127094315,999517465832,1), (127575000,414029898199,0), (128114915,923927364707,0), 
  (129276000,488686788199,1), (130126500,526015233199,1), (131176715,697157061332,1), (131827500,600672123199,1), (132197315,621566960207,1), (132678000,638000568199,0), 
  (134379000,712657458199,1), (139341515,92436252332,1), (139482000,936628128199,0), (140332500,973956573199,0), (140872415,517980525332,1), (141382715,1019114899457,1), 
  (142033500,1048613463199,1), (143423915,867934697207,0), (144585000,82739948824,1), (144954815,215620120832,0), (145435500,120068393824,0), (145975415,140030019707,1), 
  (146485715,641164393832,1), (147136500,194725283824,1), (149037215,991118565707,0), (149688000,306710618824,0), (153090000,456024398824,1), (154791000,530681288824,0), 
  (156181415,461987857832,1), (157202015,386397756707,1), (157342500,642666623824,1), (158732915,811942029707,1), (159894000,754651958824,0), (160263815,159627453332,0), 
  (161284415,84037352207,0), (162445500,866637293824,1), (163296000,903965738824,1), (164346215,935125898207,0), (165366815,859535797082,1), (166387415,783945695957,0), 
  (166897715,207221220707,1), (167408015,708355594832,1), (167548500,12749114449,0), (167918315,131631119582,1), (170100000,124734449449,1), (171490415,405995190332,1), 
  (172000715,907129564457,0), (172511015,330405089207,1), (172651500,236719784449,0), (174041915,755949362207,0), (174552215,179224886957,1), (175062515,680359261082,0), 
  (175203000,348705119449,1), (177103715,529179058832,0), (177754500,460690454449,0), (178124315,453588957707,1), (178605000,498018899449,1), (179144915,377998856582,0), 
  (182857500,684661124449,0), (183227315,75638452082,1), (184247915,48350957,1), (184758215,501182725082,1), (185268515,1002317099207,1), (185409000,796646459449,1), 
  (186259500,833974904449,0), (189350915,699956694707,1), (190371515,624366593582,0), (191902415,1049910866582,0), (192412715,473186391332,1), (192923015,974320765457,1), 
  (193063500,54743615074,1), (193914000,92072060074,0), (195474515,246416087957,0), (195984815,747550462082,0), (196465500,204057395074,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 290655055883, [
  (982800,163842033008,1), (2173500,72387342758,1), (2543315,217806104269,1), (3534300,891746710508,1), (5065200,466202437508,0), (5435015,316726483519,0), 
  (5605115,576159176269,0), (6085800,541792538633,0), (6455615,795463790644,0), (6795815,236470326769,1), (9317700,601518050633,1), (10508400,510063360383,0), 
  (11218415,514567242019,1), (11869200,251563878758,1), (13910400,402744081008,1), (13940015,354054928519,1), (14110115,613487621269,1), (14790515,573359542894,1), 
  (14998415,411395567644,0), (16121700,386879491883,0), (16461900,52789909133,1), (17482500,128380010258,0), (17822700,872149276883,0), (17852315,931712614894,1), 
  (17860500,1074552400883,0), (18192515,372719151019,0), (18843300,947739378008,0), (19250915,430059790144,1), (20034000,856284687758,1), (21394800,597785206133,0), 
  (22113000,132009164633,1), (23436000,748965408383,1), (24494400,1026958633508,0), (24664500,859913842133,1), (24796800,490465926758,0), (26357315,969041059894,1), 
  (26867615,669480288769,0), (26905415,248083620769,1), (27178200,307556546258,1), (29419115,249535282519,0), (30269615,468839896894,1), (30779915,169279125769,0), 
  (32791500,184372677758,1), (33982200,92917987508,1), (34181915,1046497583269,0), (34900115,584972836894,0), (36733415,626552577019,1), (37044000,319688290883,1), 
  (37413815,586424498644,1), (37422000,188001832133,1), (37961915,943325908894,0), (38404800,61188809258,0), (39114815,1025033727394,1), (41156015,904649492269,1), 
  (41326115,86223335644,0), (41363915,742685517019,1), (42214415,961990131394,1), (42516815,824393335519,0), (42525000,565952337758,0), (42997500,940273689008,1), 
  (44226000,1051222122758,0), (44558015,704009100394,1), (45616415,761349739519,0), (45918815,623752943644,1), (46777500,701267950883,0), (46939415,24631401394,0), 
  (47930400,407410136633,0), (48308400,275723677883,1), (48470315,203807937394,1), (49831115,123551780644,0), (50341415,901849858894,1), (51162300,467135648633,0), 
  (51880500,1359607133,0), (52560900,411039291008,0), (54394200,526861160633,1), (54764015,102087924769,1), (55282500,971899177133,0), (55312115,458989335019,0), 
  (55584900,435406470383,1), (57315515,760001767894,0), (58136400,85452298508,0), (59535000,29355940883,1), (60858000,646312184633,1), (61265615,916262786269,1), 
  (61368300,145177810508,1), (62078315,479105219269,0), (62086500,757260618383,0), (63239400,463402804133,1), (65140115,837458291269,0), (65177915,416061623269,0), 
  (65990615,1056762905644,0), (66301200,690173107508,0), (66500915,757202134519,1), (67662000,431673625883,0), (67869900,467031958508,1), (69022800,173174144258,1), 
  (69902915,556561742644,1), (70421400,117077786633,1), (70621115,95036996269,1), (70723800,658443929258,1), (71914500,566989239008,0), (71944115,436177507519,0), 
  (72254700,232899656258,1), (72454415,136616736394,0), (73445400,141444966008,1), (73682915,453390068269,0), (74673900,252393399758,0), (74806200,960804333758,0), 
  (75826800,1036394434883,0), (75856415,1013835193894,1), (76507200,368215269383,0), (76706915,155280958894,1), (76877015,414713651644,0), (77395500,813253285883,0), 
  (77935415,472054290769,0), (78275615,990919676269,1), (78785915,691358905144,0), (79058700,18261097508,1), (80279015,214073259769,1), (81129515,433377874144,1), 
  (81337415,271413898894,0), (81477900,37754841008,0), (81639815,133817103019,1), (81677615,790279284394,1), (81780300,579120983633,1), (85041815,1011035560519,0), 
  (85589915,290078121394,0), (86062415,411914018269,0), (86202900,547391805383,1), (87223500,622981906508,0), (88452000,733930340258,0), (91816200,424207936883,0), 
  (92866415,10633234519,1), (94367700,74253765008,1), (96238800,392478758633,1), (97289015,288730149769,1), (98620200,209569378133,1), (100861115,347522450644,0), 
  (103212900,10795408508,0), (103242515,746003601019,0), (104093015,965308215394,0), (104300915,803344240144,0), (107665115,1024100516269,0), (108145800,555790705508,1), 
  (108175415,724539745144,1), (109025915,943844359519,0), (109336500,464336015258,1), (110594615,701624227519,1), (110697300,205836533633,1), (111577415,523899353269,0), 
  (112427915,743203967644,0), (112598015,1002636660394,0), (112738500,357016735883,1), (112805915,840672685144,1), (113656415,1059977299519,0), (114099300,98517254258,1), 
  (114506915,201423064519,1), (116348400,285055789133,1), (116548115,81038829394,1), (117058415,859336907644,1), (117360815,721740111769,1), (117671400,902012032883,1), 
  (120222900,552057861008,0), (120762815,521099719894,0), (122804015,400715484769,0), (123624900,444738581633,1), (124645500,520328682758,0), (125185415,799196635144,1), 
  (126716315,978373171144,0), (126724500,873912009008,0), (127566815,119818936144,1), (127707300,747098986133,0), (129276000,523957837133,1), (130156115,356336111269,1), 
  (130599000,63055231508,1), (131827500,174003665258,0), (132300000,548325016508,1), (132329615,916781236894,1), (132707615,1014249954394,0), (135561515,456708152269,1), 
  (136619915,514048791394,1), (137232900,15461464133,1), (138631500,1037223955883,0), (138963515,256067760394,0), (141145200,484866660008,0), (141655500,1061591135258,1), 
  (141863400,19090618508,1), (143896415,234603904519,0), (144066515,494036597269,0), (144207000,711636963383,1), (145567800,453137481758,0), (146248200,862817165633,0), 
  (146788115,333524283769,0), (147136500,229996332758,1), (147298415,33963512644,1), (148148915,253268127019,0), (148799700,512862993758,1), (149517900,47086952258,0), 
  (149717615,11047995019,1), (150160500,254363512133,0), (151218900,532356737258,1), (151389000,365311945883,1), (151721015,312060427894,1), (151891115,571493120644,1), 
  (152541900,71454131633,0), (153222300,481133815508,1), (153770400,182402565383,1), (153940500,15357774008,1), (155093400,799358809133,1), (155633315,889718114269,0), 
  (155671115,468321446269,1), (156483815,31163879269,1), (156492000,743262451508,0), (156964500,39724953383,1), (157031915,388065289519,0), (158325300,859084321133,1), 
  (159073115,267681054394,0), (162437315,488437330519,0), (162747900,827355142883,1), (162985415,845338740769,1), (163287815,707741944894,1), (163976400,938303576633,0), 
  (164108700,568855661258,1), (164138315,927046559269,0), (165129300,644445762383,0), (166660200,218901489383,0), (167540315,726406167394,1), (168428615,524314113769,1), 
  (168531300,537126483008,1), (169079400,238395232883,1), (171282515,1044631161019,0), (171962915,1004503082644,0), (174825000,823622298383,0), (175535015,1063295383519,1), 
  (175742915,901331408269,1), (176733900,266391566633,0), (178596815,343789606144,1), (178937015,862654991644,0), (179077500,958937911508,1), (179107115,44228835019,1), 
  (179417700,624848328758,0), (179787515,4100756644,0), (179995415,919995630769,0), (181118700,32259264383,1), (181836900,644342072258,1), (182339015,662014599769,0), 
  (182989800,350484258008,0), (183670200,760163941883,1), (184690800,835754043008,1), (186221700,410209770008,1), (187101815,381118051144,0), (187612115,81557280019,0), 
  (187990115,179025997519,1), (188840615,398330611894,1), (194594400,1050288911633,1), (195066900,346751413508,0), (195606815,418446496144,0), (195615000,48020163383,1), 
  (195644615,1074908677519,1), (196465500,290655055883,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 103146282784, [
  (699300,160279541659,1), (2230200,955375420159,1), (2259815,125566928987,1), (4641215,373801088237,1), (4792415,81602315987,0), (5632200,446775357034,1), 
  (5831915,497918167862,0), (5953500,560419734034,1), (7192715,23846916362,0), (8353800,902182386034,1), (8723615,29446183112,1), (9204300,505567657909,1), 
  (9744215,751751593862,1), (11245500,847122929659,1), (12266100,1017900565534,0), (12976115,164761796237,1), (13967100,224671109284,0), (14137200,792063473284,1), 
  (14166815,288878875862,0), (14647500,338522866534,0), (15527615,892666473737,0), (17568815,181559596487,1), (18219600,397315167409,0), (18881100,567885423034,0), 
  (19780115,1027982086862,1), (20120315,909464273987,1), (21140915,553910835362,0), (21481115,435393022487,0), (22302000,2566861534,1), (22501715,79839583862,0), 
  (23692415,203956663487,1), (25053215,807744261362,0), (25874100,61359162409,0), (26554500,175210919659,1), (27094415,96637384112,1), (28455215,700424981987,1), 
  (29276100,630617948659,1), (30788100,404573476159,0), (30836615,948659141237,1), (31638600,7958748034,1), (32319000,121810505284,1), (32688815,63871304612,1), 
  (35059500,520499035909,0), (36449915,609903502862,0), (36571500,294454563409,0), (37640615,734020582487,1), (38971800,636217215409,1), (40702415,745219115987,0), 
  (42063215,271147864487,0), (43064915,221583984737,1), (43224300,808861273534,0), (44074800,412246545409,1), (44226000,1036357407784,0), (45076500,639742679659,0), 
  (45605700,129483574534,0), (45616415,949488662237,1), (46655915,287945664737,1), (47476800,981505331659,1), (48157200,17498239534,0), (48167915,599534490362,0), 
  (50349600,983164373659,0), (51588815,186225652112,1), (51729300,76290540409,0), (52409700,190142297659,1), (54791100,588623448034,1), (54820715,677094703862,0), 
  (54971915,384895931612,1), (55131300,645549326659,1), (55811700,759401083909,0), (58052615,90104906237,1), (58203815,875764983362,0), (59243315,214221985862,1), 
  (60385500,1045689519034,0), (61425000,81889807159,1), (61794815,942126663362,0), (62445600,252667443034,0), (62785800,309593321659,1), (63476915,655527157862,1), 
  (64516415,1071843009737,1), (64827000,651148593409,0), (65026715,355136865737,0), (65858315,903761317112,1), (66897815,242218319612,1), (67548600,28696773034,1), 
  (67559315,311172252737,1), (67729415,790842770987,1), (68229000,142548530284,0), (69060600,880511149909,0), (69079500,823792651534,1), (69419700,880718530159,0), 
  (69959615,253416853112,0), (70110815,1039076930237,0), (70280915,440888599112,1), (71320415,857204450987,1), (72681215,383133199487,0), (72832415,90934427237,0), 
  (74382215,868402984487,0), (75572915,992520064112,1), (75913115,874002251237,0), (77103815,998119330862,1), (78464615,524048079362,1), (79485215,168494640737,1), 
  (80136000,1057095432784,1), (80165615,1009317864362,1), (80316815,717119092112,1), (81818100,320584474909,0), (81837000,263865976534,1), (82717115,659363692487,1), 
  (84369600,208599139909,1), (85220100,889843261159,0), (85419815,17210748362,0), (85438715,789080038862,0), (87601500,210465562159,1), (88300800,267598821034,0), 
  (88641000,324524699659,1), (89861315,326207320862,1), (90881915,1048512731612,0), (92874600,553887256159,0), (93074315,45207082112,1), (94934700,838724029534,1), 
  (95256000,952368406534,1), (95474615,1065310531862,0), (96106500,555753678409,0), (97656300,216272209159,0), (98026115,715356359987,1), (98177315,423157587737,1), 
  (98506800,897516330409,1), (98658000,443768343409,1), (99187200,1011368087659,1), (99897215,602437813862,0), (102278615,850671973112,1), (103439700,106153296409,0), 
  (106312500,107812338409,0), (106871315,867469773362,0), (107163000,789056459659,1), (108372600,392649111784,0), (108542700,960041475784,0), (108712800,449574990409,1), 
  (110934815,829104427112,0), (111774600,961907898034,0), (111804215,765749760737,0), (111955415,473550988487,0), (112805915,716185880987,1), (112965300,622219048534,1), 
  (112994915,889866840362,0), (113475600,168678441784,0), (114355715,415795588862,1), (115006500,963774320284,0), (116027100,56693106784,0), (116396915,782547560987,0), 
  (117757715,308476309487,1), (118748700,512100135784,1), (121130100,910581286159,0), (121329815,680827548362,1), (123001200,684744193909,0), (123881315,330873376487,0), 
  (124362000,912447708409,1), (125382600,5366494909,1), (127283315,223554097112,0), (128303915,945859507862,0), (130666415,422224376612,0), (131365715,957058041362,1), 
  (133698600,917839594909,0), (134257415,488586056612,1), (134918915,557539989737,1), (135418500,67891640284,0), (135958415,973855841612,1), (137300315,805774148987,0), 
  (137459700,409446912034,0), (137470415,207585817862,1), (140891315,872135828987,1), (141183000,14491225909,0), (141712200,582090970159,0), (141882300,71624484784,0), 
  (142033500,695735347159,1), (142732800,752868606034,0), (143583300,356253877909,0), (143734500,980364740284,1), (144433800,1037497999159,0), (144803615,48110405612,1), 
  (145114200,73490907034,0), (145313915,409263110987,0), (145964700,754735028284,1), (147865415,59308939112,0), (148516200,642749693284,1), (149226215,663096536987,0), 
  (149688000,359779342159,0), (149906615,426060911237,0), (150227915,613532657237,1), (150387300,416912601034,0), (151237800,20297872909,1), (152239500,247794007159,0), 
  (152458115,76106739362,0), (152768700,815393751409,1), (153818915,679894337237,1), (154469700,22164295159,0), (154639800,589556659159,1), (155150100,136016052409,1), 
  (155330915,991483162862,0), (156200315,928128496487,0), (156880715,691092870737,1), (157021200,988037809534,0), (157031915,398894098487,1), (157531500,534497202784,1), 
  (158722200,194808353284,0), (158751815,578174324612,0), (159583415,48939926612,0), (160622915,465255778487,0), (161114315,54539193362,1), (161784000,707141260909,0), 
  (161954100,196674775534,0), (161983715,1069043376362,0), (162124200,764067139534,0), (164686415,426890432237,1), (165167100,255259696159,0), (165186000,198541197784,1), 
  (165366815,189854806487,1), (166406315,606170658362,1), (167767115,132099406862,1), (168088415,319571152862,0), (168569100,824518482409,1), (168758100,257333498659,1), 
  (168787715,854404817612,1), (169419600,427903754284,1), (169438500,371185255909,1), (170318615,860004084362,0), (172189715,747085538237,1), (172340915,454886765987,0), 
  (172840500,940444042159,0), (173672100,600547812409,0), (174892415,104932594112,0), (175203000,317784841534,0), (176223600,488562477409,0), (177603300,659547493534,0), 
  (177943500,716473372159,0), (178483415,171294274112,0), (178964100,887251008034,1), (180675815,245847473987,1), (182735915,306609887237,1), (183076115,188092074362,1), 
  (183227315,973752151487,1), (184777115,673361859362,1), (186108300,1004835609784,1), (186648215,560443313237,1), (187110000,154472894659,1), (187328615,323407687487,0), 
  (187479815,31208915237,0), (188349215,1045713098237,0), (188981100,1006494651784,1), (189000000,949776153409,1), (189661500,42487559659,1), (189880115,1051312364987,1), 
  (190201415,160925261612,1), (192383100,497894588659,1), (194283815,894429205862,1), (194613300,272264876659,1), (194764500,896375739034,1), (195293700,386116633909,1), 
  (195615000,499761010909,0), (196465500,103146282784,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 2304798655111, [
  (5075915,1645170597998,0), (6747300,745713935611,1), (9668615,2804218815248,1), (10319400,490947298486,1), (10716300,1540498743736,1), (15848915,1848921693623,0), 
  (16302515,1244823025373,0), (17463600,3214990572361,1), (17860500,1030965469486,1), (20951915,3136753046123,0), (22426115,2790220648373,0), (24607800,2705457298111,1), 
  (26508515,586909182248,1), (28179900,2450690660986,1), (33652715,2389873075748,0), (35324100,1941157386736,0), (35721000,2990708831986,0), (49612500,922090838236,0), 
  (53184600,667324201111,0), (55142015,2064493463498,1), (55595615,1460394795248,1), (58657415,2233093606748,0), (60328800,157790926861,0), (63900900,3136600837861,1), 
  (64297800,952575734986,1), (67473000,2881834200736,0), (69373715,1703962898873,1), (71045100,2627067563611,0), (71442000,443042460736,1), (74476715,2991794251373,0), 
  (76007615,144567108998,0), (78189300,2117534289361,1), (79579715,1046049055748,0), (80657015,2036497129748,0), (81761400,1862767652236,1), (85193015,2462663543498,0), 
  (85760015,90751934123,0), (88905600,1353234377986,1), (89302500,2402785823236,1), (89842415,1121017016123,1), (92847515,1160834024123,0), (96049800,843701103736,1), 
  (96929915,2191099106123,0), (99621900,588934466611,0), (100018800,1638485911861,1), (112238915,2821016615498,0), (113910300,2803444466236,0), (115357415,1093020682373,0), 
  (117341915,875271419873,0), (117482400,2548677829111,0), (121054500,2293911191986,0), (122955215,2291885907623,0), (125023500,3088696000111,1), (128058215,346140711998,0), 
  (129135515,1336588785998,1), (131770800,1529611280611,1), (133671515,1762755199748,1), (135342900,1274844643486,1), (135739800,2324396088736,0), (142487100,765311369236,0), 
  (142884000,1814862814486,0), (146429015,1748757032873,1), (149631300,255778094986,1), (150511415,2779022114873,0), (153203400,1011457861,1), (155614415,833276919248,0), 
  (156775500,2979821368861,0), (160347600,2725054731736,0), (162305015,6762932873,1), (167491800,2215521457486,1), (168938915,1680943691123,0), (169392515,1076845022873,0), 
  (170923415,1463194428623,1), (172964615,1978326969623,0), (178605000,2500772991361,0), (181129415,805280585498,0), (185352300,941688271861,1), (186742715,2221895073248,0), 
  (187820015,3212343147248,1), (188924400,686921634736,1), (189321300,1736473079986,0), (196465500,1226939805736,1), (197005415,2296863033623,1), (200010515,2336680041623,1), 
  (202108415,351117837998,1), (203212800,2901431634361,1), (204092915,133368575498,1), (205113515,390934845998,1), (206784900,2646664997236,0), (209195915,1421199927998,0), 
  (210357000,2391898360111,1), (215886515,594685941623,1), (216340115,3224163821498,1), (221073300,1627598448736,0), (222463715,1535984896373,1), (224645400,1372831811611,0), 
  (226546115,2566249978373,0), (228217500,1118065174486,1), (229097615,3210165654623,0), (229607915,105372241748,1), (234200615,1264420458998,1), (237829415,2898784209248,1), 
  (242902800,1148550071236,1), (246078000,3077808536986,1), (246504515,1854520960373,1), (249650100,2823041899861,1), (250047000,639016796986,0), (250586915,2884786042373,0), 
  (255633215,206159043248,1), (256710515,1196607117248,0), (257674415,721291584248,1), (258241415,1582956522998,1), (258695015,978857854748,0), (262777415,2009122936748,0), 
  (267510600,1549208714236,1), (268447415,925042679873,1), (278226900,784908802861,0), (278623800,1834460248111,0), (281799000,530142165736,1), (285371100,275375528611,1), 
  (285768000,1324926973861,1), (287782115,1852343467748,0), (296513915,1540962022373,1), (299659500,2489885528236,0), (303628500,51093788236,1), (304111715,2739827247623,0), 
  (309214715,794082051998,0), (309271415,1526963855498,1), (310292015,1784530125998,0), (311822915,2170879531748,1), (316869215,2725829080748,0), (317520000,1216052342611,1), 
  (328236300,451752431236,1), (331808400,196985794111,0), (333709115,508519447748,0), (335380500,3175795705111,0), (336260615,1152435123998,0), (338952600,2921029067986,1), 
  (339349500,737003965111,0), (340910015,3044365144748,0), (341363615,2440266476498,1), (344992415,841053678623,1), (346096800,2411495793736,0), (346466615,494521280873,0), 
  (350065800,3206280601861,0), (353241000,1901962519486,0), (356813100,1647195882361,1), (357210000,2696747327611,1), (357693215,94173708248,0), (358203515,222956843498,0), 
  (363873515,2372453134748,1), (370450715,80175541373,1), (374673600,373362696736,0), (375070500,1422914141986,1), (375610415,2100888697373,1), (382697915,3170970787373,1), 
  (385786800,658614230611,0), (387800915,1225225591748,1), (388962000,2587872696361,0), (392534100,2333106059236,1), (392931000,149080956361,1), (400048115,1082444289623,1), 
  (403250400,1568806147861,1), (403620215,1983926236373,1), (403676915,2716808039873,0), (405151115,2370275642123,1), (406822500,1314039510736,0), (410394600,1059272873611,1), 
  (416377715,1969928069498,1), (424683000,40206325111,0), (432764015,356717104748,1), (435399300,2509482961861,1), (436279415,525317247998,1), (438971400,2254716324736,1), 
  (439368300,70691221861,1), (441382415,1813148600498,1), (442543500,1999949687611,0), (446115600,1745183050486,0), (451588415,1155234757373,0), (453176015,2274465966623,1), 
  (453629615,1670367298373,0), (456831900,980883139111,0), (457201715,2571849245123,1), (457228800,2030434584361,0), (457258415,71154500498,1), (458732615,2958198650873,0), 
  (460404000,726116501986,1), (462304715,626104049498,1), (462815015,754887184748,1), (463976100,471349864861,1), (464373000,1520901310111,1), (468938615,2300284807748,0), 
  (474692400,2940626501611,0), (475118915,1344987686123,1), (475572515,740889017873,0), (477613715,1256021558873,1), (478264500,2685859864486,1), (488980800,1921559953111,1), 
  (491448515,2232471465998,0), (492552900,1666793315986,1), (496551515,286726270373,1), (498082415,673075676123,0), (498536015,68977007873,0), (499697100,1157260041736,0), 
  (500066915,455326413623,0), (500094000,2206811486986,1), (503185415,1960907028623,0), (505169915,1743157766123,1), (510413400,392960130361,0), (510783215,3159772253873,1), 
  (510810300,1442511575611,0), (512314115,312545111498,0), (515886215,1214027058248,1), (516396515,1342810193498,1), (517557600,3117003404236,0), (517954500,932978301361,0), 
  (522520115,2888207816498,1), (529154015,1328812026623,0), (539927015,1532563122248,0), (541401215,1186030724498,0), (542562300,1333636944361,0), (545483615,2216295806498,1), 
  (546531300,2128421752486,1), (549706500,824103670111,1), (551607215,528116881373,1), (551663915,1260998684873,0), (552117515,656900016623,1), (553278600,569337032986,0), 
  (553675500,1618888478236,1), (556766915,2548830037373,0), (558241115,2202297639623,0), (558751415,2331080774873,0), (562323515,3232562721623,0), (563994900,3038613669736,1), 
  (564364715,514118714498,1), (564391800,854588566861,1), (567567000,2783847032611,1), (570998615,2188299472748,1), (576101615,242554277123,1), (579673715,1144036223873,0), 
  (582252300,2814331929361,1), (588999600,1255247209861,1), (589396500,2304798655111,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 2207324205739, [
  (3658415,2251676440427,0), (5642915,1870615231052,1), (7230515,272335644302,0), (10802615,1526571396302,0), (12474000,1266336321364,0), (14374715,2780807148302,1), 
  (20412000,2431294875739,1), (21149100,2654954475364,0), (21518915,2055702104177,0), (23503415,1674640894802,0), (23700600,2682950809114,1), (25515000,2487287543239,1), 
  (27075515,2928876646802,1), (28663115,1330597060052,1), (31128300,3195594787114,1), (33396300,2142621567739,1), (33906600,2794936144114,0), (39379415,1859727767927,0), 
  (46523615,1134622723802,0), (48478500,2739254546989,0), (50095715,2388858475802,1), (59224415,1282692222302,1), (60812015,2917989183677,1), (67956215,2192884139552,0), 
  (69627600,3186884816614,1), (70137900,605622844864,1), (72689400,633619178614,1), (75100415,1467779095427,0), (77084915,1086717886052,0), (82244615,742674051302,0), 
  (83916000,2050233666364,0), (84426300,2702548242739,0), (85816715,1996909803302,0), (90549900,829593514864,1), (94122000,2162219001364,0), (94945415,890743549802,0), 
  (96533015,2526040511177,1), (98517515,2144979301802,0), (99225000,2218211668864,1), (100018800,717919250239,0), (103677215,1800935467052,1), (104838300,2926518912739,0), 
  (105121800,773911917739,0), (112266000,205586342614,0), (112776300,857900918989,0), (112805915,694769213552,1), (114393515,2330066174927,0), (116064900,1109556852364,0), 
  (116378015,1949004965552,1), (117965615,350725378802,0), (121537715,1604961130802,0), (127801800,3178485916489,1), (130353300,3206482250239,1), (130666415,498794877302,0), 
  (133415100,653216612239,0), (134238515,1753030629302,0), (135826115,154751042552,1), (139398215,1408986794552,1), (140332500,513546013864,1), (146542415,683881750427,1), 
  (148497300,1249849591489,1), (152099015,1557056293052,0), (156888900,1557498192364,0), (157258715,1213012458302,1), (159440400,1585494526114,0), (166387415,106846204802,1), 
  (167975015,1742143166177,1), (178605000,933491020114,0), (181156500,961487353864,1), (181893600,1185146953489,0), (182263415,291933077927,0), (184247915,3144448416677,1), 
  (186259500,1017480021364,0), (190058400,1921450531114,0), (191872800,1725787265239,0), (192979715,821063785802,1), (194140800,672814045864,0), (194651100,1325128622239,0), 
  (197202600,1353124955989,1), (197712900,2005439532364,1), (202815900,2061432199864,0), (205367400,2089428533614,1), (205680515,969133284302,0), (210840215,625089449552,0), 
  (211774500,1297443358864,0), (219655800,952777383364,0), (219968915,2752499744177,1), (220166100,1605091959739,1), (223541015,773158948052,1), (225128615,2408455909427,0), 
  (227083500,1465421361364,1), (228700715,429115113302,1), (230145300,2145732271489,1), (232696800,2173728605239,0), (237829415,2556525407927,1), (239417015,958245821177,1), 
  (242109000,552429810739,0), (242619300,1204744387114,1), (244660500,580426144489,1), (253705415,2741612281052,1), (254866500,692411479489,0), (255150000,1773381032614,0), 
  (255660300,2425695608989,1), (259969500,748404146989,1), (260849615,2016507236927,0), (263314800,2509684610239,0), (264421715,37166440802,0), (265582800,1456711390864,0), 
  (267907500,1913362701364,1), (271565915,2545637944802,0), (271706400,2817333211114,0), (273010500,1969355368864,1), (273550415,2164576735427,1), (275138015,566297148677,0), 
  (276809400,2873325878614,0), (277122515,185235939302,0), (278710115,1820532900677,1), (280381500,972374816989,0), (282282215,3074768652677,0), (282933000,1000371150739,1), 
  (285484500,1028367484489,1), (288036000,1056363818239,0), (288546300,1708678394614,1), (289426415,2349663608552,1), (291097800,1736674728364,0), (291410915,1968602399177,1), 
  (291608100,2388989304739,0), (292998515,370322812427,0), (294159600,2416985638489,0), (297221400,3097296548614,0), (299262600,2472978305989,1), (303855300,1876656397114,0), 
  (307286915,2153689272302,0), (308958300,1932649064614,0), (309271415,1772628062927,1), (312530400,31698002989,0), (314431115,1428584228177,0), (317633400,87690670489,0), 
  (318003215,2682819980177,0), (325147415,1957714936052,1), (332291615,1232609891927,0), (337535100,2892923312239,0), (341901000,2725256380114,0), (342638100,2948915979739,1), 
  (343007915,1761740599802,0), (346580015,3015976351802,0), (350152115,1036635555677,0), (355905900,507635676739,0), (357947100,3116893982239,1), (358457400,535632010489,1), 
  (363560400,591624677989,1), (364440515,2820002015552,1), (366425015,2438940806177,0), (367132500,1924250164489,0), (371584715,2094896971427,1), (372519000,3061212385114,1), 
  (375580800,507946747114,0), (378728915,1369791927302,1), (380173500,3145201386364,0), (380713415,988730717927,1), (380910600,135284437864,0), (382301015,2624027679302,0), 
  (383972400,815595347989,0), (384285515,2242966469927,0), (385873115,644686883177,0), (386013600,191277105364,0), (387828000,3229190387614,1), (389445215,1898922635177,1), 
  (393441300,703921083364,1), (397750500,2260206169489,0), (398573915,792756381677,0), (400302000,2288202503239,0), (402853500,2316198836989,1), (403363800,2968513413364,0), 
  (403733615,448712546927,1), (415611000,2456180505739,1), (416121300,3108495082114,0), (418022015,2232079006802,0), (420006515,1851017797427,1), (421507800,1011880754614,0), 
  (421594115,252738210677,0), (427347900,1291533021739,0), (432310415,781868918552,1), (432450900,1347525689239,0), (434294915,400807709177,1), (435882515,2036104670552,1), 
  (437867015,1655043461177,1), (441126000,2736143843239,0), (443026715,1310999626427,1), (450170915,585894582302,0), (452155415,204833372927,0), (452352600,919181782864,0), 
  (454167000,723518516989,0), (454904100,947178116614,0), (457315115,3094366086302,1), (457965900,1627489026739,0), (459780300,1431825760864,0), (460887215,1115025290177,0), 
  (468031415,389920246052,1), (471603515,1644155998052,1), (472764600,1143152452864,1), (473274900,1795467029239,0), (473588015,1263094788677,1), (478377900,1851459696739,0), 
  (485891915,193945909802,1), (489464015,1448181661802,1), (491448515,1067120452427,1), (493036115,2702417413802,0), (494991000,1171459856989,0), (496608215,723076617677,0), 
  (498279600,1423115790364,1), (500094000,1227452524489,0), (500604300,1879767100864,1), (503752415,3231548121677,1), (505736915,2850486912302,0), (510896615,2506443077552,1), 
  (512568000,286464640114,1), (516140100,1619090126614,0), (523057500,1479419528239,0), (525185015,1056232989302,0), (527877000,454442642614,1), (528757115,2310468741302,0), 
  (533490300,1162749886489,1), (541457915,2458538239802,0), (541655100,1899053464114,1), (543045515,860258653052,0), (546531300,2383701108364,1), (546617615,2114494405052,1), 
  (551634300,2439693775864,0), (557333915,2643625112927,1), (558495000,790398647614,0), (561046500,818394981364,1), (564108300,1498705891489,0), (564478115,1918520068802,1), 
  (567170100,2179016801614,1), (568984500,1983353535739,1), (575194415,2447650776677,0), (576865800,1638687560239,1), (579927600,2318998470364,1), (580751015,87248771177,0), 
  (585540900,3027305714239,1), (585910715,2976781484552,1), (589396500,2207324205739,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 6194839513259, [
  (350915,441003447037,1), (1341900,4895394866759,1), (1512000,14006335080134,0), (2192400,8413600808009,0), (2362500,3512375979509,1), (4743900,4956053589884,0), 
  (4792415,6089004555787,1), (6955200,11300956028759,0), (7154915,4323161727037,1), (9336600,12744633639134,1), (10556915,6264240867037,0), (13108415,7720050222037,0), 
  (13958915,8205320007037,1), (14809415,8690589792037,1), (15659915,9175859577037,1), (16699415,12882781545787,0), (17549915,13368051330787,1), (18522000,297463653884,0), 
  (19061915,11116938717037,0), (23625000,7394534259509,1), (24664500,10137656516384,0), (25496100,9529721313509,0), (26006400,8838211869884,0), (26716415,1472201740162,0), 
  (27367200,11664908367509,1), (28917000,13716521180759,1), (29267915,2928011095162,1), (29456915,6149663278912,0), (29748600,13108585977884,0), (29767500,3222562080134,1), 
  (30769200,11725567090634,1), (30958200,10950483406259,1), (32300100,9651038759759,1), (34511400,1983776156759,1), (34559915,9061281988912,1), (35532000,600757269509,1), 
  (36061200,4035388970009,0), (36071915,6810169375162,1), (36922415,7295439160162,1), (37111415,10517091343912,0), (38623415,8265978730162,1), (39274200,4871131377509,1), 
  (39784500,4179621933884,1), (40313700,7614253634384,1), (41164200,11132459575634,0), (41363915,12943440268912,1), (42165900,5623299544259,1), (42214415,13428710053912,0), 
  (42875915,10692327655162,0), (43064915,13913979838912,0), (43726415,11177597440162,1), (44576915,11662867225162,1), (44765915,872354367037,0), (45076500,10501608855134,0), 
  (46277915,12633406795162,0), (46928700,8510654765009,0), (47268900,12720370149884,1), (47609100,2917920492884,0), (48167915,2813433507037,0), (49018415,3298703292037,1), 
  (49868915,3783973077037,0), (49990500,4361598103259,1), (50160600,13472538316634,1), (50530415,1047590678287,0), (50719415,4269242862037,1), (52231415,2018130248287,0), 
  (52371900,5805275713634,1), (53081915,2503400033287,0), (53932415,2988669818287,1), (54413100,3039237939134,1), (55773900,5865934436759,1), (58174200,11435753191259,1), 
  (58373915,8636670927037,1), (58665600,6618102603509,1), (59175900,5926593159884,0), (59885915,6385558313287,0), (60536700,8753289657509,0), (60736415,6870828098287,1), 
  (61586915,7356097883287,0), (62437415,7841367668287,1), (62918100,10196967267884,0), (66150000,1146685777634,1), (66689915,10267716593287,1), (66878915,13489368777037,0), 
  (67729415,13974638562037,1), (68390915,11238256163287,1), (70942415,12694065518287,1), (72783900,6169228052384,0), (72954000,1268003223884,0), (73634400,9687433993634,1), 
  (74825100,3403190277884,0), (76045415,1593519186412,0), (76185900,6229886775509,0), (78397200,12574789214384,0), (79587900,6290545498634,1), (80778600,6301782884,1), 
  (82849415,5475677466412,0), (83038415,8697329650162,1), (83349000,674895708884,1), (84550415,6446217036412,0), (85201200,12696106660634,1), (85400915,6931486821412,0), 
  (87601500,4253760373259,1), (89113500,12065255940134,0), (89842415,12579487930162,1), (90153000,796213155134,1), (90503915,9843105531412,0), (92204915,10813645101412,0), 
  (92345400,3014974449884,0), (92685600,7224689834759,1), (93905915,11784184671412,1), (94745700,8584793204384,0), (95067000,8668367445134,0), (95795915,1964211383287,0), 
  (96938100,10803554499134,1), (98158415,198368554537,1), (98809200,12938741553134,0), (99859415,1168908124537,1), (100359000,978189324509,0), (101560415,2139447694537,0), 
  (102041100,3888460062884,1), (103572000,1813931732009,0), (105462000,8075259930134,0), (106001915,7787448803287,0), (107503200,5309222155634,0), (107513915,5536336189537,1), 
  (107702915,8757988373287,1), (108364415,6021605974537,0), (110376000,1935249178259,1), (110716200,6144964563134,1), (111755700,8888086820009,0), (112805915,11669607083287,1), 
  (113467415,8933224684537,1), (113607900,6897132729884,1), (113656415,12154876868287,1), (113948100,11106848114759,1), (114506915,12640146653287,0), (115168415,9903764254537,0), 
  (115819200,13242035168759,0), (116018915,10389034039537,0), (116207915,13610686223287,1), (116518500,11775442040759,1), (116869415,10874303824537,1), (117350100,11167506837884,0), 
  (118370700,9784487950634,1), (118559700,9009404266259,0), (118710900,13994203335509,0), (119731500,12611184448259,0), (120771000,1342141663259,1), (121310915,2510139891412,0), 
  (121972415,13785922534537,0), (122161415,2995409676412,1), (122822915,259027277662,0), (123673415,744297062662,1), (124523915,1229566847662,0), (125004600,794865183509,1), 
  (127386000,2238542793884,0), (129276000,8499870992009,1), (129626915,4141185557662,1), (129767400,3682220404259,0), (130107600,7891935789134,0), (130617900,7200426345509,1), 
  (131327915,5111725127662,0), (132178415,5596994912662,1), (133028915,6082264697662,0), (133868700,2276285999384,0), (133879415,6567534482662,0), (135380700,10087781566259,1), 
  (135569700,9312697881884,1), (137470415,11730265806412,1), (137592000,2420518963259,1), (138131915,8993883407662,1), (138631500,5163641220134,1), (139822200,12891562546259,0), 
  (139832915,9964422977662,0), (140683415,10449692762662,0), (142884000,8742505884509,0), (143545500,13035795510134,0), (143885700,3233345853134,0), (145926900,467308078634,1), 
  (146267100,4677023463509,0), (147487415,319686000787,1), (147676415,3541338184537,1), (148648500,6120701073884,1), (149688000,8863823330759,0), (150028200,13073538715634,0), 
  (150519600,8255888127884,1), (151029900,7564378684259,0), (154291415,4201844280787,0), (155792700,10451733905009,1), (155992415,5172383850787,0), (156643200,13969939846259,0), 
  (156842915,5657653635787,1), (157682700,2700897061259,0), (159043500,5527593558884,0), (159583415,10335115174537,1), (160433915,10820384959537,1), (160555500,13339089125759,0), 
  (161084700,2761555784384,1), (161595000,2070046340759,1), (161945915,8569272345787,0), (162445500,5588252282009,1), (163646915,9539811915787,0), (165658500,6423994689509,0), 
  (166387415,205108412662,1), (167189400,4349466358634,1), (167529600,8559181743509,0), (167899415,11966160840787,0), (168088415,1175647982662,1), (168380100,12077387684759,1), 
  (168749915,12451430625787,0), (169600415,12936700410787,0), (171301415,13907239980787,0), (171801000,2252022510134,0), (172292400,11446536964259,0), (172632600,1644087307259,1), 
  (172991700,9979943836259,0), (173002415,865614508912,0), (173842200,13498149777509,0), (174892415,5057806262662,0), (175014000,3087764917634,1), (175184100,12198705131009,0), 
  (175553915,2321423863912,1), (176404415,2806693648912,1), (177254915,3291963433912,1), (178955915,4262503003912,1), (179806415,4747772788912,1), (182158200,7418797748759,1), 
  (182857500,5952204620759,1), (184199400,4652759974259,1), (184909415,7659391498912,0), (185759915,8144661283912,0), (186610415,8629931068912,0), (186799415,11851583252662,1), 
  (187460915,9115200853912,1), (187960500,13049275226384,0), (188451900,8231624638634,1), (188792100,12441340023509,1), (189812700,11058321136259,0), (191173500,13885017633884,1), 
  (191713415,11541549778912,0), (191902415,751036920787,1), (192213000,2615974848884,1), (192752915,1236306705787,1), (193414415,12512089348912,1), (194264915,12997359133912,1), 
  (196465500,6194839513259,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 8207190349753, [
  (2562215,12826234607429,0), (3213000,6481786669753,1), (3941915,5766907207304,1), (5283815,4467462560804,0), (5453915,13578402774179,1), (5764500,5935858161628,0), 
  (6134315,7985668502054,1), (6493415,2309359989179,1), (9166500,9878675164753,0), (10386815,11564533166429,1), (10867500,4844001145378,0), (11407415,10181514279179,1), 
  (11718000,9332746656628,1), (12938315,8106985948304,0), (13608000,9966293320378,1), (13807715,1739167991804,0), (14269500,8786818148503,1), (16170215,13068869499929,0), 
  (16699415,2491336158554,1), (17860500,4385690792878,0), (19372500,7694961132253,0), (19912415,3327078566054,0), (20933015,1944059678804,1), (21073500,2660287112878,0), 
  (21802415,9588406764179,1), (21924000,7149032624128,0), (22963500,3293833776628,1), (23814000,7782579287878,0), (24475500,6603104116003,1), (26546315,8349620840804,1), 
  (26716415,3448396012304,1), (27027000,6057175607878,1), (27877500,10545921119128,0), (29438015,9101789007554,0), (30429000,9999992611003,0), (31279500,476573080378,0), 
  (31468500,6144793763503,1), (32130000,4965318591628,1), (32858915,13288588874804,1), (34030715,2878204014929,1), (35721000,564191236003,1), (36071915,112166240429,0), 
  (37092515,12741312395054,1), (37111415,2855288497304,0), (37233000,3873461575378,1), (39123000,4507008239128,1), (39784500,3327533067253,1), (40834715,2999521461179,1), 
  (42195515,5826217958804,1), (42336000,2781604559128,1), (43186500,7270350070378,1), (43556315,8652914456429,0), (43726415,3751689627929,1), (44226000,3415151222878,0), 
  (44887500,2235676051003,0), (45076500,7903896734128,0), (45616415,10013017826054,1), (47298515,12923288564429,0), (48289500,6178493054128,1), (49329000,2323294206628,1), 
  (49990500,1143819034753,1), (50379215,12900373046804,1), (50700515,12983947287554,1), (50841000,5632564546003,0), (53932415,3933665797304,0), (54102515,13044606010679,1), 
  (54442715,3242156353679,1), (54971915,6676788054179,0), (55093500,51962018503,0), (55944000,4540707529753,1), (56983500,685508682253,0), (57645000,13518198552253,1), 
  (58495500,3994779021628,1), (59224415,10255652718554,0), (59715815,5438002130804,0), (59885915,536777302304,1), (60196500,12972270044128,0), (62086500,13605816707878,1), 
  (62748000,12426341536003,0), (63136715,9624801998054,0), (63598500,2902922005378,0), (63968315,9016866795179,0), (64988915,7633847907929,1), (66028415,10376970164804,1), 
  (66349715,10460544405554,0), (66519815,5559319577054,0), (67189500,12513959691628,0), (67389215,13203666662429,0), (67710515,13287240903179,1), (67851000,11334484519753,1), 
  (68561015,2793281802554,0), (68701500,1811064989128,0), (71112515,13347899626304,0), (71452715,3545449969304,1), (73804500,719207972878,0), (74004215,87902751179,0), 
  (74193215,13324984108679,1), (74514515,13408558349429,0), (74844000,10876174167253,0), (75383915,7040740392929,1), (76895915,840070917929,0), (77935415,3583193174804,1), 
  (78057000,9150770487253,1), (78785915,7101399116054,0), (78907500,13639515998503,0), (80608500,8604841979128,1), (80797500,260897620378,1), (81459000,13093587490378,0), 
  (81828815,12838366352054,0), (81998915,7937141523554,1), (84380315,9380819133929,1), (85050000,8692460134753,1), (85711500,7512984962878,0), (86562000,12001730474128,0), 
  (87272015,10132987300679,1), (88141415,3765169344179,1), (88452000,12635277137878,1), (88632815,12959683798304,0), (89502215,6591865841804,0), (89964000,1932382435378,0), 
  (91014215,391196366804,1), (91203215,13628277724304,0), (91354415,4600911751679,0), (91665000,10909873457878,0), (92885315,2526383420804,0), (93555000,11543420121628,0), 
  (95455715,3194977346804,1), (96768000,9818016441628,0), (97137815,6105248085179,0), (97807500,5962817594128,1), (99197915,7465351454804,0), (99519215,7548925695554,1), 
  (100170000,13760833444753,0), (103761000,9359706089128,0), (104300915,550257018554,1), (104422500,8180230917253,0), (105661715,3376953516179,0), (106312500,8813777581003,0), 
  (107513915,1385999426054,0), (108534515,2980538804,1), (108553415,4129121682929,1), (109044815,13323636137054,0), (109525500,7088373901003,0), (110565000,3233175053503,1), 
  (111415500,7721920564753,1), (111426215,755148705554,0), (112276715,4273354646804,1), (112805915,7707986347304,1), (112927500,11031190904128,0), (113316215,7016476903679,1), 
  (113637515,7100051144429,1), (114317915,1507316872304,0), (114817500,11664737567878,0), (114998315,9926747642054,1), (115168415,5025522813554,1), (115479000,10485262396003,0), 
  (116518500,6630063548503,0), (116718215,7077135626804,1), (118030500,9939333887878,0), (119070000,6084135040378,0), (120582000,9393405379753,0), (124173000,4992278024128,0), 
  (124694015,10800233255054,0), (125544515,306274154429,0), (125685000,8301548363503,0), (126905315,3132970652054,1), (127386000,3266874344128,1), (127575000,8935095027253,0), 
  (128236500,7755619855378,1), (128625215,283358636804,0), (129475715,3801564578054,1), (130788000,7209691347253,0), (131157815,6711835316429,0), (131327915,1810610487929,0), 
  (132489000,2175017327878,0), (133339500,6663762839128,0), (136260815,13808905922054,1), (136430915,8907681093554,0), (137470415,11650803350429,1), (137791715,11734377591179,1), 
  (138442500,5571905822878,0), (140143500,537231803503,0), (140853515,7585320929429,1), (141722915,1217502972929,0), (142573415,4735708914179,1), (143545500,4480048806628,0), 
  (145246500,13457539829128,1), (145446215,1361735936804,1), (145956515,670226493179,0), (146097000,3934120298503,1), (148167815,7015128932054,0), (148337915,2113904103554,0), 
  (148648500,3388191790378,1), (151200000,2842263282253,1), (151569815,7075787655179,1), (152590415,5692768767929,1), (153751500,2296334774128,1), (154791000,12453300968503,0), 
  (156303000,1750406266003,1), (157153500,6239151777253,1), (157882415,12014755689179,0), (158004000,10727897288503,0), (159054215,1604370829304,0), (159224315,10715311042679,0), 
  (161406000,658549249753,1), (162116015,11467479209429,1), (162796415,5874744937304,1), (163107000,9636040272253,0), (163957500,112620741628,1), (164327315,3800216606429,0), 
  (165847500,746167405378,1), (166509000,13578857275378,1), (167219015,4552384773179,1), (171612000,12487000259128,0), (172462500,2963580728503,1), (175014000,2417652220378,1), 
  (175203000,8085872903503,1), (176904000,3051198884128,0), (178955915,2659832611679,0), (179126015,11770772825054,1), (179266500,10849214734753,1), (179466215,1968323168054,0), 
  (180486815,585304280804,0), (181156500,11482761398503,1), (181818000,10303286226628,0), (182868215,2028981891179,1), (183057215,1253898206804,1), (183378515,1337472447554,0), 
  (183708000,10936832890378,1), (184369500,9757357718503,1), (184558500,1413413359753,1), (184739315,4164168945179,0), (185759915,2781150057929,1), (187771500,13700174721628,1), 
  (188160215,8350968812429,0), (189661500,321556343503,0), (190323000,13154246213503,0), (191373215,9186711219929,1), (192412715,11929833476804,0), (192734015,12013407717554,0), 
  (192874500,12608317705378,1), (193263215,1435874376179,0), (193584515,1519448616929,0), (194764500,13241864369128,1), (196136015,12074066440679,0), (196154915,2188042542929,1), 
  (196465500,8207190349753,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 1975100572768, [
  (1156680,23649675519793,0), (2143260,20624018410318,1), (2687580,18954690349918,1), (3674160,15929033240443,1), (3975935,5319136216874,0), (4894475,21107388671849,1), 
  (6974100,5808731874268,1), (7037735,7502850249374,0), (7280280,4869734840293,0), (8568635,8594707265624,0), (9215015,5692793951324,0), (9827375,16218295587974,0), 
  (10716300,19553998534393,0), (12276815,7876507983824,1), (14420075,19493866636724,0), (19901700,16605984590518,1), (21976920,10241671360243,0), (26637660,21169946918443,0), 
  (28198175,4098682707599,0), (29729075,5190539723849,1), (33305580,720678178543,0), (34292160,22916918144443,1), (34530300,22186587118018,0), (36771215,124323168449,1), 
  (37898280,11857619744293,0), (38204460,10918622710318,1), (38816820,9040628642368,0), (39123000,8101631608393,1), (40347720,4345643472493,1), (40653900,3406646438518,0), 
  (44391695,19011023200649,0), (44396100,17151913098643,1), (48920760,3275623596568,0), (51433835,13944806645249,0), (52692575,21568394967599,1), (53270915,20299414479824,0), 
  (56332715,22483128512324,1), (56643300,4813928815018,0), (58106160,327609652693,0), (58174200,118943645143,1), (62456315,1628659501949,0), (65211935,23771519791499,1), 
  (66679200,24479486852143,1), (66742835,24863376807749,1), (68210100,19784501682268,1), (70965720,11333528376493,1), (71033760,11124862368943,1), (72496620,6638543206618,1), 
  (74027520,1943558036743,1), (74333700,1004561002768,1), (74397335,5100764813624,0), (75315875,20889017268599,1), (76574615,3290708515574,0), (77701680,15897490704418,1), 
  (78717875,14908067168474,0), (79232580,11202505534543,1), (80219160,8176848425068,1), (81069660,5568523330693,0), (81167315,6566279564324,1), (82970375,1126405274474,0), 
  (84131460,21400450066318,1), (85760015,9841850613074,1), (88792200,7106828549143,1), (90323100,2411843379268,1), (100150475,4972168320599,0), (103484435,624151046999,1), 
  (104033160,10809437008693,0), (104130815,22944134808074,0), (104743175,8247739369349,0), (105321515,6978758881574,0), (106176420,4236457770868,1), (107707320,24763369676368,0), 
  (107775360,24554703668818,0), (107804975,10431453401849,0), (108689495,14425223732399,0), (110769120,15373399336618,1), (111751295,16608937764899,1), (113898960,5774762989318,0), 
  (116280360,23693349800443,0), (117505080,19937361664543,0), (120260700,11486388358768,0), (120936695,23160079862399,1), (121791600,6791403188893,0), (126996660,16050350686693,1), 
  (129815915,24448471141574,1), (131346815,318431082449,0), (133732620,20614313014618,0), (134719200,17588655905143,1), (135875880,14041333776793,1), (136182060,13102336742818,0), 
  (136245695,8856752949524,0), (137712960,8407351572943,0), (139307495,11040466982024,0), (139613675,16303217800349,1), (139924260,1625706327568,0), (141387120,22361284240618,1), 
  (141756935,2698679377874,1), (142675475,18486931832849,0), (142918020,17666299070743,0), (145465115,1980480096074,0), (148123080,1703349493168,1), (148526915,4164194128574,0), 
  (149139275,14689695765224,0), (149717615,13420715277449,0), (150329975,23946216914099,1), (151860875,25038073930349,1), (153634320,10023299956993,1), (155471400,4389317753143,0), 
  (156181415,9623479209824,0), (157002300,24916229658643,1), (158903015,19971857374949,0), (159213600,18134584413268,1), (161901180,9892277115043,0), (163189535,17984677605374,0), 
  (165332795,4380139182899,1), (165638975,9642890001224,1), (169313135,22352105670374,0), (170844035,23443962686624,1), (172991700,1101614959768,0), (173021315,21633906388574,1), 
  (177579995,13114995312899,0), (177584400,12238556525518,1), (179417075,19469603147474,1), (180641795,15298709345399,0), (182172695,16390566361649,1), (182206715,2963151410699,0), 
  (183639960,18889178928943,0), (189214835,11324349806249,1), (190473575,18947938128599,1), (193195175,4074419218349,0), (193505760,13854504909568,0), (193535375,21131652161099,1), 
  (194050080,12185176849168,0), (195580980,7490191679293,1), (196869335,16783634887499,1), (197515715,13881721573199,0), (199867500,19566130279018,0), (200577515,16065435605699,0), 
  (201768215,100059679199,0), (202108415,17157292621949,1), (203235480,9237162905293,0), (205136195,7546524530024,1), (205140600,3394514693893,1), (206297280,25069089640918,1), 
  (208197995,9730238562524,1), (208504175,14992989380849,0), (211808520,8167143029368,0), (212178335,2480307974624,1), (214870320,23999069764993,0), (217077215,11018629841699,0), 
  (217383395,16281380660024,0), (218850660,11792108323318,1), (219531060,9705448247818,1), (221091575,15563181378224,1), (224731715,16477914922949,0), (225071915,8313250790324,1), 
  (226262615,17569771939199,1), (226573200,13330413541768,0), (227423700,10722088447393,0), (227487335,13398878137124,1), (227729880,9783091413418,1), (227793515,18661628955449,0), 
  (228716460,6757434303943,0), (228954600,6027103277518,0), (229630595,25016236790024,1), (231097860,24676021115068,0), (231778260,22589361039568,1), (232692395,1978053747149,0), 
  (233241120,18103041877243,0), (233547300,17164044843268,0), (236609100,7774074503518,0), (238203635,21041877250874,1), (238446180,2140092299668,1), (239977080,22667004205168,1), 
  (241507980,17972019035293,1), (241814160,17033022001318,0), (241911815,20323677969074,1), (244875960,7643051661568,0), (245585975,7810996562849,1), (246164315,6542016075074,0), 
  (246776675,17067517711724,0), (247019220,1070072423743,0), (248307575,18159374727974,0), (249536700,18571327219768,0), (251067600,13876342049893,1), (253512635,6738550337999,1), 
  (259572600,13014988181518,0), (261103500,8320003011643,1), (262085675,2764190798849,1), (263927160,24882260773693,1), (264228935,14381549451749,1), (265759835,15473406467999,1), 
  (266920920,15700956441493,1), (268451820,11005971271618,0), (268549475,24188851806599,0), (272495795,5144439094274,0), (273656880,20264918769418,0), (274026695,6236296110524,1), 
  (274332875,11499046928849,1), (277088495,8420010143024,1), (278555760,5240966225818,0), (280184315,22398206299949,1), (281681195,11695581191774,1), (284373180,12621919655668,0), 
  (285389375,10977381909974,0), (287809200,2084286274393,1), (293622215,15167686503449,0), (293962415,7003022370824,1), (295153115,16259543519699,1), (295463700,3831257500393,0), 
  (296105675,18620381023724,0), (296684015,17351400535949,1), (296926560,24566835413443,0), (297024215,9186736403324,0), (298214915,18443257552199,0), (300051995,24797865386774,0), 
  (300600720,13298871005743,0), (301582895,667825327649,0), (302199660,8395219828318,0), (303662520,3908900665993,1), (303730560,3700234658443,1), (304950875,8114290178474,1), 
  (305563235,18639791815124,0), (308625035,20823505847624,0), (308867580,13167848163793,1), (309271415,17921592533324,1), (310398480,8472862993918,1), (310462115,1956216606824,1), 
  (313154100,21889688143,1), (313523915,4139930639324,0), (314378820,21487798627618,0), (314685000,20548801593643,1), (317746800,11158831253893,1), (319647515,8507358704324,1), 
  (319958100,4377186008518,1), (321178415,9599215720574,0), (321489000,24904097914018,0), (321518615,1434551587949,1), (322403135,5428321918499,0), (326077295,18137537587649,0), 
  (326626020,9149814343993,0), (328769280,2576835106168,0), (330606360,22164749977693,1), (331588535,11979464015999,1), (332205300,17261098800268,0), (332507075,2545819395599,0), 
  (334650335,14163178048499,1), (338328900,23703055196143,1), (340161575,8005104476849,0), (340404120,17338741965868,0), (341386295,3834210674774,1), (341390700,14313084856393,0), 
  (342547380,10765762728043,0), (346527720,23780698361743,0), (348126660,18877047184318,0), (349074815,21087977880449,1), (349895700,13451730988018,0), (352102595,11477209788524,0), 
  (353633495,12569066804774,1), (353637900,1975100572768,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 38923100968403, [
  (539915,36576092868004,0), (3091415,12919190849254,0), (7824600,22994120275778,1), (8194415,7641881937379,0), (10745915,26021475044254,0), (15479100,33912690438278,1), 
  (18540900,13058221427903,0), (23503415,33846450327379,0), (30788100,13713335637653,1), (39973500,35222918857778,1), (41363915,36394116698629,0), (42865200,41216000702528,1), 
  (47628000,4104993894653,1), (49018415,7459905768004,1), (52220700,35878033067528,1), (54121415,2182596856129,1), (55282500,15023564057153,1), (56672915,20562189963004,0), 
  (61775915,15284881051129,1), (62937000,25942134219653,1), (64467900,36533147277278,0), (68890500,11080747054028,0), (77084915,41489449441129,0), (78246000,5742779419028,0), 
  (79636415,17832547422379,0), (81137700,11735861263778,1), (82838700,37515818591903,0), (84739415,12555238510504,1), (88792200,22654431426278,0), (91854000,1799962415903,0), 
  (93555000,27579919744028,0), (94945415,2000620686754,1), (96446700,33573001588778,0), (98147700,17316463791278,0), (100048415,38759806900504,1), (101209500,38498489906528,1), 
  (102599915,15102904881754,1), (105802200,28235033953778,0), (107333100,38826047011403,0), (110254415,28205189076754,0), (111755700,13373646788153,0), (114817500,34555672903403,1), 
  (115357415,22927880164879,1), (116518500,18299135105903,0), (117908915,41307473271754,0), (123011915,36030164359879,1), (130666415,7095953429254,1), (133217915,25475546536129,0), 
  (134719200,4092862150028,0), (136420200,29872819478153,1), (138320915,20198237624254,0), (140872415,38577830731129,0), (142373700,15011432312528,0), (145435500,36193458427778,1), 
  (145975415,33300521819254,1), (148526915,9643619800504,0), (150028200,25930002475028,1), (153090000,5075533464653,1), (153629915,4366310888629,0), (154791000,30855490792778,0), 
  (156181415,22745903995504,1), (159383700,20592034840028,0), (160744500,15994103627153,1), (161284415,17468595083629,0), (163835915,35848188190504,1), (168399000,26912673789653,1), 
  (168569100,65122934528,0), (168938915,30570879278629,0), (170100000,10656135992153,0), (176053500,37831243952153,1), (176593415,1636668348004,0), (180646200,27567787999403,0), 
  (186939900,1047794249153,1), (188300700,38486358161903,0), (191362500,17631889151528,0), (191532600,32820833422028,1), (191902415,27841236738004,0), (194453915,4184334719254,1), 
  (199017000,28550459314028,1), (199187100,1702908458903,1), (202248900,22884934574153,0), (206671500,39469029476528,1), (206841600,12621478621403,1), (207211415,12009310002379,0), 
  (209903400,33803504736653,1), (214326000,8351104513403,1), (214865915,25111594197379,0), (217417415,1454692178629,0), (217557900,2685579773528,1), (220619700,23867605888778,0), 
  (222150600,34458618946403,0), (222520415,38213878392379,0), (228274200,34786176051278,1), (229635000,30188244838403,1), (230174915,9279667461754,1), (232866900,24522720098528,1), 
  (237459600,14259264145778,0), (240380915,40761544763629,1), (240521400,35441290261028,1), (245114100,25177834308278,0), (245483915,35484235851754,1), (251237700,25505391413153,0), 
  (252598500,20907460200278,0), (252768600,36096404470778,0), (260423100,4978479507653,1), (260792915,19652309116129,1), (263484900,26160505622903,1), (268447415,32754593311129,1), 
  (271139400,37079075785403,0), (276101915,3820382380504,0), (281855700,27143176937528,1), (283386600,37734189995153,0), (286448400,16879720984778,1), (291410915,30024950770504,0), 
  (297164700,6943822136903,0), (299065415,1090739839879,1), (301757400,38716861309778,1), (306719915,14193024034879,0), (307881000,39044418414653,1), (309271415,32572617141754,0), 
  (314374415,27295308229879,1), (322028915,40397592424879,0), (324580415,16740690406129,1), (326081700,24838145458778,0), (329683415,11463381494254,1), (330844500,29763633776528,0), 
  (332234915,29842974601129,0), (340029900,9236721871028,0), (341390700,4638790658153,1), (344992415,37667949884254,1), (347543915,14011047865504,1), (350746200,41337318148778,1), 
  (352646915,8733738953629,1), (353808000,20482849138403,0), (361462500,31401419300903,0), (362852915,40215616255504,0), (362993400,41992432358528,0), (367955915,34938307343629,1), 
  (369117000,283494337778,0), (370507415,11281405324879,0), (373709700,32056533510653,0), (375610415,6004096413004,1), (376771500,11202064500278,1), (383264915,19106380608004,0), 
  (385816415,37485973714879,1), (385956900,32711647720403,0), (390919415,32208664803004,1), (392080500,33039204825278,0), (393611400,1593722757278,1), (394972200,39032286670028,1), 
  (398573915,3274453872379,1), (406228415,16376738067379,1), (410281200,18832931869403,1), (413882915,29479022262379,0), (421537415,544811331754,0), (422698500,34676990349653,0), 
  (424088915,18924404438629,0), (427291200,24413534396903,0), (428822100,35004547454528,1), (429191915,13647095526754,0), (433244700,9552147231278,0), (436306500,30734173346528,1), 
  (436846415,26749379721754,1), (438007500,14477635549028,1), (439397915,3092477703004,1), (448553700,31389287556278,1), (454706915,29297046093004,0), (459270000,21453388708403,1), 
  (459809915,24019737181129,0), (462361415,362835162379,0), (467094600,5524408015778,1), (467464415,37122021376129,0), (470156400,26706434131028,1), (474579000,1254033907778,1), 
  (475118915,8187810445504,0), (476280000,27033991235903,1), (477810900,37625004293528,0), (482403600,27361548340778,1), (490427915,34392378835504,1), (498082415,5458167904879,1), 
  (505367100,18080763702653,1), (512851500,13810389594653,1), (513391415,31662736294879,0), (521045915,2728525364254,0), (523737900,19063435017278,1), (528330600,8799979064528,0), 
  (531392400,29982005179778,1), (535815000,4529604956528,1), (536354915,28933093754254,1), (539046900,40900575342278,0), (543639600,30637119389528,0), (544009415,42035377949254,1), 
  (549763200,30964676494403,0), (551124000,26366745281528,0), (551663915,13101167018629,0), (554355900,20701220541653,1), (565072200,10765321693778,0), (566603100,21356334751403,0), 
  (566972915,39305735408629,1), (572726700,21683891856278,0), (574087500,17085960643403,1), (574627415,10371524478004,0), (577319400,11420435903528,1), (581912100,1156979950778,0), 
  (582281915,23473808673004,1), (584973900,22339006066028,1), (589396500,38923100968403,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 9259503446356, [
  (2154600,33812599215481,0), (2524415,26520181115408,0), (3175200,36763412792731,0), (13297415,52088610588533,1), (15422400,17202374401606,1), (16443000,20153187978856,1), 
  (18484200,26054815133356,1), (20525400,31956442287856,0), (31752000,9444590319481,0), (33142415,819546732908,1), (40937400,36001912514731,0), (42865200,23252071054606,1), 
  (43915415,26387976206033,0), (53071200,52760206827106,0), (56133000,6641846240731,1), (63277200,27297541281481,0), (63760415,30089713668533,0), (66339000,36149982013231,1), 
  (68863415,7482674165408,1), (84823200,52945293700231,0), (86864400,3876119536606,1), (89275415,26996118789158,0), (97070400,33384255309106,0), (98091000,36335068886356,0), 
  (99111600,39285882463606,0), (99481415,36752841101033,0), (102173400,48138323195356,1), (104584415,14145801597908,0), (109317600,13823216917981,1), (114790415,23902523909783,1), 
  (119893415,1295484406658,0), (132678000,8069659261981,1), (135202415,43415968533533,0), (140956200,50327636494606,0), (150511415,30565651342283,0), (153203400,30766598103481,1), 
  (154224000,33717411680731,0), (165337200,47524892415856,1), (166387415,33527041312283,1), (170923415,50079095966033,0), (179739000,52516949793856,0), (193914000,20206069942606,0), 
  (196438415,46985501086658,0), (201541415,24378461583533,1), (206161200,645031551481,0), (216850415,11528144392283,0), (222520415,4732812050408,1), (226686600,23341970392981,1), 
  (227623415,37096573865408,1), (227707200,26292783970231,0), (234738000,28297010396356,0), (235872000,49899292588231,1), (247468415,40798311327908,0), (250160400,36239881351606,0), 
  (272500200,27535510118356,0), (278086415,15097676945408,0), (278653415,30909384106658,1), (283189415,47461438760408,1), (288859415,40666106418533,1), (292005000,47281635382606,1), 
  (293962415,18059066915408,1), (297108000,7064901950731,0), (303601415,12004082066033,0), (306293400,33622224145981,1), (308221200,20872382685856,1), (308334600,39523851300481,1), 
  (309271415,5208749724158,0), (313807415,21760804377908,0), (317520000,11110372177606,0), (318910415,54124566192908,0), (321489000,4262157871981,0), (329116415,8910487186658,0), 
  (331695000,33770293644481,0), (334219415,41274249001658,0), (349528415,28423931810408,0), (353241000,4447244745106,0), (354261600,7398058322356,1), (360301415,53992361283533,0), 
  (362426400,31004566940356,0), (363447000,33955380517606,1), (364467600,36906194094856,1), (364837415,15573614619158,0), (372519000,41861234098231,0), (377622000,1644500666356,1), 
  (385249415,35087059242908,1), (387828000,31152636438856,1), (410281200,41099733820231,0), (418559400,28386909734731,0), (420600600,34288536889231,1), (430806600,8825871343606,1), 
  (431827200,11776684920856,0), (441949415,22104537142283,1), (444074400,47186447847856,1), (447136200,1068087261481,1), (460404000,39428663765731,1), (461424600,42379477342981,1), 
  (461794415,25806274604783,0), (466414200,38482076614606,0), (466897415,3199235101658,0), (472000415,35562996916658,1), (472567415,51374704077908,1), (481723200,27773478955231,1), 
  (484785000,36625919686981,1), (492042600,20962282024231,1), (492979415,15917347383533,1), (497515415,32469402037283,0), (502618415,9862362534158,0), (513475200,27958565828356,1), 
  (515403000,15208724368231,1), (515516400,33860192982856,1), (517557600,39761820137356,0), (518578200,42712633714606,1), (523597415,45187514319158,0), (525609000,44716860140731,1), 
  (527650200,50618487295231,1), (527763600,14299154591731,1), (528133415,6768767654783,1), (528700415,22580474816033,1), (530825400,23151595323481,0), (533236415,39132529469783,0), 
  (544009415,9730157624783,1), (548545415,26282212278533,1), (559318415,51850641751658,0), (561443400,1734400004731,0), (563854415,13431895087283,0), (564421415,29243602248533,1), 
  (568957415,45795656902283,1), (569608200,25340908622731,0), (582876000,8730683808856,0), (584917200,14632310963356,1), (595039415,3542967866033,1), (599205600,972899726731,0), 
  (599575415,20095022519783,1), (604678415,52458784334783,0), (609298200,11829566884606,0), (609781415,29851744831658,0), (610348415,45663451992908,1), (619987415,39608467143533,0), 
  (622566000,50190143388856,1), (629823600,34526505726106,0), (635296415,26758149952283,1), (645502415,36514872264158,1), (653184000,28772948070106,1), (655338600,53326043839231,0), 
  (656275415,7112500419158,1), (664524000,24912564716356,0), (665914415,1057515569783,1), (668606400,36715819025356,0), (676120415,10814237881658,1), (678699000,47572486183231,0), 
  (681223415,43177999696658,1), (681790415,4018905539783,1), (701265600,21200250861106,0), (711841415,17477365314158,1), (716944415,49841127129158,0), (720657000,22294907510731,1), 
  (725760000,37048975396981,0), (732253415,36990809937908,1), (734945400,8635496274106,1), (737356415,14383770434783,0), (737923415,30195477596033,0), (743026415,7588438092908,1), 
  (748129415,39952199907908,0), (752665415,1533453243533,0), (757285200,54901926358981,0), (762871415,11290175555408,0), (765563400,42189102273481,1), (767974415,43653937370408,1), 
  (770666400,1972368841606,0), (778180415,53410659682283,1), (781893000,34431318191356,0), (782913600,37382131768606,0), (783283415,30803620179158,0), (791078400,6017839068481,0), 
  (792099000,8968652645731,1), (793119600,11919466222981,1), (803212200,22776133380856,1), (813901415,5102985796658,1), (816480000,6165908566981,1), (819004415,37466747611658,1), 
  (824674415,30671415269783,0), (829777415,8064375766658,1), (834313415,24616430420408,0), (837005400,28862847408481,1), (847211400,3400181862856,0), (849622415,11766113229158,1), 
  (864931415,53886597356033,1), (875788200,31052160707731,0), (877829400,36953787862231,0), (880240415,41036280164783,0), (882819000,33056387133856,0), (895549415,28185962973533,0), 
  (900652415,5578923470408,1), (920694600,50946355470481,0), (921631415,40904075255408,1), (921715200,53897169047731,1), (926167415,2485328591033,0), (926734415,18297035752283,1), 
  (930787200,6832221310231,1), (931270415,34849090406033,1), (936373415,12242050902908,1), (946209600,14775092265481,1), (946579415,21998773214783,1), (947230200,17725905842731,0), 
  (954261000,19730132268856,0), (957352415,47567202687908,0), (962455415,24960163184783,1), (972745200,36525443955856,0), (976827600,48328698264856,0), (977197415,51268940150408,1), 
  (977764415,12109845993533,0), (977848200,51279511842106,0), (987033600,22866032719231,1), (987970415,21866568305408,0), (992506415,38418622959158,1), (997609415,15811583456033,1), 
  (998260200,354180750856,1), (1000188000,42575140608856,0), (1008382415,41380012929158,0), (1010507400,35763943677856,1), (1013485415,18772973426033,0), (1033330415,22474710888533,0), 
  (1037950200,41813640330856,0), (1039000415,15679378546658,0), (1047249000,32051629822606,1), (1048639415,9624393697283,0), (1056434400,3638150699731,1), (1063948415,51744877824158,1), 
  (1067661000,36097100049481,1), (1068681600,39047913626731,1), (1078774200,49904580784606,1), (1079257415,38894560632908,1), (1081836000,3786220198231,0), (1083990600,28339315967356,1), 
  (1084360415,16287521129783,1), (1085011200,31290129544606,1), (1092042000,33294355970731,1), (1094566415,26044243441658,1), (1099669415,3437203938533,1), (1110442415,29005633411658,1), 
  (1113588000,3971307071356,1), (1114978415,45557688065408,1), (1141060415,3304999029158,0), (1149309000,52278980956981,1), (1150699415,52220815497908,1), (1166008415,39370498306658,1), 
  (1178793000,9259503446356,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 2942894777539, [
  (340200,1086737849914,1), (1390415,77377368753452,0), (2381400,69352064854789,1), (2721600,67495907927164,1), (4082400,60071280216664,0), (5443200,52646652506164,0), 
  (6493415,59846997770327,1), (8194415,1068695062202,0), (9895415,21692660924702,0), (10546200,24804298591789,1), (11226600,21091984736539,0), (11907000,17379670881289,0), 
  (12247200,15523513953664,1), (12927600,11811200098414,0), (13297415,62940592649702,1), (13608000,8098886243164,1), (14628600,2530415460289,0), (14998415,4162289941577,0), 
  (15309000,78220370175664,1), (16329600,72651899392789,0), (16699415,24786255804077,1), (17010000,68939585537539,0), (18030600,63371114754664,1), (18400415,45410221666577,1), 
  (18711000,59658800899414,1), (19051200,57802643971789,1), (19731600,54090330116539,1), (20101415,66034187529077,0), (22113000,41097231623164,1), (22453200,39241074695539,1), 
  (23503415,27879850683452,0), (23814000,31816446985039,0), (25204415,48503816545952,0), (26905415,69127782408452,0), (27216000,13254877708789,1), (28606415,10349479700327,1), 
  (28917000,3974093070664,1), (30307415,30973445562827,0), (30618000,74095577003164,1), (31298400,70383263147914,1), (31638600,68527106220289,1), (32008415,51597411425327,0), 
  (32659200,62958635437414,0), (33709415,72221377287827,0), (34360200,53677850799289,1), (34700400,51821693871664,1), (35410415,13443074579702,1), (36061200,44397066161164,0), 
  (37111415,34067040442202,0), (38102400,33260124595414,1), (38812415,54691006304702,1), (39803400,23979339957289,1), (40513415,75314972167202,1), (41164200,16554712246789,0), 
  (41504400,14698555319164,1), (42214415,16536669459077,0), (43915415,37160635321577,0), (44566200,77395411541164,0), (45246600,73683097685914,1), (45616415,57784601184077,0), 
  (45927000,69970783830664,1), (46267200,68114626903039,0), (46607400,66258469975414,1), (47317415,78408567046577,1), (47968200,58833842264914,1), (48648600,55121528409664,1), 
  (49018415,19630264338452,1), (49329000,51409214554414,1), (52420415,60878196063452,0), (53751600,27279174495289,0), (54121415,2099893355327,1), (54772200,21710703712414,0), 
  (55822415,22723859217827,0), (56473200,12429919074289,0), (57523415,43347825080327,0), (57834000,5005291363789,0), (58174200,3149134436164,1), (59224415,63971790942827,0), 
  (59535000,75126775296289,1), (59875200,73270618368664,0), (60215400,71414461441039,0), (60555600,69558304513414,1), (60925415,5193488234702,1), (61236000,65845990658164,0), 
  (62626415,25817454097202,0), (62937000,56565206020039,0), (63617400,52852892164789,0), (64327415,46441419959702,1), (64638000,47284421381914,0), (65658600,41715950599039,0), 
  (66028415,67065385822202,0), (66339000,38003636743789,1), (67019400,34291322888539,0), (67729415,8287083114077,1), (68040000,28722852105664,0), (69430415,28911048976577,1), 
  (71131415,49535014839077,1), (71442000,10161282829414,0), (72832415,70158980701577,1), (73143000,880498191289,1), (74533415,11380677993452,1), (75524400,67289668268539,1), 
  (76545000,61721197485664,1), (76885200,59865040558039,1), (77225400,58008883630414,1), (77935415,52628609718452,0), (78926400,48728098992289,0), (79636415,73252575580952,1), 
  (80287200,41303471281789,1), (81337415,14474272872827,0), (81988200,32022686643664,0), (82328400,30166529716039,1), (83038415,35098238735327,1), (83689200,22741902005539,1), 
  (84739415,55722204597827,1), (85390200,13461117367414,1), (87431400,2324175801664,0), (88141415,17567867752202,1), (89842415,38191833614702,1), (90493200,65021032023664,0), 
  (91543415,58815799477202,1), (92194200,55740247385539,1), (92874600,52027933530289,0), (93244415,37496769077,1), (93555000,48315619675039,1), (94575600,42747148892164,0), 
  (94945415,20661462631577,0), (95256000,39034835036914,0), (96276600,33466364254039,0), (96646415,41285428494077,1), (96957000,29754050398789,0), (97977600,24185579615914,0), 
  (98347415,61909394356577,0), (98658000,20473265760664,1), (99678600,14904794977789,1), (100048415,3131091648452,1), (100359000,11192481122539,1), (101749415,23755057510952,1), 
  (102400200,55539556789,0), (102740400,77601651199789,1), (103450415,44379023373452,0), (105151415,65002989235952,1), (105802200,60896238851164,0), (106482600,57183924995914,1), 
  (107163000,53471611140664,1), (107843400,49759297285414,1), (108553415,26848652390327,0), (108864000,44190826502539,1), (109884600,38622355719664,1), (110254415,47472618252827,1), 
  (110905200,33053884936789,1), (111955415,68096584115327,1), (112266000,25629257226289,0), (113656415,9318281407202,1), (113967000,16348472588164,0), (114647400,12636158732914,1), 
  (114987600,10780001805289,0), (115357415,29942247269702,0), (116348400,3355374094789,1), (117058415,50566213132202,1), (117369000,77189171882539,0), (118049400,73476858027289,1), 
  (118759415,71190178994702,0), (119070000,67908387244414,0), (120460415,12411876286577,0), (120771000,58627602606289,0), (122161415,33035842149077,1), (123862415,53659808011577,1), 
  (124173000,40066033330039,1), (124853400,36353719474789,1), (125563415,74283773874077,1), (126214200,28929091764289,0), (126554400,27072934836664,1), (127264415,15505471165952,0), 
  (127915200,19648307126164,0), (129956400,8511365560414,0), (130296600,6655208632789,0), (130666415,56753402890952,0), (130977000,2942894777539,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 3330274448191, [
  (92615,55931673299438,0), (176400,7233550950316,1), (1134000,17079585023191,1), (1340015,15852432973313,1), (1453415,12208865670938,1), (1730615,47414739248813,1), 
  (1764000,42363039469441,1), (1957415,40127604644063,0), (2381400,16323372941566,1), (3238200,12595782074566,0), (4225415,46658527167188,0), (5359415,10222854143438,0), 
  (5392800,54599925881191,1), (5959800,61474581168691,0), (6266615,60476584295063,1), (6896615,75524440868813,1), (7010015,71880873566438,1), (7236815,64593738961688,0), 
  (7400615,24040911271313,1), (8681400,30951111692191,1), (9928800,30194899610566,0), (10382400,51575077554691,1), (10638815,34688988461063,1), (10865615,27401853856313,0), 
  (10886400,40040933683441,0), (12793415,44863478286563,0), (13444200,56937308678941,0), (13814015,12071372565188,0), (14578200,70686619253941,1), (16279200,11908316545816,1), 
  (16535615,4028025878813,0), (17577000,57640051219441,1), (17640000,76048850378191,1), (18009815,36063919518563,1), (18236615,28776784913813,1), (18350015,25133217611438,0), 
  (19958400,70633149712816,1), (20134800,74536426214941,1), (20248200,60030903558316,0), (20618015,31664140134563,1), (20844815,24377005529813,0), (20979000,19485714373816,0), 
  (21008615,63226446410063,1), (21268800,8883468219316,0), (21978815,67343601076688,0), (22680000,40109680236316,1), (22856400,44012956738441,1), (22999415,34551495355313,1), 
  (23112815,30907928052938,1), (23276615,69757368933188,0), (23339615,23620793448188,0), (23990400,57762267313441,1), (24444000,79142445257566,1), (24494400,46228123442191,0), 
  (24948000,67608301386316,0), (25154015,44725985180813,0), (25578000,13489487261941,0), (26338415,50783320339688,1), (27535415,47613340401563,0), (28669415,11177667377813,0), 
  (28753200,4346195729566,1), (28782815,7534100075438,1), (29206800,25726373673691,1), (30051000,50077930403191,0), (30710615,24995724505688,0), (31844615,67962320052563,1), 
  (31958015,64318752750188,1), (32608800,66974305398691,0), (34196400,22701525347191,0), (34226015,70849675273313,1), (34616615,23009712978188,1), (34990200,565135321441,1), 
  (35330400,36450835922191,1), (35360015,34414002249563,1), (35473415,30770434947188,1), (35586815,27126867644813,0), (36124200,14314445896441,1), (37174415,55519193982188,0), 
  (37451615,11322798989438,0), (37678415,4035664384688,0), (37989000,66920835857566,1), (38165400,70824112359691,1), (38845800,63193244990566,1), (39896015,47475847295813,1), 
  (40257000,15017188436941,1), (40546800,4414942282441,1), (41823815,64937471726063,1), (42071400,21135631642816,0), (42731015,35788933307063,1), (43348415,60064104977813,0), 
  (44289000,2146306037566,1), (44793000,70014430736941,1), (45082800,59412184582441,0), (45225815,35032721225438,0), (46494000,11236128028816,1), (46586615,70712182167563,0), 
  (47317415,11941517965313,0), (48258000,50268893050066,0), (48514415,8771538027188,0), (49535015,55381700876438,1), (50526000,77767514200066,0), (51319800,55631124174316,0), 
  (51433200,41125601517691,0), (52256615,47338354190063,1), (52567200,54874912092691,1), (54071015,68443545922688,0), (55402200,9845919959566,1), (55566000,41828344058191,1), 
  (56422800,38100753191191,1), (56565815,67687333841063,1), (56729615,27134506150688,1), (56763000,73986453791941,0), (57670200,37344541109566,1), (57699815,31251660817313,1), 
  (57863615,70101101697563,1), (58010400,73230241710316,1), (59060615,66931121759438,1), (59174015,63287554457063,0), (59648400,75445408414066,0), (59741015,45069717945188,1), 
  (59791415,8160457557188,1), (60875015,8634044921438,0), (60988415,4990477619063,0), (61265615,40196351196938,0), (61979400,41950560152191,1), (62206200,12939514838941,0), 
  (62659800,34319692783066,1), (63256415,11521400142188,0), (63760415,39440139115313,1), (63907200,33563480701441,0), (64071000,65545904800066,0), (64503815,50844428386688,0), 
  (64667615,10291600696313,1), (66431615,68306052816938,1), (66595415,27753225126563,0), (67536000,45800367113191,1), (67565615,31870379793188,0), (67586400,12886045297816,0), 
  (68103000,52675022400691,1), (68813015,71193408037688,0), (68896800,30538632374941,1), (69174000,48015533816941,1), (70173815,27470600409188,0), (70421400,47259321735316,0), 
  (70564415,59032906684688,0), (71194415,74080763258438,1), (71874815,52219359444188,1), (72072000,21395340842566,0), (72689400,74757942885316,1), (72979200,64155696730816,0), 
  (73349015,4852984513313,1), (73399415,47345992695938,0), (73999800,13008261391816,1), (74340000,48893961992566,1), (74369615,51463147362563,0), (76834800,47381537829316,0), 
  (76864415,50706935280938,1), (77112000,64858439271316,0), (77141615,6510540288188,0), (77544815,28845531466688,0), (78842615,31259299323188,0), (79216200,60374636322691,1), 
  (80236800,9227200983691,1), (81484200,8470988902066,0), (81677615,19572385334438,0), (82391400,51231344790316,0), (82647815,23689540001063,1), (83349000,61077378863191,1), 
  (83412000,83909451316,1), (84029400,53446511494066,0), (84235415,52081866338438,0), (85113000,20707875313816,0), (85617000,9173731442566,0), (85873415,43564932287813,0), 
  (86473800,5446140575566,0), (87885000,36672352592566,0), (88628400,47450284382191,0), (89308800,39819417013066,1), (89649000,75705117613816,0), (90182615,63913911938813,0), 
  (91350000,16926814905691,0), (91917000,23801470193191,1), (91967400,70289416948441,0), (92030400,9295947536566,1), (92286815,31595393581688,1), (92450615,70444834461938,0), 
  (92677415,63157699857188,1), (93277800,8539735454941,0), (93420815,74561989128563,1), (94525200,7783523373316,0), (94781615,30839181500063,1), (94895015,27195614197688,1), 
  (95348615,12621344988188,1), (95512415,51470785868438,1), (96503400,45884390677816,0), (96709415,48300805930313,0), (96793200,35282144523316,1), (98267400,5514887128441,1), 
  (99061200,62780765673316,0), (100615415,46314794402813,1), (102316415,71063553437813,0), (103194000,63483508213816,1), (103286615,75180708104438,0), (103400015,71537140802063,0), 
  (104534015,35101467778313,0), (105781415,74424496022813,1), (105894815,70780928720438,0), (106058615,30228101030063,1), (106205400,22357792582816,0), (106852415,4723129913438,1), 
  (107028815,34345255696688,0), (107226000,50612625814441,1), (107595815,16127419184813,1), (108927000,71236591676941,1), (109070015,48163312824563,1), (109431000,59702447805691,1), 
  (110111400,52071580436566,1), (111451415,51050668045313,0), (111988800,76598822801191,0), (112585415,14614995021563,1), (112925615,3684293114438,0), (113122800,10945864805566,0), 
  (114399815,35720186754188,0), (114790415,67282493029688,0), (115164000,67455531268816,0), (115844400,59824663899691,1), (115874015,67756080393938,1), (116348400,48290520028441,0), 
  (116802000,69670697972566,1), (117091800,59068451818066,0), (117121415,27676840067813,0), (118049400,68914485890941,1), (118255415,70643435614688,1), (118339200,58312239736441,0), 
  (118368815,66999868312313,0), (119326415,942069505313,0), (120317400,17010838470316,1), (120607200,6408592315816,0), (121594415,7472992028438,0), (121627800,34663425547441,0), 
  (121741200,20157902890816,1), (122081400,56043603491566,1), (122535000,77423781435691,0), (122791415,4303012090313,0), (122875200,33907213465816,0), (123925415,47269607637188,0), 
  (124038815,43626040334813,1), (124740000,7111334856316,1), (124803000,25520134015066,1), (125420400,78882736057816,1), (125513015,75661933974563,1), (126050400,24763921933441,1), 
  (126130415,20534837074688,0), (126844200,2627531907691,0), (127297800,24007709851816,0), (128348015,63975019985813,1), (128398415,27065759597813,0), (129843000,68983232443816,1), 
  (130729415,66862375206563,1), (130977000,3330274448191,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 61214312510287, [
  (5132615,122562066165416,1), (17010000,93848705551537,0), (21602700,85004663719912,0), (23503415,24622491807791,0), (28096115,94719712251041,1), (46466915,122889623270291,0), 
  (53581500,70319600287,0), (61265615,12466483693541,0), (83208515,53119959931916,0), (90493200,78453521622412,1), (92393915,67204915441541,1), (93384900,91567937562037,1), 
  (98147700,105749947028662,1), (124002900,74644153810162,0), (124542815,53447517036791,1), (127234800,7701186969412,1), (130126500,20815602909037,0), (130156115,55048907327291,1), 
  (153119615,27206553412916,0), (185409000,63822637604662,0), (193433315,96029940670541,1), (194453915,27534110517791,1), (196125300,1150044871912,0), (198026015,40017675736916,1), 
  (200718000,118415488417162,1), (208372500,19602428446537,0), (211434300,55742895684412,0), (220989515,12175321822541,1), (239360315,40345232841791,0), (244944000,51933527872162,0), 
  (262323815,12502878927416,0), (278793900,94176262656412,0), (280324800,49191753586912,1), (281855700,4207244517412,0), (284747400,17321660457037,1), (299065415,68842700965916,0), 
  (308250815,82927656475541,1), (309271415,14431826322791,1), (318597300,59564395241287,0), (322028915,41000347051541,0), (326621615,111097567494791,0), (335437200,69172736984287,0), 
  (344992415,13157993137166,0), (346153500,6500144251537,0), (347684400,87625120558912,1), (349585115,83255213580416,1), (350746200,123765587796787,1), (361292400,38066943765787,0), 
  (378161915,57014249956541,1), (399735000,71465636718412,1), (401125415,29171896042166,1), (405718115,99269116485416,1), (413882915,55740416770916,1), (424088915,1329542127791,0), 
  (431883900,9557343897037,1), (439538400,36853769303287,0), (442600200,72994236541162,1), (446031815,41983018366166,0), (450624515,112080238809416,0), (451645115,43584408656666,0), 
  (464402615,70152929385416,1), (468625500,64914494620912,1), (470015915,71754319675916,0), (474579000,114169377798412,1), (496181700,11850243631162,1), (496551515,56395530980666,0), 
  (497572115,114009186204791,0), (511490700,66443094443662,0), (514922315,84565441999916,0), (515942915,16069611847166,0), (537516000,58363352523412,0), (538906415,114336743309666,1), 
  (543469500,107618235700912,1), (551663915,14795778661541,1), (552654900,89930152037662,0), (560479500,14143143365287,0), (561869915,86494389395291,0), (574627415,113062910124041,0), 
  (583812815,1038380256791,1), (592628400,78344335920787,1), (597590915,85220556209666,0), (606776315,99305511719291,0), (617122800,115249103070037,1), (620554415,57378202295291,1), 
  (629739815,71463157804916,1), (635353115,73064548095416,0), (646209900,17200343010787,0), (661518900,71793193823287,1), (666481415,1693494466541,0), (671074115,71790714909791,1), 
  (699791400,82165835477662,0), (704243615,115646971729166,1), (715100400,10649200913287,1), (716631300,91774177220662,1), (719523000,104888593160287,0), (721593815,86203227524291,0), 
  (726186515,30190962590666,1), (731940300,20257542656287,0), (739594800,47553968062537,0), (741125700,2569458993037,1), (744187500,38709926230912,0), (745577915,115974528834041,0), 
  (749150015,2348608676291,0), (756434700,57162309805537,0), (759326400,70276725745162,0), (767520815,30518519695541,1), (768541415,88132174919666,0), (772113515,100615740138791,0), 
  (788413500,98337451062787,0), (808855115,30846076800416,1), (820732500,59455209539662,0), (825325200,50611167708037,0), (841004015,17088678395666,0), (854412300,78671893025662,0), 
  (860395415,102872244639041,1), (862066800,105968318431912,1), (863967515,115355809858166,1), (873152915,3331279990916,1), (877375800,34451683867537,1), (883358915,75029890724666,1), 
  (889623000,52904067442162,0), (892684800,89044534680037,0), (896116415,101598411453416,1), (904932000,107496918254662,1), (930957300,99417176334412,0), (933849000,112531592274037,1), 
  (949158000,41014957709662,1), (969599615,88168570153541,0), (973652400,77919724858912,0), (979805615,33757695510416,0), (986069700,119398159731787,1), (987970415,116338481172791,1), 
  (992563115,60326216239166,0), (999847800,92866034236912,0), (1001748515,74411171748791,0), (1004440500,84021992405287,0), (1016687700,102474375979912,0), (1020119315,102581082768041,1), 
  (1022811300,48645825078787,0), (1024712015,46568817834416,1), (1042542900,71368582761412,1), (1043082815,74738728853666,1), (1044103415,6242898700916,0), (1048666500,17540031860287,1), 
  (1048696115,76340119144166,1), (1054960200,112847017634287,0), (1061453615,102908639872916,0), (1066046315,46896374939291,0), (1067066915,104510030163416,1), (1070639015,116993595382541,1), 
  (1084047300,14798257575037,1), (1084417115,75066285958541,1), (1085578200,95923233882412,1), (1090030415,76667676249041,1), (1093602515,89151241468166,1), (1112993915,48825322334666,0), 
  (1116566015,61308887553791,0), (1117557000,10988889762787,1), (1122319800,25170899229412,0), (1130344115,19381578129791,0), (1134936815,89478798573041,0), (1149876000,98216133616537,0), 
  (1154468700,89372091784912,1), (1157360400,102486507724537,0), (1160592300,35543540883787,1), (1165185000,26699499052162,0), (1172839500,53995924458412,0), (1177432200,45151882626787,0), 
  (1186447500,4437747665287,1), (1194641915,117976266697166,0), (1209411000,86327023884037,0), (1226790815,104218868292416,0), (1231013700,110117375093662,1), (1235606400,101273333262037,1), 
  (1241730000,47444782360912,0), (1243260900,2460273291412,0), (1249214400,51715156468912,0), (1278301500,79775881786537,0), (1283064300,93957891253162,1), (1300274015,90789026992541,0), 
  (1309459415,104873982502166,1), (1312151400,122018616570787,0), (1347192000,73224739689037,1), (1347221615,92717974387916,0), (1364202000,105859132730287,1), (1364571815,63274230183041,0), 
  (1382942615,91444141202291,0), (1385464500,83597381343412,0), (1387535315,35431876268666,0), (1405906115,63601787287916,0), (1410498815,7589522354291,0), (1411519415,65203177578416,1), 
  (1415091515,77686742797541,0), (1417613400,21689088522037,0), (1425267900,48985513928287,1), (1433092500,99307990632787,0), (1434482915,37360823664041,1), (1434623400,54323481563287,0), 
  (1438055015,49844388883166,1), (1454355000,77046239245912,1), (1460648700,46243739643037,1), (1465241400,37399697811412,0), (1470203915,36086990478416,0), (1474796615,106184210921666,1), 
  (1516130915,106511768026541,0), (1518822900,102365190278287,1), (1520723615,50499503092916,0), (1529909015,64584458602541,1), (1530929615,122198113826666,1), (1535662800,111973532021287,0), 
  (1539094415,78669414112166,1), (1543317300,13160472050662,0), (1547910000,4316430219037,1), (1563048900,35883229733287,0), (1576856615,66513405997916,0), (1583120700,104658090012412,0), 
  (1586012400,117772505952037,0), (1599820115,38671052083541,1), (1607445000,118536805863412,0), (1615099500,19723745892787,1), (1621763015,79324528321916,0), (1622783615,10828698169166,0), 
  (1629047700,16217671696162,0), (1640133815,107494439341166,0), (1641154415,38998609188416,0), (1644726515,51482174407541,0), (1656603900,89262906083287,1), (1661026500,57392812953412,1), 
  (1663097315,79652085426791,0), (1664117915,11156255274041,1), (1664258400,116559331489537,0), (1667690015,23639820493166,0), (1668710615,81253475717291,0), (1679567400,45042696925162,0), 
  (1681098300,58187855662,1), (1683990000,13172603795287,0), (1685520900,94297580102662,1), (1686060815,51809731512416,0), (1687081415,109423386736541,1), (1700829900,22780945538287,1), 
  (1704061800,81947464074412,1), (1704431615,79979642531666,1), (1705592700,36962955004912,1), (1708654500,73103422242787,0), (1709024315,23967377598041,0), (1720901700,91555805817412,1), 
  (1723793400,104670221757037,0), (1734679800,65023680322537,0), (1752880500,6621461697787,1), (1766828700,3115387501162,1), (1768189500,61214312510287,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 33224349580354, [
  (510300,83850119900479,0), (10065515,3058480239872,0), (14288400,63541579398229,0), (18370800,90219285828604,1), (18400415,47727563949122,0), (31498115,45859275276872,0), 
  (39152615,7098351199997,0), (45276215,1311509013872,1), (45927000,49602204824104,1), (64297800,106597141072354,0), (65177915,77086385941622,1), (70451015,61594148055497,0), 
  (83178900,88108362263854,0), (87261300,114786068694229,0), (93414515,71420861201747,1), (94945415,38446779310997,1), (101069015,32659937124872,0), (106142400,96297289885729,0), 
  (108043115,36578490638747,1), (110224800,122974996316104,0), (114817500,74168987689729,0), (115697615,123927051938747,1), (117228515,90952970047997,0), (123352115,85166127861872,1), 
  (124883015,52192045971122,0), (129105900,104486217507604,1), (133217915,96861129680372,0), (140192015,100779683194247,1), (142884000,84177677005354,0), (149377415,29044677226622,1), 
  (152069400,112675145129479,1), (153970115,56231916931247,1), (160744500,90546842933479,0), (192242615,114646267300622,1), (192923015,71966789709872,1), (197996400,2943514996354,1), 
  (199897115,75885343223747,0), (207181800,31440983120479,0), (225042300,37810149048604,1), (225071915,10058496888497,0), (225922415,19763892588497,0), (229635000,115113625799104,1), 
  (230145300,39629910742354,1), (231195515,4271654702372,0), (232046015,13977050402372,0), (243923400,19321370240104,0), (255009515,23803763548622,0), (257701500,125122315114729,1), 
  (261813515,101446929148622,1), (266886900,27510297861979,1), (276072300,56007765986104,0), (276442115,66604558585622,0), (277973015,33630476694872,1), (289850400,35699225483854,0), 
  (293282015,82218113917997,0), (293962415,39538636327247,0), (300936515,43457189841122,0), (303628500,15390684981604,1), (309271415,88126273550372,0), (310121915,97831669250372,0), 
  (317406600,121191629856229,0), (330704015,4817583210497,1), (339209015,101871540210497,0), (339889415,59192062619747,0), (344452500,29948778531604,1), (358740900,60266008349479,0), 
  (370507415,30257851689122,0), (371357915,39963247389122,1), (385816415,78845488912247,1), (386666915,88550884612247,1), (390379500,46326633775354,1), (395482500,48146395469104,0), 
  (415754015,92590755572372,0), (416434415,49911277981622,1), (422558015,44124435795497,1), (429532115,48042989309372,0), (439397915,59737991127872,0), (441409500,64524250712854,0), 
  (454706915,108325628350997,1), (455187600,44215710210604,0), (459270000,70893416640979,1), (464373000,72713178334729,1), (485324915,79391417420372,1), (487336500,80902105956604,0), 
  (499953515,44549046857372,1), (500633915,1869569266622,0), (510300000,89091033578479,1), (524078100,68782493076229,0), (531251915,99044843712872,0), (532102415,108750239412872,1), 
  (542448900,125777429324479,1), (547041600,76971420698104,1), (547411415,31228391259122,0), (554215415,108871556859122,1), (570374915,41055104405372,0), (575648015,25562866519247,0), 
  (576498515,35268262219247,0), (579190500,113657816444104,1), (604054715,72282215070122,1), (606266015,122738140965497,0), (615932100,101538203563729,0), (642327215,4587080062622,1), 
  (643488300,60921122559229,1), (646069415,22068924067247,0), (648081000,12115113932854,1), (652193015,16282081881122,1), (661859100,117916058807479,0), (684822600,126104986429354,0), 
  (685192415,90188670136622,1), (690465515,74696432250497,0), (691996415,41722350359747,0), (692846915,51427746059747,0), (707786100,8184428674354,1), (728738015,7001297242997,0), 
  (757144715,53720645793872,0), (760886915,71202489798497,0), (769391915,42146961421622,1), (772083900,81557220166354,1), (776166300,108234926596729,0), (800009915,13212750490997,1), 
  (803071715,73374072086372,1), (804232800,118243615912354,1), (818010900,97935075410104,1), (822093300,124612781840479,1), (833689715,44439861155747,1), (840974400,106124003031979,1), 
  (845567100,57317994405604,1), (845936915,32866176783497,0), (868530600,65506922027479,1), (871962215,102854211525122,1), (873123300,16700913401104,1), (884209415,91280527152872,1), 
  (886901400,122501858275729,1), (890983800,23070079329229,1), (913976915,52640920522247,0), (917889215,122507637817622,0), (922481915,23585392145372,1), (932828400,12770228142604,0), 
  (936910800,39447934572979,1), (950038115,60599344996247,0), (960754415,81999742514747,0), (968408915,43238818437872,0), (994434215,113226853179497,1), (1001718900,37337011008229,1), 
  (1010394000,15208708812229,1), (1025052215,84292642248872,1), (1033867800,74023406754229,0), (1040361215,6770794095122,0), (1044953915,33958033799747,1), (1047645900,53714866251979,0), 
  (1061424000,33406325749729,0), (1074721415,121427912545997,1), (1079284500,39775491677854,1), (1079794800,90401261997979,0), (1083226415,92372384169122,1), (1097655300,96770427926104,1), 
  (1098165600,21286712869354,0), (1103128115,42037775719997,0), (1107351000,49784180993479,0), (1109251715,36250933533872,0), (1110782615,3276851643122,1), (1116536400,78281649117604,0), 
  (1121129100,29475640491229,0), (1121498915,24677249161622,1), (1124560715,84838570756997,1), (1125211500,56153346921604,1), (1143582300,113148283169854,1), (1148175000,64342274543479,1), 
  (1155178715,55904359826372,0), (1171138500,72531202165354,1), (1171648800,123156972485479,1), (1185426900,102848431983229,1), (1190019600,54042423356854,1), (1193451215,114318710195747,1), 
  (1194102000,80720129787229,0), (1201105715,75557786118872,0), (1222168500,90728819102854,0), (1231353900,119226287226979,0), (1239378215,7862651111372,0), (1240029000,97097985030979,1), 
  (1240539300,21614269974229,1), (1258910100,78609206222479,1), (1262992500,105286912652854,1), (1263502800,29803197596104,0), (1268095500,107106674346604,1), (1269996215,105037925557622,1), 
  (1285956000,113475840274729,0), (1291059000,115295601968479,1), (1300614215,76103714626997,0), (1308919500,121664767896604,1), (1309799615,4368708659372,1), (1315923215,124691351850122,1), 
  (1325789015,10276868291747,0), (1331232215,47169503696372,1), (1331883000,3744210141604,0), (1332763115,14195421805622,1), (1336986000,5563971835354,0), (1346171400,34061439959479,0), 
  (1346541215,95757140919497,1), (1373727600,119553844331854,0), (1382913000,21941827079104,0), (1405876500,30130754700979,1), (1410839015,98050040653622,1), (1419654600,9822214198729,1), 
  (1423737000,36499920629104,0), (1428840000,38319682322854,1), (1432271615,14741350313747,1), (1447210800,95314618571104,1), (1451803500,46508609944729,1), (1465581600,26200069442479,0), 
  (1470544115,73155700683122,0), (1488545100,34388997064354,1), (1491976715,115956495720122,1), (1492627500,61066703494729,1), (1493507615,82982413829372,0), (1495038515,50008331938622,1), 
  (1499631215,77195571643247,1), (1507285715,38434647566372,1), (1516101300,119881401436729,1), (1517151515,50129649384872,0), (1556925300,8330009609854,0), (1557435600,58955779929979,0), 
  (1561518000,85633486360354,0), (1563078515,69783075677372,1), (1571583515,40727547300497,1), (1579888800,16518937231729,0), (1580399100,67144707551854,1), (1585361615,122289266414372,1), 
  (1600670615,44767418260622,1), (1607955300,26527626547354,0), (1617510515,60380973592997,1), (1626326100,83522562795604,0), (1630918800,34716554169229,0), (1638943115,103181768629997,1), 
  (1639623515,60502291039247,0), (1646597615,64420844553122,1), (1649289600,91711490417479,1), (1654252115,25659920476247,1), (1671742800,49274647719229,0), (1671772415,124703483594747,0), 
  (1672253100,99900418039354,0), (1676845800,51094409412979,1), (1694706300,57463575341104,0), (1717669800,65652502962979,0), (1718180100,116278273283104,1), (1723142615,55140059914997,0), 
  (1724673515,22165978024247,1), (1755971915,76661774879747,0), (1756822415,86367170579747,1), (1761415115,113554410284372,0), (1768189500,33224349580354,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 83412257303267, [
  (9725315,55443306869806,1), (15309000,59937331453892,0), (22963500,111254611217642,1), (23503415,85578560518306,1), (33709415,5145093654556,0), (37281515,115713814166806,1), 
  (38272500,87779685368267,1), (55282500,117745094592017,1), (61236000,115622039282642,1), (76545000,92147113433267,1), (78615815,80010089735431,0), (85900500,70795242893267,1), 
  (98007215,103739782221931,0), (101209500,47320317043892,1), (102599915,29711876520181,0), (115357415,118334271005806,1), (120970715,111928709843806,0), (130126500,73039615648892,1), 
  (139482000,51687745108892,0), (153090000,100881969563267,1), (154791000,28212819259517,0), (161284415,8602640872681,0), (162445500,79530099023267,0), (170100000,4737893410142,1), 
  (175062515,38737894521181,1), (177754500,56055173173892,1), (184247915,16791568494556,1), (185409000,107372452937642,1), (193063500,32580247324517,0), (207211415,24980496116431,1), 
  (212824715,18574934954431,0), (216027000,60422601238892,1), (230174915,33169423738306,1), (235788215,26763862576306,1), (243953015,63304677386806,1), (258751715,34952790198181,1), 
  (262323815,19412025333556,0), (266916515,71493605008681,1), (277263000,92632383218267,0), (299065415,57736206603931,1), (309271415,103412225117056,0), (321489000,94876755973892,1), 
  (327642215,59519573063806,1), (335807015,96060387874306,0), (336798000,71401830124517,0), (355198415,119790080360806,0), (359761500,99244184038892,0), (363363215,30221409794431,0), 
  (367955915,82302989469556,1), (373569215,75897428307556,1), (375070500,75769258189517,1), (381734015,112438243118056,1), (382725000,977052576392,1), (396532715,84086355929431,1), 
  (398034000,103611612103892,0), (404697515,120627170739931,0), (407389500,82259741563892,0), (419496215,92275283551306,0), (420997500,5344480641392,0), (422698500,58784815714517,0), 
  (424088915,18247377849556,1), (427661015,2706612984931,1), (428652000,56661760405142,0), (443961000,33186834555767,1), (470015915,34625233093306,1), (474579000,112346468233892,1), 
  (476280000,39677317930142,0), (483934500,90994597693892,1), (491589000,16202392080767,0), (491958815,101301301552306,0), (499243500,67519671844517,0), (506898000,118836951608267,0), 
  (514552500,44044745995142,0), (522207000,95362025758892,0), (524107715,87543903147556,0), (534313715,7110436283806,0), (537516000,71887099909517,0), (537885815,117679156796056,0), 
  (538906415,59192015958931,0), (560849315,125868084417931,0), (565442015,51840178716181,0), (568134000,24937248210767,0), (575788500,76254527974517,1), (588405515,60029106338056,1), 
  (591097500,52779602125142,1), (592998215,112110686013181,1), (606406500,29304676275767,0), (606776315,16136454284806,1), (627669000,3706695117017,0), (637024500,108464309953892,1), 
  (642978000,106341254644517,0), (652703315,32514309528556,1), (653723915,100136654068306,0), (665941500,8074123182017,1), (699650915,116514509312056,1), (704214000,12441551247017,1), 
  (719523000,115076110774517,1), (721593815,57081092394181,1), (734832000,91601184925142,0), (742486500,16808979312017,1), (753742715,43323693989431,0), (767520815,73458947637931,1), 
  (768541415,14971806800806,1), (781298915,103594201286431,1), (782460000,74616742450142,1), (799669715,59701549233181,0), (805423500,102459096364517,0), (813078000,27666890751392,0), 
  (818040515,15808897179931,0), (820732500,78984170515142,0), (827225915,119972056530181,0), (836041500,55509244665767,0), (836411315,98025730503556,0), (841004015,23997824801806,0), 
  (843696000,106826524429517,0), (859005000,83351598580142,1), (881968500,111193952494517,0), (889623000,36401746881392,0), (891523715,92457259720681,0), (905301815,122592513369181,0), 
  (909894515,48564607667431,0), (912586500,64244100795767,1), (920241000,115561380559517,1), (927895500,40769174946392,0), (935550000,92086454710142,0), (942043415,34807209262681,0), 
  (943204500,17294249097017,1), (951228815,12860883236056,1), (960414215,117024042586306,1), (978785015,73131390533056,1), (979776000,94330827465767,1), (983377715,125212970208181,0), 
  (987970415,51185064506431,0), (1002739500,122173181380142,0), (1010933915,59373992128306,1), (1018048500,98698255530767,1), (1025703000,23906049917642,0), (1056860915,75751847372056,0), 
  (1066046315,53805521345431,0), (1085437715,77535213831931,1), (1086939000,56115831897017,0), (1093602515,114076028642431,0), (1096294500,34763961357017,1), (1102787915,92129702615806,0), 
  (1103949000,86081241120767,0), (1109902500,83958185811392,1), (1125751415,100318630237681,1), (1126912500,113923595035142,1), (1131364715,93913069075681,1), (1139529515,4344398509306,0), 
  (1142221500,90448669185767,1), (1148714915,108507557859556,1), (1149876000,15656463572642,1), (1157530500,66973743336392,1), (1167085715,64614905806306,0), (1171678415,116696485481431,0), 
  (1180494000,94816097250767,0), (1185456515,20722253753056,1), (1200255215,118479851941306,1), (1203457500,122658451165142,1), (1208420015,28911181374931,0), (1211112000,47866245552017,1), 
  (1226421000,24391319702642,0), (1234075500,75708599466392,1), (1235976215,89181688671931,1), (1241730000,916393853267,1), (1246182215,8748221808181,0), (1249384500,52233673617017,0), 
  (1257039000,103550953380767,1), (1264693500,28758747767642,0), (1277310515,53477964240556,0), (1280002500,5283821918267,1), (1287657000,56601101682017,0), (1300274015,61666891862431,0), 
  (1302966000,33126175832642,0), (1310620500,84443455596392,1), (1319665415,85396584348931,0), (1325929500,60968529747017,1), (1327830215,121937399159431,1), (1333584000,112285809510767,0), 
  (1341238500,37493603897642,0), (1346201015,78044747106181,0), (1350793715,4016841404431,0), (1369164515,86233674728056,1), (1388555915,109963367214556,0), (1392128015,94422602349931,0), 
  (1396720715,20394696648181,0), (1406926715,66070715161306,0), (1434482915,231737081431,1), (1438055015,110800457593681,1), (1448401500,125388093705767,1), (1452853715,82448570405056,0), 
  (1457446415,8420664703306,1), (1462009500,48472832783267,1), (1469664000,99790112547017,1), (1479019500,78438242007017,1), (1480409915,16609592325181,1), (1486674000,3646036393892,1), 
  (1488574715,53150407135681,0), (1501983000,106280595921392,1), (1502352815,83285660784181,0), (1503373415,24798519947056,1), (1507936500,104157540612017,0), (1524946500,8013464458892,1), 
  (1532601000,59330744222642,1), (1538554500,57207688913267,1), (1547910000,35855818373267,1), (1549300415,41176375190806,1), (1553863500,33732763063892,0), (1561518000,85050042827642,0), 
  (1569172500,10257837214517,0), (1571243315,107852443649806,0), (1572263915,49365302812681,0), (1578528000,115015452051392,0), (1586182500,40223246438267,1), (1594206815,116041371271681,1), 
  (1595227415,57554230434556,0), (1601491500,16748320588892,1), (1609146000,68065600352642,1), (1617170315,124230298893556,1), (1618190915,65743158056431,0), (1624455000,44590674503267,0), 
  (1630948415,28256067165181,1), (1639764000,21115748653892,1), (1640133815,6309741138556,0), (1641154415,73932085678306,1), (1647418500,72433028417642,1), (1655073000,123750308181392,1), 
  (1662727500,48958102568267,0), (1686060815,22687596382306,0), (1695246215,741270355681,1), (1718209715,8930197977556,1), (1731987815,39065451626056,0), (1733008415,106687796165806,1), 
  (1745765915,69200705274556,0), (1754951315,47254379247931,0), (1764136715,25308053221306,1), (1768189500,83412257303267,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 1327153166088551, [
  (23163215,1361286702497668,1), (30618000,1819034751909176,1), (35410415,1654559497062418,1), (47287800,1491319934354051,1), (50349600,468577467232676,0), (50719415,949219864564918,1), 
  (74844000,862082735889176,1), (76545000,1484926504936676,0), (105462000,1353964321709801,0), (111955415,271722585981793,1), (136080000,1845845907530426,0), (142573415,1004904572393668,0), 
  (151389000,1019856074737301,0), (153090000,1642699843784801,0), (166698000,193866241944176,1), (173191415,1738086558805543,0), (180675815,249861182167543,0), (182007000,1511737660557926,1), 
  (241911815,1716225154991293,0), (274230815,941795236854418,0), (280354415,1088431634136793,0), (306180000,1958246521481051,1), (309271415,1185364273690543,1), (329343215,117661560988918,0), 
  (366084815,997479944683168,0), (370507415,507866995107418,0), (425619815,1827594570648793,0), (451815215,906528255229543,1), (462361415,563551702936168,1), (488556815,1786346638923793,0), 
  (513051215,229030976646418,0), (543669215,962212963058293,1), (564732000,156743103391676,1), (574287215,1695394949470168,1), (586164600,1572990839169551,1), (595350000,648624689212301,1), 
  (609327815,1938963986306293,1), (615451415,2085600383588668,1), (635523215,1017897670887043,0), (653524200,511269076568051,1), (668833200,1829140495181801,0), (673596000,1429241797107926,1), 
  (687573815,1192376422083793,1), (691996415,702763472508043,1), (693327600,78784512431426,0), (714760200,1495032248209301,0), (717822000,472289781087926,1), (719523000,1095133550135426,1), 
  (733131000,1790161199701676,0), (739254600,1888537516865801,1), (750141000,1587015135956051,0), (765450000,761025303162926,0), (767180615,954788335347793,1), (779058000,1456052952729176,1), 
  (783850415,758448180336793,1), (796068000,1252906888983551,1), (802191600,1351283206147676,0), (817500600,525293373354551,1), (824985000,1121944705756676,1), (837232200,1318697340084926,1), 
  (841995000,918798642011051,0), (845086415,80950901753668,0), (846417600,394331190127676,0), (859034615,1010473043176543,1), (867850200,1810578925905551,0), (875704415,814132888165543,1), 
  (877035600,886212775948301,1), (887922000,584690395038551,0), (894045600,683066712202676,0), (898468200,158599260319301,0), (920270615,332975764593418,0), (921631415,841975242079918,0), 
  (938641415,772884956440543,1), (949158000,1568453566679801,0), (955281600,1666829883843926,1), (959704200,1142362431960551,0), (985899600,14850218257676,0), (987630215,1945976134699543,0), 
  (999877415,95387677857418,0), (1001208600,1332721636871426,0), (1012124615,388660472422168,1), (1016517600,506731804078301,0), (1018248215,535296869704543,1), (1085607815,4435988403793,0), 
  (1110102215,590981577533293,0), (1120648415,248005025239918,1), (1165214615,1910709153074668,0), (1177461815,60120696232543,1), (1206378815,157053335786293,1), (1207710000,1910811399997301,1), 
  (1208079815,793302682644418,1), (1212502415,303689733068668,0), (1236996815,890235322198168,0), (1238328000,258831734411051,0), (1244451600,357208051575176,0), (1244821415,1673121066338668,1), 
  (1275069600,849089637395801,0), (1285956000,547567256486051,1), (1306057415,995623787755543,1), (1309119215,2140872612100168,1), (1311811200,1439347540380551,1), (1318304615,1288896582320293,0), 
  (1336305600,1832852809037051,0), (1355046215,24853714607668,0), (1360800000,82496826286676,1), (1367293415,318126509172418,0), (1379170800,377625777779051,0), (1390086815,268422751443793,1), 
  (1397911415,1051308495584293,0), (1405395815,1706944370353168,1), (1408428000,371232348361676,1), (1409788800,869507363599676,1), (1416282215,1491217687431418,1), (1425097800,43517530806551,0), 
  (1428529415,1784490481996168,0), (1431591215,785878054933918,0), (1439046000,863113934182301,1), (1449592200,437022799463051,0), (1455715800,535399116627176,1), (1459147415,373811217001168,1), 
  (1460478600,135500418553301,1), (1474086600,830528068119551,1), (1477518215,813720408848293,0), (1484973000,529005687209801,1), (1489395600,4538235326426,0), (1510828200,1420785971104301,0), 
  (1512558815,1057289445684418,1), (1520013600,496419821147051,1), (1532260800,693172455475301,1), (1537023600,293273757401426,0), (1541446200,1912667556924926,0), (1556755200,1086677724131801,0), 
  (1558485815,1085131799598793,0), (1560186815,1721381146456918,0), (1572064200,260687891338676,1), (1573794815,379792167101293,0), (1599990215,1602587103088918,1), (1604412815,1112974153513168,0), 
  (1615299215,897247470591418,0), (1635030815,1846156139925043,1), (1654732800,516837547350926,1), (1656463415,1287452904709918,1), (1674804600,1434810267890801,0), (1731647615,1539477767549668,0), 
  (1748317415,1343137612538668,1), (1774512815,422071297119418,1), (1792883615,861980488966543,0), (1809553415,665640333955543,1), (1823501615,1595162475378418,0), (1829625215,1741798872660793,1), 
  (1834047815,1252185923085043,1), (1840171415,1398822320367418,1), (1860243215,331119607665793,0), (1866366815,477756004948168,1), (1884737615,917665196795293,0), (1901407415,721325041784293,1), 
  (1918047600,459296682594551,1), (1939480200,1875544418372426,0), (1959552000,649655887505426,0), (1993261415,777009749613043,0), (2005479000,315547640532926,1), (2022518615,1001192258538418,0), 
  (2036097000,807429226353551,0), (2037827615,295852626040918,0), (2051406000,2125300644967301,0), (2052766800,479714408798426,0), (2053136615,1734374244950293,1), (2057529600,79815710724551,0), 
  (2080692815,1322307407017543,1), (2085115415,832694457441793,1), (2088147600,571697296545176,1), (2092570200,47229844661801,0), (2098693800,145606161825926,0), (2114002800,1463477580439676,0), 
  (2117064600,440735113318301,1), (2141928815,644810128434418,1), (2144620800,1955359166260301,1), (2144990615,1790058952779043,0), (2153806200,1030993016303051,1), (2162991600,106626866345801,1), 
  (2173878000,1948965736842926,0), (2175238800,303379500674051,1), (2178300600,1424498284959551,1), (2180001600,2047342054007051,1), (2184424200,1522874602123676,0), (2199733200,696884769330551,1), 
  (2206226615,1112561674195918,0), (2207587415,1621561151682418,0), (2215042200,2014756187944301,1), (2219805000,1614857489870426,1), (2224597415,1552470866043043,0), (2236474800,1287142672315301,0), 
  (2236844615,1845743660607793,1), (2245660200,362776522358051,1), (2271855600,1379125560062051,1), (2282771615,1873586014522168,0), (2285833415,874973587459918,1), (2304204215,1314882779307043,1), 
  (2359316615,490749103441543,0), (2522952815,1669821231800668,0), (2530777415,308845724534293,0), (2561395415,1042027710946168,1), (2579766215,1481936902793293,0), (2582458200,1485751463571176,1), 
  (2604260615,2068482491922793,0), (2643694200,325653383805551,1), (2653249415,1097712418774918,1), (2665126800,1741901119583426,0), (2669889600,1342002421509551,1), (2676042815,1048008661046293,0), 
  (2702238215,126942345627043,1), (2711053800,1407792872610926,0), (2735548200,1801298141267426,1), (2741671800,1899674458431551,0), (2745103415,1153397126603668,1), (2746434600,1499775760357676,0), 
  (2763474215,1593306318450793,0), (2787598800,1565566211459051,1), (2794092215,182627053455793,0), (2824710215,915809039867668,0), (2842711200,307091814529301,1), (2845773000,1428210598814801,0), 
  (2858020200,1624963233143051,0), (2864143800,1723339550307176,1), (2876760815,1090287791064418,0), (2881183415,600674841488668,1), (2884215600,497451019440176,1), (2937996815,412790512481293,0), 
  (2940688800,1881112889155301,0), (2951604815,1215062784532543,1), (3014172000,917767443717926,0), (3044790000,1409649029538551,1), (3060099000,583659196745426,0), (3060468815,1201657206721918,1), 
  (3075408000,1901530615359176,0), (3078839615,1641566398569043,1), (3126127415,34546978563043,0), (3170693615,1697251106397793,1), (3187363415,1500910951386793,1), (3201311615,286571841402793,1), 
  (3250300415,1459663019661793,0), (3262547615,1752935814226543,0), (3279217415,1556595659215543,0), (3292795800,34236746168426,1), (3308104800,1352108164782176,0), (3323783615,1075438535643418,0), 
  (3336030815,1368711330208168,0), (3354031800,1017999917809676,1), (3366648815,2101893316620043,1), (3384649800,1509881503630301,0), (3399958800,683891670837176,0), (3427884815,1424396038036918,0), 
  (3446255615,1864305229884043,0), (3458133000,546536058192926,0), (3461194800,1667654842478426,1), (3479565600,1962783793970801,0), (3488751000,1038417644013551,0), (3510553415,188195524238668,0), 
  (3525492600,1628675546998301,0), (3536379000,1327153166088551,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (309271415,1128737208286643,1), (331044215,1335595585887518,1), (334106015,1599169869610268,0), (339889415,1620618794107268,0), (349415015,773180036817143,1), (352476815,1036754320539893,0), 
  (376971215,1001487338915018,1), (383094815,1528635906360518,0), (385816415,1286510547134768,0), (395342015,439071789844643,1), (398403815,702646073567393,0), (404187215,724094998064393,1), 
  (404527415,1229794641012893,0), (419496215,2041966416678143,0), (429021815,1194527659388018,0), (438207215,1985250510556268,1), (462361415,1444283885982893,1), (496041215,55878504119393,0), 
  (505566815,1352300998236143,0), (517814015,262736881720268,1), (548432015,754618467540893,1), (557277215,1039641675760643,0), (572926415,719351485916018,0), (579050015,1246500053361518,1), 
  (587895215,1531523261581268,1), (603204215,705533428788143,0), (603544415,1211233071736643,1), (615451415,1759830563679143,1), (618513215,2023404847401893,1), (618853415,385243238943518,0), 
  (628038815,1175966090111768,1), (634162415,1703114657557268,1), (640286015,86401973595893,0), (974022215,945802631086268,0), (982867415,1230825839306018,1), (992393015,383387082015893,0), 
  (1016887415,348120100391018,1), (1026072815,1138842951559268,1), (1028794415,896717592333518,0), (1047505415,840001686211643,1), (1059412415,1388599178154143,0), (1062474215,1652173461876893,1), 
  (1071999815,804734704586768,1), (1074721415,562609345361018,1), (1081185215,1595457555755018,0), (1087308815,2122606123200518,0), (1105339415,1054490931181643,0), (1117926815,470626457614268,0), 
  (1127112215,1261349308782518,0), (1130174015,1524923592505268,1), (1139019215,1809946800725018,0), (1148544815,962508043434893,0), (1151266415,720382684209143,0), (1169977415,663666778087268,1), 
  (1191410015,364825512739643,0), (1197193415,386274437236643,1), (1200595415,1155548363907893,1), (1209780815,1946271215076143,0), (1222028015,856707098560268,1), (1231213415,1647429949728518,1), 
  (1234275215,1911004233451268,1), (1237337015,30717265767143,1), (1246522415,821440116935393,0), (1252646015,1348588684380893,1), (1258429415,1370037608877893,1), (1261831415,2139311535549143,1), 
  (1264893215,259024567865018,1), (1276800215,807622059807518,1), (1277140415,1313321702756018,1), (1595227415,349151298684143,0), (1620062015,819583960007768,1), (1632309215,1873881094898768,0), 
  (1638432815,257168410937393,1), (1659525215,1596488754048143,1), (1659865415,2102188396996643,1), (1662927215,221901429312518,1), (1684359815,2066921415371768,1), (1690143215,2088370339868768,1), 
  (1690483415,450208731410393,1), (1714977815,414941749785518,1), (1717699415,172816390559768,1), (1724163215,1205664600953768,1), (1748317415,664697976380393,0), (1760904815,80833502813018,0), 
  (1773152015,1135130637704018,1), (1781997215,1420153845923768,0), (1794244415,330589729407893,1), (1812955415,273873823286018,1), (1828264415,1591745241899768,1), (1834388015,2118893809345268,0), 
  (1837449815,238606841661143,0), (1861944215,203339860036268,0), (1865006015,466914143759018,1), (1873851215,751937351978768,0), (1874191415,1257636994927268,1), (1877253215,1521211278650018,1), 
  (1880315015,1784785562372768,1), (1895624015,958795729579643,1), (1907871215,2013092864470643,0), (1913994815,396380180509268,0), (1920118415,923528747954768,1), (1926242015,1450677315400268,0), 
  (2263040015,429791005206518,0), (2266101815,693365288929268,0), (2268823415,451239929703518,1), (2271885215,714814213426268,1), (2281410815,2011236707543018,0), (2302843415,1712395442195393,1), 
  (2305905215,1975969725918143,1), (2314750415,117131682731018,0), (2324276015,1413554176847768,1), (2327337815,1677128460570518,1), (2333461415,60415776609143,1), (2345368415,609013268551643,0), 
  (2348430215,872587552274393,0), (2357955815,25148794984268,1), (2360677415,1926884687165393,1), (2373264815,1343020213598018,1), (2416130015,745337682902768,1), (2434500815,182922133832393,0), 
  (2455933415,2027942119891643,0), (2483149415,1750549779041018,1), (2486211215,2014124062763768,0), (2504922215,1957408156641893,1), (2523293015,1394992607571518,0), (2529076415,1416441532068518,1), 
  (2538602015,569002774778393,1), (2550849215,1623299909669393,1), (2556972815,6587225708018,1), (2566158215,797310076876268,1), (3536379000,1,1)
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

private def list22_0 : List ℕ := [95454, 102174, 103119, 104904, 107844, 108789, 116349, 118239, 119079, 122019, 122964, 124749, 124854, 129474, 132414, 135249, 142704, 153099, 156039, 159819, 169269, 171999, 176829, 178719, 181449, 186174, 186279, 189954, 190899, 191004, 193839, 195729, 197619, 300624, 303354, 306294, 313854, 316689, 317529, 323304]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,0,8),(14,0,64),(4,0,108),(12,0,120),(16,0,38),(11,0,226),(5,0,154),(6,0,143),(7,0,128),(8,0,135),(17,0,59),(18,0,41),(9,0,132),(10,0,148),(13,0,67),(15,0,97),(19,0,23),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,10),(2,8,3),(3,14,58),(14,43,138),(4,51,184),(12,62,179),(16,88,133),(11,166,146),(5,139,55),(6,222,134),(7,77,214),(8,77,220),(17,208,2),(18,112,155),(9,25,201),(10,55,222),(13,204,26),(15,125,1),(19,256,20),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,5,32),(14,140,57),(4,89,35),(12,149,51),(16,122,172),(11,182,160),(5,135,49),(6,205,130),(7,242,135),(8,218,105),(17,157,207),(18,68,109),(9,71,245),(10,143,63),(13,189,10),(15,156,34),(19,40,78),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,10),(2,14,17),(3,66,38),(14,61,168),(4,15,154),(12,201,123),(16,73,120),(11,112,100),(5,170,106),(6,123,50),(7,206,108),(8,112,10),(17,9,69),(18,2,46),(9,103,35),(10,71,3),(13,103,181),(15,32,194),(19,2,26),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,39,45),(14,81,21),(4,94,56),(12,146,55),(16,33,85),(11,241,239),(5,85,24),(6,137,81),(7,106,3),(8,149,50),(17,163,211),(18,69,114),(9,2,189),(10,47,240),(13,119,190),(15,38,213),(19,41,83),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,30,16),(14,177,119),(4,135,95),(12,9,144),(16,68,117),(11,253,251),(5,75,16),(6,127,70),(7,24,169),(8,34,189),(17,118,165),(18,19,70),(9,29,232),(10,136,82),(13,96,178),(15,72,251),(19,107,144),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,34,24),(14,48,28),(4,74,58),(12,50,183),(16,80,128),(11,79,94),(5,256,240),(6,23,3),(7,143,57),(8,134,37),(17,219,25),(18,116,165),(9,77,52),(10,38,18),(13,236,58),(15,47,16),(19,259,25),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,15,45),(14,59,47),(4,150,142),(12,6,151),(16,146,199),(11,101,121),(5,244,231),(6,256,242),(7,234,149),(8,151,64),(17,123,176),(18,21,78),(9,144,126),(10,205,195),(13,202,35),(15,105,89),(19,112,147),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,7,1),(14,68,56),(4,43,33),(12,194,131),(16,64,115),(11,32,53),(5,31,19),(6,175,165),(7,29,185),(8,167,72),(17,21,86),(18,7,61),(9,149,135),(10,54,44),(13,139,219),(15,216,201),(19,8,29),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,56,8),(14,87,91),(4,118,120),(12,137,68),(16,27,82),(11,147,186),(5,206,210),(6,196,201),(7,168,93),(8,201,117),(17,173,228),(18,73,121),(9,34,39),(10,32,34),(13,148,228),(15,219,223),(19,46,85),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,10),(2,8,3),(3,48,58),(14,4,8),(4,158,166),(12,3,152),(16,57,113),(11,161,196),(5,192,203),(6,179,188),(7,96,15),(8,82,6),(17,126,179),(18,23,80),(9,81,86),(10,124,129),(13,132,216),(15,254,4),(19,114,149),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,10),(2,6,13),(3,33,65),(14,104,118),(4,88,92),(12,74,2),(16,12,67),(11,95,129),(5,236,253),(6,106,119),(7,59,219),(8,229,153),(17,221,35),(18,194,13),(9,112,124),(10,46,62),(13,45,137),(15,138,161),(19,57,89),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,31,1),(14,12,31),(4,50,60),(12,176,114),(16,124,181),(11,187,228),(5,177,188),(6,157,167),(7,177,111),(8,104,28),(17,29,93),(18,163,223),(9,148,163),(10,29,42),(13,95,187),(15,57,78),(19,222,241),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,62,1),(14,45,83),(4,90,116),(12,72,5),(16,177,233),(11,153,205),(5,187,228),(6,40,71),(7,157,92),(8,169,89),(17,226,44),(18,195,17),(9,44,84),(10,211,239),(13,223,57),(15,25,79),(19,58,93),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,35,8),(14,66,115),(4,177,19),(12,204,155),(16,131,193),(11,21,75),(5,111,152),(6,52,104),(7,58,235),(8,204,139),(17,133,192),(18,26,88),(9,187,233),(10,193,232),(13,234,74),(15,27,100),(19,119,155),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,7,1),(14,175,56),(4,99,147),(12,38,192),(16,234,46),(11,58,116),(5,79,138),(6,17,72),(7,70,7),(8,108,47),(17,230,53),(18,118,179),(9,42,100),(10,190,238),(13,188,33),(15,116,203),(19,5,30),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,13,73),(14,134,49),(4,77,144),(12,182,145),(16,127,192),(11,63,136),(5,61,155),(6,113,203),(7,61,6),(8,73,22),(17,42,111),(18,10,79),(9,54,137),(10,117,201),(13,18,118),(15,176,58),(19,14,38),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,69,73),(14,114,73),(4,132,44),(12,53,14),(16,247,60),(11,190,35),(5,222,99),(6,230,105),(7,184,151),(8,75,38),(17,243,75),(18,203,34),(9,199,85),(10,15,158),(13,102,211),(15,237,186),(19,69,108),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,42,1),(14,132,108),(4,20,131),(12,191,169),(16,201,24),(11,54,165),(5,137,18),(6,243,131),(7,89,52),(8,115,76),(17,144,218),(18,32,98),(9,91,235),(10,241,142),(13,116,222),(15,245,205),(19,129,164),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,4,45),(14,159,150),(4,181,106),(12,117,95),(16,83,161),(11,96,223),(5,100,257),(6,183,97),(7,19,238),(8,166,137),(17,200,24),(18,83,142),(9,237,143),(10,73,228),(13,54,168),(15,102,94),(19,60,104),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,69,73),(14,40,73),(4,3,152),(12,113,101),(16,165,245),(11,217,97),(5,1,212),(6,55,4),(7,228,212),(8,25,14),(17,204,37),(18,85,150),(9,95,41),(10,156,98),(13,159,28),(15,141,189),(19,65,113),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,10),(2,10,15),(3,44,52),(14,58,106),(4,159,129),(12,41,25),(16,141,218),(11,163,55),(5,33,254),(6,224,168),(7,118,105),(8,61,49),(17,4,96),(18,206,43),(9,174,127),(10,168,127),(13,55,182),(15,54,115),(19,75,127),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,75,1),(14,95,160),(4,130,113),(12,148,142),(16,175,6),(11,50,207),(5,186,168),(6,210,182),(7,104,100),(8,122,110),(17,72,142),(18,176,16),(9,129,111),(10,51,31),(13,41,164),(15,112,206),(19,231,6),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,55,24),(14,105,2),(4,18,7),(12,109,106),(16,241,69),(11,71,244),(5,172,161),(6,173,162),(7,190,181),(8,144,141),(17,210,52),(18,87,158),(9,206,193),(10,215,206),(13,11,138),(15,175,23),(19,70,123),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,31,1),(14,120,31),(4,179,176),(12,33,32),(16,217,52),(11,22,195),(5,201,199),(6,88,85),(7,81,79),(8,180,179),(17,10,106),(18,209,50),(9,32,28),(10,231,227),(13,165,39),(15,88,208),(19,77,136),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,61,16),(14,65,174),(4,187,4),(12,29,37),(16,129,215),(11,78,12),(5,158,174),(6,24,42),(7,175,180),(8,106,116),(17,14,110),(18,210,54),(9,217,234),(10,153,170),(13,87,221),(15,228,133),(19,80,138),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,60,32),(14,155,85),(4,146,157),(12,143,147),(16,2,84),(11,170,85),(5,101,128),(6,74,98),(7,67,73),(8,232,237),(17,78,149),(18,178,22),(9,3,15),(10,133,152),(13,146,22),(15,154,48),(19,232,10),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,10),(2,8,3),(3,27,58),(14,92,34),(4,149,180),(12,162,170),(16,17,102),(11,122,62),(5,131,157),(6,232,5),(7,121,130),(8,156,171),(17,81,152),(18,20,103),(9,106,141),(10,218,8),(13,32,163),(15,92,12),(19,22,72),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,17,32),(14,6,136),(4,194,27),(12,26,40),(16,48,130),(11,131,69),(5,122,148),(6,215,255),(7,45,55),(8,43,56),(17,20,114),(18,211,58),(9,146,183),(10,56,97),(13,16,152),(15,119,50),(19,82,140),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,15,45),(14,98,47),(4,150,183),(12,139,151),(16,167,4),(11,229,155),(5,48,93),(6,14,48),(7,167,173),(8,173,183),(17,82,155),(18,180,27),(9,178,218),(10,35,76),(13,69,201),(15,33,220),(19,233,12),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,10),(2,14,17),(3,66,38),(14,27,168),(4,82,114),(12,178,184),(16,13,97),(11,9,203),(5,20,76),(6,234,25),(7,174,196),(8,74,92),(17,172,8),(18,39,120),(9,33,87),(10,33,86),(13,29,160),(15,126,74),(19,141,196),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,10),(2,8,3),(3,48,58),(14,37,8),(4,158,10),(12,135,152),(16,76,170),(11,28,234),(5,2,66),(6,204,7),(7,26,46),(8,99,124),(17,84,164),(18,181,30),(9,104,167),(10,200,5),(13,244,134),(15,182,146),(19,235,16),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,31,1),(14,50,31),(4,50,93),(12,99,114),(16,139,229),(11,46,5),(5,249,53),(6,169,248),(7,120,137),(8,131,147),(17,222,76),(18,90,171),(9,180,1),(10,120,183),(13,220,100),(15,240,211),(19,76,137),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,50,32),(14,109,7),(4,175,163),(12,158,92),(16,202,90),(11,26,222),(5,15,7),(6,33,22),(7,32,189),(8,16,178),(17,103,231),(18,154,48),(9,117,107),(10,79,67),(13,112,68),(15,82,193),(19,35,134),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,25,8),(14,125,36),(4,136,137),(12,103,18),(16,183,77),(11,235,177),(5,50,51),(6,187,189),(7,161,83),(8,44,215),(17,145,40),(18,45,177),(9,195,196),(10,99,100),(13,15,224),(15,248,121),(19,42,142),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,74,16),(14,146,69),(4,28,41),(12,21,172),(16,151,37),(11,87,42),(5,229,237),(6,213,227),(7,60,222),(8,79,4),(17,61,191),(18,108,6),(9,88,97),(10,72,89),(13,27,238),(15,255,147),(19,101,198),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,78,24),(14,16,154),(4,153,190),(12,69,4),(16,166,53),(11,188,150),(5,153,195),(6,107,150),(7,170,114),(8,176,100),(17,151,60),(18,205,104),(9,122,172),(10,225,22),(13,157,125),(15,225,171),(19,254,73),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,51,16),(14,123,97),(4,85,124),(12,112,47),(16,10,157),(11,225,198),(5,132,180),(6,63,122),(7,182,126),(8,81,21),(17,3,148),(18,67,201),(9,238,38),(10,221,30),(13,111,82),(15,61,17),(19,166,236),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,10),(2,10,15),(3,44,52),(14,131,106),(4,159,12),(12,94,25),(16,178,72),(11,143,120),(5,173,235),(6,259,56),(7,229,165),(8,91,29),(17,153,64),(18,47,185),(9,243,48),(10,78,141),(13,42,13),(15,173,135),(19,48,145),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,10),(2,10,15),(3,64,52),(14,79,78),(4,171,45),(12,60,8),(16,244,132),(11,43,36),(5,60,145),(6,235,57),(7,136,87),(8,39,230),(17,159,70),(18,207,111),(9,240,76),(10,50,139),(13,9,232),(15,7,5),(19,257,79),(20,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [326979, 327924, 330864, 331704, 333699, 335589, 341154, 345039, 347874, 348819, 351549, 354489, 355329, 361104, 367719, 369504, 370554, 373389, 377169, 380004, 380949, 381894, 384729, 386619, 388404, 389454, 390399, 394074, 394179, 492354, 500019, 503799, 505689, 512199, 512304, 513249, 519864, 521649, 521754, 529314]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,31,1),(14,12,31),(4,179,60),(12,86,32),(16,7,156),(11,13,11),(5,82,181),(6,121,228),(7,191,142),(8,212,160),(17,166,74),(18,51,189),(9,99,197),(10,160,246),(13,150,123),(15,202,224),(19,51,148),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,10),(2,10,15),(3,21,52),(14,111,130),(4,24,98),(12,166,127),(16,35,184),(11,18,19),(5,74,179),(6,110,217),(7,118,69),(8,94,49),(17,119,12),(18,3,140),(9,131,242),(10,229,88),(13,135,105),(15,232,6),(19,121,200),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,10),(2,8,3),(3,70,58),(14,129,165),(4,103,196),(12,105,59),(16,3,155),(11,133,142),(5,248,113),(6,124,246),(7,14,210),(8,138,84),(17,13,169),(18,71,212),(9,22,138),(10,212,75),(13,144,122),(15,238,28),(19,173,238),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,61,16),(14,137,174),(4,187,84),(12,82,37),(16,171,70),(11,64,68),(5,34,160),(6,54,170),(7,53,10),(8,143,95),(17,168,79),(18,53,193),(9,26,150),(10,60,184),(13,73,49),(15,95,152),(19,52,152),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,10),(2,10,15),(3,44,52),(14,58,106),(4,36,129),(12,141,110),(16,93,5),(11,176,189),(5,219,89),(6,84,218),(7,23,227),(8,42,3),(17,122,23),(18,162,75),(9,130,12),(10,209,85),(13,94,75),(15,69,137),(19,45,146),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,26,73),(14,70,124),(4,110,23),(12,104,64),(16,168,66),(11,197,216),(5,197,80),(6,58,193),(7,117,78),(8,65,24),(17,18,174),(18,72,216),(9,207,92),(10,128,4),(13,66,46),(15,130,204),(19,174,240),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,49,45),(14,19,99),(4,5,126),(12,75,45),(16,249,154),(11,184,208),(5,202,115),(6,172,86),(7,17,226),(8,12,224),(17,175,89),(18,55,202),(9,142,50),(10,138,39),(13,179,162),(15,131,239),(19,56,156),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,11,24),(14,135,51),(4,127,70),(12,97,71),(16,246,150),(11,56,91),(5,118,26),(6,177,108),(7,80,54),(8,184,155),(17,31,186),(18,74,225),(9,74,246),(10,197,125),(13,176,158),(15,164,40),(19,177,242),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,61,16),(14,65,174),(4,57,4),(12,132,116),(16,87,1),(11,84,130),(5,81,9),(6,146,75),(7,94,72),(8,86,67),(17,131,45),(18,164,86),(9,179,108),(10,194,132),(13,130,120),(15,252,155),(19,50,154),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,10),(2,6,13),(3,53,65),(14,162,96),(4,91,49),(12,206,189),(16,119,29),(11,99,148),(5,72,3),(6,132,66),(7,16,239),(8,225,208),(17,88,238),(18,117,35),(9,215,154),(10,21,213),(13,110,99),(15,21,185),(19,118,203),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,28,45),(14,1,121),(4,61,22),(12,153,140),(16,105,18),(11,47,103),(5,107,46),(6,38,247),(7,145,129),(8,15,240),(17,134,49),(18,9,159),(9,37,244),(10,37,235),(13,14,4),(15,195,111),(19,130,210),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,10),(2,10,15),(3,76,52),(14,17,158),(4,141,111),(12,91,77),(16,65,226),(11,173,240),(5,11,234),(6,51,16),(7,44,27),(8,48,33),(17,36,199),(18,77,230),(9,181,140),(10,17,223),(13,25,19),(15,199,140),(19,182,246),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,68,8),(14,25,167),(4,29,1),(12,66,52),(16,236,149),(11,88,156),(5,65,28),(6,245,207),(7,82,71),(8,59,46),(17,183,104),(18,59,213),(9,185,152),(10,126,84),(13,205,198),(15,55,257),(19,61,160),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,12,8),(14,153,141),(4,42,30),(12,31,28),(16,44,205),(11,257,70),(5,214,196),(6,225,208),(7,237,232),(8,5,1),(17,188,112),(18,219,135),(9,184,175),(10,95,83),(13,175,173),(15,148,128),(19,7,96),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,28,45),(14,107,121),(4,123,134),(12,196,199),(16,23,189),(11,72,172),(5,144,164),(6,129,141),(7,178,186),(8,211,216),(17,101,7),(18,122,44),(9,188,203),(10,176,189),(13,64,70),(15,93,114),(19,126,211),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,10),(2,10,15),(3,9,52),(14,29,53),(4,53,71),(12,54,65),(16,220,143),(11,16,109),(5,183,215),(6,45,67),(7,148,155),(8,102,113),(17,195,116),(18,64,226),(9,229,7),(10,107,131),(13,237,240),(15,229,11),(19,68,170),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,10),(2,14,17),(3,77,38),(14,35,67),(4,54,75),(12,24,35),(16,121,40),(11,108,209),(5,130,146),(6,89,117),(7,197,205),(8,121,133),(17,197,117),(18,222,138),(9,43,79),(10,172,196),(13,24,31),(15,179,218),(19,9,99),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,50,32),(14,144,7),(4,175,9),(12,76,92),(16,216,140),(11,141,258),(5,92,136),(6,47,91),(7,209,220),(8,27,41),(17,54,217),(18,82,1),(9,156,191),(10,169,204),(13,230,239),(15,10,70),(19,192,253),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,13,73),(14,170,49),(4,139,185),(12,190,205),(16,99,21),(11,193,51),(5,52,123),(6,258,49),(7,147,162),(8,70,90),(17,107,22),(18,124,52),(9,47,102),(10,237,43),(13,174,183),(15,127,207),(19,131,217),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,10),(2,6,13),(3,63,65),(14,100,171),(4,69,115),(12,20,43),(16,196,123),(11,232,86),(5,22,97),(6,216,27),(7,159,176),(8,231,9),(17,201,128),(18,224,144),(9,157,227),(10,234,53),(13,129,141),(15,212,60),(19,11,106),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,10),(2,14,17),(3,54,38),(14,13,94),(4,104,160),(12,115,133),(16,231,160),(11,243,105),(5,12,91),(6,198,19),(7,86,113),(8,125,146),(17,147,85),(18,173,101),(9,190,14),(10,70,146),(13,108,127),(15,242,96),(19,63,169),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,46,8),(14,112,9),(4,148,11),(12,187,1),(16,16,186),(11,254,117),(5,4,86),(6,181,9),(7,8,31),(8,11,30),(17,108,32),(18,125,56),(9,230,55),(10,161,220),(13,93,107),(15,14,132),(19,132,219),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,19,1),(14,39,133),(4,76,140),(12,17,46),(16,111,36),(11,30,157),(5,239,71),(6,148,239),(7,18,49),(8,172,199),(17,202,132),(18,227,147),(9,89,176),(10,159,233),(13,52,63),(15,101,233),(19,13,109),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,78,24),(14,52,154),(4,153,38),(12,185,4),(16,179,106),(11,48,191),(5,225,58),(6,120,223),(7,115,141),(8,194,222),(17,113,34),(18,127,62),(9,160,9),(10,64,163),(13,23,40),(15,163,49),(19,135,220),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,60,32),(14,155,85),(4,83,157),(12,42,78),(16,126,54),(11,248,126),(5,258,117),(6,41,142),(7,75,112),(8,85,126),(17,205,135),(18,66,234),(9,200,53),(10,244,102),(13,191,207),(15,42,200),(19,74,188),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,51,16),(14,164,97),(4,85,162),(12,13,47),(16,26,203),(11,81,236),(5,190,42),(6,80,184),(7,124,156),(8,97,140),(17,206,137),(18,228,152),(9,18,120),(10,59,174),(13,229,245),(15,249,157),(19,15,115),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,10),(2,6,13),(3,43,65),(14,77,15),(4,121,13),(12,111,138),(16,56,242),(11,90,249),(5,182,37),(6,65,171),(7,47,84),(8,233,23),(17,154,97),(18,175,106),(9,56,165),(10,149,1),(13,217,235),(15,20,191),(19,67,176),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,6,16),(14,10,147),(4,128,34),(12,129,165),(16,75,8),(11,57,211),(5,207,78),(6,221,92),(7,103,140),(8,157,203),(17,156,100),(18,18,188),(9,169,40),(10,236,122),(13,98,126),(15,217,159),(19,143,230),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,5,32),(14,103,57),(4,89,188),(12,10,51),(16,185,118),(11,137,41),(5,147,13),(6,20,145),(7,224,22),(8,31,71),(17,209,141),(18,229,156),(9,198,80),(10,216,101),(13,156,180),(15,139,75),(19,18,120),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,72,32),(14,128,163),(4,55,78),(12,188,136),(16,219,197),(11,237,102),(5,25,56),(6,135,161),(7,154,85),(8,109,36),(17,33,248),(18,91,65),(9,177,205),(10,41,74),(13,71,161),(15,168,210),(19,98,226),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,10),(2,10,15),(3,76,52),(14,93,158),(4,141,192),(12,128,77),(16,98,79),(11,149,44),(5,156,218),(6,90,151),(7,153,97),(8,78,19),(17,182,161),(18,148,130),(9,4,64),(10,187,243),(13,8,97),(15,63,160),(19,158,1),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,41,16),(14,116,18),(4,107,169),(12,34,195),(16,227,207),(11,201,98),(5,129,193),(6,37,116),(7,94,36),(8,132,67),(17,233,216),(18,198,183),(9,139,224),(10,11,94),(13,196,43),(15,177,35),(19,95,225),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,10),(2,14,17),(3,22,38),(14,126,38),(4,193,65),(12,198,163),(16,47,28),(11,227,124),(5,103,184),(6,12,99),(7,174,127),(8,150,92),(17,138,121),(18,105,92),(9,216,49),(10,182,10),(13,172,17),(15,234,106),(19,208,53),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,10),(2,8,3),(3,37,58),(14,172,113),(4,122,16),(12,57,11),(16,164,145),(11,219,132),(5,95,211),(6,118,238),(7,5,199),(8,227,187),(17,239,224),(18,42,31),(9,186,46),(10,20,137),(13,12,113),(15,9,180),(19,168,17),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,36,73),(14,84,24),(4,87,172),(12,164,125),(16,25,11),(11,45,230),(5,32,150),(6,166,35),(7,132,90),(8,101,60),(17,48,30),(18,12,235),(9,221,83),(10,2,123),(13,62,170),(15,181,99),(19,33,191),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,28,45),(14,1,121),(4,123,22),(12,27,199),(16,55,41),(11,61,246),(5,21,143),(6,158,26),(7,56,13),(8,238,200),(17,242,225),(18,200,187),(9,8,116),(10,90,203),(13,50,154),(15,209,134),(19,97,228),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,42,1),(14,132,108),(4,20,131),(12,191,169),(16,34,24),(11,134,77),(5,223,119),(6,68,219),(7,4,213),(8,202,168),(17,144,136),(18,107,98),(9,10,151),(10,167,52),(13,194,53),(15,162,122),(19,212,64),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,25,8),(14,54,36),(4,136,62),(12,49,18),(16,240,222),(11,73,20),(5,255,159),(6,249,139),(7,211,171),(8,93,62),(17,244,235),(18,45,36),(9,45,196),(10,99,242),(13,115,224),(15,37,19),(19,171,19),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,23,24),(14,145,127),(4,96,25),(12,156,130),(16,101,89),(11,159,104),(5,200,104),(6,43,195),(7,98,64),(8,221,190),(17,58,41),(18,14,4),(9,82,231),(10,77,219),(13,171,30),(15,214,196),(19,36,197),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,29,32),(14,14,33),(4,39,178),(12,186,175),(16,112,108),(11,1,218),(5,134,54),(6,191,125),(7,209,183),(8,63,41),(17,150,143),(18,110,102),(9,115,51),(10,230,173),(13,48,166),(15,197,215),(19,214,71),(20,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [530154, 532149, 539604, 543489, 547269, 549999, 553779, 559554, 564279, 566169, 567114, 574674, 575619, 578349, 578454, 579399, 580344, 585069, 588849, 590739, 592629, 594519, 698469, 699414, 700254, 701199, 704139, 710754, 711699, 714429, 717369, 718314, 720204, 723879, 724824, 727764, 728604, 732489, 745719, 751389]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,4,10),(2,6,13),(3,20,65),(14,22,42),(4,112,66),(12,174,157),(16,30,22),(11,185,138),(5,176,121),(6,128,60),(7,9,230),(8,69,54),(17,65,56),(18,96,93),(9,119,61),(10,87,19),(13,233,92),(15,46,80),(19,111,237),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,78,24),(14,122,154),(4,153,109),(12,15,4),(16,206,204),(11,33,6),(5,105,40),(6,153,100),(7,221,203),(8,223,206),(17,1,247),(18,205,199),(9,228,172),(10,225,180),(13,7,125),(15,22,66),(19,103,234),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,6,16),(14,86,147),(4,128,105),(12,168,165),(16,109,107),(11,38,24),(5,87,57),(6,257,231),(7,216,202),(8,193,185),(17,71,67),(18,97,95),(9,236,209),(10,162,135),(13,86,206),(15,85,174),(19,117,239),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,47,73),(14,20,101),(4,59,52),(12,181,180),(16,104,103),(11,174,168),(5,250,238),(6,1,252),(7,35,30),(8,111,107),(17,162,160),(18,115,113),(9,161,153),(10,214,210),(13,81,203),(15,113,227),(19,218,81),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,10),(2,14,17),(3,10,38),(14,46,142),(4,26,31),(12,107,108),(16,235,238),(11,220,224),(5,216,221),(6,202,212),(7,215,217),(8,161,165),(17,212,215),(18,160,161),(9,57,66),(10,45,49),(13,21,151),(15,230,110),(19,172,24),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,61,16),(14,65,174),(4,187,4),(12,29,37),(16,214,215),(11,167,179),(5,245,259),(6,109,126),(7,103,110),(8,197,203),(17,14,17),(18,53,54),(9,125,150),(10,60,80),(13,177,49),(15,149,43),(19,184,27),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,10),(2,8,3),(3,27,58),(14,92,34),(4,149,180),(12,162,170),(16,95,102),(11,210,238),(5,208,243),(6,53,93),(7,39,48),(8,236,2),(17,81,83),(18,100,103),(9,21,65),(10,145,179),(13,114,243),(15,3,187),(19,124,243),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,10),(2,8,3),(3,48,58),(14,37,8),(4,158,10),(12,135,152),(16,162,170),(11,110,139),(5,94,151),(6,34,94),(7,187,208),(8,188,205),(17,84,90),(18,23,30),(9,20,86),(10,124,178),(13,80,216),(15,98,59),(19,47,201),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,2,73),(14,161,152),(4,167,37),(12,134,154),(16,71,81),(11,171,212),(5,43,133),(6,229,44),(7,51,76),(8,120,145),(17,87,95),(18,24,33),(9,204,27),(10,26,110),(13,6,147),(15,243,231),(19,49,202),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,61,16),(14,173,174),(4,57,117),(12,96,116),(16,134,148),(11,194,247),(5,27,126),(6,194,30),(7,138,166),(8,142,175),(17,227,236),(18,164,174),(9,23,108),(10,194,23),(13,227,120),(15,44,45),(19,179,28),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,10),(2,6,13),(3,53,65),(14,90,96),(4,91,161),(12,171,189),(16,173,180),(11,204,259),(5,14,120),(6,176,21),(7,65,95),(8,26,58),(17,178,189),(18,117,128),(9,70,154),(10,21,118),(13,213,99),(15,77,84),(19,224,87),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,57,73),(14,139,178),(4,32,119),(12,200,23),(16,182,190),(11,39,106),(5,205,70),(6,76,200),(7,172,218),(8,123,162),(17,38,57),(18,218,231),(9,101,226),(10,186,48),(13,91,242),(15,52,104),(19,122,247),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,49,45),(14,55,99),(4,73,164),(12,89,121),(16,212,224),(11,49,118),(5,191,64),(6,64,186),(7,106,144),(8,8,50),(17,232,246),(18,168,182),(9,134,13),(10,13,140),(13,79,226),(15,83,143),(19,185,31),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,23,24),(14,72,127),(4,40,138),(12,12,56),(16,195,209),(11,2,74),(5,230,116),(6,233,111),(7,236,34),(8,40,83),(17,39,62),(18,63,76),(9,219,98),(10,28,171),(13,231,131),(15,250,71),(19,195,37),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,10),(2,14,17),(3,22,38),(14,166,38),(4,193,97),(12,126,163),(16,62,78),(11,83,162),(5,167,45),(6,29,160),(7,119,158),(8,170,214),(17,98,109),(18,29,40),(9,5,128),(10,9,155),(13,37,186),(15,169,246),(19,54,207),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,12,8),(14,80,141),(4,42,145),(12,197,28),(16,91,110),(11,92,181),(5,162,41),(6,15,154),(7,42,88),(8,53,96),(17,43,63),(18,219,232),(9,31,175),(10,95,226),(13,20,173),(15,198,24),(19,125,249),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,10),(2,8,3),(3,3,58),(14,176,60),(4,80,189),(12,85,122),(16,125,142),(11,107,192),(5,149,36),(6,2,147),(7,204,11),(8,192,234),(17,237,250),(18,169,184),(9,75,213),(10,181,66),(13,5,155),(15,222,62),(19,186,32),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,36,73),(14,117,24),(4,87,17),(12,81,125),(16,39,58),(11,169,8),(5,109,10),(6,185,102),(7,68,122),(8,129,181),(17,241,6),(18,170,186),(9,6,164),(10,92,245),(13,185,85),(15,109,235),(19,189,34),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,10),(2,14,17),(3,77,38),(14,143,67),(4,54,191),(12,193,35),(16,176,187),(11,213,60),(5,67,252),(6,136,62),(7,2,62),(8,174,226),(17,51,73),(18,222,237),(9,145,79),(10,172,96),(13,128,31),(15,226,117),(19,128,252),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,10),(2,8,3),(3,59,58),(14,157,88),(4,133,86),(12,159,202),(16,243,9),(11,242,82),(5,44,242),(6,114,46),(7,96,152),(8,196,6),(17,198,213),(18,123,139),(9,222,155),(10,81,14),(13,90,246),(15,29,192),(19,229,102),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,42,1),(14,169,108),(4,20,168),(12,119,169),(16,50,74),(11,7,111),(5,29,232),(6,87,31),(7,177,1),(8,217,28),(17,105,120),(18,32,49),(9,36,235),(10,241,192),(13,60,222),(15,91,259),(19,59,215),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,23,24),(14,3,127),(4,96,63),(12,73,130),(16,116,138),(11,27,135),(5,8,224),(6,59,13),(7,28,99),(8,235,57),(17,245,19),(18,172,190),(9,109,69),(10,165,115),(13,36,193),(15,153,76),(19,194,39),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,34,24),(14,156,28),(4,74,174),(12,7,183),(16,210,31),(11,17,114),(5,35,169),(6,155,36),(7,115,74),(8,17,222),(17,80,140),(18,191,25),(9,90,223),(10,208,91),(13,169,149),(15,13,87),(19,204,100),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,26,73),(14,70,124),(4,110,23),(12,104,64),(16,250,66),(11,25,125),(5,23,165),(6,144,28),(7,35,240),(8,148,107),(17,18,99),(18,143,216),(9,121,11),(10,36,177),(13,153,136),(15,39,120),(19,244,162),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,17,32),(14,76,136),(4,194,101),(12,79,40),(16,169,239),(11,206,59),(5,77,220),(6,73,220),(7,75,40),(8,159,126),(17,170,240),(18,131,197),(9,123,16),(10,144,25),(13,84,59),(15,158,236),(19,159,44),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,7,1),(14,175,56),(4,43,147),(12,161,131),(16,194,19),(11,221,65),(5,68,217),(6,61,209),(7,241,201),(8,45,13),(17,124,193),(18,89,149),(9,166,59),(10,217,119),(13,65,47),(15,183,15),(19,209,110),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,56,8),(14,11,91),(4,118,47),(12,100,68),(16,163,232),(11,80,200),(5,241,140),(6,77,240),(7,134,109),(8,80,51),(17,26,102),(18,145,220),(9,58,208),(10,202,109),(13,77,56),(15,190,36),(19,245,167),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,71,45),(14,148,71),(4,14,151),(12,44,19),(16,136,211),(11,164,37),(5,175,110),(6,250,164),(7,91,66),(8,35,18),(17,177,249),(18,57,126),(9,62,241),(10,24,207),(13,225,215),(15,136,26),(19,90,258),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,61,16),(14,65,174),(4,57,4),(12,132,116),(16,174,1),(11,178,52),(5,166,102),(6,237,159),(7,12,233),(8,177,152),(17,131,203),(18,8,86),(9,94,24),(10,113,40),(13,212,197),(15,166,65),(19,157,43),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,36,73),(14,84,24),(4,21,172),(12,70,48),(16,158,230),(11,119,14),(5,194,142),(6,133,78),(7,139,123),(8,209,191),(17,180,5),(18,134,208),(9,173,114),(10,130,68),(13,109,101),(15,81,253),(19,161,55),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,7,1),(14,102,56),(4,99,72),(12,203,192),(16,114,191),(11,250,128),(5,125,69),(6,152,112),(7,38,21),(8,239,228),(17,92,158),(18,196,38),(9,67,19),(10,106,58),(13,124,117),(15,86,18),(19,206,116),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,10),(2,10,15),(3,76,52),(14,17,158),(4,141,111),(12,91,77),(16,153,226),(11,3,145),(5,108,62),(6,138,101),(7,200,188),(8,136,119),(17,36,115),(18,148,230),(9,96,64),(10,187,154),(13,104,97),(15,107,56),(19,248,178),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,57,73),(14,32,178),(4,32,6),(12,36,23),(16,213,43),(11,23,180),(5,83,47),(6,115,79),(7,51,43),(8,154,145),(17,185,11),(18,60,133),(9,171,133),(10,103,65),(13,76,72),(15,172,123),(19,94,3),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,23,24),(14,145,127),(4,40,25),(12,63,56),(16,228,63),(11,245,140),(5,114,90),(6,8,253),(7,107,102),(8,68,66),(17,187,16),(18,136,217),(9,30,17),(10,198,185),(13,218,214),(15,108,90),(19,163,62),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,13,73),(14,62,49),(4,77,68),(12,150,145),(16,14,92),(11,255,154),(5,98,84),(6,254,241),(7,25,20),(8,213,207),(17,139,220),(18,94,167),(9,72,60),(10,27,16),(13,199,195),(15,144,124),(19,216,133),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,10),(2,2,11),(3,62,1),(14,82,83),(4,155,156),(12,83,84),(16,223,59),(11,113,31),(5,5,6),(6,10,11),(7,163,164),(8,241,242),(17,46,125),(18,151,233),(9,210,211),(10,6,7),(13,209,210),(15,150,151),(19,250,187),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,10),(2,14,17),(3,54,38),(14,89,94),(4,46,48),(12,58,61),(16,144,225),(11,40,214),(5,59,63),(6,192,199),(7,206,207),(8,7,10),(17,190,27),(18,137,221),(9,214,220),(10,112,116),(13,143,145),(15,258,8),(19,165,66),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,10),(2,20,9),(3,18,16),(14,23,44),(4,165,182),(12,80,87),(16,137,221),(11,175,93),(5,226,246),(6,197,226),(7,24,33),(8,182,189),(17,50,130),(18,153,236),(9,136,159),(10,175,191),(13,140,142),(15,30,67),(19,251,193),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,46,8),(14,112,9),(4,148,11),(12,187,1),(16,94,186),(11,76,34),(5,96,171),(6,18,95),(7,168,192),(8,88,117),(17,108,196),(18,204,56),(9,147,225),(10,69,151),(13,184,192),(15,188,41),(19,213,139),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,69,73),(14,149,73),(4,3,81),(12,67,101),(16,42,135),(11,144,115),(5,39,141),(6,190,39),(7,193,225),(8,163,198),(17,66,146),(18,157,11),(9,110,212),(10,61,166),(13,89,106),(15,103,256),(19,255,199),(20,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [758004, 766404, 767349, 773124, 778794, 780579, 783519, 787299, 789189, 792024]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,5,32),(14,103,57),(4,89,188),(12,10,51),(16,20,118),(11,233,215),(5,233,112),(6,103,236),(7,146,179),(8,118,158),(17,209,68),(18,68,156),(9,113,245),(10,143,12),(13,241,10),(15,53,244),(19,105,21),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,10),(2,4,1),(3,2,73),(14,161,152),(4,100,37),(12,30,88),(16,200,51),(11,252,256),(5,213,127),(6,178,96),(7,61,116),(8,219,22),(17,214,77),(18,141,5),(9,158,73),(10,157,57),(13,51,78),(15,142,129),(19,181,86),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,71,45),(14,74,71),(4,143,79),(12,124,167),(16,237,86),(11,4,15),(5,198,124),(6,163,82),(7,223,37),(8,103,164),(17,167,15),(18,99,192),(9,194,105),(10,224,150),(13,38,61),(15,170,165),(19,227,151),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,15,45),(14,26,47),(4,150,102),(12,102,151),(16,45,152),(11,152,183),(5,88,17),(6,149,83),(7,133,195),(8,52,114),(17,171,28),(18,21,119),(9,192,126),(10,205,147),(13,3,35),(15,2,31),(19,175,84),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,40,32),(14,63,110),(4,8,170),(12,177,16),(16,248,96),(11,231,10),(5,30,251),(6,69,32),(7,160,231),(8,127,195),(17,127,229),(18,214,81),(9,162,118),(10,199,164),(13,167,200),(15,178,247),(19,221,150),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,10),(2,14,17),(3,22,38),(14,166,38),(4,125,97),(12,22,98),(16,188,49),(11,158,202),(5,73,38),(6,251,214),(7,125,194),(8,20,87),(17,223,94),(18,146,15),(9,202,170),(10,134,104),(13,83,121),(15,64,145),(19,190,92),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,10),(2,12,5),(3,71,45),(14,5,71),(4,14,195),(12,173,19),(16,159,15),(11,29,66),(5,247,227),(6,6,244),(7,19,101),(8,55,137),(17,129,234),(18,215,84),(9,93,78),(10,114,93),(13,88,133),(15,68,167),(19,223,153),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,10),(2,0,21),(3,35,8),(14,30,115),(4,177,173),(12,93,155),(16,32,147),(11,67,123),(5,209,204),(6,211,206),(7,198,41),(8,98,186),(17,181,47),(18,26,129),(9,239,233),(10,193,188),(13,34,74),(15,184,51),(19,180,88),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,10),(2,16,7),(3,17,32),(14,41,136),(4,64,67),(12,39,118),(16,100,208),(11,89,151),(5,185,189),(6,174,180),(7,50,131),(8,130,210),(17,91,194),(18,166,37),(9,63,68),(10,108,111),(13,1,44),(15,241,118),(19,4,205),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,10),(2,18,19),(3,67,24),(14,151,75),(4,186,2),(12,90,160),(16,198,61),(11,127,199),(5,163,178),(6,140,156),(7,63,150),(8,32,128),(17,184,55),(18,28,132),(9,168,182),(10,105,121),(13,208,2),(15,73,221),(19,183,91),(20,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [792969, 889254, 895974, 896919, 900699, 901644, 909099, 912039, 912879, 915819, 926214, 929049, 930939, 940389, 943224, 946899, 949839, 956454, 959289, 963069, 968739, 970629, 972519, 975249, 978189, 979974, 980079, 983754, 984699, 984804, 991419, 1094424, 1096314, 1097154, 1098099, 1099149, 1107654, 1108599, 1111329, 1117104, 1124664, 1127499, 1134954, 1141674, 1148289, 1149129, 1154904, 1157739, 1159629, 1161519, 1164249, 1167189, 1170969, 1173699, 1173804, 1175694, 1176639, 1178424, 1178529, 1182204, 1183149, 1183254, 1186089, 1292874, 1293819, 1298544, 1307049, 1308939, 1309779, 1313664, 1315449, 1346739, 1353354, 1361754, 1367529, 1372149, 1372254, 1375089, 1376874, 1376979, 1380654, 1384539, 1386324, 1387374, 1388319, 1484604, 1492269, 1494999, 1496049, 1504554, 1507389, 1514004, 1517679, 1518624, 1521564, 1522404, 1524399, 1531854, 1535739, 1538574, 1545189, 1546029, 1558419]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1559364, 1560204, 1565979, 1566924, 1570599, 1570704, 1572594, 1575324, 1579104, 1580154, 1582989, 1584774, 1585824, 1586769, 1683054, 1693449, 1696389, 1707624, 1712349, 1722849, 1724739, 1730304, 1734189, 1737024, 1737969, 1740699, 1750254, 1754979, 1756869, 1758654, 1759599, 1759704, 1770099, 1771044, 1771989, 1772829, 1773774, 1777554, 1778499, 1778604, 1781439, 1783224, 1783329, 1785219, 1881504, 1890114, 1890954, 1901349, 1902399, 1908069, 1909014, 1914579, 1919304, 1923189, 1928754, 1935474, 1936419, 1942929, 1951539, 1962879, 1963824, 1967604, 1968549, 1969494, 1970439, 1972224, 1972329, 1974219, 1976949, 1977054, 1981674, 2087619, 2088564, 2091399, 2093289, 2099904, 2106519, 2107464, 2109354, 2116914, 2119749, 2121639, 2127204, 2131089, 2140539, 2141379, 2147154, 2151879, 2153769, 2155554, 2161329, 2163219, 2166999, 2168889, 2170674, 2172669, 2174454, 2175399, 2175504, 2176449, 2178339, 2181174, 2182119]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [104064, 106899, 115299, 133254, 149424, 167379, 171054, 172104, 177774, 181554, 182499, 183444, 185229, 195624, 293904, 301569, 302514, 305349, 307239, 314799, 318474, 320469, 323199, 365829, 368664, 376224, 384624, 389349, 392289, 395124, 396069, 500964, 501804, 502749, 518919, 525429, 526374, 534039, 552939, 567954, 571839, 583074, 583179, 587799, 593574, 703194, 713589, 715374, 720099, 744774, 748449, 755169, 762729, 765564, 770289, 774069, 776799, 776904, 781524, 781629, 786249, 786354, 790974, 897864, 899649, 902589, 909204, 913824, 918549, 927054, 944169, 950679, 953619, 964854, 965799, 971574, 977244, 981969, 985749, 987639, 1087704, 1095369, 1112274, 1114269, 1115214, 1116999, 1129389, 1138839, 1142619, 1152069, 1163304, 1169079, 1170024, 1174749, 1177479, 1180419, 1184199, 1187874, 1187979, 1189869, 1286154, 1294764, 1299489, 1305999, 1306104, 1312719, 1315554, 1327839, 1340124, 1356189, 1358079, 1382649, 1505499, 1508229, 1509174, 1513899, 1539519, 1554639, 1564089, 1567869, 1573539, 1574379, 1575429, 1577319, 1580049, 1581099, 1584879, 1690719, 1692504, 1694499, 1702899, 1703949, 1705839, 1706679, 1709619, 1710564, 1712454, 1717074, 1720014, 1743639, 1744479, 1753089, 1765374, 1766319, 1769049, 1775769, 1784274, 1888224, 1892949, 1893894, 1901454, 1906074, 1910799, 1910904, 1921299, 1945869, 1953429, 1956264, 1957104, 1960989, 1964769, 1967499, 1971279, 1977999, 1979889, 2079954, 2086674, 2089404, 2090349, 2092344, 2099799, 2102739, 2103579, 2113029, 2113974, 2117754, 2133924, 2134869, 2137599, 2156499, 2159439, 2162274, 2165949, 2166054, 2167944, 2169729, 2180124]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [105849, 115404, 120024, 128529, 137139, 146589, 150369, 156879, 162654, 165489, 170214, 174939, 184389, 188169, 191949, 196674, 304299, 313749, 321414, 358269, 363939, 370449, 375279, 379899, 382839, 383679, 499074, 504744, 515139, 515979, 516924, 546324, 556719, 562389, 568899, 569004, 573729, 581289, 582129, 586854, 587904, 592524, 690804, 697524, 702249, 710649, 730599, 738054, 741939, 752229, 760839, 764619, 767454, 772179, 777849, 779739, 785304, 791079, 898704, 910149, 916764, 918654, 922329, 923274, 936504, 961179, 964014, 965904, 975354, 976299, 979029, 989424, 989529, 990474, 1100094, 1101039, 1107549, 1110489, 1120779, 1121724, 1125504, 1145349, 1162464, 1164354, 1188924, 1295604, 1296549, 1297599, 1310724, 1319229, 1320174, 1323114, 1323954, 1325949, 1333404, 1337289, 1341069, 1343799, 1347579, 1350519, 1359969, 1360914, 1362699, 1362804, 1365639, 1368474, 1369419, 1373199, 1374144, 1375929, 1378869, 1381599, 1381704, 1386429, 1491324, 1493214, 1494054, 1496994, 1497939, 1504449, 1511169, 1512114, 1526289, 1542249, 1548969, 1551804, 1556529, 1561149, 1561254, 1571649, 1689774, 1691664, 1695444, 1703004, 1716129, 1720854, 1747419, 1757814, 1762539, 1764429, 1769154, 1773879, 1779549, 1889169, 1891899, 1894839, 1904289, 1905129, 1915524, 1918464, 1932639, 1939149, 1942089, 1948704, 1955319, 1958049, 1958154, 1976004, 1981779, 1982724, 1983669, 2100849, 2104524, 2109249, 2144319, 2149989, 2154714, 2156604, 2170779, 2180229]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([95454, 102174, 103119, 104064, 104904, 105849, 106899, 107844, 108789, 115299, 115404, 116349, 118239, 119079, 120024, 122019, 122964, 124749, 124854, 128529, 129474, 132414, 133254, 135249, 137139, 142704, 146589, 149424, 150369, 153099, 156039, 156879, 159819, 162654, 165489, 167379, 169269, 170214, 171054, 171999, 172104, 174939, 176829, 177774, 178719, 181449, 181554, 182499, 183444, 184389, 185229, 186174, 186279, 188169, 189954, 190899, 191004, 191949, 193839, 195624, 195729, 196674, 197619] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([95454, 102174, 103119, 104064, 104904, 105849, 106899, 107844, 108789, 115299, 115404, 116349, 118239, 119079, 120024, 122019, 122964, 124749, 124854, 128529, 129474, 132414, 133254, 135249, 137139, 142704, 146589, 149424, 150369, 153099, 156039, 156879, 159819, 162654, 165489, 167379, 169269, 170214, 171054, 171999, 172104, 174939, 176829, 177774, 178719, 181449, 181554, 182499, 183444, 184389, 185229, 186174, 186279, 188169, 189954, 190899, 191004, 191949, 193839, 195624, 195729, 196674, 197619] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([792969, 889254, 895974, 896919, 900699, 901644, 909099, 912039, 912879, 915819, 926214, 929049, 930939, 940389, 943224, 946899, 949839, 956454, 959289, 963069, 968739, 970629, 972519, 975249, 978189, 979974, 980079, 983754, 984699, 984804, 991419, 1094424, 1096314, 1097154, 1098099, 1099149, 1107654, 1108599, 1111329, 1117104, 1124664, 1127499, 1134954, 1141674, 1148289, 1149129, 1154904, 1157739, 1159629, 1161519, 1164249, 1167189, 1170969, 1173699, 1173804, 1175694, 1176639, 1178424, 1178529, 1182204, 1183149, 1183254, 1186089, 1292874, 1293819, 1298544, 1307049, 1308939, 1309779, 1313664, 1315449, 1346739, 1353354, 1361754, 1367529, 1372149, 1372254, 1375089, 1376874, 1376979, 1380654, 1384539, 1386324, 1387374, 1388319, 1484604, 1492269, 1494999, 1496049, 1504554, 1507389, 1514004, 1517679, 1518624, 1521564, 1522404, 1524399, 1531854, 1535739, 1538574, 1545189, 1546029, 1558419] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1559364, 1560204, 1565979, 1566924, 1570599, 1570704, 1572594, 1575324, 1579104, 1580154, 1582989, 1584774, 1585824, 1586769, 1683054, 1693449, 1696389, 1707624, 1712349, 1722849, 1724739, 1730304, 1734189, 1737024, 1737969, 1740699, 1750254, 1754979, 1756869, 1758654, 1759599, 1759704, 1770099, 1771044, 1771989, 1772829, 1773774, 1777554, 1778499, 1778604, 1781439, 1783224, 1783329, 1785219, 1881504, 1890114, 1890954, 1901349, 1902399, 1908069, 1909014, 1914579, 1919304, 1923189, 1928754, 1935474, 1936419, 1942929, 1951539, 1962879, 1963824, 1967604, 1968549, 1969494, 1970439, 1972224, 1972329, 1974219, 1976949, 1977054, 1981674, 2087619, 2088564, 2091399, 2093289, 2099904, 2106519, 2107464, 2109354, 2116914, 2119749, 2121639, 2127204, 2131089, 2140539, 2141379, 2147154, 2151879, 2153769, 2155554, 2161329, 2163219, 2166999, 2168889, 2170674, 2172669, 2174454, 2175399, 2175504, 2176449, 2178339, 2181174, 2182119] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([104064, 106899, 115299, 133254, 149424, 167379, 171054, 172104, 177774, 181554, 182499, 183444, 185229, 195624, 293904, 301569, 302514, 305349, 307239, 314799, 318474, 320469, 323199, 365829, 368664, 376224, 384624, 389349, 392289, 395124, 396069, 500964, 501804, 502749, 518919, 525429, 526374, 534039, 552939, 567954, 571839, 583074, 583179, 587799, 593574, 703194, 713589, 715374, 720099, 744774, 748449, 755169, 762729, 765564, 770289, 774069, 776799, 776904, 781524, 781629, 786249, 786354, 790974, 897864, 899649, 902589, 909204, 913824, 918549, 927054, 944169, 950679, 953619, 964854, 965799, 971574, 977244, 981969, 985749, 987639, 1087704, 1095369, 1112274, 1114269, 1115214, 1116999, 1129389, 1138839, 1142619, 1152069, 1163304, 1169079, 1170024, 1174749, 1177479, 1180419, 1184199, 1187874, 1187979, 1189869, 1286154, 1294764, 1299489, 1305999, 1306104, 1312719, 1315554, 1327839, 1340124, 1356189, 1358079, 1382649, 1505499, 1508229, 1509174, 1513899, 1539519, 1554639, 1564089, 1567869, 1573539, 1574379, 1575429, 1577319, 1580049, 1581099, 1584879, 1690719, 1692504, 1694499, 1702899, 1703949, 1705839, 1706679, 1709619, 1710564, 1712454, 1717074, 1720014, 1743639, 1744479, 1753089, 1765374, 1766319, 1769049, 1775769, 1784274, 1888224, 1892949, 1893894, 1901454, 1906074, 1910799, 1910904, 1921299, 1945869, 1953429, 1956264, 1957104, 1960989, 1964769, 1967499, 1971279, 1977999, 1979889, 2079954, 2086674, 2089404, 2090349, 2092344, 2099799, 2102739, 2103579, 2113029, 2113974, 2117754, 2133924, 2134869, 2137599, 2156499, 2159439, 2162274, 2165949, 2166054, 2167944, 2169729, 2180124] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([105849, 115404, 120024, 128529, 137139, 146589, 150369, 156879, 162654, 165489, 170214, 174939, 184389, 188169, 191949, 196674, 304299, 313749, 321414, 358269, 363939, 370449, 375279, 379899, 382839, 383679, 499074, 504744, 515139, 515979, 516924, 546324, 556719, 562389, 568899, 569004, 573729, 581289, 582129, 586854, 587904, 592524, 690804, 697524, 702249, 710649, 730599, 738054, 741939, 752229, 760839, 764619, 767454, 772179, 777849, 779739, 785304, 791079, 898704, 910149, 916764, 918654, 922329, 923274, 936504, 961179, 964014, 965904, 975354, 976299, 979029, 989424, 989529, 990474, 1100094, 1101039, 1107549, 1110489, 1120779, 1121724, 1125504, 1145349, 1162464, 1164354, 1188924, 1295604, 1296549, 1297599, 1310724, 1319229, 1320174, 1323114, 1323954, 1325949, 1333404, 1337289, 1341069, 1343799, 1347579, 1350519, 1359969, 1360914, 1362699, 1362804, 1365639, 1368474, 1369419, 1373199, 1374144, 1375929, 1378869, 1381599, 1381704, 1386429, 1491324, 1493214, 1494054, 1496994, 1497939, 1504449, 1511169, 1512114, 1526289, 1542249, 1548969, 1551804, 1556529, 1561149, 1561254, 1571649, 1689774, 1691664, 1695444, 1703004, 1716129, 1720854, 1747419, 1757814, 1762539, 1764429, 1769154, 1773879, 1779549, 1889169, 1891899, 1894839, 1904289, 1905129, 1915524, 1918464, 1932639, 1939149, 1942089, 1948704, 1955319, 1958049, 1958154, 1976004, 1981779, 1982724, 1983669, 2100849, 2104524, 2109249, 2144319, 2149989, 2154714, 2156604, 2170779, 2180229] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([95454, 102174, 103119, 104064, 104904, 105849, 106899, 107844, 108789, 115299, 115404, 116349, 118239, 119079, 120024, 122019, 122964, 124749, 124854, 128529, 129474, 132414, 133254, 135249, 137139, 142704, 146589, 149424, 150369, 153099, 156039, 156879, 159819, 162654, 165489, 167379, 169269, 170214, 171054, 171999, 172104, 174939, 176829, 177774, 178719, 181449, 181554, 182499, 183444, 184389, 185229, 186174, 186279, 188169, 189954, 190899, 191004, 191949, 193839, 195624, 195729, 196674, 197619] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 545) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
