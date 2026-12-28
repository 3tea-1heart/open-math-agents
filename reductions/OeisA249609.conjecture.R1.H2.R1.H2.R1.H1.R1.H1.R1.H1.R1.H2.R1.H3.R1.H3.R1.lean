import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 66 classes mod 198450.
   Unconditionally proves 130/726 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (225 col-22 checks), H2 (186 col-23 checks), and H3 (185 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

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
private def orb2 : Orbit := (10082827755, 8617267541, [
  (6480,5998351241,0), (6599,193795543,0), (7560,2200922606,1), (14040,9664834061,0), (14159,2027036953,1), (15120,5867405426,1), 
  (21600,3248489126,1), (21719,3860278363,1), (22680,9533888246,1), (29160,6914971946,0), (29279,5693519773,0), (30240,3117543311,0), 
  (36720,498627011,1), (36839,7526761183,1), (37800,6784026131,0), (44280,4165109831,1), (44399,9360002593,1), (45360,367681196,0), 
  (51840,7831592651,1), (51959,1110416248,0), (52920,4034164016,1), (59400,1415247716,0), (59519,2943657658,1), (60480,7700646836,0), 
  (66960,5081730536,0), (67079,4776899068,1), (68040,1284301901,0), (74520,8748213356,0), (74639,6610140478,0), (75600,4950784721,1), 
  (82080,2331868421,1), (82199,8443381888,1), (83160,8617267541,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 329644780081, [
  (445680,163786993756,0), (517500,197859568831,1), (567000,125893684456,1), (857700,75608911456,0), (2138519,182392807328,1), (2403119,74969837828,1), 
  (3280680,222890365006,0), (3447119,252378704078,1), (3556019,17525508578,1), (3608280,145088207881,1), (3820619,269388822203,1), (3919619,317185032203,0), 
  (3949859,191989575278,0), (5103000,292316335081,1), (5254200,118220615206,1), (5367359,27122276528,0), (5548680,126458548756,1), (5821200,273755802706,1), 
  (5960700,38280466456,1), (6471000,34547621956,1), (8089200,177323986456,0), (8356619,172957005953,0), (8455619,220753215953,0), (9873119,55885917203,0), 
  (10357200,80892170206,1), (10837019,331805339828,1), (11101619,224382370328,0), (11475119,241392488453,1), (11914200,234254802706,0), (12519119,59515071578,1), 
  (12555659,342374819903,1), (12628019,183948159203,1), (13021859,358412225903,0), (13324500,32572571956,1), (13770180,226001068756,0), (13993200,85977923956,1), 
  (14097780,148198911631,1), (14560200,241513111456,1), (14664780,303734099131,1), (15107159,333042708653,0), (15592500,295427038831,0), (16011119,144960672203,0), 
  (16159500,91675943206,0), (16261200,348832390831,0), (16365780,51767095381,0), (17164019,87516342953,1), (17527619,27889583453,1), (17557859,261980409653,1), 
  (17924519,226041412328,1), (18306180,33137436256,0), (18718200,304245637081,1), (18975359,97113110903,1), (19096200,48649478956,1), (19342019,61174113578,1), 
  (19643159,236610892403,0), (20547119,48528855953,0), (21060659,71743593653,1), (21413700,239538061456,1), (21591119,225937722203,0), (21700019,350370809828,0), 
  (21964619,242947840328,1), (22063500,329880706,0), (22063619,290744050328,1), (22093859,165548593403,0), (22319280,247741431631,1), (22460519,129609596078,0), 
  (22725119,22186626578,1), (22834019,146619714203,0), (23481119,125876751578,0), (23681700,143106245206,1), (24179159,140179076153,1), (24251519,341038698578,0), 
  (24331500,263184347581,0), (24671700,140933690206,1), (25949700,46674428956,0), (26500619,146516024078,1), (26527680,132679956256,0), (26599500,166752531331,0), 
  (26649000,94786646956,1), (27094680,288215143756,1), (27317700,148191998956,0), (27422280,210412986631,1), (28047359,263535761528,0), (28414019,227596764203,0), 
  (28715159,43747259903,0), (28787519,244606882328,0), (29362680,191783327506,0), (29690280,113981170381,0), (30132659,238166244278,1), (31185000,261209297581,1), 
  (31903200,242648765206,1), (32553000,3440584456,0), (32950019,131164947953,1), (33214619,23741978453,0), (33323519,148175066078,1), (33453000,164777481331,0), 
  (33588119,40752096578,0), (33717359,322639132778,0), (34171200,146216948956,1), (34821000,266295051331,1), (35134859,157771834028,1), (35643780,309955506631,1), 
  (36068519,199600430453,1), (36333119,92177460953,0), (37584180,291325847506,0), (37807200,151302702706,0), (37911780,213523690381,0), (38253359,226207316528,1), 
  (38478780,9772594756,0), (39670859,61340017778,1), (39973500,157000721956,1), (40179780,117091874131,0), (40642200,210406073956,0), (40869119,355031927828,0), 
  (41674500,264320001331,1), (42120180,98462215006,1), (42241500,60568905706,0), (42286619,190164629078,1), (42323159,113738094278,0), (42910200,113974257706,1), 
  (43014780,176195245381,1), (43099200,165819320206,1), (44660700,149327652706,0), (44874659,104405983028,1), (45178200,17542441456,0), (45367200,69387503956,0), 
  (45594119,284522642828,1), (45778619,275610229703,0), (46928700,52895836456,0), (46931519,218165900453,0), (47196119,110742930953,1), (47325359,33343684028,0), 
  (47495700,208431023956,1), (48145500,328509126331,1), (48712619,352958125328,1), (48742859,227762668403,1), (49763700,111999207706,0), (50130119,188090826578,0), 
  (50341680,198004735006,0), (50828159,202393151153,1), (50908680,353539922506,1), (50980500,28326214456,1), (51131700,213516777706,1), (51236280,275737765381,0), 
  (51358619,356587279703,1), (51467519,121734084203,1), (51732119,14311114703,1), (53176680,257108106256,1), (53248500,291180681331,1), (53278859,131330852153,1), 
  (53504280,179305949131,0), (53588700,168930023956,1), (53946659,270828633653,1), (54999000,326534076331,0), (55063019,289810839203,1), (55364159,105961334903,1), 
  (55444680,160676290006,1), (55856700,72498207706,1), (55894619,260155463453,1), (56268119,277165581578,1), (57712680,64244473756,0), (57814859,34899035903,1), 
  (57935700,283507612081,1), (58124700,335352674581,1), (58181519,358246321703,1), (58446119,250823352203,1), (58482659,174396817403,1), (58635000,331619830081,1), 
  (59202119,354513477203,0), (59599019,193379022953,1), (59972519,210389141078,1), (60804119,180733765328,0), (62320619,63662676578,0), (62521200,18678095206,0), 
  (62717519,261814505453,1), (63018659,77965001153,0), (63091019,278824623578,0), (63738000,294291385081,1), (63993780,182416652881,0), (64078200,172040727706,1), 
  (64135019,96947206703,1), (64436159,272383985528,1), (64456200,275730852706,1), (65488500,329644780081,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 301020256693, [
  (18720,95110431418,1), (69120,93485952793,0), (120899,96465960284,1), (283500,336793349818,1), (343800,174454115068,0), (1152720,238202803918,0), 
  (1383300,185860028818,1), (1486620,272351418418,1), (1666800,221633121943,1), (2286720,22008893293,1), (2517300,328952401318,0), (2551500,263691811693,0), 
  (2683800,304338340693,1), (3745800,244444949443,0), (3817800,88144430068,0), (3913499,200017831784,1), (3934800,148531583818,1), (4101300,123917523193,0), 
  (5235300,267009895693,0), (5824019,239802251459,0), (6107519,78045656459,1), (6357899,130683701534,1), (6524219,217824882584,1), (7034519,142234781459,0), 
  (8130719,259300932584,1), (10150499,234235573034,1), (10606500,247866723568,0), (10643519,4944118334,0), (11976120,158810731543,0), (12137519,104906336459,0), 
  (12477719,54512935709,0), (12873719,193556455709,0), (12878399,3144847784,0), (13059720,303527582668,0), (13157219,31799860709,1), (13158000,210538278568,0), 
  (13290300,251184807568,1), (13324500,185924217943,1), (14084219,95988985709,1), (14291219,103346046959,1), (14292000,353630651068,1), (14527620,121482286543,1), 
  (14707800,70763990068,1), (14969999,358663723034,0), (15327720,230426044543,0), (15592500,112822679818,1), (15724800,153469208818,0), (15841800,213856362568,1), 
  (15936300,345542821318,1), (16008300,189242301943,0), (16387499,268453314284,0), (16670999,106696719284,1), (16726500,255915052318,0), (16880519,39161859584,1), 
  (16975800,356948735068,1), (17070300,129348910693,1), (17142300,332334674443,0), (17697899,127572997784,1), (17981399,325102685909,0), (18276300,116140763818,1), 
  (18374519,139124077709,0), (18658019,336653765834,1), (19110719,227774196959,1), (19115399,37362589034,1), (19394219,66017601959,1), (20604719,327736415084,0), 
  (20888219,165979820084,0), (21490499,231124869284,0), (22624499,302671055534,1), (23477519,101795632709,0), (23817719,51402231959,0), (23883120,224135510293,1), 
  (24218399,34144034,1), (24611519,173341818959,1), (24966720,9566078293,0), (25065000,275863057318,0), (25424219,92878281959,1), (25707719,290407970084,1), 
  (26199000,59669146693,1), (26425800,232002134443,0), (26434620,186807065293,0), (26614800,136088768818,0), (27234720,295750823293,0), (27333000,202761519193,0), 
  (27499500,178147458568,1), (27559800,15808223818,1), (27568620,329899437793,1), (27727499,265342610534,1), (29049300,38373170068,0), (29638019,305127030209,0), 
  (30111300,337766061943,0), (30183300,181465542568,0), (30450719,224663493209,1), (30738899,231781573409,0), (31868219,134453084459,0), (34457519,70268897084,1), 
  (35157719,48291528209,1), (35951519,170231115209,0), (36158519,177588176459,0), (36235019,8474520209,1), (36575219,317367402584,1), (36687719,258881234459,0), 
  (36971219,97124639459,1), (38106000,124993925443,1), (38341620,252131844043,1), (38783999,64702218659,0), (39141720,1789318918,1), (39406500,243472237318,0), 
  (39466800,81133002568,1), (39475620,35937933418,1), (39523500,303859391068,0), (40484999,172021498034,0), (40540500,27278326693,0), (40559220,180654784543,0), 
  (40657500,87665480443,0), (40789800,128312009443,1), (40824000,63051419818,0), (41511899,192897776534,0), (41678219,280038957584,1), (41693220,323747157043,1), 
  (41795399,31141181534,1), (42188519,204448856459,1), (43001219,123985319459,1), (43208219,131342380709,0), (44358300,173688783193,0), (44418719,33774910709,1), 
  (44702219,231304598834,1), (47498519,174477472709,1), (47631719,116727010709,0), (47915219,314256698834,0), (48032399,65358922784,1), (48315899,262888610909,1), 
  (48709019,76910002709,1), (49238219,158203060709,1), (49521719,355732748834,1), (49728719,3803526959,0), (50013000,190318704193,1), (51541499,330667389284,0), 
  (51824999,168910794284,0), (52182720,210206470168,0), (52466220,245979563293,1), (52516620,244355084668,0), (52696800,193636788193,1), (52731000,128376198568,1), 
  (52800120,280128177793,1), (53581500,235695477943,0), (53600220,29785652668,0), (53650620,28161174043,1), (53735519,208695213959,1), (53865000,271468571068,0), 
  (53925300,109129336318,1), (54435719,186717845084,0), (54548219,128231676959,1), (54552899,297106352159,1), (55059300,252221708818,1), (55758719,30664206959,1), 
  (55965719,38021268209,0), (56098800,263627622568,1), (56193300,36027798193,1), (56548800,274786655068,1), (57682800,58592744443,0), (57778499,5598847409,1), 
  (58061999,203128535534,1), (58555019,333123363959,1), (58816800,201685116943,0), (59255219,311145995084,0), (59372399,62248219034,0), (59972519,242912955209,0), 
  (60049019,73799298959,0), (60389219,23405898209,1), (60785219,162449418209,1), (60789899,331324093409,0), (63054000,39449572318,0), (63289620,166587490918,0), 
  (64089720,275531248918,1), (64188000,182541944818,0), (64298999,237346276784,0), (64373220,311304342043,0), (64423620,309679863418,1), (64707120,345452956543,1), 
  (64792019,8054822084,0), (64868519,198227448959,0), (65075519,205584510209,1), (65488500,301020256693,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 64016026306, [
  (1927800,89834867431,1), (2059139,133702228853,1), (2394000,2147585056,0), (2835000,123119397556,1), (2922239,228129369353,0), (3079739,129969384353,0), 
  (5103000,26687581306,0), (5229000,61250956306,1), (7458239,131697553103,0), (7881300,285809203681,0), (10716300,344912574931,1), (13450500,160793476306,0), 
  (14545739,25933625603,1), (15252300,152048942431,1), (15718500,64361660056,0), (17084639,38825764478,1), (17986500,327216126931,0), (19239239,190628107478,0), 
  (20656739,25760808728,1), (21205800,348023278681,1), (23617739,192356276228,0), (24172139,292348120103,0), (25192739,288615275603,1), (26208000,67472363806,0), 
  (26736239,260791758728,0), (26775000,223007551306,0), (28009800,58727829931,1), (28153739,95924459978,1), (28311239,357050758103,0), (29043000,126575735056,1), 
  (31311000,30143918806,1), (32689739,358778926853,0), (33244139,99484487603,0), (33453000,258435010681,1), (34264739,95751643103,0), (34661639,293903471978,1), 
  (37780139,3052671353,0), (39066300,217373721181,0), (39197639,197471655728,0), (39406500,95123063806,1), (39532500,129686438806,1), (41334300,120941904931,0), 
  (41674500,357977530681,0), (43733639,101039839478,1), (44470739,58423198103,0), (46777500,320649085681,1), (46903500,355212460681,1), (47287800,316916241181,0), 
  (48269639,4608023228,1), (48849239,60151366853,0), (49006739,321277664978,0), (49555800,220484424931,0), (50266739,254570351228,1), (50424239,156410366228,1), 
  (51823800,124052608681,0), (52731000,157337138806,0), (52857000,191900513806,1), (53385239,323005833728,1), (53939639,63711394478,0), (54999000,60905322556,0), 
  (55125000,95468697556,1), (57267000,323759789431,0), (57393000,358323164431,0), (57921239,226574017478,0), (58078739,128414032478,0), (58475639,326565861353,0), 
  (59338739,61706718728,0), (59496239,322833016853,0), (59535000,227327973181,0), (60612300,19844033056,1), (62457239,130142201228,1), (63011639,230134045103,0), 
  (63874739,324561185603,0), (64429139,65266746353,0), (65148300,186266683681,0), (65488500,64016026306,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 293190500143, [
  (907200,263949884893,1), (1417500,112769682643,1), (1662239,285492728984,1), (1945739,123736133984,0), (2456039,48146032859,0), (2551500,255862055143,0), 
  (2575739,323166807734,0), (2859239,161410212734,1), (4599000,354540490768,0), (5733000,138346580143,0), (6867000,281438952643,1), (7899239,319710470234,0), 
  (10546200,43089918643,1), (11680200,186182291143,1), (12814200,329274663643,0), (14079539,242565017234,1), (14199239,158299508984,0), (14703239,30415021484,1), 
  (15333239,229845695234,1), (16726500,248085295768,0), (17640000,203671358893,1), (18774000,346763731393,0), (19908000,130569820768,1), (20033039,79253070359,1), 
  (20152739,354273845234,1), (20316539,276782758484,0), (20436239,192517250234,0), (20656739,226389357734,0), (23587200,251507069893,1), (25004700,71086252393,1), 
  (25759739,189060912734,0), (26365500,27225329518,1), (26553539,311000499734,1), (26673239,226734991484,0), (26837039,149243904734,1), (27272700,357270997393,1), 
  (27499500,170317702018,1), (28633500,313410074518,0), (29767500,97216163893,0), (30681000,52802227018,0), (31373039,76142366609,0), (31996739,223278653984,1), 
  (32280239,61522058984,1), (34366500,158566154518,0), (37610039,110360107859,1), (37729739,26094599609,1), (37893539,307889795984,1), (38013239,223624287734,0), 
  (38233739,257496395234,0), (39179700,63309493018,1), (40313700,206401865518,0), (44250239,257842028984,1), (44414039,180350942234,1), (44856000,45025467643,1), 
  (46273500,223890933268,0), (49952700,344828182393,1), (50367539,17038995359,1), (50487239,292059770234,1), (50651039,214568683484,0), (50770739,130303175234,1), 
  (52220700,271726644268,1), (52447500,84773348893,1), (53354700,55532733643,0), (53581500,227865721393,0), (56094239,126846837734,1), (56133000,190537276393,0), 
  (56763000,110350246393,1), (57007739,164520916484,1), (57046500,146123339518,0), (58180500,289215712018,1), (59314500,73021801393,1), (61827239,288949066484,1), 
  (61991039,211457979734,0), (62331239,161064578984,0), (62993700,193959050518,0), (65488500,293190500143,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 712085129099, [
  (6480,961536906674,1), (22680,1055817893474,1), (45360,340853743574,1), (51959,156317651662,0), (74520,934038285524,0), (113400,313355122424,1), 
  (119999,142568341087,0), (136080,657087886799,1), (165240,191575514474,0), (187920,535308278849,1), (204120,629589265649,1), (210719,830033869837,1), 
  (233280,164076893324,1), (255960,507809657699,0), (272160,602090644499,1), (278640,851542422074,0), (278759,816284559262,1), (294840,945823408874,0), 
  (324000,480311036549,1), (340200,574592023349,0), (362880,918324787724,1), (369360,109079651024,1), (369479,445053173737,1), (392040,452812415399,0), 
  (408240,547093402199,1), (414720,796545179774,1), (430920,890826166574,0), (437519,431303863162,1), (453600,175862016674,1), (460080,425313794249,1), 
  (482760,769046558624,0), (498960,863327545424,0), (505440,54082408724,1), (521640,148363395524,1), (528120,397815173099,0), (528239,60072477637,1), 
  (544320,492096159899,1), (567000,835828924274,1), (573480,26583787574,1), (589680,120864774374,1), (596160,370316551949,0), (596279,46323167062,1), 
  (664200,342817930799,1), (686999,733788695812,0), (703080,780831681974,0), (709560,1030283459549,1), (732240,315319309649,1), (748440,409600296449,1), 
  (754920,659052074024,1), (755039,720039385237,1), (771120,753333060824,0), (793800,38368910924,1), (816480,382101675299,1), (822960,631553452874,1), 
  (845759,348807999712,0), (861840,10870289774,1), (868320,260322067349,1), (913680,947787596099,0), (913799,335058689137,0), (929880,1042068582899,0), 
  (959040,576556210574,1), (997920,1014569961749,0), (1004519,1022524217887,1), (1020600,299605811849,1), (1043280,643338576224,1), (1065960,987071340599,1), 
  (1072440,177826203899,0), (1072559,1008774907312,1), (1088640,272107190699,1), (1117800,865291732649,0), (1156680,244608569549,0), (1163160,494060347124,0), 
  (1163279,637543521787,0), (1179360,588341333924,0), (1202040,932074098299,0), (1208520,122828961599,0), (1231319,623794211212,0), (1253880,810294490349,0), 
  (1270080,904575477149,1), (1276560,95330340449,0), (1292760,189611327249,1), (1299240,439063104824,1), (1321920,782795869199,0), (1322039,252562825687,0), 
  (1338120,877076855999,0), (1344600,67831719299,1), (1367280,411564483674,0), (1383480,505845470474,1), (1390079,238813515112,1), (1406160,849578234849,0), 
  (1412640,40333098149,0), (1451520,478346849324,0), (1474200,822079613699,0), (1480680,12834476999,1), (1480799,926279043862,0), (1519560,450848228174,0), 
  (1526040,700300005749,0), (1548720,1044032770124,0), (1548839,912529733287,1), (1564920,79616842649,0), (1587600,423349607024,0), (1594080,672801384599,0), 
  (1610280,767082371399,0), (1616760,1016534148974,0), (1639559,541298347762,0), (1678320,739583750249,1), (1684800,989035527824,0), (1701000,24619600349,0), 
  (1707480,274071377924,1), (1707599,527549037187,0), (1723680,368352364724,1), (1746360,712085129099,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 248516567524, [
  (223679,833952359237,0), (972000,1061076825649,0), (2682839,56427513062,1), (2818919,490557328412,1), (3285479,901143560237,1), (4989600,826796394649,0), 
  (5103000,472487237524,1), (6254939,134817247562,0), (9987300,378899493274,1), (10943100,10236660274,1), (11178000,431159316274,1), (13491479,47255380862,0), 
  (15440339,336390850562,0), (16281000,655129986274,0), (16460939,358787917562,0), (16961519,338977178537,0), (18084179,148042182362,0), (18597600,346192665274,0), 
  (18832500,767115321274,1), (19342800,789512388274,0), (20298600,420849555274,1), (20412000,66540398149,0), (20543339,448376185562,1), (20679419,882506000912,1), 
  (21043919,428565446537,0), (21384000,879100656274,1), (21894300,901497723274,1), (22064519,450962513537,1), (22963500,178525733149,1), (24616019,506955181037,0), 
  (25296300,1050811503274,1), (25646339,560361520562,1), (26146919,540550781537,1), (26252100,682148670274,0), (28290179,372012852362,1), (28803600,794134005274,1), 
  (29038500,137197811899,1), (30504600,868790895274,1), (30618000,514481738149,1), (31351979,439204053362,0), (33393179,483998187362,1), (33436919,84610489037,1), 
  (34822019,730925851037,0), (36352919,764521451537,1), (38272500,850437743149,0), (39009600,164216495899,1), (41796000,697124486899,0), (42112019,274985558537,0), 
  (43506839,952310193062,0), (44007419,932499454037,1), (44109479,719167390862,0), (44112600,388187165899,1), (44347500,809109821899,0), (44527439,974707260062,1), 
  (44857800,831506888899,1), (46150679,763961524862,1), (46899000,921095156899,0), (47215019,386970893537,1), (48478500,220520233774,1), (48745919,420566494037,1), 
  (49110419,1044484789037,1), (50811300,14947154524,0), (51253679,875946859862,1), (52002000,67206977524,1), (52181939,64826413187,1), (52318019,498956228537,1), 
  (52512300,89604044524,1), (52682519,45015674162,0), (53581500,444490903774,0), (53712839,98422013687,0), (54213419,78611274662,0), (54315479,943138060862,0), 
  (56264339,154414681187,0), (56764919,134603942162,0), (56870100,948113840899,0), (57105000,291177647524,1), (59418479,1055123395862,1), (59972519,666934231037,0), 
  (61122600,56897216524,0), (61236000,780446908774,0), (61367339,266400016187,1), (61969979,33257213987,1), (62208000,515148317524,0), (62387939,288797083187,0), 
  (64759500,627133652524,0), (66120300,686859164524,1), (66970919,358574612162,1), (70543019,436964346662,0), (71223300,910829834524,0), (71573339,490370686187,0), 
  (72175979,257227883987,0), (72414000,963089657524,0), (73880100,616823891524,1), (74217179,302022017987,0), (74625419,526552614662,0), (74730600,654152336524,1), 
  (74965500,1075074992524,1), (75281519,1002890236037,1), (75475800,19613210149,0), (76431600,728809226524,1), (76545000,374500069399,0), (77278979,369213218987,1), 
  (77282100,766137671524,1), (79728419,638537949662,1), (80068500,221186813149,0), (80749019,660935016662,0), (81871679,470000020487,0), (82620000,333172148149,0), 
  (84199500,710456074399,1), (84330839,770334023687,1), (87723000,557142818149,0), (88039019,204994724162,1), (89433839,882319358687,0), (89569919,238590324662,0), 
  (90036479,649176556487,1), (90274500,669128153149,0), (90784800,691525220149,1), (91740600,322862387149,0), (91854000,1046412079399,1), (92077679,693970690487,0), 
  (92591100,360190832149,1), (92826000,781113488149,0), (93142019,316980059162,1), (94405500,80538565024,0), (95139479,761161891487,0), (96738300,952824335149,0), 
  (97088339,1050297361187,1), (97694100,584161502149,0), (98108939,1072694428187,1), (98609519,1052883689162,0), (99395100,658818392149,1), (99508500,304509235024,1), 
  (100242479,873147226487,0), (100245600,696146837149,0), (100990800,61607710774,1), (102191339,84423846812,0), (103211939,106820913812,0), (104392800,210921490774,0), 
  (106093800,285578380774,1), (107049600,994774397149,0), (107294339,196409181812,0), (107430419,630538997162,1), (107900100,1032102842149,1), (109714500,752450575024,0), 
  (109938179,8060513612,1), (110451600,66229327774,0), (110686500,487151983774,0), (113238000,599137318774,1), (114704100,252871552774,0), (114948839,364387184312,1), 
  (115449419,344576445287,1), (116105519,820914066662,1), (116299800,733519720774,1), (117636419,854509667162,1), (118000919,400569112787,0), (119920500,122533065649,0), 
  (120051839,476372519312,1), (120144179,232031183612,0), (121072439,498769586312,1), (121208519,932899401662,1), (122253300,994818835774,0), (123209100,626156002774,0), 
  (125023500,346503735649,1), (125154839,588357854312,0), (125655419,568547115287,0), (125760600,738141337774,0), (125995500,81205144399,0), (128312100,850126672774,0), 
  (128547000,193190479399,0), (130013100,924783562774,0), (130257839,700343189312,1), (130758419,680532450287,1), (131098500,305175814399,0), (132901679,511994521112,0), 
  (133309919,736525117787,0), (133966019,135003889787,0), (135010800,476886661399,0), (135229500,794445075649,1), (135496919,168599490287,0), (135861419,792517785287,0), 
  (139069019,246989224787,0), (140332500,1018415745649,0), (141069600,332194498399,0), (142665300,812842666399,1), (143856000,865102489399,1), (144035939,1002703593812,1), 
  (145322100,518836723399,0), (146917800,999484891399,0), (148618919,1072481122787,1), (148724100,668150503399,1), (149138939,36830079437,0), (150319800,70939822024,1), 
  (150762179,903943193612,1), (151510500,123199645024,1), (151826519,526952562287,0), (152871300,182925157024,0), (153221339,126418347437,1), (153357419,560548162787,0), 
  (153827100,892121173399,0), (154742519,129004675412,0), (155528100,966778063399,1), (155641500,612468906274,1), (156378600,1004106508399,1), (157294019,184997342912,0), 
  (160875839,294396349937,0), (162032519,750923232287,0), (162226800,593538052024,0), (163296000,948424911274,1), (163927919,330578278412,1), (164029979,117246215237,1), 
  (165628800,742851832024,0), (166114919,840511500287,1), (167500019,408968012912,0), (168622679,218033016737,1), (169881300,929494057024,1), (171217919,952496835287,0), 
  (171922500,1019082325024,1), (172102439,540764086937,0), (172432800,1041479392024,0), (175154519,576946015412,0), (175834800,112934322649,1), (176184839,630352354937,0), 
  (177025500,165194145649,0), (177535800,187591212649,0), (179236919,666534283412,0), (179342100,934115674024,0), (181156500,654463406899,0), (181423919,98608655912,0), 
  (181890479,509194887737,0), (183975419,154601323412,0), (184445100,80227494649,1), (184859939,820727424437,0), (185190300,523547217649,0), (186146100,154884384649,1), 
  (186483179,609981689237,0), (186891419,834512285912,1), (188811000,990419411899,0), (188942339,910315692437,1), (189442919,890504953412,1), (191143800,784846332649,1), 
  (192096479,733165557737,0), (193914000,136531232524,1), (194045339,1022301027437,1), (194181419,378571993412,1), (194651100,528168834649,1), (195065939,1044698094437,0), 
  (196465500,248516567524,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1315428671026, [
  (963900,2879801586901,0), (2665019,869659948238,1), (4536000,1449188932276,1), (10648260,2809686324376,0), (10901520,2650086483976,1), (11146259,2794477514063,1), 
  (16193639,403552098338,0), (17156459,1077680114438,0), (17666759,1206463249688,1), (18824400,2193891410026,1), (20824020,113307575851,0), (21296639,1691383450838,1), 
  (22259459,2365511466938,0), (22396500,763278755401,1), (24396120,1916271469351,0), (28554239,289389270713,1), (28762020,1964176307101,1), (35721000,3177184865401,0), 
  (36684900,1507981233151,0), (38102400,1145584246276,0), (38684520,2660973947101,1), (38760239,2865051975713,1), (40257000,77368578526,0), (42256620,1230361292476,1), 
  (43472819,1467492770363,1), (47215019,2411902428863,0), (51143519,169751604488,0), (53581500,2491274688526,1), (56246519,1457582956988,1), (61349519,2745414309488,0), 
  (64672139,2937220302713,0), (65023560,2230473286126,0), (65634959,377771770688,1), (69775139,991475107088,0), (74878139,2279306459588,0), (75840959,2953434475688,1), 
  (77977620,3092117486851,1), (78359400,3141100701901,0), (80943959,1007689280063,1), (82135739,877312279463,0), (92341739,219398436338,1), (99950760,2613711988126,1), 
  (100744560,858652932376,1), (100796519,2999825437613,1), (105899519,1054080241988,1), (107163000,433544157901,0), (108126900,1997917073776,0), (109828019,2045505965738,0), 
  (113698620,1720297133101,0), (114080400,1769280348151,1), (117811260,1927801811251,0), (118064520,1768201970851,0), (124319459,2253526131938,1), (127987020,2464999610851,1), 
  (128459639,2867229468338,1), (129559500,3114970790401,1), (135671760,1241891634376,1), (135925020,1082291793976,0), (139628459,2883443641313,1), (142884000,2295300352276,0), 
  (145923239,807321445088,0), (150635819,2643338787863,1), (153532260,555981457501,0), (155738819,697593592238,0), (159481019,1642003250738,0), (163409519,2633428974488,1), 
  (167280120,2896143150601,1), (167661900,2945126365651,1), (169687019,984089407613,1), (172186560,1348588773001,0), (178605000,923479998526,0), (182041139,221575928963,0), 
  (183003959,895703945063,0), (185522400,2259216188776,0), (186883319,2090300099738,1), (188106959,2183535297563,1), (191986319,144554904113,0), (193209959,237790101938,0), 
  (196465500,237569821651,0), (203382900,1573306011901,1), (204607739,2683075806338,1), (205060259,3228420687188,0), (207113760,1731827475001,1), (209320319,1285516600988,0), 
  (218165519,284181063863,1), (220861620,838412619976,0), (220903319,975112805363,0), (222094019,1275606787613,1), (224974260,1045917298126,1), (225227520,886317457726,0), 
  (227197019,2563438140113,0), (228371519,2859843768863,0), (231109319,317198962238,1), (232186500,2099326016026,0), (233474519,914098573238,0), (234567900,67725396901,0), 
  (235150020,1583115097726,1), (236722500,2233086277276,1), (238722120,152502443101,0), (241688459,2771458306313,1), (243088020,200407280851,1), (250670819,2020309265363,1), 
  (252428400,2615391768151,0), (253010520,897204920851,0), (254583000,1547176100401,1), (256582620,2700168814351,0), (258189239,37422266963,0), (258641759,582767147813,0), 
  (260695260,2907673492501,1), (260948520,2748073652101,1), (261489060,1152614436751,0), (270265259,282584235938,1), (270288900,1929481591276,1), (279349560,466704259876,1), 
  (279587819,2850867166613,0), (280778519,3151361148863,1), (281953019,214190229488,1), (284690819,905121970988,1), (286731900,1605968401276,1), (288149400,1243571414401,0), 
  (289793819,2192953323488,0), (297210060,3014370631126,0), (303628500,2589261856651,1), (304592400,920058224401,0), (306592020,2073050938351,1), (307120259,3116435352188,0), 
  (308164500,2723022117901,1), (310545900,691421498776,1), (312167639,725509936463,0), (312223259,1170690156563,0), (314276760,849942961876,1), (314530020,690343121476,1), 
  (317326259,2458521509063,0), (318743759,2816252440313,0), (322452900,234148047526,1), (323846759,870507244688,1), (326025000,2037111941026,0), (332390520,4432944601,0), 
  (333169319,205213627238,0), (335534519,802113238238,0), (340637519,2089944590738,1), (341730900,2419417431901,1), (345885120,2504194478101,0), (350251020,2552099315851,0), 
  (357833819,3196155282863,0), (359591400,1733507255026,0), (362936819,1250410087238,1), (365749139,1313432945213,0), (365804759,1758613165313,1), (368039819,2538241439738,0), 
  (368652060,270729923626,0), (370907759,3046444517813,0), (375955139,655519102088,0), (376010759,1100699322188,0), (376034400,1409994065026,0), (377451900,1047597078151,0), 
  (381987900,1181357339401,0), (386512560,2818396294876,0), (387634259,800516410313,1), (392931000,2393287520401,0), (393028319,2377373617238,0), (395894520,1877076602101,0), 
  (396956819,135222792863,0), (398131319,431628421613,1), (399322019,732122403863,0), (403234319,1719459774113,0), (403579260,653968625626,0), (403832520,494368785226,1), 
  (404373060,2132486118001,1), (410791500,1707377343526,0), (410905019,421718608238,0), (411415319,550501743488,0), (413755020,1191166425226,1), (415327500,1841137604776,0), 
  (416008019,1709549960738,1), (421439760,3201634996876,0), (421693020,3042035156476,1), (424489259,400790978438,0), (426724319,1180419252863,0), (429592259,1688622330938,0), 
  (429615900,2585840082526,1), (431009759,2046353262188,0), (431615520,505256248351,0), (434639639,2531273463338,1), (434695259,2976453683438,0), (435187620,2308220141851,0), 
  (435569400,2357203356901,0), (436112759,100608066563,1), (439553520,2356124979601,1), (441215759,1388439419063,0), (446318759,2676270771563,1), (447000239,2417110635713,0), 
  (448893900,1537532918776,0), (449476020,3052922619601,1), (450538319,723145801613,1), (451712819,1019551430363,1), (452103239,471365440088,1), (452903519,1320045412613,1), 
  (456815819,2307382782863,0), (457954560,74755587376,0), (465847319,1353063310988,1), (466754400,851622741901,1), (470908620,936399788101,1), (475815060,2622421958626,0), 
  (482233500,2197313184151,1), (483173759,2276545339688,0), (484614900,165712565026,1), (488221139,3119196472088,0), (489150900,299472826276,1), (493324139,1173451276463,0), 
  (493675560,1936511781751,0), (500581739,3005033644463,0), (504630000,1645163268526,0), (505294319,1607474439113,0), (505684739,1059288448838,1), (510397319,2895305791613,1), 
  (510742260,3005660660626,1), (511536060,1250601604876,1), (514325819,653154967238,0), (515500319,949560595988,1), (519428819,1940986319738,0), (522490500,959253091651,1), 
  (524490120,2112245805601,0), (528602760,2319750483751,1), (528784319,1068433917863,0), (528856020,2160150643351,1), (533887319,2356265270363,1), (535815000,139582653526,0), 
  (541802639,473542932713,1), (542350620,1426335628726,1), (542732400,1475318843776,1), (542765459,1147670948813,1), (546905639,1761374285213,0), (546961259,2206554505313,0), 
  (547257060,3112357799251,1), (548378759,2564285436563,0), (552971459,489757105688,1), (553481759,618540240938,1), (554163239,359380105088,0), (556056900,655648405651,1), 
  (559266239,1647211457588,1), (560592900,789408666901,1), (563978819,249652252238,1), (564369239,2935042810088,0), (567907319,1241077975988,1), (569081819,1537483604738,0), 
  (569472239,989297614463,0), (573917400,3203314776901,1), (582184260,262019953126,1), (582978060,1740537445501,1), (586958519,2815405143863,0), (587468819,2944188279113,1), 
  (589396500,1315428671026,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 2803358583349, [
  (3657960,1271594730499,0), (7275539,2908320829037,1), (8349059,310800245687,0), (11720819,2718443472137,0), (16287059,2281431071312,0), (17674319,1771234180262,0), 
  (19715400,1945559804974,0), (24818400,1707590968099,1), (25515000,1613514398974,0), (26209559,702748918187,0), (29014319,428965512137,0), (29581319,3110392144637,1), 
  (32348160,2736114055999,0), (34147559,2673379743812,1), (34344000,3203528401474,0), (35534819,2163182852762,1), (41291759,2830159212812,0), (42679019,2319962321762,1), 
  (46874819,820914184637,0), (47033460,865647891124,0), (47441819,268764269012,1), (48632400,597069729349,1), (52613820,2282771941774,1), (52760160,1784238708499,0), 
  (53735400,359100892474,0), (59152259,3222107885312,0), (59972519,30484361762,0), (60539519,2711910994262,1), (64237320,1201802388649,0), (68193900,1301644128724,1), 
  (72122400,733496308099,0), (74351639,2583874427912,0), (77012759,380480009687,0), (78400019,3103859666762,1), (83162819,1052661614012,1), (92212139,2975823100412,0), 
  (94873259,772428682187,1), (95511960,221732214874,0), (95693519,814381706762,0), (95989320,1876825102399,1), (96135660,1378291869124,0), (96578039,1634487643412,0), 
  (97110900,3186730601224,1), (97637400,2777228671849,1), (97651559,2270543608187,1), (100456319,1996760202137,1), (101238660,1140323032249,0), (102112920,297831878899,1), 
  (103234500,1607737377724,1), (106466400,1133666126224,1), (106976819,497400994637,1), (107215920,59863042024,1), (107612820,795855549274,0), (110072639,134195224787,0), 
  (111569400,895697289349,1), (112266000,801620720224,1), (114438539,2026436315912,1), (115512059,2662492280687,0), (115923960,2503433415499,1), (118883819,1836558959012,1), 
  (121026960,2265464578624,0), (133372559,3054440953187,1), (136177319,2780657547137,0), (137084400,2939429653099,0), (139511160,972345029749,0), (141012900,2371281832474,0), 
  (144614160,734376192874,0), (146115900,2133312995599,0), (150591420,2887492750774,1), (150988320,389908709899,1), (151713000,963821701474,1), (159299460,2097486576124,1), 
  (159776820,519002915524,1), (160898400,1828908414349,1), (164402460,1859517739249,1), (164879820,281034078649,1), (166315259,2340223372187,1), (167702519,1830026481137,1), 
  (168020039,3202282333412,0), (170129160,2778108556624,0), (175356900,2771451650599,0), (181514639,1701989914787,1), (184388400,1965334993099,1), (185880539,360654457787,1), 
  (186259500,2201437407724,1), (189758819,722927016512,1), (194892059,2967341248187,1), (195088500,557874862099,1), (196279319,2457144357137,1), (199375139,2093938587287,1), 
  (202856519,3166073741762,0), (203152320,113056076149,1), (203741039,752603130287,0), (204273900,1422961574974,1), (204814559,1388659095062,1), (207619319,1114875689012,1), 
  (207777960,1453570899874,0), (208255320,3108663787399,0), (212752559,125713372562,0), (217235639,2485887259787,0), (219481920,1291701727024,0), (219878820,2027694234274,1), 
  (222675059,1780607767562,1), (224532000,2033459405224,1), (224981820,1789725397399,1), (225479819,1506824361512,1), (230613059,517662045062,1), (232866900,1321419316849,1), 
  (240535559,2172556440062,1), (243907319,1346623118387,1), (251630820,2702716948024,0), (252752400,779045898724,0), (253278900,369543969349,0), (255617759,1066390186562,0), 
  (256438019,1108343211137,0), (256880160,1966214877874,0), (257754420,1123723724524,0), (258381900,131575132474,0), (258876000,2433629223349,1), (263254320,1621747394899,0), 
  (263979000,2195660386474,0), (268357320,1383778558024,0), (270817139,428156729162,0), (274865519,948141968012,1), (275183039,2320397820287,1), (276668460,3091356424249,0), 
  (278267400,2822778262474,0), (281771460,2853387587374,0), (284194559,1693508062562,0), (285581819,1183311171512,1), (288677639,820105401662,1), (291338759,1850287531562,1), 
  (293043539,2712346492787,0), (294117059,114825909437,1), (297488819,2522469135887,1), (298525500,199699544599,1), (300255660,1560268038499,1), (301129920,717776885149,0), 
  (301757400,2959204841224,1), (302055059,2085456735062,1), (303442319,1575259844012,0), (306232920,479808048274,0), (306538139,1212054074162,1), (311732820,977831718649,1), 
  (311977559,506774581937,1), (314782319,232991175887,0), (320521320,1106925924274,1), (324398639,1604002746662,1), (325146960,2447440747999,0), (327059759,2634184876562,0), 
  (328764539,262667289662,0), (330873660,132455017249,0), (332144820,25956371149,0), (332642819,624939848387,1), (332869500,599869362724,0), (344920259,3026133549062,0), 
  (345740519,3068086573637,0), (346307519,2515936658012,0), (362780759,184505673437,0), (363601019,226458698012,1), (363896820,700979084899,0), (364168019,2907885330512,1), 
  (369146160,3198053562874,1), (380173500,2859351250849,1), (380623320,2615617243024,0), (380641259,576454345937,1), (382346039,1438513307162,0), (385276500,2621382413974,0), 
  (391357559,811623549437,1), (395840639,3171797436662,0), (399322019,1010356043012,0), (404084819,2192734538387,1), (409218059,1203572221937,1), (412375320,57063408649,0), 
  (413496900,1366968907474,1), (414023400,957466978099,1), (418498920,1711646733274,0), (419126400,719498141224,0), (419140559,2858466616937,0), (419620500,3021552232099,1), 
  (423601920,1473677896399,1), (428465819,1085324003387,0), (428652000,2215435574599,0), (433908900,415093559974,0), (434222759,1752300363437,1), (435043019,1794253388012,0), 
  (435927539,2614359324662,1), (437412960,445702884874,0), (439805819,2976631883387,1), (448367400,1357636796224,0), (452083259,2144249035937,0), (452903519,2186202060512,0), 
  (453470400,1119667959349,1), (453470519,1634052144887,1), (459270000,787622553349,0), (461000160,2148191047249,1), (461874420,1305699893899,1), (466977420,1067731057024,0), 
  (467282639,1506015578537,1), (468099000,2377636555849,0), (470764019,2578150733012,1), (475685460,277724882374,1), (482387400,3004754431849,1), (488511000,1425761208349,1), 
  (488624519,2970099405512,1), (489191519,2417949489887,0), (489509039,556628794037,1), (492889320,613879379899,1), (493954319,366751437137,0), (496845900,713721119974,0), 
  (497542500,619644550849,1), (497992320,375910543024,0), (502645500,381675713974,1), (503003639,2289912923537,1), (505877400,3141181010599,1), (506485019,128471529887,0), 
  (507369539,948577466537,0), (508443059,1584633431312,1), (511247819,1310850025262,0), (511814819,758700109637,0), (517768319,3045067365887,1), (519538320,1526870930524,0), 
  (520659900,2836776429349,1), (524163960,2867385754249,1), (526303559,1976582103812,1), (529675319,1150648782137,1), (529890660,552400023499,1), (530764920,2943485418274,1), 
  (531392400,1951336826224,0), (535118400,545743117474,0), (536264820,207932540524,1), (540221400,307774280599,1), (541367820,3203540251774,0), (542773019,360218959262,1), 
  (544164059,2368530776312,0), (546021000,3209305422724,1), (549678960,1677541569874,1), (556585139,232182392912,1), (560066519,1304317547387,1), (560633519,752167631762,0), 
  (565396319,1934546127137,0), (569962559,1497533726312,0), (571349819,987336835262,1), (573266160,146453184124,1), (574140420,2537538578899,1), (574445639,624131065412,1), 
  (574767900,1545389986849,0), (575262000,613867529599,0), (578369160,3142060895374,1), (578811539,2516372156537,1), (580365000,375898692724,1), (582689819,2878644715262,0), 
  (589396500,2803358583349,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 3927667345999, [
  (28019,11670251106212,1), (689519,13557411381212,0), (837000,9465905050999,0), (1587600,1776304632499,1), (2996280,13568180678449,1), (4406519,4811322154337,0), 
  (4636019,6323938884962,1), (5089500,3703326354124,0), (5377680,10341136608199,0), (6904019,4787251232462,0), (7654500,7567190733499,0), (8099280,6653086242199,0), 
  (8659019,8936115326837,1), (9353340,6332679805849,1), (9630180,4578557911324,0), (10525140,74047550974,0), (10839780,7610146095949,0), (11156519,8912044404962,1), 
  (11780100,8649034246249,0), (12757500,652096297249,1), (15220019,8494173201212,1), (16046100,10207867146874,0), (16070519,911832810587,0), (18739019,13004743014962,0), 
  (19400519,879738248087,1), (19589519,5422402624337,1), (20195280,8944638004699,0), (20251019,7309562899337,0), (22550519,6529985976212,0), (22780019,8042602706837,0), 
  (22950000,7524825910999,1), (23117519,6145814063087,0), (23700600,13847390534374,1), (24197519,76090403087,1), (25048019,6505915054337,1), (25615019,6121743141212,1), 
  (27490680,8400057468199,1), (28803600,6932296098124,0), (31466340,4391600665849,1), (31743180,2637478771324,1), (32305500,8859317819749,1), (32638140,12145133452849,1), 
  (32952780,5669066955949,1), (33836519,7557332921837,1), (34781519,2246324719337,1), (35560019,10949086286837,0), (36569340,11488671271474,0), (36846180,9734549376949,1), 
  (38089019,11682126094337,1), (38159100,8266788006874,0), (38300519,6756894533087,1), (38656019,11297954181212,0), (39506519,3715613790587,0), (39567780,6046499010949,1), 
  (39812519,1061714417462,0), (39960000,12498841207249,1), (39973500,5808087762874,1), (41261519,7864477884962,0), (41993640,13479625361599,1), (43248600,8042447014999,0), 
  (44226000,45509065999,0), (44326019,7456235049962,1), (47784600,1895696404999,0), (49648140,3106983707224,1), (50090519,5885848106837,1), (50916600,4991216958124,0), 
  (52325280,2770927962199,0), (52759019,3966593269337,0), (53579340,2450521525849,1), (54271019,12283578195587,1), (54751140,10204054312849,1), (55065780,3727987815949,0), 
  (55720019,5074176621212,1), (56800019,13016618003087,1), (57140100,3230188313749,1), (57428280,9867998567824,1), (57650519,5434277612462,1), (57673019,9978546716837,0), 
  (58523519,2396206326212,1), (58682340,9547592131474,0), (59854140,3288959876599,0), (59972519,9198969793712,1), (61109100,11863946571874,1), (61680780,4105419870949,0), 
  (62934840,3785013434599,0), (63887519,1208386568087,0), (64421280,5062479724699,0), (67856519,12531348218087,0), (68037840,10882084040224,1), (68729519,9493276931837,1), 
  (68801519,7220340015587,0), (69580019,1910936541212,0), (70464600,13198438480624,1), (71442000,5201500531624,0), (71470019,5301085178087,0), (72109019,2643976348712,0), 
  (72320519,11730909829337,0), (73029600,3050137818124,1), (74431019,6408668529962,0), (75000600,7051687870624,1), (75281519,12838493181212,0), (75511019,338944869962,0), 
  (75848519,12454321268087,0), (76531500,4977159539749,0), (76699019,4871980877462,0), (78346019,12430250346212,1), (79196519,4847909955587,0), (79253100,1289109173749,1), 
  (79541280,7926919427824,1), (80101019,2566949398712,0), (82598519,2542878476837,0), (83222100,9922867431874,0), (83260019,4430038751837,0), (86175180,12949461702574,1), 
  (86219640,9597467081599,1), (86534280,3121400584699,0), (87418019,6283499736212,0), (87440519,10827768840587,0), (87474600,4160288734999,0), (87488100,11481700332499,0), 
  (87512519,8554831924337,0), (88363019,972491533712,1), (88452000,10175515827874,0), (89289000,1701588490999,0), (90150840,8941004900224,0), (91387019,3594296344337,1), 
  (91637280,10218471190324,1), (92543519,7370221622462,1), (93555000,3260421391624,1), (93992519,160820048087,1), (94559519,13788813176837,0), (94843019,6590644699337,0), 
  (95410019,6206472786212,1), (95639519,7719089516837,0), (96490019,136749126212,1), (97113600,5110608730624,1), (97907519,6182401864337,0), (98644500,3036080399749,1), 
  (102821519,12194355311837,1), (102908340,5665433851474,1), (104080140,13418966638474,0), (104498100,2443550586874,1), (105278519,1188166993712,1), (105906780,223261590949,0), 
  (106129019,7617991644962,0), (106223519,9889323833087,1), (106340519,2692760083712,0), (107160840,13915020196474,0), (107852519,11009745009962,0), (108451019,11382683826212,1), 
  (108647280,1180321444699,1), (109531019,5312960166212,0), (109742519,387728604962,1), (110098019,4928788253087,0), (110381519,11742784817462,1), (110404019,2274888879962,0), 
  (110565000,8234436687874,1), (110948519,11358612904337,0), (111009780,7320332196574,1), (113435640,741293505349,0), (114123600,10084624026874,1), (114690600,9316280200624,1), 
  (115668000,1319342251624,0), (117469019,13946718424337,1), (119793600,2401185764374,1), (121090140,4380816892849,1), (121532519,13528847220587,0), (122358600,6265050143749,1), 
  (123479100,11419115935624,0), (123767280,4044761147824,0), (124201019,11609592383087,1), (125051519,4027251992462,1), (125298180,1970232816949,0), (125690519,1370143163087,0), 
  (125713019,5914412267462,1), (126193140,11477887498474,0), (126507780,5001821001574,0), (126611100,502471446874,1), (127162019,12717175734962,0), (128242019,6647452074962,1), 
  (128579519,4750663431212,1), (128582100,4504021499374,1), (129659519,12693104813087,0), (130401180,9067303422574,0), (130760280,13251407346574,0), (132678000,6293357547874,0), 
  (132832019,8875456603712,0), (134376840,5058846620224,0), (135548640,12812379407224,0), (135863280,6336312910324,0), (140149019,12592006941212,0), (141022019,9553935654962,1), 
  (141339600,1228450450624,0), (143551019,10286975462462,0), (143762519,5361743901212,1), (145274519,13678728827462,0), (147290519,6085155339962,0), (147803519,399603593087,0), 
  (147973500,6250992725374,0), (148141019,12514979991212,1), (148306140,9536808358474,1), (149788019,6061084418087,1), (150638519,12490909069337,0), (152514180,7126224282574,1), 
  (153827100,5658462912499,1), (154702019,12073037865587,0), (155235780,3438173916574,0), (156489840,3117767480224,0), (157329000,7585484634124,0), (157617180,211129846324,1), 
  (157976280,4395233770324,0), (158916600,5434121920624,0), (159733019,10888427563712,1), (159805019,8615490647462,0), (160583519,3306087173087,1), (161592840,10214838085849,1), 
  (161869680,8460716191324,0), (163135019,8583396084962,0), (163452600,13299536352499,1), (163985519,1001055694337,1), (165434519,7803819161837,1), (166852019,13849471899962,0), 
  (169349519,13825400978087,1), (170086500,4309913585374,1), (170200019,6243060587462,1), (175940100,3717383772499,0), (176932019,3905934546212,1), (177782519,10335759197462,1), 
  (178421519,7678650368087,1), (178444019,12222919472462,1), (178602840,1176688340224,1), (179442000,5644405494124,0), (179730180,12282215748199,0), (179774640,8930221127224,1), 
  (179893019,5013517898087,1), (180089280,2454154630324,0), (181029600,3493042780624,1), (181043100,10814454378124,1), (181823519,5373618889337,1), (182007000,9508269873499,0), 
  (182696519,2335547603087,1), (183241019,11419271627462,1), (183547019,8765372254337,0), (183982680,6519637051324,1), (184877640,2015126690974,1), (184996019,1555970679962,0), 
  (185192280,9551225235949,1), (186413519,7601623418087,1), (187110000,2593175437249,1), (188911019,7577552496212,1), (191235600,3675018949999,0), (192974519,7159681292462,0), 
  (193061340,9608250854599,1), (193825019,13589505943712,1), (194921100,12692949121249,0), (195488100,11924605294999,0), (196282019,2583317625587,1), (196465500,3927667345999,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 7231677370403, [
  (809579,947429078839,0), (850500,4926645891653,0), (1557900,3009445106153,0), (1896300,11433754249403,1), (2991539,7954853152489,1), (3597300,6823691291903,0), 
  (3996000,10413853242278,1), (5086919,10097498982814,0), (5697000,5803790284778,1), (5732039,8911913006239,1), (6337800,13408532680028,1), (6914279,2016370577464,0), 
  (7188300,11103501201278,1), (8038800,8798469722528,1), (9355500,9900661187903,1), (9984539,3149334309364,1), (10062900,7983460402403,1), (10189919,3182404546564,1), 
  (10206000,7595629709153,1), (10401300,2395604503778,0), (10913400,5678428923653,0), (11251800,90573025028,1), (11480519,6104229327439,0), (12425400,1580595183653,0), 
  (12952800,9492675109403,0), (13567079,11684023071964,0), (15087539,10246404914989,0), (16543800,13772485018778,1), (17717400,1250342135528,1), (17819579,5921444375089,1), 
  (17860500,862511442278,0), (18711000,12569645005403,0), (18906300,7369619800028,1), (19418400,10652444219903,1), (19545419,4516896455314,0), (19671779,12752964570589,1), 
  (20607300,2759556842528,1), (20836019,7438721236189,0), (24198300,7039366751903,1), (24634919,2290817600314,0), (25048800,4734335273153,0), (25899300,2429303794403,0), 
  (27072900,3919325953028,1), (27411300,12343635096278,1), (27923400,1614294474278,0), (28584900,13833657254903,0), (29112300,7733572138778,1), (29170919,10156232032189,0), 
  (29962800,5428540660028,1), (30285900,9223594297403,1), (32302919,1241325406564,1), (33553800,9708350569403,1), (33593519,4163150187439,0), (34460039,7348265921239,1), 
  (35577900,8893341249278,0), (37200539,8305325774989,1), (37278900,4283278291778,0), (37940400,2490476030528,1), (38526419,11490723940939,1), (39318300,8097524477528,0), 
  (42495419,6112317157189,0), (42949019,5497642096189,1), (43985639,8452254682114,0), (44933400,11562325066778,0), (45035579,11077435840714,0), (45076500,11174494373528,0), 
  (45271800,5974469168153,0), (45514019,11363244338689,1), (45594900,9769522805528,0), (46122300,3669437689403,0), (46237500,8027943466028,1), (46972800,1364406210653,0), 
  (50617019,4448149902439,0), (51140279,12146377339339,1), (51850919,7446809065939,1), (54288900,219143842403,0), (54415919,13312411308439,0), (54627300,8643452985653,0), 
  (54950400,12438506623028,1), (55593000,10696927283528,0), (55800900,10133475144278,1), (56243279,5231282903089,1), (56328300,4033390028153,1), (56386919,1300058455939,0), 
  (57178800,1728358549403,0), (59313539,6364246634989,0), (59972519,5782641811189,1), (60639419,9549644800939,1), (60809519,9319141653064,1), (62793900,5193159138653,0), 
  (63247500,3963809016653,1), (63455400,3400356877403,0), (63982800,11312436803153,0), (64098000,1658777537903,1), (64305900,1095325398653,1), (64416539,13461317240614,0), 
  (64608419,4171238017189,1), (65062019,3556562956189,1), (65156400,12802458961778,1), (67148579,9136356700714,1), (67627019,9422165198689,0), (68860919,12420824362189,1), 
  (68874419,7731808780939,1), (71637300,4579318536278,0), (72251579,2221262264464,0), (72487800,2274287057528,1), (72730019,2507070762439,0), (72810900,6069340694903,1), 
  (73661400,3764309216153,1), (74188800,11676389141903,0), (78356279,3290203763089,0), (78499919,13371144357814,0), (78686039,3466107641239,1), (80257500,13911839609153,0), 
  (80992800,7248302353778,0), (81108000,11606808130403,0), (81315900,11043355991153,1), (82166400,8738324512403,0), (82693800,2638239396278,1), (82922519,7378062513064,1), 
  (83108639,11485190838364,1), (83789039,10563178246864,1), (85884419,12705824077189,0), (86529539,11520238100614,0), (87318000,8788584597278,1), (88211639,4570096402114,0), 
  (89261579,7195277560714,1), (89497800,12222317650028,0), (90463500,263626906028,0), (92278019,8712554421814,1), (95509919,4332994612189,0), (95823000,13762599893528,0), 
  (95885039,12854730009364,1), (96076919,3564650785939,0), (96673500,11457568414778,1), (98118000,7542673681028,1), (99176400,4674190063028,0), (99932519,12352077809314,1), 
  (99946019,7663062228064,0), (100469279,1349124623089,0), (101179919,10661721391564,0), (103720079,1614675033214,1), (103744919,2515158592189,0), (104198519,1900483531189,0), 
  (104865419,5667486520939,1), (105178500,2419418669153,0), (107997419,10764744937189,1), (108324000,7906626019778,0), (108642539,9579158960614,1), (109824779,2683616531839,1), 
  (109968419,12764557126564,1), (110324639,2629017262114,0), (113683500,7393433965403,0), (115257539,9956591015614,1), (115427639,9726087867739,1), (116477579,12351269026339,1), 
  (116829000,12880641316028,0), (117479279,6323139919339,1), (119680139,3963509170864,0), (121338000,660315698528,0), (122188500,12367449261653,0), (122582279,13420210524964,1), 
  (122725919,9488986077814,0), (123039000,10062417782903,0), (123066000,9989242180403,0), (124483500,6147523049153,1), (127685279,6505116088714,1), (128015039,6681019966864,1), 
  (129843000,5634330994778,0), (130755539,7638079820614,1), (131414519,7056474996814,0), (131544000,1024268037278,0), (133118039,13778090572489,0), (135213419,1908571360939,1), 
  (136504019,4830396141814,1), (137370539,8015511875614,1), (137540639,7785008727739,0), (138375000,10535170688528,0), (138590579,10410189886339,1), (140049000,5998283333528,1), 
  (140076000,5925107731028,0), (140111039,8972571729364,1), (140302919,13694657547814,0), (140926500,3620076252278,1), (141777000,1315044773528,1), (141793139,2022430030864,0), 
  (142344000,13790522162903,0), (143693579,3495095450089,0), (144838919,7547906937814,1), (145435500,5411915676653,0), (146880000,1497020942903,0), (147703500,13277330108528,0), 
  (147730500,13204154506028,1), (148424519,12030490293064,1), (148581000,10899123027278,0), (149261519,1554825093064,1), (149404500,8667267151028,1), (153527519,5115395856814,1), 
  (153940500,10385930972903,1), (154050779,12813623293714,0), (155231039,11837011432489,0), (155385000,6471036239153,1), (156235500,4166004760403,1), (157059000,1934148884153,1), 
  (157326419,13979657262814,0), (158617019,2889317001814,1), (159653639,5843929587739,0), (160278300,2550621240653,0), (160703579,8469110746339,1), (162224039,7031492589364,0), 
  (162415919,11753578407814,1), (162429419,7064562826564,0), (162445500,1347781227278,1), (163296000,13054914790403,1), (163906139,81350890864,0), (165591000,6834988577903,1), 
  (165806579,1554016310089,0), (166441500,4529957099153,0), (167292000,2224925620403,0), (167327039,116398153114,1), (168142500,13932059183528,0), (168783300,7524636536903,0), 
  (170059079,9803602655089,1), (170537519,10089411153064,1), (171657900,4404595738028,1), (171801000,4016765044778,0), (171911279,2622957808714,1), (172621919,11935554577189,0), 
  (173245500,101870311028,1), (174096000,11809003874153,1), (175162079,2888508218839,1), (175640519,3174316716814,1), (176307419,6941319706564,0), (176647500,4893909437903,1), 
  (176874419,6172975880314,1), (177288300,12498651833153,0), (179439419,12038578122814,1), (179455500,11295811819778,0), (181266779,3957449717464,1), (181596539,4133353595614,1), 
  (181766639,3902850447739,0), (184337039,5090413449364,0), (185793300,3460502087528,0), (186019139,12152436792739,0), (186643800,1155470608778,1), (186699539,11230424201239,0), 
  (188667900,340461288653,0), (188921279,7596973104964,0), (189518400,12047594851778,1), (189631919,2897404831564,1), (191122139,5237342356489,1), (191956500,5439837946028,1), 
  (192650519,8148332013064,1), (193657500,829774988528,1), (193897919,6457975595314,1), (194024279,681878668714,1), (195148800,6129485905028,1), (196465500,7231677370403,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 19998504356062, [
  (6838020,5447689852837,1), (12208439,3150204747806,0), (17763300,16402308627937,0), (19294200,7121523989812,0), (25281839,17169302215181,0), (27118919,6556452017231,0), 
  (31906019,9861485874356,0), (35171939,21820959725681,1), (35827920,17865397029712,1), (37529039,5268060738056,0), (38233739,12540175087556,0), (38986920,12326389055212,0), 
  (40420620,15244940190712,0), (40517820,3045604417087,1), (51443100,14000223192187,0), (53144219,15946422356981,1), (55112400,13774919363437,0), (55219320,18010977965212,0), 
  (56750220,8730193327087,1), (58281120,24671305764337,0), (62533739,9344326932056,0), (64259039,21930145427306,0), (71038620,6182526955837,0), (72569520,22123639393087,0), 
  (79568039,748119312056,0), (82231319,16055608058606,0), (83956619,3419529478481,0), (85122900,11598137756437,0), (85497239,2793184834556,0), (86653800,2317353118312,0), 
  (88792200,11372833927687,1), (90430020,6328107891337,1), (91854000,18033161726812,1), (99265619,7459400438606,1), (100806239,6833055794681,1), (103868039,22774168231931,0), 
  (118666739,24157187119181,0), (123565619,4263552283106,0), (125290919,16849370778356,0), (125533800,15631076291062,1), (125640720,19867134892837,0), (126831539,16223026134431,1), 
  (127171620,10586350254712,1), (129310020,19641831064087,0), (130840920,10361046425962,0), (131618639,19528059991556,0), (133975739,2975161003931,0), (141766200,21315665201062,0), 
  (143297100,12034880562937,0), (149590919,13653522622856,1), (151316219,1017444042731,1), (152652719,4372737984731,1), (152856839,391099398806,0), (154378019,16958556479981,1), 
  (155918639,16332211836056,0), (157643939,3696133255931,0), (160744500,3948206217187,1), (162989820,17239745628337,1), (163062839,3084346705556,1), (164423520,20158296763837,0), 
  (164520720,7958960990212,0), (172952939,7736004216056,1), (177341519,10407414382481,1), (189088139,12474317045306,0), (195712319,5166500704481,1), (196572420,1815098890837,0), 
  (197252939,4540156060556,0), (198103320,17756211328087,1), (199634220,8475426689962,0), (200314739,20481268497806,0), (204703319,23152678664231,0), (210656700,7230709691437,1), 
  (212187600,23171822128687,1), (213718500,13891037490562,1), (214432920,11241464464462,1), (216950519,11251437187106,1), (217494720,17901792263587,0), (221737619,14556471044231,0), 
  (223278239,13930126400306,1), (224799419,5275686406106,0), (225003539,1294047820181,0), (227360639,9963045907931,1), (228065339,17235160257431,1), (233411220,19095902555962,1), 
  (244336500,4828624255687,1), (246037619,11360622888731,0), (248005800,4603320426937,1), (248112720,8839379028712,0), (249303539,23320096740056,1), (249536700,20544432864187,1), 
  (252365339,14039312101931,0), (253385939,19353016247681,0), (256447739,10072231609556,0), (265462920,12952040456587,0), (273788219,8114514648356,0), (279547200,18367651257187,0), 
  (283216500,18142347428437,1), (283323420,22378406030212,1), (286278300,24802675227562,0), (287809200,15521890589437,1), (287916120,19757949191212,0), (288523620,12872317563337,1), 
  (290054520,3591532925212,1), (291585420,19532645362462,0), (295424939,14833074821681,1), (298088219,4918666492856,1), (318184319,12263571310106,0), (318427200,6459477354562,1), 
  (318534120,10695535956337,1), (319958100,22400589791812,0), (321450239,24223045161431,0), (322106220,22669567901212,0), (322203420,10470232127587,1), (323637120,13388783263087,1), 
  (323734320,1189447489462,1), (324512039,14942260523306,1), (325265220,17130559926712,0), (326869139,23611258611056,0), (336759239,3041019046181,0), (339422519,18348507792731,0), 
  (341147819,5712429212606,1), (342484319,9067723154606,0), (349832639,17060116513556,1), (353637900,19998504356062,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 1041578853547, [
  (4830840,22759828081222,1), (6123719,15678553435661,1), (6361740,13479043443097,0), (20854379,1574187134636,0), (32149019,25068523775411,1), (35210819,15787739137286,1), 
  (36163379,5614058094761,0), (36979740,4416630208222,1), (38510640,20357742645472,1), (39225179,21555170532011,1), (40041540,11076958007347,1), (41572440,1796173369222,1), 
  (55112400,20039890936297,1), (58174200,1478321660047,1), (58174319,9236597039786,0), (61236119,25177709477036,1), (62188679,15004028434511,0), (65250479,5723243796386,0), 
  (72190440,17955657209722,1), (73483319,13276467999911,0), (75252240,24615985008847,0), (91275779,15113214136136,0), (91854000,24298133299672,0), (93384900,15017348661547,1), 
  (102570419,13385653701536,0), (103522979,3211972659011,1), (108932040,22213899573097,0), (127064700,12615263225797,1), (128595600,3334478587672,0), (128595719,22775624041286,0), 
  (129548279,12601942998761,1), (132610079,3321158360636,0), (154621019,6943697305661,0), (158635379,12711128700386,1), (160744500,10213177790047,1), (169930019,10983568265786,1), 
  (197724240,13588229144722,0), (199017119,11092753967411,0), (199255140,4307444506597,1), (199969679,919072924886,1), (215856900,3989592797422,1), (221980619,4541611869911,1), 
  (232934940,1905359070847,0), (235996740,8565686869972,1), (252598500,8247835160797,0), (255082079,10418228966261,0), (268145640,15444386072347,1), (278045579,3867086868761,0), 
  (284747400,15126534363172,1), (286278300,5845749725047,1), (289340219,2139526434161,1), (296416379,23848070266136,1), (301825440,13042300636597,0), (315365519,11529496773911,1), 
  (318427200,12724448927422,0), (318427319,2248712135786,1), (319958100,3443664289297,1), (321489000,19384776726547,0), (322441679,8016143530511,0), (353637900,1041578853547,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 11409390918157, [
  (7218839,7907951476541,1), (32999400,18736964671657,0), (33244139,17297921816291,1), (47668619,21776961931841,0), (50730419,12496177293716,1), (59269439,1465995080666,0), 
  (61140539,11207786014541,1), (65148300,393766798657,0), (66679200,16334879235907,0), (68210100,7054094597782,0), (76755719,21886147633466,0), (90323100,18724832927032,0), 
  (91854000,9444048288907,0), (99719219,15335005535966,1), (100359000,13932793800157,0), (105938280,14859659089507,0), (107469180,5578874451382,1), (124002900,16322747491282,1), 
  (125438339,18086485216916,1), (125533800,7041962853157,0), (126629039,24285806720291,0), (127064700,22983075290407,1), (128595600,13702290652282,1), (129690839,15005022082166,1), 
  (135569700,2249923726282,0), (138087180,21738358291882,0), (141053519,3542949760466,1), (142679880,19117901452882,1), (152654339,8453879984666,0), (154525439,18195670918541,1), 
  (155716139,24394992421916,1), (159213600,4639877417407,1), (160744500,20580989854657,0), (167078819,12932920100216,1), (170140619,3652135462091,1), (173297880,10055488218007,0), 
  (180550739,2363744182916,1), (193743900,2686666532782,0), (221885039,15793585482791,1), (223075739,21992906986166,0), (224361900,18846150373282,1), (225892800,9565365735157,1), 
  (227423700,284581097032,0), (240562019,17191162463591,1), (247910339,25183555822541,0), (250972139,15902771184416,1), (252162839,22102092687791,1), (252598500,18615647225407,1), 
  (259572600,7163280299407,1), (261103500,23104392736657,1), (262634400,13823608098532,0), (263620980,17370930226882,0), (264410039,10200851210666,0), (266587319,1359235727966,1), 
  (266682780,24031258026007,0), (273935639,9351629086916,1), (276997439,70844448791,1), (287809200,6932777151532,1), (290435339,19590821550416,0), (293497139,10310036912291,1), 
  (296314200,11421522662782,0), (297300780,14968844791132,0), (300362580,21629172590257,0), (301893480,12348387952132,0), (304859819,24069861665966,0), (307921619,14789077027841,0), 
  (315269939,22781470386791,1), (316460639,3758894814791,1), (319522439,19700007252041,1), (330885119,8237934930341,0), (332511480,3285974717257,1), (333946919,24179047367591,0), 
  (334042380,19227087154507,1), (335573280,9946302516382,1), (341295239,6949543651166,0), (353637900,11409390918157,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 4591199792558, [
  (1043280,6543601894208,1), (1213380,37018544392208,1), (8697780,32748170284208,0), (10765019,19551203811829,0), (11664119,28029560198329,0), (13826819,41606715540079,0), 
  (15187500,17216879734433,1), (16378319,17949813521329,0), (18487440,11512533411758,0), (21311100,21365936396183,0), (24006780,1084316812958,0), (30496500,27589521388808,0), 
  (33796440,21885175066133,1), (39341819,15220170980704,1), (41383019,29923845466204,0), (45805500,37962163043183,0), (49105440,32257816720508,0), (49936619,9467990922079,1), 
  (54650819,41424739370704,0), (54794880,10268047494083,0), (56692019,14091918730579,1), (62279280,5997673386083,1), (62694119,17292966205204,1), (64414440,593963249258,1), 
  (65245619,35672559312079,0), (67238100,10447366233683,0), (69959819,25592812635079,1), (70103880,20640689148458,1), (72462600,39676205248058,1), (72900119,6738348381454,0), 
  (80554619,19840632576454,1), (83711880,20519371702208,0), (85268819,9760885899454,1), (85412880,31013330802833,0), (87310019,24464560384954,0), (87377940,37171173293633,1), 
  (93312119,27665607859579,1), (95426100,34216920166808,1), (95863619,4008705840829,1), (105510600,15360722806808,0), (108451019,38632705000579,0), (108621119,11833681123954,1), 
  (110735100,2553066695558,1), (114329880,41264655010958,1), (116030880,9722118985958,0), (117995940,15879961476758,1), (118268100,31010673373058,0), (121984380,25432728275333,0), 
  (123930119,38038249513954,0), (125582519,5902991108704,1), (126044100,12925708349933,0), (126481619,14381347495204,0), (129638880,9600801539708,0), (131195819,4301600818204,1), 
  (133577100,41383315027433,1), (136128600,36106006115558,0), (141231600,25551388291808,1), (141353100,23298350004308,1), (147253140,3008180429633,0), (151437600,4442152644308,0), 
  (152602380,4141516458458,1), (154378019,33173419919329,1), (156540600,35924029946183,0), (157099619,24753989149579,0), (162562140,13380822084008,0), (166916819,9396933560704,1), 
  (169687019,17341493183704,1), (171509519,443706027454,1), (176053500,18785341003808,1), (177511619,3644753502079,1), (177871140,23753463738383,1), (179504100,30464744864933,0), 
  (180063119,22024346608954,1), (183220380,24886799767208,0), (183586500,5206452555683,0), (184996019,1509566448079,1), (187158600,14632818129308,0), (187280100,12379779841808,0), 
  (187717619,35126630803954,1), (191362500,29157982658183,1), (195372119,6192419873329,0), (199017000,13326055922558,1), (200305019,27714134838079,0), (200834640,18294178657133,1), 
  (202127519,10816347681829,1), (208489140,2462251921508,1), (209782019,23918631876829,1), (212843819,3937648479454,1), (215614019,11882208102454,0), (217776600,35378101438058,1), 
  (223268519,24984492297454,0), (225990119,16565061527704,0), (229513500,36324377518808,1), (231452640,39039461965883,0), (232745519,21188989336204,1), (235807319,1208005938829,0), 
  (237289500,18239412495683,0), (243461819,14310290133829,1), (244822500,4660524047558,1), (248054519,5357062600579,1), (252598500,28612054150058,1), (253886519,35357133951829,0), 
  (255709019,18459346795579,0), (261541019,6422923021204,0), (263363519,31561630990579,0), (266425319,11580647593204,1), (267786000,41237734091933,1), (267907500,38984695804433,0), 
  (271018019,2627420059954,0), (271085940,35533387769258,1), (276850019,32627491411204,0), (277379640,28120891803383,1), (278672519,15729704254954,0), (279571619,24208060641454,0), 
  (281734319,37785215983204,0), (283095000,9573880620683,0), (286394940,3869534298008,0), (294049440,30074102688008,0), (294880619,8376133905829,1), (297043319,21953289247579,1), 
  (299568780,19645886089208,0), (301636019,13000061714329,1), (301703940,14242175952383,0), (304527600,24095578936808,0), (307249319,11398671423829,0), (310189619,34580702295829,0), 
  (313713000,30319163929433,0), (314877780,30018527743583,0), (316945019,39204630104329,1), (317844119,5646491365204,1), (319836600,34468220591183,0), (322558319,37603239813829,0), 
  (322702380,2625048380333,0), (325498619,18748775560204,0), (330601619,13471466648329,1), (332321940,34987459261133,0), (337841280,24559242662333,1), (338011380,12997690034708,1), 
  (339976440,19155532525508,1), (345495780,8727315926708,0), (348462119,16019133019579,0), (350454600,13177008774308,0), (353150280,34931884316708,0), (353176319,5939386342579,1), 
  (353320380,23370331689083,1), (360830819,19041670537579,0), (360974880,7538404953458,1), (361219619,23844108302704,1), (362872019,33745345023079,1), (363771119,187206283954,0), 
  (365763600,23549650428683,1), (368459280,3268030845458,0), (368629380,33742973343458,0), (370594440,39900815834258,1), (373418100,7717723693058,1), (376283880,17911046607833,1), 
  (376358519,34811205443704,0), (376528619,8012181567079,0), (378642600,36946562707433,1), (383768280,13640672499833,1), (385903440,8236962363008,0), (391448819,29414312191954,1), 
  (391592880,28283688262208,1), (391667519,18979278708079,0), (391837619,34216749957079,1), (393951600,5282709236183,1), (394389119,10559847938329,1), (399103319,480101261329,1), 
  (399492119,5282539026454,0), (405200880,28162370815958,0), (406757819,13582385456329,0), (406901880,38656329916583,1), (407146619,18384823221454,0), (408799019,28286059941829,0), 
  (409260600,15655350890558,1), (409698119,36764416328329,0), (414801119,31487107416454,0), (416453519,41388344136829,1), (419345100,38835648656183,0), (422066819,39786953846329,1), 
  (430110119,15655180680829,1), (430469640,5737822970258,1), (431762519,25556417401204,0), (432224100,10196065809308,0), (435818880,6871158999083,0), (437519880,17365118099708,1), 
  (437594519,13519993626829,1), (439417019,38658701596204,0), (439757100,38653672486808,0), (439878600,36400634199308,1), (440316119,5100562857079,0), (445249019,26622277821829,1), 
  (445419119,41859749070829,0), (447533100,20568707463683,0), (452903519,39724562016829,1), (458782380,1411873917833,1), (461087640,26483106279008,0), (462380519,35929059055579,1), 
  (463279619,2370920316454,1), (468742140,10651179543383,0), (470035019,6994848124954,1), (475867019,36994919476204,0), (476396640,36855747933383,1), (477689519,20097132319954,0), 
  (478029600,1530533934308,1), (483521519,8060708545579,0), (484051140,21023821197758,0), (488405819,13218433117579,1), (489400380,22157157226583,1), (489766500,2476810015058,1), 
  (489888000,223771727558,0), (491176019,21162992740579,0), (493460100,9650137301183,1), (493897619,12743561970829,0), (497542500,26428340117558,1), (499360140,31396462852133,1), 
  (500653019,17367489779329,1), (500993100,38107743978683,1), (503714819,39423001507579,1), (504709380,32529798880958,1), (505197000,10596413381933,0), (506485019,5331066004954,1), 
  (508647600,22275817243058,1), (508769100,20022778955558,0), (512851500,36800981771933,0), (514139519,18433350199954,0), (515962019,1535563043704,0), (528160500,5137128300683,1), 
  (529448519,2601423464329,0), (529978140,10105251035258,0), (531271019,27740131433704,1), (534332819,7759148036329,0), (535693500,33594734978183,0), (537103019,15703707659329,1), 
  (538925519,40842415628704,0), (539265600,984605426183,1), (544757519,28805991854329,0), (545287140,20477892689633,1), (549641819,33963716426329,1), (551002500,1930881506933,0), 
  (552412019,41908276049329,1), (557296319,5029505495704,0), (558778500,25882411609433,1), (561956940,22431103574258,1), (564950819,18131789690704,0), (567476280,12002886975458,0), 
  (572605319,31234073885704,1), (575156819,7577171866954,0), (582785280,22375528629833,1), (584852519,35383130547454,0), (589396500,4591199792558,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 20422393603516, [
  (2668680,50866892680816,0), (3839519,13774801744733,1), (5464919,44812989001733,1), (8942519,51135909134108,1), (12344519,39396113181608,1), (13656719,19161962937608,1), 
  (18759719,1552269008858,0), (19225080,9893947167316,1), (25745040,20738476655416,0), (29845919,15648585993608,0), (34948919,53009693382983,0), (40305719,37141830612608,0), 
  (48595680,8746408553941,1), (50257919,180611596733,0), (51192000,10023533160391,0), (56133000,17804736397891,1), (61398000,49526360081641,0), (65152080,22744264358566,1), 
  (66339000,2336762001016,1), (70178519,4731985943483,0), (71803919,35770173200483,1), (79995719,10119147136358,0), (80789519,7379861414108,1), (81878040,18120819449791,1), 
  (87933600,31297947177016,0), (92215919,20302198803608,0), (93992519,32495016912233,0), (100407719,49621974057608,0), (112266000,15187079192266,1), (112722840,43445991889666,1), 
  (121285080,20126607152941,1), (121953719,30240734343233,1), (122472000,54689906113516,1), (123314519,25544815962233,0), (127056719,12631040414483,0), (138623519,27686535494108,1), 
  (142365600,40420085923891,1), (147306600,48201289161391,1), (156929519,35191997063483,1), (158355000,40007606606641,1), (159035519,12218561097233,1), (160331519,23452201110983,1), 
  (167540519,37839872534108,1), (177832919,54675475241108,1), (178835040,8602065974791,1), (182935919,37065781312358,0), (189993600,41530607162641,1), (200199600,26062632765766,1), 
  (203439600,45583631955766,0), (211891680,36112824794566,0), (214488000,37389949401016,1), (223268519,26149181262233,0), (225374519,3175745295983,0), (226670519,14409385309733,1), 
  (228448080,50110680599191,1), (233085719,31536342455108,0), (234968040,5984408769166,1), (245174040,45487235690416,1), (248394719,33678061986983,1), (254631719,12155102740733,1), 
  (260086680,51633681155191,1), (268024680,33495167588941,1), (271301519,9600903891608,1), (275043719,51657929661983,0), (291101040,3366751563541,1), (291713519,49103730812858,0), 
  (295115519,37363934860358,1), (297156600,16543879290766,1), (300396600,36064878480766,1), (304916519,19248084992858,0), (305661600,12815700846391,1), (306541919,50286272249858,0), 
  (310510919,36589843638608,0), (315527519,21895960463483,0), (324157680,30877510383316,0), (326754000,32154634989766,1), (340714080,44875366187941,0), (341382719,42615113860733,0), 
  (366735600,17979246878266,0), (367249680,26646953283316,1), (367578000,25253538720391,0), (374657519,53436274557233,0), (376763519,30462838590983,0), (377622000,52786155418516,1), 
  (381866519,12853144662233,0), (388284840,10606292400916,1), (402618719,51181991988233,0), (421114680,21358756908316,1), (422868600,15361589672641,0), (432491519,18772147319108,0), 
  (439700519,33159818742233,1), (444417840,7988635195291,1), (452903519,3304172922233,1), (454397040,30733167804166,1), (461408519,28925484359108,1), (462720719,8691334115108,1), 
  (463514519,5952048392858,0), (463600919,3036237639233,1), (465555600,8690907673891,1), (478909919,5177957171108,0), (479844000,20018224309141,0), (487453680,3273125305816,1), 
  (489369719,26671201790108,1), (504010080,17270981110441,1), (506039519,24117002940983,1), (510530040,28115510598541,0), (514884600,53032434278266,0), (519242519,49232158439108,1), 
  (520867919,25299544377983,0), (522644519,37492362486608,1), (527747519,19882668557858,0), (529059719,54619319631983,1), (529853519,51880033909733,0), (533380680,16123442497066,0), 
  (535648680,18793981666441,0), (540918000,25181770341016,0), (541374840,53440683038416,1), (551124000,9713795944141,1), (555708719,17628385988858,1), (560143080,14653323904816,1), 
  (560811600,10911950151391,1), (562512600,54142955517016,1), (565660919,35637968291108,0), (571017600,50414777072641,1), (572378519,15074187139733,0), (591089519,5476110719108,0), 
  (595398719,45576503830733,0), (597051000,22564113135391,1), (597507840,50823025832791,1), (606070080,27503641096066,1), (607487040,18596757123541,1), (607618919,788754179858,0), 
  (611587919,42063126886733,0), (626896919,44204846418608,0), (631999919,26595152489858,1), (632091600,607521786391,0), (637356719,10727289719483,1), (638717519,6031371338483,0), 
  (642811680,48778055112691,1), (653640840,48205368627166,0), (659129519,45534198259733,1), (663620040,15979099917916,0), (663846840,32737394230291,1), (667229519,33288246368483,1), 
  (668854919,9355632307358,0), (672332519,15678552439733,1), (673826040,511125521041,1), (674438519,47675917791608,0), (675734519,3938756487233,1), (677046719,38675407561358,0), 
  (677840519,35936121839108,1), (677926919,33020311085483,0), (688224600,52960665898891,0), (693235919,35162030617358,1), (696676680,43489858737691,1), (698944680,46160397907066,1), 
  (703695719,1684473918233,1), (713233080,2516913224191,0), (713647919,19694056220483,0), (724107600,38278366392016,1), (733568519,24245430567233,0), (734313600,22810391995141,0), 
  (743385719,29632591760108,1), (744871680,4039913780191,0), (745200000,2646499217266,0), (750141000,10427702454766,1), (752809680,40872201532066,0), (755605919,39815643427358,0), 
  (757382519,52008461535983,1), (760347000,49930529376016,0), (760803840,23218640755291,1), (764677919,8509520887358,0), (785181600,43441912423891,1), (790446600,20192734789516,0), 
  (802013519,47199980117858,0), (807116519,29590286189108,1), (815293080,12749573209816,0), (816480000,47312872170391,0), (816936840,20600983549666,1), (821944919,30772827626108,0), 
  (822425519,31732005720983,1), (825913919,17076399014858,0), (830136719,5121801561983,1), (836373600,33043051980766,0), (838074600,21303256028266,0), (841222919,19218118546733,0), 
  (846325919,1608424617983,1), (851682719,40711363165733,1), (852034680,34023987226441,0), (852363000,32630572663516,0), (862863840,33451300740916,0), (873455519,20547470387858,1), 
  (883049040,40727858952916,1), (884001600,34153573219516,1), (886658519,45662625885983,0), (888764519,22689189919733,1), (890060519,33922829933483,0), (891372719,13688679689483,1), 
  (897269519,48310501356608,0), (897447600,38206598012641,0), (903592919,23871731356733,0), (908167680,31406330020816,0), (908496000,30012915457891,1), (912664919,47536410134858,0), 
  (927973919,49678129666733,1), (934691519,29114348515358,1), (939182040,38110201747291,1), (939794519,11504654586608,1), (943536600,8056324108891,0), (953580600,35588940807016,0), 
  (958505519,1906578165983,0), (962032680,26118133645816,1), (964300680,28788672815191,0), (964629000,27395258252266,1), (969570000,35176461489766,0), (969931919,14828915555483,1), 
  (970026840,8464572869041,1), (971708519,27021733664108,0), (976811519,9412039735358,1), (978123719,44148690809483,1), (978589080,40115989450441,0), (985109040,50960518938541,0), 
  (989463600,20906641300141,1), (991164600,9166845347641,0), (994312919,40635313865483,1), (995315040,35492544541666,1), (1004772719,7157757166358,1), (1018165680,23500476440191,0), 
  (1026159840,5846915663416,0), (1034722080,37498332244816,1), (1036270919,5786099754233,0), (1036751519,6745277849108,1), (1044462719,35105875008233,1), (1050537600,26070187332016,0), 
  (1060651919,31592498064233,0), (1060743600,10602212935141,0), (1066008719,15724635293858,0), (1074298680,20882819234566,1), (1081063919,16124523667358,0), (1082292840,3229258457791,1), 
  (1086420719,256660896983,1), (1090855080,34880675039191,1), (1092498840,42732085379041,0), (1103090519,52673263365983,0), (1103430600,3931530936391,1), (1104386519,8936102061608,0), 
  (1106670600,23452530126391,1), (1116876600,7984555729516,1), (1117390680,16652262134566,1), (1117719000,15258847571641,1), (1117918919,53855804802983,1), (1123021919,36246110874233,1), 
  (1138425840,611601252166,1), (1152759600,48273057540766,0), (1159563600,1313873730766,1), (1171255680,11364065759566,1), (1173523680,14034604928941,1), (1178793000,20422393603516,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 26873168050354, [
  (22680,12793874021554,1), (194519,43694398136702,0), (437519,36328696042952,0), (534600,57985893694354,1), (1043280,14443791290554,0), (1215000,32618415683479,0), 
  (1723680,68478581850304,1), (1895519,71536752051077,1), (2235600,34268332952479,0), (2744280,70128499119304,1), (3596519,19976837394827,0), (3936600,10550772210604,0), 
  (4445280,46410938377429,1), (5297519,47819191309202,0), (5540519,40453489215452,1), (6123600,36772671664354,1), (6998519,75661545223577,0), (7241519,68295843129827,0), 
  (8505000,67089901482229,0), (8527680,53010607453429,0), (8699519,24101630567327,0), (9039600,18800358555604,0), (10228680,29293046711554,0), (10400519,51943984481702,1), 
  (10740600,74485066384354,1), (11421000,49117588373479,0), (12344519,72420636302327,1), (12849840,35547018835954,0), (12950280,7225403238679,1), (13122000,25400027631604,1), 
  (13608000,75339487827229,0), (14142600,27049944900604,0), (15309000,51621927085354,0), (15746519,48703075560452,0), (16329600,53271844354354,1), (17612640,16779209901079,0), 
  (17952840,43796605180954,1), (18225000,33649613976604,0), (19148519,24985514818577,1), (19653840,20079044439079,0), (19926000,9932053234729,1), (20849519,52827868732952,0), 
  (21354840,75763752267829,0), (21432600,61521430699354,0), (22307519,8633656170452,0), (22550519,1267954076702,0), (23055840,52046191525954,0), (23133600,37803869957479,0), 
  (24008519,36476010084827,0), (25709519,64318363999202,0), (27653519,5392747249202,1), (27818640,33278382591079,0), (29111519,40600803257327,0), (29354519,33235101163577,1), 
  (29519640,9560821849204,0), (30812519,68443157171702,0), (31055519,61077455077952,1), (32513519,16883242515452,0), (35915519,72567950344202,0), (36323640,73495116022954,1), 
  (37859519,13642333594202,1), (39560519,41484687508577,1), (40166280,24755774221804,0), (40338000,42930398614729,0), (41018519,76692743516702,0), (41261519,69327041422952,1), 
  (42962519,17767126766702,1), (43568280,56722921308679,0), (44248680,31355443297804,0), (44420519,52975182774827,0), (44663519,45609480681077,0), (45269280,33005360566804,0), 
  (46364519,73451834595452,0), (46970280,9287799824929,1), (47628000,77401884413479,0), (47822519,29257622032952,0), (48671280,64972507653679,1), (48843000,3744863475979,0), 
  (49351680,39605029642804,1), (49766519,49734273853577,1), (50271840,69576562509079,1), (50372280,41254946911804,1), (52050600,31616680198729,0), (52731000,6249202187854,1), 
  (52753680,71572176729679,1), (52925519,33382415205452,1), (53265600,37361927831854,1), (53751600,7899119456854,0), (54869519,53859067026077,0), (56133000,38216349274729,1), 
  (56155680,24137055245929,0), (56327519,9664854463577,0), (57075840,54108588112204,0), (57834000,14498788532854,0), (58028519,37507208377952,1), (58271519,30141506284202,1), 
  (58368600,45611514176854,1), (58854600,16148705801854,1), (59972519,57983860198577,0), (60477840,6673466628454,1), (60555600,71833413630604,1), (61236000,46465935619729,1), 
  (61673519,6423945542327,1), (61770600,77578661263729,1), (63131519,41632001550452,1), (63471600,53861100521854,0), (64832519,69474355464827,0), (65075519,62108653371077,1), 
  (65172600,30143539779979,1), (65240640,67307926264204,0), (65580840,14923052973454,0), (66533519,17914440808577,0), (66776519,10548738714827,1), (67281840,70607760802204,1), 
  (67359600,56365439233729,0), (68234519,45756794722952,1), (68477519,38391092629202,0), (69060600,32647878491854,0), (70178519,66233446543577,0), (70761600,8930317749979,1), 
  (72044640,51839951867329,1), (73580519,42515885801702,0), (73745640,28122391125454,1), (74186280,26818170808054,1), (75281519,70358239716077,1), (76982519,18798325059827,0), 
  (77079600,22925151728104,1), (78848640,36371977470454,0), (79289280,35067757153054,0), (80141519,2446466411702,1), (80384519,74483032888577,1), (80990280,11350196411179,1), 
  (81842519,30288820326077,0), (82085519,22923118232327,0), (82250640,68339124557329,0), (82691280,67034904239929,1), (83371680,41667426229054,1), (83543519,58131174240452,1), 
  (83883600,7457177331229,0), (84392280,43317343498054,0), (85244519,6571259584202,0), (85487519,78607826061077,1), (86093280,19599782756179,0), (86265000,37774407149104,0), 
  (87188519,27047911404827,1), (87794280,75284490584929,1), (87966000,14056846407229,0), (88646519,62255967412952,1), (88986600,15706763676229,0), (89495280,51566929843054,1), 
  (90175680,26199451832179,1), (90590519,3330350662952,1), (91854000,16561185119104,1), (92388600,47673910763104,0), (92897280,4131808359304,0), (93555000,72245892947854,0), 
  (93577680,58166598919054,0), (93749519,66380760585452,0), (94770000,77991140580979,1), (95278680,34449038177179,1), (95693519,7455143835452,1), (95790600,238789279354,0), 
  (96299280,36098955446179,0), (96471000,54273579839104,1), (97151519,42663199843577,0), (97394519,35297497749827,0), (97899840,40703010301579,1), (98172000,30556019097229,1), 
  (98658000,1093210722229,1), (98852519,70505553757952,1), (99095519,63139851664202,0), (100553519,18945639101702,0), (100893600,8488375624354,1), (102060000,33060357809104,0), 
  (102254519,46787993016077,1), (103955519,74630346930452,1), (104198519,67264644836702,0), (104703840,25235035904704,1), (104781600,10992714336229,0), (105656519,23070432274202,1), 
  (105899519,15704730180452,0), (106482600,66677422164979,0), (107357519,50912786188577,1), (107697600,72422669798104,1), (108105840,57202182991579,1), (108183600,42959861423104,0), 
  (109058519,78755140102952,0), (109301519,71389438009202,1), (109466640,6467226969829,1), (111099600,24987548314354,1), (111167640,62151934798579,0), (112703519,47671877267327,1), 
  (112868640,38434374056704,0), (113208840,65451769336579,1), (114404519,75514231181702,0), (114909840,41734208594704,0), (115862519,31320018619202,1), (117563519,59162372533577,0), 
  (117806519,51796670439827,0), (119672640,22966399659829,1), (120113280,21662179342429,0), (120965519,35444811791702,1), (121208519,28079109697952,1), (121373640,78651107488579,1), 
  (121814280,77346887171179,0), (123006600,17769160262479,1), (124367519,11727251049827,0), (124610519,4361548956077,0), (124707600,73453868091229,1), (126068519,39569604964202,0), 
  (126311519,32203902870452,0), (126476640,7498425262954,1), (126917280,6194204945554,0), (128012519,60046256784827,1), (129298680,36511434763429,1), (130977000,26873168050354,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 82776618433627, [
  (486119,59834326694201,1), (1472580,5330680339102,1), (6439500,66251449148002,1), (21761460,115319618998702,1), (22326959,93579987543101,0), (23449619,43456471450451,1), 
  (39560519,8745816971951,1), (40289519,48260642321951,1), (45290459,77202132299351,0), (45684119,113673276233576,1), (58673160,98165332098952,0), (62524019,118477447105076,1), 
  (69123899,33994403885501,1), (69376619,10700760962951,1), (78586200,1506061190752,0), (81249480,69956483956477,1), (87577200,9365698601377,1), (91217459,44446421811851,1), 
  (99994619,30900115763576,0), (104212980,37200773468977,1), (104844899,78578565382376,1), (109180019,125236561967576,0), (114574619,64539710502326,0), (121269960,57451197137452,0), 
  (122472000,118261971461752,1), (131414519,69343881373826,1), (137144459,11690711324351,1), (145921619,124253890652951,1), (147199799,79197284358251,1), (154494659,119820951166976,0), 
  (160501619,31784000014826,1), (167184000,89180446489252,0), (170163299,62819429114501,1), (173735399,29444999651126,0), (178094700,69747124706377,0), (181145160,7541199750202,1), 
  (193126799,46441573870751,1), (202407660,565446590827,1), (210049200,44851051629502,1), (214812119,75120324921701,1), (219662399,122798774540501,1), (222806700,40665599733877,1), 
  (225371160,93919221480202,1), (241993980,92885481297727,0), (252831899,29081047312376,0), (266692500,31312024628002,0), (282014460,80380194478702,1), (298758899,122434822201751,0), 
  (303617160,43026552778327,0), (321722399,106056966958001,1), (321975119,82763324035451,0), (338839200,92676122047627,0), (347830200,100535759458252,1), (361049519,31674814313201,1), 
  (361778519,71189639663201,1), (364465980,2261348948977,1), (367173119,10492788197951,1), (384197580,5876608847227,1), (389742959,83753274396851,0), (390865619,33629758304201,0), 
  (398520119,70206968348576,0), (404486460,115865547506827,0), (405688500,50566836454252,0), (412128000,34041667168627,0), (426333899,101507562723626,0), (441398160,98711260607077,1), 
  (444447119,37451257861076,0), (452903519,92272878715076,0), (453020159,33018318375101,1), (458633459,34619708665601,1), (464361660,65955550119577,1), (468688799,102126281699501,1), 
  (472260899,68751852236126,0), (475983659,16640463131351,0), (483059700,5726175213877,0), (485624160,58979796960202,0), (495224399,52373996992376,0), (506023200,99079950103252,1), 
  (506669580,41361961875352,1), (514615799,69370571212001,0), (521332200,119279304903877,1), (525210480,25190346290227,0), (528160500,86052189482377,0), (529633080,8606251387852,1), 
  (537579299,52992715968251,1), (541151399,19618286504876,0), (542267460,45440769958702,0), (549909000,89726374997377,0), (565230960,12685059471202,1), (568450019,49898427846326,1), 
  (574320899,52010044653626,0), (599092200,57736697527627,1), (614377019,17142717358826,0), (620840700,61410883042627,1), (624718980,93431409805852,0), (642341459,29706352092476,0), 
  (643804200,28655172555127,1), (644450580,97046669704102,0), (646368660,81908794301452,0), (647682480,60675699318352,0), (662991480,80875054118977,0), (664739460,80926122986827,0), 
  (665698619,49799640782951,1), (667414080,64290959216602,1), (672381000,125211728025502,0), (683267519,94118637004451,1), (687702960,48170412499327,1), (688662119,33421785539201,1), 
  (689391119,72936610889201,0), (705502019,38225956410701,0), (705618659,105080881447601,0), (711231959,106682271738101,1), (724614660,31016125599577,1), (747822899,124436560064876,1), 
  (751545659,72325170960101,0), (767214299,15323648907626,1), (774509159,55947315716351,0), (784149660,11484016753327,0), (791791200,55769621792002,0), (803722500,71312119763002,0), 
  (805195080,119975667045352,0), (810162000,54786950477377,1), (820436159,23191605228851,0), (848434500,42230594790502,0), (862395660,86700833428327,0), (872846399,91316897238626,1), 
  (882308700,116151047897002,1), (897617700,10240917320752,0), (906621660,46969369781452,1), (907935480,25736274798352,0), (912902519,56449569943826,0), (918297119,121862203855451,0), 
  (926194500,106797472791127,0), (927020700,87069522924502,0), (927667080,29351534696602,1), (929572200,111454329620752,0), (935866019,40071714700076,1), (941260619,105484348611701,0), 
  (941736899,42183331507376,0), (949158000,74041762303627,1), (958100519,110288519483201,1), (963830459,52635349433726,1), (970906500,77715947818627,1), (972607619,39089043385451,0), 
  (981064019,93910664239451,0), (981793019,7316004212576,1), (984867660,122186186456452,1), (987187619,72728638124201,0), (1007831160,89430475968952,0), (1010880119,95865608230451,1), 
  (1018534619,6333332897951,1), (1026529200,29201101063252,0), (1027107659,1900393411976,0), (1033114619,39972927636701,1), (1041498119,116064963031076,0), (1045716480,81420982627102,1), 
  (1046348399,37633927273001,0), (1050139080,64836887724727,0), (1069311899,21256072029251,0), (1073034659,95254168301351,0), (1086939000,3616984755502,0), (1087425119,83309252543576,1), 
  (1088411580,52280532037852,0), (1095998159,78876313057601,0), (1107339660,31562054107702,0), (1108700460,36159985320577,1), (1111666799,21874791005126,1), (1141925159,46120602570101,0), 
  (1142561700,81211623377002,1), (1145612160,19005698420827,1), (1166874660,12029945261452,1), (1186447500,71858048271127,1), (1194335399,114245894579876,0), (1194588119,90952251657326,0), 
  (1208208960,104401048836202,0), (1216428959,124697912506226,0), (1217298899,97868039336126,1), (1217551619,74574396413576,1), (1233662519,39863741935076,0), (1239786119,18681715819826,1), 
  (1240515119,58196541169826,0), (1246481460,91844693149327,0), (1262355959,91942202018726,0), (1263225899,65112328848626,0), (1268084160,54491051448952,1), (1279589519,7108031447576,0), 
  (1280342700,10786845828877,1), (1285713119,112035490709201,1), (1289346660,47515298289577,0), (1303282019,30245001553826,1), (1303306200,104140620718252,0), (1325054700,107814806233252,0), 
  (1325633159,41207245996976,0), (1327619160,34958942602702,0), (1328932980,13725847619602,1), (1333355580,123251238094102,0), (1341301799,110315209321376,0), (1345989960,33976271288077,1), 
  (1347192000,94787045612377,0), (1348596659,24829390753226,1), (1348664580,17341107517852,0), (1354603619,62901924977951,0), (1362987119,12884474995451,0), (1367837399,60562924614251,1), 
  (1391904000,65705520639877,1), (1394523659,118183165642601,0), (1408914119,106238249884826,1), (1410192299,61181643590126,1), (1425778200,13516488369502,1), (1427127660,103200006118327,0), 
  (1434769200,21376125780127,1), (1441063019,58087355468201,0), (1441087200,33715843170127,1), (1451404980,49211200647727,1), (1466713980,69410555448352,0), (1469664000,4162913263627,0), 
  (1469897399,43821117031751,1), (1471136580,52826460545977,1), (1473041700,8819770093252,1), (1486990019,25331644980701,0), (1491990959,54273134958101,1), (1492627500,97516688153002,1), 
  (1514376000,101190873668002,0), (1528337160,19551626928952,1), (1532188019,79170594520076,0), (1537917959,21517424470601,1), (1539040619,97503393754826,1), (1555151519,62792739276326,1), 
  (1561275119,41610713161076,1), (1562004119,81125538511076,1), (1563559200,69201196198252,1), (1572550200,77060833608877,1), (1583844959,114871199359976,1), (1585307700,72875381713252,1), 
  (1587872160,19518082702,0), (1595513700,44305123121377,1), (1601078519,30037028788826,0), (1601195159,96891953825726,0), (1606808459,98493344116226,0), (1608271200,40119671225752,0), 
  (1608917580,108511168374727,1), (1612149480,72140197988977,0), (1620435899,6516002309876,0), (1629206460,92390621657452,1), (1643399399,116247632443001,0), (1652157000,30766096119877,1), 
  (1662790799,7134721285751,1), (1685754299,116866351418876,1), (1686031200,104686549226377,0), (1689081660,42480624270202,1), (1689326399,83491921955501,1), (1701340200,124885904027002,0), 
  (1711657980,14271776127727,0), (1717985700,79790476149502,1), (1730743200,75605024253877,0), (1731389580,17887036025977,0), (1731681299,84110640931376,0), (1733294700,99989830950127,1), 
  (1752880500,62577263633002,0), (1768189500,82776618433627,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 62289539323489, [
  (11761319,39158317166207,1), (12101400,24677664773239,1), (35064900,67260088406989,0), (42719400,81454229618239,1), (47215019,38000602107707,1), (47457900,24183729456364,0), 
  (48366839,61888353895607,1), (56021339,68985424501232,1), (76408920,13413166578289,0), (80651819,103031952616832,0), (81604260,2229084519139,0), (91854000,106509748481614,0), 
  (93384900,109348576723864,0), (103955400,68897873931364,1), (108462359,53685330341882,0), (119366460,114290009620264,1), (125388000,108641469322864,0), (131681819,66272766403082,1), 
  (139311900,68403938614489,1), (140220839,20943715786232,1), (157196819,47893173296207,1), (157536900,42147377033239,1), (168262920,57633375736414,1), (182041020,83182829916664,0), 
  (183708000,24620472262864,1), (185007359,124656036398132,0), (185238900,27459300505114,1), (208226819,11133987082457,0), (209111339,84817351236857,1), (215881319,18231057688082,0), 
  (217242000,26752193104114,1), (218772900,29591021346364,1), (223535819,25328128293707,1), (227968020,42238191807289,1), (229635000,109785319530364,0), (237153420,59271161260789,0), 
  (249050819,6948535186832,0), (252598500,26258257787239,1), (254129400,29097086029489,0), (260116920,101853584894539,1), (261552359,69517257077507,1), (263169000,111917040371614,1), 
  (269206859,76614327683132,1), (273895020,1293553697914,1), (275562000,68840681420989,0), (278001839,22581501310607,0), (283080420,18326523151414,0), (284504519,5790820128332,0), 
  (292159019,12887890733957,1), (293310839,36775642521857,0), (295317900,45422948081989,0), (295837920,126056415421414,0), (296858520,43875977331664,0), (298525500,111423105054739,0), 
  (317941319,70822170637457,1), (319822020,86458400965414,1), (332059500,113554825895989,0), (338097359,14378477756882,1), (361049519,76761526184582,1), (368704019,83858596790207,1), 
  (374934420,62546732309539,1), (377986500,72610187786614,1), (384280319,48257125634957,0), (387691920,44167139202664,1), (388712520,88096186489789,0), (402140819,22780461922457,0), 
  (409795319,29877532528082,0), (422296859,92446254418757,0), (433618920,3222501093289,1), (434639520,47151548380414,0), (438746339,45510498651857,1), (445249019,28719817469582,0), 
  (445516319,105033690479957,0), (452903519,35816888075207,1), (453170819,112130761085582,1), (460825319,119227831691207,0), (479545920,88387348360789,1), (498841859,37307475098132,0), 
  (502509420,4860286617664,0), (506496359,44404545703757,0), (515767500,75885758835364,1), (525472920,47442710251414,0), (533372159,13274488996007,0), (540874260,97220644932889,0), 
  (548436420,90025133885164,1), (555230819,38612388658082,0), (562885319,45709459263707,0), (594363420,49080495775789,1), (602262659,77148124446632,1), (605993519,51648814810832,1), 
  (609917159,84245195052257,0), (613915319,8950273049957,0), (614119439,25954126316357,1), (617571659,91342265657882,1), (631775819,109583094714332,1), (640290420,8135857666414,0), 
  (647526960,84809870181514,1), (667240859,67333543045007,1), (674884019,115522450261457,0), (678655260,100496215981639,0), (686462159,29106415731632,0), (690664439,96924832372607,0), 
  (693453960,43865232072139,0), (713399400,124088646443239,1), (715975319,61541385999332,1), (743785859,12194763724382,1), (747545760,102134001506014,1), (751429019,60383670940832,0), 
  (759083519,67480741546457,0), (759326400,83144008333864,0), (763007159,100077121787882,0), (770509260,18606939762889,1), (770661659,107174192393507,1), (774863939,48883123657607,0), 
  (778316159,114271262999132,0), (785307960,88085441230264,0), (808271460,4558379487139,0), (812676359,76068399175007,0), (820330859,83165469780632,1), (835628519,12341962225832,1), 
  (839399760,20244725287264,1), (843754439,112756759108232,0), (847206659,52035413072882,0), (859063439,841414942607,1), (869405400,101107655910739,0), (876974159,9574306885382,0), 
  (880131420,116593654613914,0), (884714400,3386452956364,0), (885326760,105409572554764,0), (896875859,28026690460007,0), (897107400,86419579382614,1), (900125460,48778588645264,0), 
  (912173519,83312668282082,0), (920070900,2892517639489,1), (923088960,91361012279014,0), (923751659,123006119129132,0), (925441319,53577762206207,1), (926058420,75649016504539,0), 
  (927953939,64715050393232,1), (929110500,85712471981614,0), (931253760,64464934445389,1), (931406159,3993704357882,0), (935608439,71812120998857,0), (943034400,45474941273239,1), 
  (946052460,7833950535889,1), (953519159,80545012941632,0), (964467000,85218536664739,1), (975037500,44767833872239,1), (976568400,47606662114489,0), (978269519,94551863123957,1), 
  (991979460,92998797803389,0), (994331819,117451397656832,1), (999531900,90189085748239,0), (1004498939,9576271072607,1), (1007186400,104383226959489,1), (1007951159,74964410414132,0), 
  (1009640819,5536053491207,0), (1010394000,44273898555364,0), (1011924900,47112726797614,0), (1017912420,119869225662664,0), (1019807939,23770412283857,0), (1020964500,3823195762864,1), 
  (1030149900,20856165216364,0), (1054814519,39413083803332,1), (1056321000,3329260445989,1), (1057851900,6168088688239,1), (1068422400,91826871272614,1), (1076076900,106021012483864,0), 
  (1078531319,69409688941832,1), (1081043939,80546977128857,0), (1084496159,19825631093507,0), (1086802920,121507011187039,0), (1088698439,87644047734482,0), (1103778900,91332935955739,0), 
  (1106609159,96376939677257,1), (1114263659,103474010282882,0), (1114349400,50882233163239,0), (1137312900,93464656796989,1), (1146508020,106111827257914,0), (1155076319,14270909621207,1), 
  (1161041159,90796337149757,1), (1165243439,32505268413857,1), (1167930900,24131736265114,0), (1170385319,28465050832457,0), (1171138500,90131893237864,1), (1178656920,39617734968289,1), 
  (1181709000,49681190445364,1), (1183239900,52520018687614,0), (1194102000,6604831494739,1), (1198463159,55432301567882,1), (1213857900,109296583532614,0), (1215559019,62342081144582,0), 
  (1223213519,69439151750207,0), (1227636000,8736552335989,1), (1231621319,85241615677457,1), (1239275819,92338686283082,0), (1240029000,91769678762239,0), (1241788439,103475974470107,0), 
  (1246930319,99435756888707,0), (1249442939,110573045075732,1), (1260304920,22875927385789,0), (1261325520,66804974672914,0), (1267353659,119305937018507,0), (1284449519,106231218332,1), 
  (1292104019,7203301823957,0), (1307252520,25860336563539,0), (1315820819,37199906962457,0), (1330216020,68442760197289,0), (1351553159,71264228303507,1), (1352158920,67096136543914,0), 
  (1353179520,111025183831039,0), (1359207659,78361298909132,0), (1365417000,12012123384739,0), (1376303519,85271078485832,1), (1383958019,92368149091457,1), (1392365819,108170613018707,1), 
  (1398085920,26151498434539,1), (1399106520,70080545721664,0), (1402532939,295486434482,1), (1426176839,78266209139357,0), (1435752659,23222519588507,0), (1444012920,111316345702039,0), 
  (1451249460,61880872840264,1), (1452848519,30132299165207,1), (1460503019,37229369770832,1), (1468910819,53031833698082,1), (1476565319,60128904303707,0), (1504643159,87096155039132,1), 
  (1505341260,120149642274139,0), (1521739019,94005934615832,1), (1537048019,108200075827082,0), (1543103460,106101081998389,1), (1551268260,79205004164764,1), (1553110319,4990124983082,0), 
  (1579266839,94098135874982,0), (1586921339,101195206480607,1), (1588842659,39054446324132,1), (1604757420,31064855007664,0), (1611993960,107738867522764,0), (1619206319,16229319824957,0), 
  (1643122260,123425213322889,0), (1655811839,38959356554357,1), (1657920960,66794229413389,0), (1663466339,46056427159982,1), (1670236319,105579618988082,0), (1673127900,78178658569489,0), 
  (1677866400,20908158407614,1), (1688436900,106566940991989,0), (1689049260,82480575213514,0), (1703847960,25849591304014,0), (1712012760,125062998847264,1), (1719054900,37234020460114,1), 
  (1732356839,109930062610607,0), (1734976260,41535937104139,1), (1740011339,117027133216232,1), (1746781319,50440839667457,0), (1747665839,124124203821857,0), (1749774960,111014438571514,1), 
  (1757939760,84118360737889,1), (1768189500,62289539323489,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 79678241033192, [
  (12888839,33954546220996,1), (22074239,543721523746,1), (30618000,67121885346317,1), (34587000,105195343894442,0), (45037739,43126145157496,1), (58815839,119119393488496,0), 
  (61236000,54565529659442,1), (68001239,85708568791246,0), (76258379,63948031768021,0), (76545000,111342094504442,1), (81779339,35592331745371,0), (91854000,42009173972567,0), 
  (95377500,113127194070692,1), (104742839,78174755379121,0), (109431000,102526360076942,0), (110686500,43794273538817,0), (140049000,89970004390067,0), (141304500,31237917851942,1), 
  (145148879,65585817292396,1), (154062000,36515226763817,1), (155358000,20637083858192,1), (156613500,88014482696942,1), (159855239,3819292572496,1), (170221500,110458210253192,1), 
  (171922500,18681562165067,1), (173633339,79812540903496,0), (184680000,23958871076942,1), (185530500,41125289721317,0), (185976000,8080728171317,0), (191075879,24641179183021,0), 
  (199989000,80735435921942,1), (200839500,97901854566317,1), (201285000,64857293016317,1), (216148500,28568934034442,0), (219560339,38867902794121,0), (227715419,79132123340671,0), 
  (231903000,52300937329442,0), (237002879,109806026450521,0), (243024419,107520405763171,0), (252822179,80289491777896,1), (262075500,72789143192567,1), (282929879,68861388341146,0), 
  (287420519,114180733562296,1), (321489000,10891249009442,1), (333347519,73236095452921,0), (334878419,25631129544421,1), (336798000,67667813854442,1), (352107000,124444378699442,0), 
  (357841919,68213553178171,0), (362580419,52979548141921,0), (365496419,82407694389421,0), (379274519,32291457343546,0), (388459919,124990118023171,0), (390603179,83565062826646,0), 
  (398034000,42555102480692,1), (413343000,99331667325692,1), (420710879,72136959389896,1), (426732419,69851338702546,0), (430920000,33739368053192,1), (432175500,101116766891942,0), 
  (434386919,84045479913796,1), (446229000,90515932898192,1), (452903519,18695237831671,1), (455829239,90257973025621,0), (459493679,85202848351021,0), (461538000,21183012366317,0), 
  (462793500,88560411205067,0), (472659419,28906700593171,0), (476847000,77959577211317,1), (478102500,19227490673192,1), (482457179,1675786607896,0), (491710500,41671218229442,1), 
  (493411500,76004055518192,0), (495622919,71489124226921,0), (500361419,56255119190671,0), (506169000,81281364430067,1), (507465000,65403221524442,0), (521478000,11948443898192,1), 
  (522328500,29114862542567,0), (526240919,2156203695046,0), (537637500,85891427387567,1), (538083000,52846865837567,1), (540019019,78149452026046,1), (541549919,30544486117546,1), 
  (544757519,62915446989796,0), (546288419,15310481081296,1), (547683239,8368696806871,0), (551347679,3313572132271,1), (552096000,125501573588192,1), (552946500,16558506855692,0), 
  (557199000,102390600077567,0), (567405000,56168653056317,1), (568701000,40290510150692,0), (572167919,87321050962546,0), (585946019,37204813916671,0), (587817000,89834244390692,1), 
  (592215419,100475328348796,1), (593610239,93533544074371,0), (597274679,88478419399771,1), (598023000,43612297369442,1), (618435000,77277888703817,0), (636611519,107135656147921,0), 
  (638142419,59530690239421,0), (639537239,52588905964996,1), (643201679,47533781290396,0), (665052239,57866214876871,1), (673596000,55657386675692,1), (682538519,66191018038546,0), 
  (688905000,112433951520692,0), (705502019,108773441672296,0), (707032919,61168475763796,0), (709317000,19990057478192,0), (710979239,16921576767496,1), (723727019,40480384965421,1), 
  (724626000,76766622323192,0), (728465519,25246379929171,0), (751429019,67828803562921,0), (753664500,32329774868192,1), (768973500,89106339713192,1), (770553000,120986831481317,0), 
  (777073500,84450060585692,1), (785862000,51653910949442,0), (799591500,76549984026317,0), (800281739,98446900647496,0), (802833239,61141785925621,1), (807691500,71893704898817,0), 
  (812349000,81827292938192,1), (823000500,2560784366942,1), (827658000,12494372406317,1), (838309500,59337349211942,1), (844263000,53392794345692,1), (853618500,116113914056942,0), 
  (871723739,62779571449996,1), (873585000,56714581564442,0), (874881000,40836438658817,0), (878688000,33603608053817,0), (909306000,21047252366942,0), (919512000,100934790722567,1), 
  (931428839,97828181671621,0), (939924000,8490896680067,0), (948871379,42656819951146,1), (955233000,65267461525067,0), (963577739,106999780608121,1), (979776000,56203315183817,0), 
  (994798379,1712181841771,0), (1030806000,77312550831317,0), (1031437919,56203125999421,0), (1046246339,58521329086621,1), (1046746919,84591408421921,1), (1076733000,121532759989442,1), 
  (1077364919,15258487890046,0), (1086652379,45932390999896,0), (1092042000,52199839457567,0), (1092173339,17576690977246,0), (1098562500,15663068561942,1), (1107351000,108976404302567,0), 
  (1109615879,88514814633646,0), (1115136839,60159114610996,1), (1122660000,39643483770692,0), (1129180500,3106712875067,0), (1138100339,102741538244746,1), (1138600919,2702132203171,1), 
  (1144489500,59883277720067,1), (1150443000,53938722853817,0), (1159798500,116659842565067,0), (1161564419,45284555836921,1), (1165752000,110715287698817,1), (1166302919,30050550800671,0), 
  (1169218919,59478697048171,1), (1184027339,61796900135371,1), (1184868000,34149536561942,1), (1196370000,98158932011942,0), (1201469879,6625538414896,1), (1212229919,115215398068171,1), 
  (1217289179,103218489119146,1), (1224433379,49207962048646,1), (1225692000,101480719230692,0), (1230454919,46922341361296,0), (1246104000,9036825188192,0), (1247396879,91790385682396,1), 
  (1249951500,44657938215692,1), (1251887519,11000245526671,1), (1259551739,67328975684371,0), (1263216179,62273851009771,0), (1265260500,101434503060692,0), (1271619000,19591443011942,1), 
  (1280569500,32101582528817,0), (1284036419,20171844463171,0), (1293323879,50845747573021,1), (1295433000,121922708923817,0), (1295878500,88878147373817,0), (1326051000,109366353236942,0), 
  (1343741519,55220454684796,0), (1345272419,7615488776296,1), (1350010919,118490969116921,0), (1351405739,111549184842496,0), (1355070179,106494060167896,1), (1367604000,65302123652567,0), 
  (1372974419,34963907373796,1), (1389668519,14275816575421,1), (1395937919,77546331007546,0), (1397332739,70604546733121,0), (1398222000,52745767965692,0), (1400997179,65549422058521,0), 
  (1413531000,109522332810692,0), (1417370519,41624235172921,1), (1421817419,23447415511921,1), (1423960679,108131845692271,1), (1428840000,40189412278817,1), (1435360500,3652641383192,1), 
  (1443259739,29659908623746,0), (1446924179,24604783949146,1), (1450669500,60429206228192,0), (1458559019,15913602099796,0), (1463297519,679597063546,1), (1464828419,79184116531921,0), 
  (1465978500,117205771073192,1), (1466223239,72242332257496,0), (1469887679,67187207582896,1), (1481287500,47872850541317,1), (1489186739,114824755891246,0), (1504486019,101078449367296,1), 
  (1506357000,91472029915067,1), (1509224519,85844444331046,0), (1510755419,38239478422546,0), (1512150239,31297694148121,0), (1516563000,45250082893817,1), (1531872000,102026647738817,1), 
  (1542078000,55804700717567,0), (1552284000,9582753696317,1), (1556682419,123404325690046,1), (1558077239,116462541415621,1), (1561741679,111407416741021,0), (1562490000,89470292051942,0), 
  (1567593000,66359318541317,0), (1571440500,101980431568817,1), (1577799000,20137371520067,1), (1588005000,100024909875692,0), (1600762500,105302218787567,0), (1604004239,75517903306246,0), 
  (1616071500,35969298255692,0), (1616922000,53135716900067,0), (1618623000,87468554188817,0), (1624042019,46537591746046,0), (1629519239,80795212218121,1), (1631380500,92745863100692,1), 
  (1632231000,109912281745067,1), (1632676500,76867720195067,1), (1642267019,104354020416046,1), (1647005519,89120015379796,1), (1662849000,97355926058192,1), (1692932519,48175377270421,0), 
  (1708776000,15466649839442,1), (1721373239,125015421376246,1), (1735020000,40735340786942,0), (1735151339,74899184330371,0), (1752593879,19727822609896,1), (1768189500,79678241033192,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 200085733948808, [
  (70200,131440664080433,0), (1431000,230023220903183,0), (2136960,111396569935358,1), (2905200,217717587938558,1), (4833000,66001536308,1), (5103000,212460113466308,1), 
  (5994119,66582072282079,0), (7352399,8589007977904,0), (8575200,152064629942933,1), (8870159,2312556821929,0), (10641960,132020535797858,1), (17065080,235115048919458,1), 
  (18441000,33064346916308,0), (24251519,72838008593704,1), (24362399,29212973840404,1), (26063399,31275370426654,0), (26365799,42228987851404,1), (26669160,181472222832608,1), 
  (27386399,138749148087904,1), (35174160,202096188695108,1), (41261519,93461974456204,0), (41715119,109892400593329,0), (42580080,58780140795083,1), (42890159,43560488546929,0), 
  (43073399,51899336289154,1), (43679160,222720154557608,0), (44591159,45622885133179,0), (45076799,64915350300154,1), (47683080,71154520312583,0), (48741480,227232110856458,1), 
  (52377959,208575130964554,1), (55208160,144807394632608,1), (59972519,116148336904954,1), (60083399,72523302151654,0), (61009200,93941056309808,0), (62086799,85539316162654,0), 
  (63713160,165431360495108,1), (65751480,30273236869583,1), (65842200,132128129609183,1), (71512200,66475171613558,1), (73313399,194433855916654,1), (74347200,152752095471683,0), 
  (74617200,126939401689808,0), (76982519,136772302767454,0), (77436119,153202728904579,1), (78019200,135188988034808,0), (78611159,86870816858179,1), (78656519,112334540043079,0), 
  (78681960,58805456985983,0), (78794399,95209664600404,1), (79110119,128764966180204,1), (79359480,63271582249583,0), (80017200,87099137476058,0), (80797799,108225678611404,0), 
  (81648000,159869000516933,0), (82852200,173376061334183,0), (83122200,147563367552308,0), (86397959,11616256977679,0), (87955200,185750440851683,1), (89883119,221229079797079,0), 
  (91627200,168187333414808,1), (93625200,120097482856058,1), (95666519,132958505905579,0), (95691960,100053388710983,0), (95804399,115833630462904,1), (97367519,135020902491829,1), 
  (98658000,201116932241933,1), (103491000,1097199829433,1), (104965200,226998372576683,0), (106353119,188263470870829,0), (107163000,221740898104433,1), (109034399,237744184227904,1), 
  (109299960,133051734090983,1), (111719160,149505075745733,1), (112703519,180082631078704,0), (114332159,130181145169429,0), (114377519,155644868354329,1), (117804960,153675699953483,1), 
  (120224160,170129041608233,0), (120771000,16532437772558,0), (122118959,54926585288929,0), (124228080,18563407363208,0), (125037119,184449674008954,0), (125604000,54719511071933,1), 
  (126044399,20161344378529,1), (131525399,159143958774154,1), (133528799,172159972785154,0), (133791480,195264963769583,1), (133832160,203127386988233,1), (140373119,229511402595829,1), 
  (141238080,59811339088208,0), (142074119,231573799182079,0), (142296480,215888929632083,1), (142337160,223751352850733,0), (142614119,46956568258954,1), (143734799,184534352302654,0), 
  (143748119,207136036457704,0), (149743080,80435304950708,0), (150538799,192783938647654,0), (151035959,89987327255179,1), (155904480,10680469300208,1), (159667200,94972254602933,1), 
  (160259159,185865852998179,1), (161765399,63471672689779,1), (165434519,5810119540579,0), (168045959,110611293117679,1), (168172200,115596220465433,1), (172236960,47462275761608,1), 
  (173005200,153783293764808,1), (175203000,148525819292558,0), (175640519,18184499058079,1), (176094119,34614925195204,1), (177452399,214828666602904,1), (178675200,88130335769183,0), 
  (179455799,227844680613904,1), (179469119,12239559057079,1), (180476399,86158035138529,0), (180741960,68086241624108,1), (181510200,174407259627308,1), (182444519,26434085403079,0), 
  (185182200,156844152190433,1), (186756959,133297655566429,0), (190015200,195031225489808,1), (192283200,121128681149183,0), (192989160,2502030181358,1), (194349960,101084587004108,0), 
  (195118200,207405605007308,1), (195980159,229176181309429,1), (196465799,10261840764529,0), (196479119,32863524919579,1), (197046000,227960824316933,0), (197046119,112953259018954,1), 
  (203766959,153921621428929,0), (205551000,10377984467558,0), (205821000,222772096397558,0), (209293200,162376612874183,1), (210654000,22752363985058,0), (211815119,77925253506454,1), 
  (212128200,10446731020433,1), (213035519,37057064644954,0), (214056119,133577224881454,1), (218165519,69744413714329,1), (226288080,27844192001333,1), (227387160,191784205763858,1), 
  (230183399,40556155064779,0), (231066119,154201190743954,0), (231701159,34279703908804,0), (231746519,59743427093704,1), (232186799,53572169075779,1), (232200119,76173853230829,0), 
  (233207399,150092329312279,1), (234793080,48468157863833,1), (239487959,197231949740179,1), (239896080,60842537381333,0), (240954480,216920127925208,0), (240995160,224782551143858,0), 
  (242406119,88548232748329,0), (243413399,162466708829779,0), (247082519,104805155680579,0), (247536119,121235581817704,1), (248401080,81466503243833,1), (248711159,54903669771304,0), 
  (248756519,80367392956204,0), (249210119,96797819093329,1), (249459480,237544093787708,1), (249777119,176887553192704,1), (253222200,83629073378558,0), (256906080,102090469106333,1), 
  (257964480,19961253938333,1), (259983119,189261932710204,0), (263067480,32335633455833,1), (264092519,125429121543079,1), (264431160,175743343426358,0), (264546119,141859547680204,0), 
  (265904399,83866483376029,1), (267467519,103053755404954,1), (269534160,188117722943858,0), (270232200,124877005103558,1), (271572480,52959599318333,0), (275335200,137251384621058,0), 
  (277333200,89161534062308,1), (278039160,208741688806358,0), (278127119,131858561059579,0), (280735200,97411120407308,0), (282366000,170180983448183,1), (284432159,98213998082554,0), 
  (284477519,123677721267454,1), (284931119,140108147404579,0), (285414959,14709851857054,0), (293463119,176920289646454,1), (299376000,211428915173183,1), (301442159,118837963945054,0), 
  (301512960,122739751159733,1), (301625399,127176811687279,1), (303628799,140192825698279,1), (304209000,11409182760683,1), (309312000,23783562278183,1), (310017960,143363717022233,1), 
  (312437160,159817058676983,0), (312714000,32033148623183,1), (314855399,10880559740404,0), (319843080,16501010776958,0), (320153159,141524326393804,1), (320198519,166988049578704,1), 
  (320942160,180441024539483,0), (321135959,58020180168304,1), (326322000,65031494003183,1), (328348080,37124976639458,1), (329447160,201064990401983,0), (331425119,37675783620829,1), 
  (333451080,49499356156958,1), (334550160,213439369919483,1), (337163159,162148292256304,0), (338145959,78644146030804,1), (341956080,70123322019458,1), (343055160,234063335781983,0), 
  (346194119,2647778108329,1), (347868119,216416821095829,1), (348117480,368486368958,0), (348435119,58299749483329,1), (350576399,54190888051654,1), (351519480,8618072713958,1), 
  (352544519,232673744028079,0), (354218519,208235981303704,1), (354356399,191111105861029,1), (354584160,156150575856983,0), (356359799,204127119872029,0), (356622480,20992452231458,0), 
  (356856959,101330508479554,1), (360385200,105284237534183,1), (363089160,176774541719483,1), (364905119,25334140557079,1), (365127480,41616418093958,0), (365218200,143471310833558,1), 
  (365445119,78923715345829,1), (366565799,216501499389529,1), (367146119,80986111932079,0), (367416000,138213836361308,0), (367586399,74814853914154,0), (368890200,125908203396683,1), 
  (371594160,197398507581983,1), (372884159,205458620567554,0), (372954960,57774258692858,1), (373866959,121954474342054,0), (375921000,158837802223808,0), (376697160,209772887099483,0), 
  (381459960,78398224555358,0), (381915119,45958106419579,1), (382498200,158906548776683,1), (383090159,217833000085054,0), (383135519,5089917558079,0), (383273399,226171847827279,1), 
  (383589119,21520343695204,0), (384426000,179461768086308,1), (385202160,230396852961983,1), (387898200,119066284562933,0), (388265519,37777266627454,0), (390876959,142578440204554,0), 
  (392577959,144640836790804,1), (392931000,200085733948808,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1250956114967906, [
  (12150000,1180098060826031,0), (12843479,1318465831612603,1), (32840640,443142870754931,1), (61236000,1065340422205406,1), (74079479,1225657985231353,0), (116931719,939293237136928,1), 
  (122472000,879724729442906,0), (135315479,1132850138850103,1), (153090000,786916883061656,0), (179881679,326865552943603,1), (183708000,694109036680406,1), (196551479,1040042292468853,1), 
  (225309719,94447206983803,1), (239403719,753677544374428,0), (239743800,1490694986715281,1), (241117679,234057706562353,0), (283289519,1187399546462803,1), (286545719,1639360602553,1), 
  (302353679,141249860181103,1), (326154719,264889553433178,0), (331597800,1212271447571531,1), (361875719,568061851611928,0), (362215800,1119463601190281,1), (363589679,48442013799853,1), 
  (405761519,1001783853700303,0), (411301800,1004705962569656,1), (423111719,475254005230678,0), (452903519,249745669928428,0), (466997519,908976007319053,0), (470253719,1867077072865678,0), 
  (502038000,1839033770132906,0), (503155800,726282423425906,0), (509862719,2130327265696303,0), (522728640,1102078580061806,1), (531489719,1774269226484428,1), (532656000,1746225923751656,0), 
  (533773800,633474577044656,1), (564391800,540666730663406,1), (575375519,64129977165928,1), (583964640,916462887299306,1), (595009800,447858884282156,0), (600634440,913575532078556,0), 
  (614582640,823655040918056,1), (615120599,79438852397578,1), (624510000,1467802384607906,1), (641315999,587613371249578,0), (642978000,1445852592368531,1), (661870440,727959839316056,0), 
  (673596000,1353044745987281,1), (676356599,2130492257423203,0), (688807800,844133656925906,0), (692488440,635151992934806,1), (697847519,2022375535810303,1), (704214000,1260236899606031,1), 
  (719425800,751325810544656,0), (723106440,542344146553556,0), (737592599,2037684411041953,0), (753724440,449536300172306,0), (759083519,1929567689429053,0), (763787999,401997678487078,1), 
  (780661800,565710117782156,1), (791742719,307905253660678,0), (796068000,981813360462281,1), (798828599,1944876564660703,1), (820319519,1836759843047803,0), (825023999,309189832105828,0), 
  (826686000,889005514081031,0), (835628519,741627255749053,0), (886259999,216381985724578,1), (958939679,98970730162978,0), (982536599,1666453025516953,1), (1038546479,835865030430103,0), 
  (1065613320,1960178945609231,1), (1081411679,2057216288807353,0), (1083112679,29880444523603,0), (1084897800,1106794593589031,0), (1122426720,25238468389481,0), (1146133800,921178900826531,0), 
  (1157467320,1681755406465481,0), (1165706640,1296975057462431,1), (1168149719,60712291394428,1), (1176751800,828371054445281,1), (1183662720,1983484027033856,0), (1196324640,1204167211081181,0), 
  (1205584679,1988126003167978,1), (1207369800,735563208064031,1), (1218703320,1496139713702981,0), (1226942640,1111359364699931,0), (1229385719,2111765696420053,0), (1243612440,1108472009479181,1), 
  (1257560640,1018551518318681,0), (1266820679,1895318156786728,1), (1283490479,464633644905103,1), (1304848440,922856316716681,0), (1328056679,1802510310405478,1), (1331785800,1039030134326531,0), 
  (1335466440,830048470335431,1), (1341651719,1226997560918803,0), (1347192000,1455133377006656,0), (1351857719,1926150003657553,0), (1366084440,737240623954181,1), (1377810000,1362325530625406,1), 
  (1383094440,209267097874181,1), (1389292679,1709702464024228,1), (1413712440,116459251492931,0), (1423639800,760606595182781,0), (1474948440,2074704810137306,1), (1489638719,645401723596303,0), 
  (1511265719,289343684384428,1), (1544546999,290628262829578,1), (1550874719,552593877215053,0), (1579587599,1833507149003203,1), (1586595719,855766175393803,0), (1649545679,243338491200478,0), 
  (1673346719,366978184452553,1), (1691717519,1196680331100928,0), (1694973719,10920145240678,0), (1702059599,1647891456240703,0), (1708591320,11214171602981,0), (1728254999,12204723685828,0), 
  (1734582719,274170338071303,1), (1738859519,444642147329053,0), (1739209320,2062267576628606,0), (1752953519,1103872484719678,0), (1756209719,2061973550266303,1), (1765404720,220134945790106,1), 
  (1796022720,127327099408856,0), (1800095519,351834300947803,1), (1800445320,1876651883866106,0), (1817445719,1969165703885053,1), (1819729800,1023267531845906,1), (1831063320,1783844037484856,0), 
  (1850726999,1970450282330203,1), (1857258720,2085572658053231,0), (1861331519,259026454566553,0), (1861681320,1691036191103606,0), (1862170679,1945846873149853,0), (1877806800,813197708132156,1), 
  (1878681719,1876357857503803,1), (1901076599,274335329798203,0), (1917208440,1210560640498556,0), (1923406679,1853039026768603,0), (1927271999,782509848650203,1), (1936661519,825448945575928,0), 
  (1939042800,627582015369656,0), (1947826440,1117752794117306,1), (1949112720,1807149118909481,1), (1959552000,1742837700788531,0), (1978444440,1024944947736056,0), (1988507999,689702002268953,1), 
  (2000278800,441966322607156,0), (2009062440,932137101354806,0), (2023548599,88719637035703,0), (2026072440,404163575274806,0), (2035999800,1048310918964656,1), (2045039519,2124464166829678,0), 
  (2045878679,1667423334006103,1), (2078865000,1347152184312281,0), (2084784599,2139773042061328,0), (2087308440,218547882512306,0), (2106275519,2031656320448428,0), (2109483000,1254344337931031,0), 
  (2110979999,504086309506453,0), (2127853800,769887379820906,1), (2140101000,1161536491549781,0), (2146020599,2046965195680078,1), (2148544440,32932189749806,0), (2183659679,386675053944853,0), 
  (2244895679,293867207563603,0), (2263266479,1123569354211978,0), (2367354719,744396759736303,1), (2367367679,108251514801103,1), (2369068679,224776921924228,0), (2382187320,113302802622356,0), 
  (2385738479,937953661449478,1), (2408382720,415031423190731,1), (2439000720,322223576809481,1), (2443423320,2071548361266731,0), (2446974479,845145815068228,1), (2454105719,255608768795053,0), 
  (2469618720,229415730428231,1), (2474041320,1978740514885481,0), (2489826719,558781066973803,0), (2491540679,39161229161728,1), (2500236720,136607884046981,0), (2504659320,1885932668504231,0), 
  (2520784800,1008094185532781,0), (2533712519,992503069062178,1), (2552776679,2090214634187353,0), (2582020800,822478492770281,0), (2592090720,2002045596310106,1), (2594948519,899695222680928,0), 
  (2612298719,373165374211303,1), (2614012679,1997406787806103,0), (2617741800,1428823089127781,0), (2627607719,1421894038319428,1), (2637813719,2121046481058178,0), (2643256800,636862800007781,0), 
  (2648359800,1336015242746531,1), (2652040440,1127033578755431,0), (2656184519,806887376299678,0), (2673874800,544054953626531,0), (2699668440,506252206294181,0), (2709595800,1150399549984031,0), 
  (2721843000,1542048661712906,0), (2740213800,1057591703602781,0), (2760904440,320636513531681,0), (2783079000,1356432968950406,0), (2803769640,619477778879306,1), (2811315719,1143470499175678,0), 
  (2813697000,1263625122569156,0), (2830502999,485524740230203,0), (2834387640,526669932498056,0), (2858457719,391432315403803,1), (2865005640,433862086116806,0), (2865543599,2028403626403828,0), 
  (2872551719,1050662652794428,1), (2891738999,392716893848953,1), (2895623640,341054239735556,0), (2916437519,1484384654882803,1), (2926779599,1935595780022578,0), (2977673519,1391576808501553,1), 
  (2980929719,205816622641303,0), (3014210999,207101201086453,0), (3025165320,308199280022981,0), (3042165719,113008776260053,0), (3049251599,1749980087260078,1), (3051360720,609927900591356,0), 
  (3055783320,215391433641731,1), (3075446999,114293354705203,0), (3103401719,20200929878803,1), (3112596720,424312207828856,1), (3117019320,29775740879231,1), (3133144800,1295798509314656,1), 
  (3136682999,21485508323953,0), (3143214720,331504361447606,1), (3147287519,453922931967178,1), (3148126679,2140743350550478,1), (3161381519,1113153269357803,0), (3173832720,238696515066356,0), 
  (3208523519,361115085585928,1), (3232959599,1471556548116328,0), (3255616800,924567123789656,1), (3270598679,1955127657787978,1), (3288969479,640968553029478,0), (3304702800,809809485169031,0), 
  (3312028440,793956530076056,1), (3335320800,717001638787781,1), (3342646440,701148683694806,1), (3350205479,548160706648228,0), (3393070679,1769511965025478,0), (3403882440,515532990932306,0), 
  (3411441479,455352860266978,0), (3426057000,1551329446351031,0), (3427174800,438578099644031,0), (3446747640,814374256279931,1), (3456675000,1458521599969781,0), (3457792800,345770253262781,1), 
  (3472677479,362545013885728,0), (3536379000,1250956114967906,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (452903519,1760481159224288,1), (454847519,19081870219913,0), (456985919,33017778581288,0), (457160879,755274955647713,0), (478933679,117581931179213,0), (479076239,1261903659153638,1), 
  (479341919,373607843396288,1), (482478239,1966212093358013,1), (485199839,814569839596013,1), (485465519,2070135275245538,1), (487603919,2084071183606913,1), (489547919,342671894602538,1), 
  (509694239,1169095812772388,0), (509959919,280799997015038,1), (514139519,1574865466461788,0), (515817839,721761993214763,0), (516083519,1977327428864288,1), (518396879,569659262885213,1), 
  (543714239,1780596400595513,1), (546435839,628954146833513,0), (550783919,157056201840038,1), (570787679,1983019643442338,0), (570930239,983480120009888,1), (571195919,95184304252538,0), 
  (574332239,1687788554214263,1), (575375519,1389249773699288,0), (577053839,536146300452263,0), (579457919,1805647644463163,1), (604950239,1594980707833013,0), (605993519,1296441927318038,0), 
  (610075919,1712839798081913,0), (612019919,2115301760484413,1), (632023679,1797403950679838,0), (635568239,1502172861451763,0), (636611519,1203634080936788,0), (1095881519,1955377636624913,1), 
  (1097825519,213978347620538,1), (1099963919,227914255981913,1), (1100138879,950171433048338,1), (1121911679,312478408579838,0), (1122054239,1456800136554263,0), (1122319919,568504320796913,0), 
  (1125456239,17247319351763,0), (1126499519,1862569790243663,0), (1128177839,1009466316996638,1), (1130756879,857363586667088,1), (1132525919,537568372003163,1), (1152529679,219670562198588,1), 
  (1157117519,1769761943862413,0), (1159061519,28362654858038,0), (1183290239,1271184443791763,1), (1186692239,1975492877996138,1), (1189679519,2079416059883663,1), (1191817919,2093351968245038,0), 
  (1191992879,671747893904588,0), (1193761919,351952679240663,1), (1213765679,34054869436088,1), (1214173919,290080781653163,0), (1217310239,1882685031614888,0), (1222435919,2000544121863788,1), 
  (1244383679,2085108274461713,1), (1244526239,1085568751029263,0), (1247928239,1789877185233638,1), (1248971519,1491338404718663,0), (1250649839,638234931471638,1), (1253053919,1907736275482538,1), 
  (1254997919,166336986478163,1), (1275001679,1992300428080463,1), (1279589519,1398530558337413,1), (1283671919,1814928429101288,1), (1283846879,393324354760838,0), (1285615919,73529140096913,1), 
  (1740537839,1297170640778513,1), (1743116879,1145067910448963,0), (1744885919,825272695785038,0), (1773559919,330002887001288,1), (1773734879,1052260064067713,0), (1795507679,414567039599213,1), 
  (1795650239,1558888767573638,1), (1799052239,119335950371138,0), (1800095519,1964658421263038,0), (1801773839,1111554948016013,1), (1802039519,223259132258663,1), (1804352879,959452217686463,1), 
  (1826533919,577785105435038,1), (1829670239,26528103989888,0), (1830713519,1871850574881788,1), (1832391839,1018747101634763,0), (1832657519,130451285877413,0), (1834795919,144387194238788,1), 
  (1834970879,866644371305213,1), (1856743679,228951346836713,0), (1856886239,1373273074811138,1), (1860288239,2077581509015513,0), (1865413919,51579347857538,0), (1867357919,454041310260038,0), 
  (1887361679,136143500455463,0), (1890906239,1984773662634263,0), (1896031919,2102632752883163,1), (1917979679,43335654074213,0), (1918387919,299361566291288,0), (1924511519,1995888998140538,1), 
  (1926824879,588220832161463,0), (2383515839,1492067118179138,1), (2386094879,1339964387849588,1), (2387863919,1020169173185663,0), (2408010239,1846593091355513,1), (2408275919,958297275598163,1), 
  (2412455519,108501493638038,0), (2414133839,1399259271797888,1), (2414399519,510963456040538,1), (2438485679,609463516999838,0), (2438628239,1753785244974263,0), (2438893919,865489429216913,1), 
  (2444751839,1306451425416638,0), (2445017519,418155609659288,0), (2447330879,1154348695087088,1), (2469103679,516655670618588,1), (2475369839,1213643579035388,1), (2477948879,1061540848705838,0), 
  (2479717919,741745634041913,1), (2499864239,1568169552211763,1), (2500129919,679873736454413,1), (2508391919,246475825258163,0), (2508566879,968733002324588,1), (2510335919,648937787660663,0), 
  (2530339679,331039977856088,1), (2530747919,587065890073163,0), (2533884239,35808888628013,1), (2536871519,139732070515538,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [139785, 140385, 141045, 141099, 147819, 147863, 147945, 148913, 149753, 149835, 150495, 151095, 157313, 157395, 158685, 159203, 159285, 159999, 167813, 168653, 169995, 176169, 176213, 176295, 177263, 177585, 178103, 178845, 186713, 187035, 188295, 188895, 195069, 196163, 196485, 338235, 338835, 339495, 339549, 346269]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(7,0,42),(18,0,99),(8,0,78),(16,0,195),(19,0,68),(13,0,34),(3,0,171),(4,0,168),(9,0,198),(10,0,192),(20,0,74),(21,0,63),(11,0,82),(12,0,87),(17,0,93),(22,0,33),(23,0,28),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,16,2),(7,22,73),(18,64,175),(8,148,220),(16,16,217),(19,124,190),(13,96,6),(3,168,155),(4,27,24),(9,174,116),(10,88,28),(20,140,215),(21,239,43),(11,209,30),(12,202,38),(17,81,181),(22,134,176),(23,158,188),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,27,2),(7,93,59),(18,16,119),(8,156,230),(16,224,157),(19,128,202),(13,84,119),(3,15,11),(4,47,40),(9,142,84),(10,108,46),(20,104,184),(21,112,168),(11,22,110),(12,169,255),(17,69,169),(22,46,92),(23,246,13),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,28,8),(7,58,36),(18,36,133),(8,161,235),(16,46,248),(19,2,70),(14,0,26),(3,65,57),(4,72,69),(9,131,72),(10,13,207),(20,223,20),(21,190,257),(11,59,146),(12,69,150),(17,217,59),(22,208,259),(23,77,112),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,7,14),(7,76,105),(18,81,14),(8,219,82),(16,112,66),(19,101,168),(14,53,20),(3,139,16),(4,175,64),(9,151,107),(10,38,246),(20,84,161),(21,229,40),(11,253,111),(12,29,142),(17,131,241),(22,222,27),(23,73,110),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,14),(7,53,89),(18,124,54),(8,36,150),(16,220,167),(19,118,184),(15,0,19),(5,0,19),(6,0,28),(9,54,9),(10,174,140),(20,127,212),(21,29,106),(11,54,175),(12,47,154),(17,80,187),(22,173,221),(23,103,137),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,13,17),(7,31,84),(18,127,58),(8,57,175),(16,60,15),(19,136,207),(13,94,10),(3,74,127),(4,109,170),(9,47,252),(10,175,141),(20,246,63),(21,89,147),(11,75,194),(12,195,59),(17,224,66),(22,184,237),(23,51,81),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,17),(7,40,68),(18,129,61),(8,38,157),(16,186,135),(19,11,86),(15,25,53),(5,24,53),(6,67,19),(9,52,6),(10,144,95),(20,52,115),(21,121,183),(11,27,153),(12,11,133),(17,88,201),(22,209,16),(23,42,75),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,26),(7,25,7),(18,137,71),(8,146,8),(16,160,114),(19,182,257),(15,36,65),(5,10,36),(6,29,57),(9,143,100),(10,198,159),(20,24,98),(21,181,256),(11,217,78),(12,44,159),(17,55,159),(22,247,54),(23,209,245),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,4,29),(7,5,4),(18,144,76),(8,169,30),(16,12,227),(19,205,22),(13,28,76),(3,92,170),(4,173,74),(9,137,88),(10,200,162),(20,148,225),(21,241,45),(11,232,102),(12,191,62),(17,190,41),(22,5,66),(23,162,192),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,15,29),(7,74,99),(18,83,34),(8,178,42),(16,213,164),(19,213,31),(13,12,62),(3,123,22),(4,13,95),(9,103,62),(10,215,172),(20,110,199),(21,115,174),(11,50,187),(12,160,35),(17,173,27),(22,178,232),(23,248,18),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,31,26),(7,98,23),(18,154,95),(8,64,189),(16,236,188),(19,81,150),(13,109,35),(3,106,8),(4,37,126),(9,38,245),(10,55,4),(20,248,67),(21,91,149),(11,256,134),(12,114,235),(17,254,97),(22,56,116),(23,138,171),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,8),(7,34,17),(18,201,181),(8,52,205),(16,209,176),(19,194,13),(15,32,67),(5,40,23),(6,62,49),(9,21,236),(10,40,5),(20,138,221),(21,33,113),(11,84,230),(12,37,176),(17,189,46),(22,37,117),(23,105,142),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,1,11),(7,10,12),(18,206,187),(8,83,225),(16,56,21),(19,219,40),(13,23,82),(3,180,138),(4,80,31),(9,10,225),(10,43,6),(20,252,76),(21,92,151),(11,108,257),(12,181,88),(17,68,176),(22,53,132),(23,55,89),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,26),(7,71,7),(18,153,134),(8,39,195),(16,243,206),(19,161,237),(13,108,39),(3,34,9),(4,108,90),(9,170,140),(10,236,201),(20,12,90),(21,3,85),(11,61,221),(12,238,144),(17,215,70),(22,254,75),(23,4,39),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,30,20),(7,6,50),(18,215,203),(8,166,65),(16,152,119),(19,4,85),(15,71,27),(5,48,39),(6,13,5),(9,106,73),(10,69,33),(20,34,106),(21,185,1),(11,244,156),(12,33,186),(17,158,14),(22,118,195),(23,213,250),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,25,23),(7,97,44),(18,6,207),(8,185,88),(16,7,231),(19,32,106),(13,85,16),(3,20,181),(4,137,122),(9,98,66),(10,71,34),(20,162,231),(21,246,52),(11,8,180),(12,178,98),(17,40,148),(22,131,204),(23,165,201),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,4,29),(7,19,4),(18,189,176),(8,196,107),(16,36,8),(19,163,239),(14,55,31),(3,102,89),(4,174,162),(9,57,31),(10,249,217),(20,232,50),(21,192,9),(11,115,21),(12,46,200),(17,171,28),(22,202,31),(23,83,118),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(7,0,42),(18,63,99),(8,79,13),(16,172,148),(19,170,251),(15,15,59),(5,41,67),(6,40,58),(9,226,206),(10,122,103),(20,64,142),(21,126,196),(11,87,24),(12,243,182),(17,50,168),(22,205,50),(23,48,85),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,14),(7,100,89),(18,69,113),(8,183,129),(16,143,126),(19,89,167),(15,26,70),(5,20,44),(6,75,24),(9,67,53),(10,181,166),(20,44,119),(21,187,6),(11,15,218),(12,20,215),(17,8,123),(22,243,87),(23,215,253),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,7,14),(7,61,105),(18,87,130),(8,108,50),(16,223,201),(19,240,60),(13,98,42),(3,143,30),(4,143,39),(9,209,195),(10,30,12),(20,2,87),(21,96,162),(11,60,7),(12,91,40),(17,209,74),(22,42,150),(23,145,183),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,4,29),(7,19,4),(18,93,176),(8,27,5),(16,94,88),(19,82,164),(14,19,51),(3,105,52),(4,75,22),(9,43,40),(10,149,143),(20,100,200),(21,238,54),(11,85,62),(12,247,223),(17,193,64),(22,93,203),(23,79,120),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,15,29),(7,106,99),(18,132,214),(8,96,73),(16,196,191),(19,99,177),(15,18,75),(5,56,35),(6,32,12),(9,194,182),(10,23,14),(20,160,237),(21,37,125),(11,144,118),(12,6,240),(17,139,11),(22,32,151),(23,107,157),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,10,32),(7,86,95),(18,139,2),(8,122,95),(16,40,35),(19,119,203),(13,9,92),(3,29,169),(4,5,129),(9,181,172),(10,25,16),(20,4,92),(21,100,169),(11,169,143),(12,165,145),(17,25,141),(22,40,166),(23,61,100),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,32),(7,92,77),(18,143,15),(8,100,81),(16,163,158),(19,250,77),(15,49,21),(5,12,73),(6,21,7),(9,189,178),(10,233,225),(20,69,156),(21,128,202),(11,116,95),(12,236,210),(17,155,26),(22,79,194),(23,52,92),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,14),(7,38,89),(18,84,177),(8,80,58),(16,228,226),(19,63,145),(13,97,51),(3,79,32),(4,38,181),(9,94,85),(10,213,205),(20,25,109),(21,7,102),(11,123,99),(12,213,194),(17,170,39),(22,245,105),(23,7,53),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,8),(7,79,17),(18,151,27),(8,203,186),(16,137,134),(19,166,248),(15,62,34),(5,70,49),(6,56,45),(9,37,33),(10,52,37),(20,56,130),(21,191,14),(11,40,25),(12,4,244),(17,104,239),(22,108,227),(23,219,259),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,11),(7,18,110),(18,98,195),(8,227,216),(16,194,187),(19,191,23),(13,58,8),(3,91,61),(4,89,63),(9,248,243),(10,68,63),(20,131,227),(21,120,195),(11,142,131),(12,132,123),(17,236,95),(22,35,160),(23,255,30),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,26),(7,71,7),(18,5,134),(8,118,141),(16,156,165),(19,71,159),(15,8,68),(5,57,5),(6,9,25),(9,144,149),(10,105,109),(20,77,171),(21,130,211),(11,151,171),(12,222,242),(17,1,132),(22,199,86),(23,56,95),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,8),(7,15,17),(18,169,80),(8,101,123),(16,225,229),(19,140,228),(13,31,121),(3,3,46),(4,4,54),(9,60,65),(10,85,91),(20,35,120),(21,10,108),(11,157,179),(12,199,224),(17,19,146),(22,110,257),(23,9,59),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(7,0,42),(18,179,99),(8,0,24),(16,184,195),(19,15,108),(13,113,81),(3,18,76),(4,50,102),(9,207,214),(10,178,189),(20,144,234),(21,122,201),(11,178,197),(12,125,147),(17,79,219),(22,167,45),(23,258,35),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,16,2),(7,22,73),(18,32,175),(8,148,180),(16,205,217),(19,134,227),(13,88,53),(3,183,59),(4,82,134),(9,128,139),(10,8,21),(20,14,105),(21,101,178),(11,119,154),(12,71,102),(17,162,43),(22,39,188),(23,151,193),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,13,17),(7,94,84),(18,37,210),(8,67,125),(16,84,98),(19,242,74),(14,8,54),(3,141,83),(4,178,118),(9,218,239),(10,128,148),(20,112,219),(21,243,71),(11,148,202),(12,225,30),(17,147,35),(22,88,242),(23,87,133),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,30,20),(7,56,50),(18,74,51),(8,140,197),(16,147,173),(19,149,245),(15,41,29),(5,26,9),(6,69,46),(9,110,126),(10,212,235),(20,82,181),(21,132,221),(11,185,227),(12,208,16),(17,102,252),(22,74,225),(23,58,104),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,27,2),(7,111,59),(18,31,211),(8,119,181),(16,215,237),(19,222,54),(13,87,63),(3,111,60),(4,144,96),(9,28,44),(10,195,216),(20,45,133),(21,12,116),(11,186,235),(12,190,253),(17,118,4),(22,238,142),(23,11,65),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,11),(7,52,110),(18,75,161),(8,163,48),(16,108,76),(19,120,26),(13,57,65),(3,115,72),(4,146,99),(9,205,165),(10,183,157),(20,147,49),(21,44,206),(11,94,246),(12,31,171),(17,166,144),(22,71,14),(23,47,122),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,28,8),(7,72,36),(18,147,17),(8,47,204),(16,127,95),(19,246,146),(13,30,38),(3,100,54),(4,176,133),(9,127,91),(10,15,234),(20,17,193),(21,20,182),(11,41,198),(12,229,130),(17,250,232),(22,200,148),(23,205,17),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,8),(7,34,17),(18,88,181),(8,59,212),(16,78,41),(19,252,154),(13,14,25),(3,129,97),(4,15,157),(9,96,64),(10,31,252),(20,247,157),(21,146,50),(11,120,13),(12,192,103),(17,234,218),(22,121,70),(23,26,109),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,7,14),(7,109,105),(18,110,198),(8,62,214),(16,161,125),(19,121,27),(14,35,40),(3,179,140),(4,29,177),(9,83,55),(10,196,167),(20,97,257),(21,242,141),(11,160,45),(12,92,239),(17,117,96),(22,23,229),(23,126,216),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,19,20),(7,14,63),(18,167,65),(8,135,51),(16,238,208),(19,215,123),(14,27,36),(3,77,101),(4,140,172),(9,111,81),(10,224,199),(20,229,124),(21,13,175),(11,89,18),(12,55,231),(17,45,32),(22,38,10),(23,119,212),(24,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [346313, 346395, 347363, 347685, 348203, 348999, 349545, 355719, 357135, 357735, 365213, 366263, 367185, 367845, 367899, 368445, 374619, 374745, 375713, 377295, 384069, 384113, 385163, 385485, 386003, 386745, 387345, 393519, 394935, 396195, 396249, 396795, 537203, 537999, 538545, 547395, 547449, 554169, 554213, 555263]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,6,7),(2,30,20),(7,103,50),(18,205,108),(8,199,127),(16,74,52),(19,235,139),(15,33,39),(5,43,54),(6,64,74),(9,11,238),(10,111,87),(20,9,190),(21,77,245),(11,159,70),(12,72,246),(17,249,235),(22,241,201),(23,154,238),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,25,23),(7,80,44),(18,209,116),(8,217,151),(16,179,149),(19,258,162),(13,24,47),(3,4,24),(4,86,101),(9,1,227),(10,112,89),(20,125,33),(21,134,36),(11,182,96),(12,218,151),(17,122,105),(22,256,210),(23,96,180),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,3,23),(7,88,28),(18,213,122),(8,201,136),(16,45,23),(19,125,41),(15,61,1),(5,3,13),(6,54,68),(9,5,234),(10,70,45),(20,201,94),(21,155,64),(11,127,51),(12,39,220),(17,256,251),(22,26,252),(23,90,173),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(7,32,42),(18,156,66),(8,182,112),(16,101,83),(19,199,110),(13,110,7),(3,41,86),(4,113,149),(9,160,141),(10,56,27),(20,158,60),(21,47,215),(11,129,58),(12,15,198),(17,16,2),(22,191,159),(23,49,128),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,32),(7,75,77),(18,1,131),(8,46,232),(16,22,5),(19,47,208),(15,73,4),(5,52,74),(6,14,33),(9,99,76),(10,142,114),(20,179,80),(21,236,139),(11,48,241),(12,67,251),(17,221,205),(22,64,28),(23,256,72),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,28,8),(7,91,36),(18,191,105),(8,86,17),(16,154,132),(19,201,112),(14,57,7),(3,107,156),(4,179,51),(9,51,34),(10,67,42),(20,103,8),(21,247,145),(11,189,121),(12,79,12),(17,229,220),(22,152,122),(23,127,221),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,10,32),(7,41,95),(18,22,158),(8,223,172),(16,90,68),(19,192,109),(13,41,67),(3,36,94),(4,7,66),(9,242,219),(10,232,209),(20,128,37),(21,136,39),(11,93,34),(12,136,75),(17,160,151),(22,123,97),(23,187,6),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,7,14),(7,109,105),(18,28,198),(8,153,115),(16,230,219),(19,44,206),(14,47,2),(3,1,110),(4,107,33),(9,70,61),(10,97,82),(20,233,143),(21,16,184),(11,125,86),(12,43,1),(17,142,137),(22,169,147),(23,123,218),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,32),(7,11,77),(18,19,199),(8,202,176),(16,97,89),(19,25,186),(13,40,78),(3,154,95),(4,85,20),(9,123,117),(10,168,160),(20,165,72),(21,48,224),(11,163,130),(12,2,232),(17,116,108),(22,67,44),(23,54,135),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,4,29),(7,39,4),(18,78,53),(8,92,68),(16,116,105),(19,143,55),(13,15,50),(3,134,84),(4,104,61),(9,56,48),(10,251,240),(20,31,214),(21,27,193),(11,104,74),(12,203,175),(17,203,196),(22,196,187),(23,208,25),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,8),(7,64,17),(18,136,145),(8,231,238),(16,61,64),(19,129,50),(15,20,45),(5,60,68),(6,37,42),(9,183,188),(10,98,99),(20,23,209),(21,82,254),(11,207,213),(12,49,54),(17,202,204),(22,231,239),(23,160,244),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,11),(7,52,110),(18,146,161),(8,234,243),(16,34,37),(19,36,204),(15,50,3),(5,15,21),(6,22,34),(9,177,180),(10,53,58),(20,210,113),(21,160,87),(11,190,195),(12,13,27),(17,212,216),(22,20,25),(23,94,184),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,25,23),(7,16,44),(18,159,180),(8,111,130),(16,107,113),(19,223,137),(13,72,120),(3,62,93),(4,76,98),(9,23,27),(10,121,124),(20,42,224),(21,31,200),(11,138,152),(12,193,206),(17,51,53),(22,68,77),(23,211,29),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,3,23),(7,88,28),(18,101,122),(8,124,142),(16,58,62),(19,231,148),(13,61,105),(3,99,131),(4,92,124),(9,240,246),(10,139,146),(20,6,196),(21,150,75),(11,205,222),(12,161,174),(17,38,42),(22,240,248),(23,32,117),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,4,29),(7,54,4),(18,121,141),(8,126,145),(16,139,144),(19,104,18),(14,49,17),(3,144,182),(4,105,138),(9,224,229),(10,47,57),(20,116,29),(21,251,152),(11,234,252),(12,58,74),(17,179,183),(22,143,153),(23,134,227),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,19,20),(7,1,63),(18,173,197),(8,11,33),(16,77,85),(19,97,14),(13,32,79),(3,81,118),(4,116,156),(9,157,163),(10,210,220),(20,149,66),(21,137,46),(11,162,183),(12,116,134),(17,107,113),(22,119,130),(23,190,14),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,16,2),(7,70,73),(18,178,21),(8,188,229),(16,216,232),(19,195,117),(14,43,5),(3,35,136),(4,34,131),(9,250,16),(10,75,90),(20,241,173),(21,18,197),(11,188,223),(12,17,65),(17,94,103),(22,165,186),(23,129,224),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,22,5),(7,24,55),(18,4,59),(8,26,74),(16,155,174),(19,236,155),(13,66,123),(3,152,69),(4,151,71),(9,135,145),(10,203,221),(20,155,75),(21,138,51),(11,255,44),(12,184,233),(17,185,192),(22,114,141),(23,106,197),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(7,32,42),(18,10,66),(8,6,49),(16,28,42),(19,113,34),(15,9,40),(5,61,28),(6,10,52),(9,138,152),(10,165,179),(20,217,123),(21,163,98),(11,211,1),(12,257,56),(17,62,72),(22,144,175),(23,97,189),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,17),(7,69,68),(18,182,39),(8,144,198),(16,51,67),(19,52,229),(13,115,46),(3,21,147),(4,57,171),(9,202,216),(10,247,11),(20,13,207),(21,153,86),(11,226,32),(12,153,205),(17,136,149),(22,107,138),(23,37,125),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,4,29),(7,54,4),(18,40,141),(8,207,40),(16,207,239),(19,20,200),(14,9,42),(3,148,150),(4,1,3),(9,211,241),(10,188,214),(20,249,182),(21,22,204),(11,208,36),(12,3,100),(17,207,227),(22,30,76),(23,132,230),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,15,29),(7,27,99),(18,68,188),(8,18,110),(16,48,79),(19,43,217),(15,12,56),(5,4,6),(6,2,3),(9,104,134),(10,76,107),(20,40,228),(21,93,5),(11,5,90),(12,25,113),(17,156,172),(22,226,19),(23,167,251),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,32),(7,11,77),(18,77,199),(8,21,113),(16,20,49),(19,185,114),(15,42,6),(5,30,32),(6,70,72),(9,101,130),(10,29,62),(20,222,136),(21,165,104),(11,236,68),(12,245,86),(17,167,180),(22,18,65),(23,101,194),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,14),(7,66,89),(18,33,142),(8,7,98),(16,80,104),(19,259,179),(13,90,27),(3,117,130),(4,150,164),(9,18,45),(10,9,39),(20,189,99),(21,55,250),(11,240,73),(12,226,68),(17,178,195),(22,185,223),(23,63,156),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,8),(7,2,17),(18,85,208),(8,134,218),(16,1,30),(19,107,33),(15,52,14),(5,11,16),(6,30,41),(9,203,232),(10,101,132),(20,208,118),(21,248,158),(11,173,2),(12,22,121),(17,120,135),(22,49,99),(23,3,93),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,11),(7,52,110),(18,44,161),(8,163,4),(16,43,76),(19,127,57),(13,44,111),(3,133,160),(4,18,32),(9,156,196),(10,118,154),(20,19,216),(21,156,97),(11,4,103),(12,146,237),(17,248,5),(22,230,22),(23,38,130),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,28,8),(7,72,36),(18,104,17),(8,47,155),(16,63,95),(19,255,178),(13,18,89),(3,113,145),(4,43,77),(9,80,115),(10,193,226),(20,167,86),(21,140,58),(11,212,52),(12,94,183),(17,71,85),(22,109,164),(23,198,22),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,25,23),(7,35,44),(18,111,56),(8,224,102),(16,200,245),(19,100,30),(14,37,15),(3,80,162),(4,141,58),(9,169,212),(10,61,100),(20,254,198),(21,25,212),(11,231,106),(12,249,127),(17,58,78),(22,155,213),(23,136,235),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,8),(7,51,17),(18,102,57),(8,22,160),(16,69,111),(19,83,7),(13,17,95),(3,43,146),(4,117,28),(9,228,26),(10,136,171),(20,197,108),(21,56,252),(11,11,150),(12,214,101),(17,33,52),(22,55,120),(23,67,161),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(7,32,42),(18,115,66),(8,182,60),(16,38,83),(19,209,138),(13,102,56),(3,58,172),(4,160,93),(9,120,161),(10,229,19),(20,27,226),(21,159,103),(11,33,181),(12,135,8),(17,89,111),(22,102,174),(23,41,139),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,1,11),(7,107,12),(18,128,86),(8,184,63),(16,118,168),(19,84,9),(14,13,48),(3,109,31),(4,180,106),(9,109,148),(10,152,187),(20,135,71),(21,253,176),(11,64,206),(12,24,158),(17,243,7),(22,12,81),(23,147,242),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,16,2),(7,57,73),(18,184,138),(8,76,209),(16,57,100),(19,78,6),(13,75,29),(3,38,159),(4,9,123),(9,50,87),(10,64,110),(20,177,95),(21,142,68),(11,237,126),(12,80,211),(17,174,199),(22,234,51),(23,202,27),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,11),(7,37,110),(18,7,62),(8,190,159),(16,140,130),(19,87,80),(15,74,66),(5,55,22),(6,15,59),(9,86,78),(10,197,185),(20,53,43),(21,15,11),(11,114,79),(12,104,63),(17,18,134),(22,11,115),(23,34,170),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,19,20),(7,49,63),(18,193,45),(8,221,193),(16,24,14),(19,241,233),(14,58,52),(3,112,40),(4,2,112),(9,42,35),(10,137,125),(20,239,236),(21,24,19),(11,245,214),(12,117,82),(17,30,150),(22,98,206),(23,176,44),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,1,11),(7,107,12),(18,25,86),(8,116,87),(16,218,204),(19,234,230),(13,43,36),(3,44,166),(4,11,127),(9,231,221),(10,50,35),(20,3,1),(21,171,166),(11,165,135),(12,166,141),(17,223,83),(22,69,183),(23,234,98),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,8),(7,64,17),(18,35,145),(8,237,244),(16,190,192),(19,187,188),(13,1,2),(3,174,6),(4,125,136),(9,20,25),(10,83,86),(20,134,137),(21,198,199),(11,238,248),(12,204,212),(17,247,110),(22,61,190),(23,76,214),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,7,14),(7,30,105),(18,52,170),(8,240,1),(16,17,19),(19,58,59),(14,28,32),(3,37,55),(4,142,163),(9,4,7),(10,244,250),(20,243,244),(21,28,30),(11,16,23),(12,108,111),(17,129,6),(22,215,100),(23,177,50),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,19,20),(7,49,63),(18,100,45),(8,55,91),(16,86,96),(19,156,160),(14,21,25),(3,116,13),(4,83,154),(9,32,41),(10,20,32),(20,107,114),(21,60,65),(11,216,250),(12,64,105),(17,57,188),(22,233,128),(23,174,46),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,30,20),(7,21,50),(18,140,73),(8,128,164),(16,185,199),(19,171,173),(15,22,30),(5,62,18),(6,38,65),(9,173,190),(10,161,169),(20,172,176),(21,131,133),(11,12,46),(12,83,122),(17,257,133),(22,182,72),(23,203,70),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,3,23),(7,8,28),(18,150,89),(8,131,171),(16,153,169),(19,66,73),(15,51,60),(5,17,50),(6,23,60),(9,168,185),(10,120,134),(20,79,83),(21,210,218),(11,247,26),(12,52,96),(17,13,145),(22,216,113),(23,141,10),(24,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [555585, 556103, 556185, 556899, 563745, 564713, 565035, 565553, 565635, 566295, 566349, 573069, 573113, 574163, 575745, 576345, 582519, 583613, 585195, 591969, 592095, 593985, 594699, 735653, 736449, 736995, 743213, 743295, 744585, 745103, 745185, 752619, 752663, 752745, 754553, 754635, 755349, 762069, 764003, 764799]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(7,62,42),(18,90,46),(8,109,152),(16,221,234),(19,133,141),(13,99,107),(3,90,177),(4,46,128),(9,79,92),(10,104,115),(20,38,48),(21,107,110),(11,249,29),(12,32,73),(17,29,161),(22,135,21),(23,99,237),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,32),(7,108,77),(18,157,103),(8,226,15),(16,128,141),(19,244,247),(15,63,72),(5,75,33),(6,61,26),(9,24,36),(10,177,191),(20,65,68),(21,17,26),(11,184,220),(12,78,126),(17,230,100),(22,3,149),(23,40,175),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,16,2),(7,87,73),(18,164,107),(8,2,43),(16,240,250),(19,3,8),(13,73,86),(3,73,165),(4,79,169),(9,14,29),(10,180,194),(20,187,192),(21,76,83),(11,199,239),(12,230,23),(17,101,244),(22,13,163),(23,254,116),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,28,8),(7,9,36),(18,123,70),(8,9,56),(16,13,27),(19,135,142),(14,50,59),(3,151,71),(4,110,26),(9,217,233),(10,116,133),(20,250,255),(21,32,38),(11,42,91),(12,95,140),(17,240,112),(22,91,244),(23,181,57),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,13,17),(7,94,84),(18,9,210),(8,173,239),(16,26,50),(19,17,28),(13,68,93),(3,158,135),(4,155,130),(9,124,147),(10,22,51),(20,22,30),(21,177,188),(11,63,145),(12,219,48),(17,245,125),(22,62,220),(23,155,20),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,17),(7,101,68),(18,13,3),(8,149,222),(16,145,177),(19,147,157),(15,10,24),(5,63,58),(6,11,8),(9,132,154),(10,231,3),(20,85,91),(21,213,226),(11,17,97),(12,41,124),(17,114,3),(22,94,8),(23,146,16),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,32),(7,45,77),(18,174,171),(8,132,206),(16,211,241),(19,216,225),(13,33,54),(3,14,5),(4,12,183),(9,46,69),(10,211,239),(20,54,59),(21,109,117),(11,20,101),(12,19,107),(17,128,20),(22,6,172),(23,102,241),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,26),(7,90,7),(18,20,18),(8,245,84),(16,121,150),(19,62,72),(15,16,35),(5,38,37),(6,50,47),(9,230,8),(10,48,77),(20,70,78),(21,21,35),(11,204,28),(12,70,152),(17,77,225),(22,126,36),(23,43,179),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,4,29),(7,67,4),(18,26,24),(8,14,106),(16,233,4),(19,88,93),(13,3,26),(3,178,175),(4,36,30),(9,222,251),(10,49,78),(20,194,205),(21,78,95),(11,224,49),(12,216,53),(17,214,91),(22,137,48),(23,257,124),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,15,29),(7,27,99),(18,186,188),(8,29,114),(16,175,202),(19,92,103),(13,117,11),(3,25,28),(4,60,65),(9,193,220),(10,66,96),(20,159,169),(21,203,216),(11,38,133),(12,180,18),(17,200,82),(22,57,217),(23,78,223),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,16,2),(7,104,73),(18,200,202),(8,31,120),(16,9,33),(19,218,226),(14,23,34),(3,82,85),(4,81,88),(9,176,208),(10,227,2),(20,258,7),(21,34,42),(11,71,167),(12,81,162),(17,86,233),(22,211,133),(23,185,64),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,28,8),(7,9,36),(18,43,70),(8,99,210),(16,71,106),(19,56,69),(14,11,30),(3,157,33),(4,6,73),(9,204,244),(10,1,36),(20,121,139),(21,67,88),(11,14,137),(12,45,156),(17,9,157),(22,228,162),(23,178,60),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,6,8),(7,96,17),(18,72,117),(8,168,23),(16,170,214),(19,76,91),(15,13,37),(5,7,29),(6,6,31),(9,97,136),(10,147,173),(20,186,203),(21,135,143),(11,67,192),(12,60,168),(17,213,98),(22,177,104),(23,207,74),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,11),(7,81,110),(18,82,126),(8,170,32),(16,138,181),(19,224,243),(15,43,69),(5,31,64),(6,71,27),(9,90,133),(10,102,145),(20,88,101),(21,217,232),(11,43,172),(12,28,149),(17,228,109),(22,212,145),(23,149,19),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,3,23),(7,8,28),(18,48,89),(8,45,179),(16,166,212),(19,169,180),(13,45,83),(3,137,42),(4,19,103),(9,146,199),(10,176,219),(20,166,180),(21,205,225),(11,66,200),(12,172,51),(17,49,197),(22,180,112),(23,82,226),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,19,20),(7,33,63),(18,106,165),(8,194,71),(16,189,235),(19,42,51),(13,19,55),(3,120,27),(4,48,135),(9,74,118),(10,7,60),(20,32,55),(21,179,194),(11,19,158),(12,129,250),(17,124,23),(22,59,253),(23,243,113),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,16,2),(7,104,73),(18,114,202),(8,117,12),(16,65,115),(19,130,153),(14,39,56),(3,87,48),(4,147,121),(9,158,215),(10,126,170),(20,129,154),(21,70,99),(11,39,203),(12,34,179),(17,106,12),(22,101,47),(23,182,66),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(7,62,42),(18,163,46),(8,187,90),(16,133,193),(19,49,65),(15,2,31),(5,8,71),(6,55,48),(9,58,108),(10,208,10),(20,96,111),(21,220,240),(11,72,228),(12,14,170),(17,75,231),(22,89,34),(23,152,24),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,17),(7,101,68),(18,118,3),(8,69,228),(16,159,222),(19,249,10),(13,103,22),(3,70,56),(4,161,153),(9,113,164),(10,44,106),(20,174,195),(21,209,231),(11,98,6),(12,164,77),(17,153,54),(22,43,7),(23,86,231),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,4,29),(7,83,4),(18,194,112),(8,139,77),(16,59,120),(19,214,238),(14,1,33),(3,7,64),(4,114,167),(9,122,192),(10,237,54),(20,141,170),(21,73,105),(11,69,10),(12,21,209),(17,226,119),(22,219,192),(23,186,69),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,10,32),(7,41,95),(18,22,158),(8,223,172),(16,10,68),(19,254,19),(13,112,37),(3,122,173),(4,49,97),(9,19,75),(10,127,182),(20,51,73),(21,186,207),(11,161,88),(12,185,131),(17,48,208),(22,181,146),(23,164,33),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,1,11),(7,10,12),(18,38,187),(8,83,28),(16,210,21),(19,64,90),(13,48,106),(3,142,26),(4,111,182),(9,105,171),(10,155,206),(20,213,230),(21,92,114),(11,56,257),(12,181,138),(17,17,176),(22,2,224),(23,1,144),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,13,17),(7,47,84),(18,212,148),(8,89,41),(16,244,54),(19,196,221),(14,41,4),(3,39,119),(4,145,44),(9,63,129),(10,80,151),(20,16,46),(21,41,57),(11,166,113),(12,50,248),(17,143,56),(22,82,58),(23,191,71),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,17),(7,85,68),(18,79,125),(8,103,137),(16,11,18),(19,198,37),(15,28,5),(5,27,59),(6,1,35),(9,49,59),(10,138,150),(20,202,15),(21,59,148),(11,210,243),(12,128,155),(17,177,186),(22,78,96),(23,80,2),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,31,26),(7,98,23),(18,55,95),(8,138,174),(16,136,146),(19,98,183),(14,29,10),(3,45,124),(4,148,52),(9,249,12),(10,65,79),(20,117,220),(21,72,157),(11,81,122),(12,137,167),(17,191,198),(22,168,189),(23,228,140),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,13,17),(7,47,84),(18,97,148),(8,19,61),(16,72,87),(19,94,181),(13,101,70),(3,163,67),(4,158,67),(9,187,201),(10,230,241),(20,153,240),(21,223,49),(11,251,35),(12,187,228),(17,121,126),(22,139,157),(23,15,196),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,32),(7,92,77),(18,143,15),(8,10,81),(16,53,73),(19,210,48),(15,23,7),(5,69,45),(6,39,18),(9,162,191),(10,222,242),(20,36,126),(21,164,2),(11,76,149),(12,119,173),(17,61,73),(22,125,158),(23,247,168),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,16,2),(7,70,73),(18,149,21),(8,37,104),(16,151,178),(19,232,67),(13,13,118),(3,51,12),(4,14,152),(9,155,179),(10,223,243),(20,163,245),(21,227,53),(11,100,174),(12,9,84),(17,194,206),(22,136,170),(23,195,108),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,24,17),(7,20,68),(18,94,192),(8,242,66),(16,82,102),(19,172,12),(13,100,80),(3,96,68),(4,53,21),(9,71,95),(10,164,186),(20,185,5),(21,144,244),(11,57,132),(12,66,139),(17,84,90),(22,80,111),(23,148,68),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,11),(7,65,110),(18,160,42),(8,121,191),(16,3,25),(19,24,116),(15,64,44),(5,1,66),(6,63,53),(9,15,39),(10,245,17),(20,206,26),(21,62,154),(11,233,55),(12,115,177),(17,31,44),(22,198,236),(23,84,5),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,7,14),(7,46,105),(18,168,49),(8,147,213),(16,99,122),(19,46,131),(13,74,52),(3,78,49),(4,84,62),(9,3,30),(10,248,18),(20,57,150),(21,127,214),(11,3,77),(12,7,89),(17,165,175),(22,207,251),(23,31,220),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,31,26),(7,98,23),(18,185,95),(8,215,72),(16,203,242),(19,16,115),(14,44,38),(3,50,98),(4,45,94),(9,235,22),(10,202,238),(20,251,93),(21,118,208),(11,47,164),(12,90,188),(17,222,237),(22,52,103),(23,225,143),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,9,26),(7,71,7),(18,5,134),(8,34,141),(16,44,81),(19,38,126),(15,58,46),(5,34,51),(6,20,43),(9,125,159),(10,92,129),(20,47,146),(21,167,8),(11,109,215),(12,110,201),(17,164,182),(22,255,41),(23,249,169),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,4,29),(7,54,4),(18,12,141),(8,53,165),(16,142,183),(19,53,151),(13,69,59),(3,164,23),(4,159,23),(9,119,150),(10,94,130),(20,168,256),(21,228,61),(11,136,229),(12,254,112),(17,47,63),(22,9,60),(23,199,111),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,0,5),(7,48,42),(18,23,166),(8,143,246),(16,249,31),(19,102,197),(15,17,11),(5,42,72),(6,51,73),(9,223,13),(10,117,156),(20,211,41),(21,66,161),(11,9,128),(12,106,207),(17,130,154),(22,73,129),(23,88,8),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,28,8),(7,26,36),(18,30,172),(8,167,16),(16,93,129),(19,122,220),(13,4,122),(3,2,66),(4,41,100),(9,213,2),(10,119,158),(20,62,164),(21,129,222),(11,31,155),(12,252,120),(17,15,36),(22,84,140),(23,36,222),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,7,14),(7,61,105),(18,204,130),(8,177,35),(16,123,162),(19,256,96),(14,24,18),(3,88,153),(4,87,139),(9,167,210),(10,41,84),(20,132,235),(21,79,173),(11,141,254),(12,118,227),(17,140,163),(22,161,214),(23,232,153),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,19,20),(7,78,63),(18,47,11),(8,233,133),(16,197,247),(19,95,193),(14,12,6),(3,161,108),(4,10,132),(9,200,247),(10,72,123),(20,259,102),(21,119,219),(11,80,225),(12,76,217),(17,65,87),(22,179,250),(23,229,150),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,21,32),(7,29,77),(18,91,67),(8,162,54),(16,246,39),(19,175,29),(15,55,54),(5,14,2),(6,36,16),(9,186,237),(10,228,26),(20,218,58),(21,69,170),(11,37,196),(12,93,241),(17,242,10),(22,193,17),(23,91,12),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,28,8),(7,43,36),(18,60,50),(8,192,94),(16,117,171),(19,79,176),(14,45,46),(3,10,167),(4,42,16),(9,131,184),(10,163,207),(20,145,242),(21,81,180),(11,176,65),(12,109,256),(17,253,22),(22,29,106),(23,236,159),(24,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [765345, 771563, 771645, 774195, 774249, 774795, 780969, 781095, 782063, 782985]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,2,7),(2,10,32),(7,102,95),(18,109,92),(8,85,236),(16,55,103),(19,75,174),(13,20,21),(3,125,104),(4,55,25),(9,68,121),(10,81,135),(20,178,10),(21,230,74),(11,83,242),(12,157,61),(17,184,211),(22,4,83),(23,21,210),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,18,14),(7,38,89),(18,155,177),(8,75,3),(16,32,92),(19,189,45),(15,48,57),(5,46,65),(6,66,4),(9,54,112),(10,73,140),(20,61,175),(21,172,23),(11,170,92),(12,85,5),(17,115,152),(22,246,85),(23,252,172),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,13,17),(7,13,84),(18,162,183),(8,97,25),(16,131,198),(19,211,61),(13,60,64),(3,19,47),(4,91,119),(9,47,102),(10,74,141),(20,183,18),(21,234,80),(11,193,117),(12,234,163),(17,255,34),(22,1,95),(23,204,115),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,15,29),(7,60,99),(18,120,152),(8,208,154),(16,29,91),(19,35,132),(13,104,116),(3,75,128),(4,165,35),(9,103,166),(10,113,172),(20,39,152),(21,255,111),(11,168,105),(12,197,143),(17,210,246),(22,249,90),(23,131,62),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,16,2),(7,22,73),(18,135,175),(8,211,158),(16,110,180),(19,158,5),(14,14,22),(3,121,176),(4,8,68),(9,89,153),(10,24,93),(20,151,253),(21,90,189),(11,201,139),(12,99,36),(17,92,127),(22,154,258),(23,240,166),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,31,26),(7,82,23),(18,190,8),(8,105,44),(16,47,109),(19,152,1),(13,77,91),(3,53,114),(4,17,78),(9,38,93),(10,190,4),(20,188,21),(21,235,84),(11,112,53),(12,148,97),(17,37,67),(22,127,218),(23,23,217),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,28,8),(7,43,36),(18,196,50),(8,20,241),(16,182,6),(19,253,111),(14,3,16),(3,17,132),(4,120,59),(9,114,197),(10,59,131),(20,11,122),(21,123,233),(11,140,107),(12,57,26),(17,24,60),(22,171,24),(23,233,163),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,1,11),(7,107,12),(18,25,86),(8,116,87),(16,124,204),(19,39,144),(13,114,5),(3,126,63),(4,56,166),(9,10,77),(10,184,6),(20,191,28),(21,237,94),(11,219,191),(12,221,189),(17,99,138),(22,124,235),(23,206,121),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,12,11),(7,3,110),(18,29,96),(8,93,70),(16,2,70),(19,165,21),(15,38,47),(5,47,25),(6,44,17),(9,17,82),(10,153,218),(20,238,89),(21,4,124),(11,177,147),(12,42,10),(17,238,21),(22,156,15),(23,200,114),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,25,23),(7,80,44),(18,41,116),(8,217,200),(16,75,149),(19,105,212),(13,49,71),(3,149,103),(4,115,70),(9,98,175),(10,204,34),(20,81,204),(21,134,249),(11,124,96),(12,218,196),(17,76,105),(22,197,63),(23,45,239),(24,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [783645, 783699, 792435, 793095, 793149, 933585, 934845, 934899, 935445, 941663, 941745, 943553, 951069, 951113, 951195, 952163, 953745, 953799, 960519, 960645, 961613, 962453, 962535, 963195, 970013, 971063, 971903, 971985, 972645, 972699, 973245, 979545, 980835, 981353, 981435, 988913, 988995, 989963, 990803, 990885, 991545, 992145, 1132035, 1132553, 1132635, 1133295, 1133349, 1140113, 1149519, 1149645, 1151453, 1152195, 1152249, 1152795, 1159013, 1159095, 1160903, 1160985, 1162245, 1168419, 1168463, 1169513, 1170353, 1170435, 1171095, 1171695, 1179285, 1179803, 1180599, 1181145, 1187319, 1187445, 1188735, 1189335, 1190049, 1190595, 1331085, 1331745, 1338645, 1339935, 1340453, 1341195, 1341249, 1348013, 1348095, 1349903, 1349985, 1359435, 1360095, 1360695, 1366869, 1366995, 1367963, 1368285, 1368803, 1369599, 1370145, 1376319, 1376363, 1376445, 1378253, 1378335, 1378995, 1379049, 1379595, 1387785, 1388499, 1389045, 1528935, 1530195, 1536969, 1538063]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1539699, 1540245, 1546463, 1547513, 1548353, 1548435, 1549095, 1549695, 1557885, 1566413, 1567253, 1568049, 1574769, 1575863, 1576703, 1576785, 1577499, 1584219, 1584345, 1585313, 1586235, 1586949, 1727385, 1727903, 1727985, 1728645, 1728699, 1729245, 1735419, 1735545, 1737353, 1738095, 1744913, 1744995, 1746885, 1755413, 1755735, 1756253, 1756335, 1756995, 1757595, 1763769, 1763895, 1765185, 1765785, 1766445, 1766499, 1767045, 1773263, 1775235, 1775895, 1775949, 1782713, 1783763, 1784603, 1785345, 1925835, 1927095, 1927695, 1933869, 1933995, 1935285, 1935803, 1935885, 1936599, 1943363, 1944735, 1945253, 1945335, 1946595, 1952769, 1952895, 1953863, 1956045, 1963635, 1964153, 1964235, 1965495, 1971669, 1973085, 1973685, 1981163, 1981245, 2124285, 2125545, 2126145, 2134253, 2134335, 2141813, 2142863, 2151345, 2152313, 2152635, 2153235, 2153895, 2153949, 2160669, 2161763, 2162085, 2162603, 2162685, 2163345, 2170119, 2171213, 2171535, 2172053, 2173395, 2179569, 2179613, 2180985, 2181585, 2182245, 2182845]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [141645, 157269, 158363, 159945, 160545, 166719, 166763, 169395, 185619, 185745, 187635, 188349, 195113, 195195, 338753, 340095, 348285, 355845, 357653, 365295, 366585, 367103, 374663, 376553, 377895, 384195, 386085, 393645, 394613, 395453, 536685, 537945, 544845, 545813, 546735, 556845, 563619, 566895, 573195, 574485, 575003, 575085, 582563, 583935, 584453, 584535, 592013, 593063, 593385, 593903, 735135, 735735, 736395, 743169, 744263, 745899, 746445, 763485, 764745, 782385, 790545, 934103, 941619, 942713, 943635, 944295, 944895, 953003, 961935, 963795, 970095, 982095, 982149, 990285, 1140195, 1141485, 1142085, 1142745, 1143345, 1158969, 1160063, 1168545, 1169835, 1177913, 1177995, 1178963, 1180545, 1188413, 1330485, 1331003, 1338519, 1340535, 1341795, 1349063, 1349385, 1350645, 1350699, 1357419, 1357463, 1357545, 1360149, 1369545, 1385769, 1385895, 1387185, 1387703, 1388445, 1529453, 1530795, 1537013, 1537095, 1538385, 1538903, 1538985, 1539645, 1546545, 1547835, 1549149, 1555995, 1556963, 1559145, 1566735, 1567335, 1567995, 1568595, 1574813, 1577445, 1585635, 1587495, 1735463, 1738149, 1744869, 1748145, 1754445, 1757049, 1763813, 1774635, 1776495, 1782795, 1784085, 1785399, 1785945, 1926353, 1926435, 1933913, 1934963, 1944413, 1945995, 1946049, 1954185, 1954703, 1955445, 1955499, 1962263, 1962345, 1963313, 1971713, 1971795, 1972763, 1974399, 1982213, 1982535, 1983135, 1983795, 1984395, 2124803, 2125599, 2132319, 2132363, 2133413, 2133735, 2141769, 2143185, 2143703, 2143785, 2144499, 2145045, 2153153, 2154495, 2160713, 2163399, 2163945, 2170163, 2172135, 2181503, 2182299]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [140303, 149235, 150549, 166845, 168135, 168735, 169449, 178185, 178899, 179445, 185663, 187553, 197003, 197085, 197745, 197799, 198345, 348945, 355763, 356813, 358395, 358449, 358995, 365169, 376035, 376635, 377349, 386799, 393563, 395535, 537285, 544719, 544763, 546135, 546653, 547995, 554295, 557445, 563663, 575799, 582645, 585249, 585795, 594645, 595245, 745845, 753713, 754035, 755295, 755895, 762113, 762195, 763163, 764085, 771519, 772613, 772935, 773453, 773535, 781013, 782903, 784245, 790419, 790463, 791513, 791835, 792353, 793695, 934185, 943035, 944349, 952485, 953085, 954345, 960563, 963249, 969969, 971385, 979419, 979463, 980513, 982695, 988869, 991599, 1133895, 1140069, 1141163, 1142003, 1142799, 1149563, 1150613, 1150935, 1151535, 1160385, 1161645, 1161699, 1171149, 1177869, 1179885, 1187363, 1189253, 1189995, 1331799, 1332345, 1338563, 1339613, 1347969, 1351245, 1358513, 1358835, 1359353, 1366913, 1368885, 1377413, 1377735, 1385813, 1386863, 1529535, 1530249, 1546419, 1555869, 1555913, 1557285, 1557803, 1558545, 1558599, 1565319, 1565363, 1565445, 1574895, 1576185, 1578045, 1584263, 1586153, 1586895, 1736513, 1736835, 1737435, 1738695, 1745963, 1746285, 1746803, 1747545, 1747599, 1754319, 1754363, 1764863, 1765703, 1773219, 1773345, 1774313, 1775153, 1782669, 1784685, 1927149, 1936545, 1937145, 1943319, 1943445, 1952813, 1954785, 1962219, 1964895, 1964949, 1973603, 1974345, 1974945, 1981119, 1983053, 1983849, 2124885, 2132445, 2134995, 2135049, 2135595, 2141895, 2144445, 2151219, 2151263, 2160795, 2170245, 2172795, 2172849, 2179695, 2180663]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([139785, 140303, 140385, 141045, 141099, 141645, 147819, 147863, 147945, 148913, 149235, 149753, 149835, 150495, 150549, 151095, 157269, 157313, 157395, 158363, 158685, 159203, 159285, 159945, 159999, 160545, 166719, 166763, 166845, 167813, 168135, 168653, 168735, 169395, 169449, 169995, 176169, 176213, 176295, 177263, 177585, 178103, 178185, 178845, 178899, 179445, 185619, 185663, 185745, 186713, 187035, 187553, 187635, 188295, 188349, 188895, 195069, 195113, 195195, 196163, 196485, 197003, 197085, 197745, 197799, 198345] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([139785, 140303, 140385, 141045, 141099, 141645, 147819, 147863, 147945, 148913, 149235, 149753, 149835, 150495, 150549, 151095, 157269, 157313, 157395, 158363, 158685, 159203, 159285, 159945, 159999, 160545, 166719, 166763, 166845, 167813, 168135, 168653, 168735, 169395, 169449, 169995, 176169, 176213, 176295, 177263, 177585, 178103, 178185, 178845, 178899, 179445, 185619, 185663, 185745, 186713, 187035, 187553, 187635, 188295, 188349, 188895, 195069, 195113, 195195, 196163, 196485, 197003, 197085, 197745, 197799, 198345] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([783645, 783699, 792435, 793095, 793149, 933585, 934845, 934899, 935445, 941663, 941745, 943553, 951069, 951113, 951195, 952163, 953745, 953799, 960519, 960645, 961613, 962453, 962535, 963195, 970013, 971063, 971903, 971985, 972645, 972699, 973245, 979545, 980835, 981353, 981435, 988913, 988995, 989963, 990803, 990885, 991545, 992145, 1132035, 1132553, 1132635, 1133295, 1133349, 1140113, 1149519, 1149645, 1151453, 1152195, 1152249, 1152795, 1159013, 1159095, 1160903, 1160985, 1162245, 1168419, 1168463, 1169513, 1170353, 1170435, 1171095, 1171695, 1179285, 1179803, 1180599, 1181145, 1187319, 1187445, 1188735, 1189335, 1190049, 1190595, 1331085, 1331745, 1338645, 1339935, 1340453, 1341195, 1341249, 1348013, 1348095, 1349903, 1349985, 1359435, 1360095, 1360695, 1366869, 1366995, 1367963, 1368285, 1368803, 1369599, 1370145, 1376319, 1376363, 1376445, 1378253, 1378335, 1378995, 1379049, 1379595, 1387785, 1388499, 1389045, 1528935, 1530195, 1536969, 1538063] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1539699, 1540245, 1546463, 1547513, 1548353, 1548435, 1549095, 1549695, 1557885, 1566413, 1567253, 1568049, 1574769, 1575863, 1576703, 1576785, 1577499, 1584219, 1584345, 1585313, 1586235, 1586949, 1727385, 1727903, 1727985, 1728645, 1728699, 1729245, 1735419, 1735545, 1737353, 1738095, 1744913, 1744995, 1746885, 1755413, 1755735, 1756253, 1756335, 1756995, 1757595, 1763769, 1763895, 1765185, 1765785, 1766445, 1766499, 1767045, 1773263, 1775235, 1775895, 1775949, 1782713, 1783763, 1784603, 1785345, 1925835, 1927095, 1927695, 1933869, 1933995, 1935285, 1935803, 1935885, 1936599, 1943363, 1944735, 1945253, 1945335, 1946595, 1952769, 1952895, 1953863, 1956045, 1963635, 1964153, 1964235, 1965495, 1971669, 1973085, 1973685, 1981163, 1981245, 2124285, 2125545, 2126145, 2134253, 2134335, 2141813, 2142863, 2151345, 2152313, 2152635, 2153235, 2153895, 2153949, 2160669, 2161763, 2162085, 2162603, 2162685, 2163345, 2170119, 2171213, 2171535, 2172053, 2173395, 2179569, 2179613, 2180985, 2181585, 2182245, 2182845] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([141645, 157269, 158363, 159945, 160545, 166719, 166763, 169395, 185619, 185745, 187635, 188349, 195113, 195195, 338753, 340095, 348285, 355845, 357653, 365295, 366585, 367103, 374663, 376553, 377895, 384195, 386085, 393645, 394613, 395453, 536685, 537945, 544845, 545813, 546735, 556845, 563619, 566895, 573195, 574485, 575003, 575085, 582563, 583935, 584453, 584535, 592013, 593063, 593385, 593903, 735135, 735735, 736395, 743169, 744263, 745899, 746445, 763485, 764745, 782385, 790545, 934103, 941619, 942713, 943635, 944295, 944895, 953003, 961935, 963795, 970095, 982095, 982149, 990285, 1140195, 1141485, 1142085, 1142745, 1143345, 1158969, 1160063, 1168545, 1169835, 1177913, 1177995, 1178963, 1180545, 1188413, 1330485, 1331003, 1338519, 1340535, 1341795, 1349063, 1349385, 1350645, 1350699, 1357419, 1357463, 1357545, 1360149, 1369545, 1385769, 1385895, 1387185, 1387703, 1388445, 1529453, 1530795, 1537013, 1537095, 1538385, 1538903, 1538985, 1539645, 1546545, 1547835, 1549149, 1555995, 1556963, 1559145, 1566735, 1567335, 1567995, 1568595, 1574813, 1577445, 1585635, 1587495, 1735463, 1738149, 1744869, 1748145, 1754445, 1757049, 1763813, 1774635, 1776495, 1782795, 1784085, 1785399, 1785945, 1926353, 1926435, 1933913, 1934963, 1944413, 1945995, 1946049, 1954185, 1954703, 1955445, 1955499, 1962263, 1962345, 1963313, 1971713, 1971795, 1972763, 1974399, 1982213, 1982535, 1983135, 1983795, 1984395, 2124803, 2125599, 2132319, 2132363, 2133413, 2133735, 2141769, 2143185, 2143703, 2143785, 2144499, 2145045, 2153153, 2154495, 2160713, 2163399, 2163945, 2170163, 2172135, 2181503, 2182299] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([140303, 149235, 150549, 166845, 168135, 168735, 169449, 178185, 178899, 179445, 185663, 187553, 197003, 197085, 197745, 197799, 198345, 348945, 355763, 356813, 358395, 358449, 358995, 365169, 376035, 376635, 377349, 386799, 393563, 395535, 537285, 544719, 544763, 546135, 546653, 547995, 554295, 557445, 563663, 575799, 582645, 585249, 585795, 594645, 595245, 745845, 753713, 754035, 755295, 755895, 762113, 762195, 763163, 764085, 771519, 772613, 772935, 773453, 773535, 781013, 782903, 784245, 790419, 790463, 791513, 791835, 792353, 793695, 934185, 943035, 944349, 952485, 953085, 954345, 960563, 963249, 969969, 971385, 979419, 979463, 980513, 982695, 988869, 991599, 1133895, 1140069, 1141163, 1142003, 1142799, 1149563, 1150613, 1150935, 1151535, 1160385, 1161645, 1161699, 1171149, 1177869, 1179885, 1187363, 1189253, 1189995, 1331799, 1332345, 1338563, 1339613, 1347969, 1351245, 1358513, 1358835, 1359353, 1366913, 1368885, 1377413, 1377735, 1385813, 1386863, 1529535, 1530249, 1546419, 1555869, 1555913, 1557285, 1557803, 1558545, 1558599, 1565319, 1565363, 1565445, 1574895, 1576185, 1578045, 1584263, 1586153, 1586895, 1736513, 1736835, 1737435, 1738695, 1745963, 1746285, 1746803, 1747545, 1747599, 1754319, 1754363, 1764863, 1765703, 1773219, 1773345, 1774313, 1775153, 1782669, 1784685, 1927149, 1936545, 1937145, 1943319, 1943445, 1952813, 1954785, 1962219, 1964895, 1964949, 1973603, 1974345, 1974945, 1981119, 1983053, 1983849, 2124885, 2132445, 2134995, 2135049, 2135595, 2141895, 2144445, 2151219, 2151263, 2160795, 2170245, 2172795, 2172849, 2179695, 2180663] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([139785, 140303, 140385, 141045, 141099, 141645, 147819, 147863, 147945, 148913, 149235, 149753, 149835, 150495, 150549, 151095, 157269, 157313, 157395, 158363, 158685, 159203, 159285, 159945, 159999, 160545, 166719, 166763, 166845, 167813, 168135, 168653, 168735, 169395, 169449, 169995, 176169, 176213, 176295, 177263, 177585, 178103, 178185, 178845, 178899, 179445, 185619, 185663, 185745, 186713, 187035, 187553, 187635, 188295, 188349, 188895, 195069, 195113, 195195, 196163, 196485, 197003, 197085, 197745, 197799, 198345] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
