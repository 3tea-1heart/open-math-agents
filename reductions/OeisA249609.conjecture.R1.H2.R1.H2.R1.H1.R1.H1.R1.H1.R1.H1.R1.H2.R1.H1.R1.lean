import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and column-23 reduction
   for OeisA249609 progression 3240*q + 209 on 51 classes mod 198450.
   Unconditionally proves 282/561 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (138 finite column-23 checks) and H2 (141 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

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
private def orb1 : Orbit := (3556553, 1807074, [
  (360,1160428,1), (720,513782,1), (1080,3423689,0), (1199,2945577,0), (1440,2777043,0), (1800,2130397,0), 
  (2160,1483751,0), (2520,837105,1), (2880,190459,0), (3240,3100366,0), (3600,2453720,1), (3960,1807074,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 9664834061, [
  (119,2027036953,1), (1080,5867405426,1), (7560,3248489126,1), (7679,3860278363,1), (8640,9533888246,1), (15120,6914971946,0), 
  (15239,5693519773,0), (16200,3117543311,0), (22680,498627011,1), (22799,7526761183,1), (23760,6784026131,0), (30240,4165109831,1), 
  (30359,9360002593,1), (31320,367681196,0), (37800,7831592651,1), (37919,1110416248,0), (38880,4034164016,1), (45360,1415247716,0), 
  (45479,2943657658,1), (46440,7700646836,0), (52920,5081730536,0), (53039,4776899068,1), (54000,1284301901,0), (60480,8748213356,0), 
  (60599,6610140478,0), (61560,4950784721,1), (68040,2331868421,1), (68159,8443381888,1), (69120,8617267541,1), (75600,5998351241,1), 
  (75719,193795543,1), (76680,2200922606,0), (83160,9664834061,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 155975671006, [
  (78120,167823995956,0), (134939,214600935203,1), (174539,161862162578,1), (399539,107177965703,0), (567000,311510858506,0), (645120,323359183456,0), 
  (796320,149263463581,1), (839279,277672181903,0), (1268939,10849839578,1), (1362420,51340484581,1), (1381320,343954017331,0), (1552439,49733636453,0), 
  (1592039,356281146953,1), (1984500,341062544131,0), (2100539,340480746953,0), (2256779,112804883153,0), (2835000,215079042256,0), (3082320,91987013581,0), 
  (3234539,136729651328,0), (3277379,109072038653,1), (3631320,208366834831,0), (3649320,247522201081,0), (3674279,307223867528,0), (3763620,100943865331,0), 
  (4252500,244630727881,0), (4330620,256479052831,1), (4387439,79285322078,0), (4427039,26546549453,1), (4481820,82383332956,0), (4499820,121538699206,0), 
  (4652039,331148635703,0), (4670939,118169118953,0), (4694879,303491023028,1), (4710539,65430346328,1), (4935539,10746149453,1), (5047920,343746637081,0), 
  (5315339,76525189703,1), (5375279,181240365653,0), (5804939,273704306453,1), (5828879,99739927403,0), (5917320,151090384831,1), (6088439,312588103328,1), 
  (6112379,138623724278,1), (6128039,259849330703,0), (6180300,270449569006,0), (6509279,336775553153,0), (6732839,270944174078,1), (6749820,345237799831,0), 
  (6792779,16373066903,0), (7030800,144466067131,0), (7222439,108837007703,1), (7262039,56098235078,1), (7315920,247314820831,1), (7334820,180642070456,1), 
  (7449120,34063734706,0), (7545539,94982031953,0), (7938000,177750597256,1), (8054039,79181631953,1), (8185320,54658568581,0), (8448300,174017752756,0), 
  (9035820,287961349831,0), (9230879,207059206778,1), (9298800,48034250881,1), (9471539,273600616328,0), (9567839,300495859703,0), (9602820,84210254206,0), 
  (9627779,45924752528,1), (9639000,285069876631,1), (9851339,339379656578,1), (10206000,81318781006,1), (10453320,317513035456,0), (10624439,216156287078,0), 
  (10664039,163417514453,0), (10716300,77585936506,0), (11001420,180434690206,0), (11268839,174512357828,1), (11758439,12405191453,0), (11870820,347064721081,1), 
  (11907000,188638060381,0), (12133800,107137622131,0), (12306539,303152301953,1), (12474000,344173247881,1), (12686339,9645059078,0), (12746279,114360235028,1), 
  (12984300,340440403381,1), (13199879,32859796778,0), (13215539,154085403203,1), (13269420,84002873956,0), (13402620,230038070956,0), (13459439,245707972703,0), 
  (13499039,192969200078,1), (13891500,14438650381,0), (14007539,177168800078,1), (14120820,211477538581,0), (14163779,308779219403,1), (14401800,10705805881,1), 
  (14686920,113554559581,1), (14820120,259589756581,0), (14876939,80840673953,0), (14916539,28101901328,0), (14971320,85494036706,0), (14989320,124649402956,1), 
  (15184379,305046374903,1), (15252300,244008587131,0), (15425039,12301501328,1), (15521339,39196744703,0), (15537420,346857340831,1), (15592500,121757929756,0), 
  (15670620,133606254706,0), (15804839,78080541578,1), (15819300,40257491506,0), (16159500,277293117256,1), (16237620,289141442206,0), (16334039,222520885703,1), 
  (16388820,115045722331,0), (16406820,154201088581,1), (16559039,167836688828,0), (16577939,314143455203,1), (16617539,261404682578,1), (16669800,273560272756,1), 
  (16842539,206720485703,1), (16954920,17122743331,0), (17088120,163157940331,1), (17239320,348348503581,0), (17282279,17928418778,1), (17711939,110392359578,1), 
  (17735879,295714263653,1), (17805420,250425524581,1), (17806320,144597407956,1), (17824320,183752774206,1), (18019379,334598060528,0), (18087300,303111958381,0), 
  (18260039,41853186953,0), (18416279,173463606278,0), (18505620,192709625956,0), (18639839,107632227203,1), (19169039,252072571328,0), (19222920,279977210206,0), 
  (19436879,169730761778,1), (19452539,290956368203,0), (20057339,302051211578,1), (20074320,48165591706,1), (20092320,87320957956,1), (20355300,206680142131,1), 
  (20773620,96277809706,1), (21205800,80696640256,1), (21378539,110288669453,0), (21474839,137183912828,0), (21624120,329580590956,1), (21758339,176067709703,0), 
  (22191120,125829495331,0), (22360320,350175424831,0), (22623300,110248325881,1), (22952279,77031790028,1), (23041620,359132276581,1), (23665439,208379527703,1), 
  (23758920,87113577706,0), (23892120,233148774706,1), (24381000,17549354131,0), (24593339,205619395328,1), (24610320,214588242331,1), (24653279,310334571278,1), 
  (25106879,228834133028,0), (25122539,350059739453,1), (25195320,49992512956,0), (25390379,267717929903,0), (25631039,334259339453,0), (26070779,145467272528,1), 
  (26308800,43368195256,0), (26783939,276815010203,0), (26878320,118156426081,0), (27091379,141734428028,0), (27445320,273691613581,1), (27463320,312846979831,1), 
  (27488279,339886256903,1), (27499500,154420319131,0), (27577620,166268644081,1), (27711839,274054877828,1), (28144620,321803831581,0), (28295820,147708111706,1), 
  (28484939,150831508328,1), (28508879,336153412403,1), (28524539,98092735703,1), (28576800,306222662131,0), (28861920,49785132706,1), (28905779,175018958153,0), 
  (28917000,183972004756,1), (28995120,195820329706,1), (29129339,109187579078,0), (29146320,21724609831,0), (29712420,283087913956,1), (29767500,57988502881,1), 
  (29845620,69836827831,1), (29942039,292511720078,1), (29994300,335774347756,1), (30167039,237827523203,0), (30323279,10151659403,1), (30412620,225372015331,0), 
  (30546839,303606563453,0), (30844800,209790845881,0), (31060379,326821301153,1), (31129920,312639599581,1), (31148820,245966849206,0), (31359539,127644421328,0), 
  (31584539,72960224453,1), (31752000,243075376006,0), (31868039,111844021328,1), (31981320,80827981081,1), (31999320,119983347331,1), (32024279,243454440653,0), 
  (32547420,342191285206,1), (32737439,15515895203,0), (32777039,322063405703,1), (32831820,314130762331,0), (32849820,353286128581,1), (33002039,267379208828,0), 
  (33044879,239721596153,0), (33381839,333158249078,0), (33416820,149535032956,1), (33531120,2956697206,1), (33665339,12755762828,1), (34020000,146643559756,1), 
  (34154939,209934879578,0), (34438439,248818676453,0), (34462379,74854297403,1), (34478039,196079903828,0), (34703039,141395706953,1), (34815420,245759468956,1), 
  (34859279,273006126278,0), (35082839,207174747203,1), (35572439,45067580828,1), (35665920,119775967081,0), (35666820,13947850456,1), (35684820,53103216706,0), 
  (35879879,269273281778,1), (36120539,335814691328,0), (36276779,108138827528,0), (36366120,62060068456,1), (36500339,42307448453,1), (36989939,239486565203,0), 
  (37013879,65522186153,0), (37029539,186747792578,1), (37273439,278370362078,0), (37313039,225631589453,1), (37538039,170947392578,1), (37705500,79763429131,1), 
  (37934820,276802317331,1), (38215800,76030584631,0), (38556000,313066210381,1), (38690939,113503063328,1), (38955539,6080093828,0), (38998379,337708764278,1), 
  (39066300,309333365881,1), (39352320,306354002956,1), (39395279,176574310028,1), (39406500,187082708506,1), (39633300,105582270256,0), (40051620,354466220956,1), 
  (40148039,255183275078,0), (40202820,180370501081,1), (40220820,219525867331,0), (40431539,294067071953,0), (40656539,239382875078,0), (40902120,228482719081,1), 
  (41036339,305161915328,0), (41619420,315750303331,1), (41752620,102499217206,0), (41809439,181938545828,0), (41833379,7974166778,0), (41849039,129199773203,1), 
  (41901300,9150454006,1), (42074039,74515576328,1), (42470820,83938684831,0), (42513779,245009792528,1), (42751800,242453235256,1), (43055820,278629238581,1), 
  (43775039,307818357578,0), (43888320,113490370456,1), (43931279,80142493778,0), (44454420,15567391456,0), (44509500,149754263506,0), (44668379,37525852403,0), 
  (44756820,26662234831,1), (44951879,76409649278,1), (45019800,146021419006,1), (45305820,143042056081,1), (45360000,23770761631,0), (45438120,35619086581,0), 
  (46061939,46622932703,1), (46156320,17058554206,0), (46345439,85506729578,0), (46385039,32767956953,0), (46437300,175573104631,1), (46610039,337370043203,0), 
  (46766279,109694179403,0), (46777500,53322447256,0), (46989839,43862800328,0), (47049779,148577976278,0), (47479439,241041917078,0), (47503379,67077538028,1), 
  (47591820,85765606081,1), (47762939,279925713953,1), (47854800,205124790256,0), (48027539,172502744453,0), (48183779,304113163778,1), (48195000,82874132881,1), 
  (48273120,94722457831,1), (48705300,79141288381,1), (48896939,76174618328,0), (48936539,23435845703,0), (48990420,181990042081,1), (49009320,115317291706,0), 
  (49123620,328025239081,1), (49204379,300380319278,1), (49612500,112425818506,1), (49884779,178129661903,1), (50122800,108692974006,1), (50407920,211541727706,0), 
  (50597939,309477399578,0), (50621879,135513020528,1), (50637539,256738626953,1), (50710320,222636571081,0), (50973300,341995755256,1), (51146039,240938226953,0), 
  (51242339,267833470328,0), (51302279,13262363153,1), (51540300,138244659631,0), (51880500,15994002256,0), (51958620,27842327206,1), (52055039,91871328203,1), 
  (52109820,213032890456,1), (52127820,252188256706,0), (52322879,9529518653,0), (52390800,12261157756,1), (52675920,115109911456,0), (52809120,261145108456,0), 
  (52943339,141849968453,1), (53003279,246565144403,0), (53432939,339029085203,0), (53456879,165064706153,0), (53527320,242584576081,0), (53545320,281739942331,0), 
  (53581500,123313281631,0), (53716439,18626598953,1), (53740379,203948503028,1), (54148500,278848469131,0), (54226620,290696794081,0), (54360839,336268952828,0), 
  (54420779,81697845653,0), (54658800,275115624631,1), (55173539,160306810703,1), (55566000,308400154756,1), (55778339,171401654078,0), (55795320,146152759831,0), 
  (55838279,276116830028,0), (56076300,304667310256,0), (56494620,194264977831,0), (56575379,233500188653,1), (56645820,20169257956,1), (56816039,300041598203,0), 
  (57195839,6534355328,1), (57211920,281532562081,1), (57345120,68281475956,0), (57493800,334218995881,1), (57834000,211968338506,0), (57912120,223816663456,0), 
  (58008539,189858496328,0), (58063320,49720943581,1), (58252439,281481065828,1), (58276379,107516686778,1), (58629420,311084247706,0), (58673279,305668515653,1), 
  (58762620,97833161581,0), (59410379,263051874278,1), (59480820,79272629206,0), (59498820,118427995456,0), (59535000,319287617881,1), (59669939,116613767078,1), 
  (59693879,301935671153,1), (59761800,237787179631,1), (59934539,9190797578,0), (60090779,140801216903,1), (60102000,115536522256,0), (60374279,179685013778,0), 
  (60827879,98184575528,0), (60897420,214652431456,0), (60916320,147979681081,1), (61111379,137068372403,0), (61127039,258293978828,1), (61352039,203609781953,1), 
  (61791779,14817715028,1), (62029800,141355363381,1), (62314920,244204117081,0), (62370000,19104706006,0), (62504939,146165452703,1), (63166320,12392498581,0), 
  (63209279,209236699403,0), (63220500,252407487256,1), (63298620,264255812206,1), (63865620,60504716581,1), (63962039,287845664453,1), (64016820,245695279831,1), 
  (64187039,233161467578,1), (64205939,20181950828,1), (64229879,205503854903,1), (64470539,272045264453,1), (64582920,147772300831,0), (64626779,44369400653,0), 
  (64638000,281959172881,1), (64850339,337824304703,0), (64867320,119711777956,0), (65339939,175717138328,0), (65363879,1752759278,1), (65433420,21788798956,0), 
  (65452320,314402331706,0), (65488500,155975671006,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 12607655293, [
  (56700,235334043793,1), (102179,354619808159,0), (283500,48380748418,1), (346680,296561581318,0), (385679,192863213159,0), (669179,31106618159,0), 
  (810299,148594442459,0), (1009379,339999500534,1), (1169280,334206034318,1), (1190700,19140133168,1), (1292879,178242905534,1), (1377299,184367535584,0), 
  (1388999,247267940459,0), (1417500,191473120918,1), (1660799,22610940584,0), (1955999,283041033584,0), (2028780,197433821818,0), (2170980,77365594693,1), 
  (2324700,162232505668,1), (2756999,139677091709,0), (2898180,259233136318,0), (3304980,220457967193,1), (3323999,175450184834,1), (3437280,261104496193,1), 
  (3969000,154144675918,0), (4032180,43039225693,0), (4819500,261463955293,0), (4854780,80683678693,1), (5103000,297237048418,0), (5205179,317291363159,1), 
  (5261879,69368274284,1), (5545379,266897962409,0), (5572980,147356429068,0), (5772179,353064456284,0), (5856480,183129522193,0), (5953500,45270044668,0), 
  (6010200,267996433168,1), (6196799,308795685584,0), (6237000,81043137793,1), (6480299,147039090584,1), (6622679,227080954409,0), (6706980,290448801568,0), 
  (6775499,48182900459,0), (6962879,176687553659,1), (7047299,182812183709,1), (7122780,7582140568,0), (7246379,14930958659,1), (7342499,83955993584,1), 
  (7614299,218585276834,0), (7717680,148803153193,0), (7897799,56828681834,1), (7909499,119729086709,0), (8143499,299878334834,1), (8256780,150674513068,1), 
  (8278200,194894895043,1), (8476499,155502179834,1), (8851680,291895525693,0), (8993999,173894832959,1), (9119099,100235343209,1), (9258480,253120356568,0), 
  (9277499,12138237959,1), (9399780,49675393693,0), (9402599,297765031334,1), (9412200,337987267543,1), (9674280,329539978693,1), (9844499,47911331084,0), 
  (9985680,75701615068,0), (10250280,156994673068,0), (10533780,192767766193,1), (10829700,157566450043,1), (11442179,351509104409,1), (11526480,180018818443,0), 
  (11667780,335860138693,1), (11725679,189752509409,1), (11963700,300658822543,1), (12190500,113705527168,0), (12253680,2600076943,0), (12292679,225525602534,0), 
  (12349379,336888796784,1), (12576179,63769007534,0), (12728999,244157236709,0), (12943980,358884284068,0), (13012499,82400641709,0), (13097700,84464911918,1), 
  (13199879,210905294909,1), (13295999,279930329834,1), (13567799,55273329959,0), (13935780,262758600568,0), (14231700,227557284418,1), (14429999,351476516084,0), 
  (14458500,40603989043,0), (14663999,172339481084,1), (14789099,98679991334,1), (14805180,324557915068,1), (15072599,296209679459,0), (15211980,285782745943,1), 
  (15344280,326429274943,1), (15353280,82337783068,1), (15514499,46355979209,1), (15639599,331982772584,1), (15649200,47136466918,1), (15876000,219469454668,0), 
  (15939180,108364004443,0), (16203780,189657062443,1), (16478280,110235364318,0), (16761780,146008457443,1), (16783200,190228839418,0), (17010000,3275544043,0), 
  (17395679,188197157534,1), (17452379,299560351784,0), (17479980,212681207818,0), (17621280,9236244943,0), (17679179,26440562534,1), (17735879,137803756784,1), 
  (17895780,289100829943,0), (17917200,333321211918,0), (18103799,341458074959,0), (18207180,35262466318,0), (18246179,62213655659,0), (18387299,179701479959,0), 
  (18869879,209349943034,1), (18897480,32260390318,0), (18954299,215474573084,0), (18965999,278374977959,0), (19249499,116618382959,1), (19278000,289460289043,0), 
  (19889280,295420989943,1), (20050499,332540724209,1), (20163780,215999291818,0), (20333999,170784129209,1), (20900999,206557222334,1), (21026099,132897732584,1), 
  (21165480,318445135318,1), (21297780,359091664318,0), (21581280,35578474318,0), (21876599,6914230709,0), (22431780,142897753693,0), (22680000,164840293,0), 
  (22736700,222891228793,1), (23122379,298004999909,0), (23405879,136248404909,0), (23433480,245343597193,0), (23574780,41898634318,1), (23689379,333778093034,0), 
  (23716980,281116690318,0), (23849280,321763219318,1), (23870700,6697318168,0), (23916179,60658303784,1), (24057299,178146128084,1), (24097500,179030305918,0), 
  (24199679,258187991909,1), (24340799,16389533084,0), (24624299,213919221209,0), (24635999,276819626084,0), (24907799,52162626209,1), (25004700,149789690668,0), 
  (25106879,243567684284,1), (25202999,312592719209,0), (25474799,87935719334,1), (25578180,246790321318,0), (25769999,348365812334,1), (26003999,169228777334,0), 
  (26138700,292882063168,1), (26712180,30596410693,0), (26854499,43245275459,1), (26979599,328872068834,0), (27137999,240774963584,1), (27260280,147662561818,1), 
  (27263099,167115473834,0), (27272700,76688152543,1), (27534780,68240863693,1), (27556200,112461245668,0), (27783000,284794233418,0), (28110780,254981841193,1), 
  (28394280,290754934318,0), (28690200,255553618168,0), (28917000,68600322793,1), (28980180,316781155693,1), (29019179,23329858784,1), (29075879,134693053034,0), 
  (29302679,220859546909,0), (29359379,332222741159,0), (29386980,278005986568,1), (29528280,74561023693,0), (29586179,59102951909,1), (29642879,170466146159,1), 
  (29670480,313779079693,0), (29767500,175919602168,1), (29802780,354425608693,0), (29824200,39359707543,1), (29869679,256632640034,0), (29926379,8709551159,1), 
  (30010799,14834181209,1), (30051000,211692695293,0), (30436679,292405733159,1), (30577799,50607274334,1), (30589499,113507679209,0), (30662280,217653396193,0), 
  (30776879,242012332409,0), (30936780,138231698068,1), (30958200,182452080043,0), (31185000,354785067793,0), (31428299,283910055584,1), (31531680,279452710693,0), 
  (31711799,122153460584,0), (31796280,1459485568,0), (32290499,220826958584,0), (32319000,138591157168,1), (32649599,327316716959,0), (32665680,63258800068,0), 
  (32807999,239219611709,0), (32933099,165560121959,0), (33736500,317456622793,0), (33799680,206351172568,0), (34064280,287644230568,1), (34206480,167576003443,0), 
  (34622280,243995625568,0), (34643700,288216007543,1), (34870500,101262712168,0), (35340480,310668375943,0), (35481780,107223413068,1), (35596379,7154199284,1), 
  (35623980,346441469068,0), (35756280,27801714943,0), (35823179,93320693159,0), (35879879,204683887409,0), (35964299,210808517459,0), (36247799,49051922459,1), 
  (36390179,129093786284,0), (36542999,309482015459,1), (36615780,250315785568,0), (36730379,78700385534,0), (36757980,130247558443,1), (36890280,170894087443,0), 
  (37098299,282354703709,0), (37381799,120598108709,0), (37393499,183498513584,1), (37676999,21741918584,0), (37749780,34121874943,0), (37891980,273339930943,0), 
  (38194499,40134571709,1), (38243999,57515011709,0), (38477999,237664259834,1), (38619180,95921189443,0), (38761499,75907664834,0), (38886599,2248175084,0), 
  (39025980,57146020318,1), (39167280,212987340568,0), (39170099,199777863209,1), (39179700,142012931293,0), (39328499,111680757959,0), (39441780,133565642443,0), 
  (39463200,177786024418,1), (39690000,350119012168,1), (39737099,235550956334,0), (39753180,239013561943,0), (40292280,240884921818,0), (40301280,356079713068,0), 
  (40540500,98152008418,1), (40597200,320878396918,0), (40824000,133925101543,1), (40887180,22819651318,0), (40982879,167355442409,1), (41209679,253521936284,0), 
  (41293980,343330765318,1), (41493179,91765341284,0), (41577480,19817575318,0), (41776679,289295029409,0), (42021180,165912023818,1), (42060179,127538434409,1), 
  (42116879,238901628659,1), (42201299,245026258709,0), (42343679,325068122534,0), (42427980,127136854693,0), (42569280,282978174943,1), (42711480,162909947818,1), 
  (42843780,203556476818,1), (42865200,247776858793,1), (42967379,112918126784,1), (43063499,181943161709,0), (43335299,316572444959,0), (43864499,38579219834,1), 
  (43977780,346648849318,0), (43999200,31582948168,0), (44197499,253489347959,0), (44431499,74352312959,1), (44556599,692823209,0), (44714999,271882001084,1), 
  (44998499,110125406084,1), (45123599,36465916334,1), (45133200,174675320668,0), (45416700,210448413793,1), (45565499,145898499209,0), (45690599,72239009459,0), 
  (46494000,130814397793,1), (46936379,4043495534,1), (47163179,90209989409,1), (47219879,201573183659,1), (47446679,287739677534,0), (47503379,39816588659,1), 
  (47530980,52479964693,1), (47628000,273906770293,0), (47663280,93126493693,0), (47684700,137346875668,0), (47871299,243470906834,1), (47974680,198574413193,1), 
  (48013679,323512770659,0), (48381480,159799244068,1), (48721799,117487404959,1), (48797280,236218866193,1), (49300499,216160902959,0), (49392180,18153595693,0), 
  (49817999,234553556084,0), (50510099,196667159459,1), (50526180,161245968193,0), (50668499,108570054209,0), (50793599,34910564459,0), (51074280,278312119318,0), 
  (51077099,232440252584,0), (51235499,144343147334,0), (51597000,56157507793,1), (51644099,268213345709,0), (51924780,26345115568,1), (52066980,265563171568,1), 
  (52447500,163476787168,1), (52833179,88654637534,0), (53116679,286184325659,1), (53342280,205210581193,0), (53400179,124427730659,1), (53484480,85142354068,0), 
  (53740379,74034329909,1), (53824799,80158959959,1), (53928180,231236802568,0), (54108299,277688648084,0), (54403499,178832457959,1), (54590879,307337111159,0), 
  (54618480,228234726568,1), (54675299,313461741209,0), (54686999,17075862959,0), (54750780,268881255568,0), (54970499,214605551084,0), (54999000,126148342168,0), 
  (55242299,349234834334,1), (55345680,50815985068,0), (55525799,187478239334,1), (55537499,250378644209,0), (55752480,12040815943,0), (55906200,96907726918,0), 
  (56054999,268771297334,0), (56133000,269240714668,0), (56338499,107014702334,0), (56747099,230884900709,1), (56886480,155133188443,0), (57018780,195779717443,1), 
  (57027780,310974508693,1), (57030599,69128305709,1), (57040200,240000099418,1), (57188999,340317483584,0), (57314099,266657993834,1), (57550500,88819897168,1), 
  (57597599,104901398834,0), (57613680,337000730068,0), (58436280,15358899943,1), (58457700,59579281918,1), (58684500,231912269668,0), (58843379,36705884909,1), 
  (59154480,82031650318,1), (59295780,237872970568,1), (59410379,72478978034,0), (59437980,117804743443,1), (59535000,339231549043,1), (59570280,158451272443,1), 
  (59591700,202671654418,1), (59637179,158645471909,1), (59693879,270008666159,0), (59778299,276133296209,1), (59818500,15718359043,0), (59977379,108252071159,0), 
  (60288480,225124022818,1), (60356999,15520511084,0), (60571980,260897115943,0), (60628799,150149794334,1), (60640499,213050199209,1), (60704280,301543644943,0), 
  (60725700,345764026918,0), (60912299,347679482459,1), (60923999,51293604209,1), (61207499,248823292334,0), (61479299,24166292459,0), (61490999,87066697334,1), 
  (61563780,164771432443,1), (61838280,85349734318,0), (62008499,105459350459,1), (62057999,122839790459,0), (62291999,302989038584,1), (62417099,229329548834,0), 
  (62433180,226570746943,0), (62575499,141232443584,1), (62981280,343636898068,0), (62984099,265102641959,0), (62993700,272662488793,0), (63255780,264215199943,1), 
  (63425999,15248941709,0), (63551099,300875735084,0), (63567180,10376836318,0), (63831780,91669894318,1), (63973980,330887950318,1), (64115280,127442987443,1), 
  (64354500,228801565918,0), (64740179,121317026909,1), (64796879,232680221159,0), (65023679,318846715034,0), (65080379,70923626159,0), (65249280,270535359943,0), 
  (65307179,157090120034,1), (65488500,12607655293,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 326732239681, [
  (584939,50888382353,0), (850500,200748737806,1), (1077300,119248299556,1), (1417500,356283925306,0), (1927800,352551080806,0), (2739539,202690725353,0), 
  (2835000,26549327806,0), (3023039,241574522228,1), (3345300,22816483306,1), (3685500,259852109056,1), (3703439,119323864853,0), (4157039,37823426603,1), 
  (4440539,76707223478,0), (4536000,133868607181,1), (5103000,289403794681,1), (5858039,271126207853,0), (5953500,163420292806,1), (7371000,192971978431,1), 
  (7955939,343294534853,1), (8239439,22892048603,1), (8976539,339561690353,1), (9639000,96540162181,1), (10110539,135810594728,1), (10489500,329842943431,1), 
  (11074439,52443734228,1), (11566800,122359003306,1), (11811539,9827092853,1), (12491939,246862718603,0), (12984300,151910688931,0), (13324500,29660031556,0), 
  (13512539,243129874103,1), (13834800,25927187056,1), (14192939,120879216728,0), (14646539,39378778478,1), (14742000,59211717181,1), (15252300,55478872681,0), 
  (15592500,292514498431,0), (16064039,233797762853,0), (16443000,166530996556,1), (16669800,85030558306,1), (17010000,322066184056,1), (17027939,150430902353,0), 
  (17765039,107814260978,1), (17860500,196082682181,0), (18048539,146698057853,1), (18711000,70099180306,1), (18937800,347885025181,0), (20146439,218866384853,0), 
  (20600039,137365946603,1), (21205800,251453208931,0), (21280439,15115289228,0), (21546000,129202551556,0), (22056300,125469707056,1), (22301039,11382444728,1), 
  (22396500,3219049681,1), (22623300,281004894556,0), (22963500,158754237181,0), (22981439,248418070478,0), (23718539,205801429103,0), (23814000,32770735306,0), 
  (24002039,244685225978,1), (24664500,266073516556,1), (25419539,79817927228,1), (25816439,277969756103,0), (26099939,316853552978,0), (26837039,274236911603,1), 
  (27233939,113102457353,1), (27499500,325176887806,1), (27517439,151986254228,1), (28254539,109369612853,1), (28350000,199193385931,1), (28576800,117692947681,1), 
  (28917000,354728573431,0), (28934939,346405238603,0), (29672039,303788597228,0), (30618000,102761569681,1), (31185000,258296757181,1), (31769939,16670641103,1), 
  (32507039,333340282853,1), (33112800,284115598306,1), (33470939,249973422353,0), (33924539,168472984103,0), (34303500,35881439056,0), (35625539,42489482228,0), 
  (35721000,65433124681,1), (35909039,81373279103,0), (36571500,298735905931,1), (36798300,217235467681,0), (37326539,275792263478,0), (37723439,114657809228,1), 
  (38006939,153541606103,0), (38460539,72041167853,0), (38744039,110924964728,1), (39140939,309076793603,0), (39424439,347960590478,0), (39878039,266460152228,0), 
  (39916800,354106432681,0), (41334300,24371835181,0), (41674500,261407460931,0), (41862539,179360447228,1), (42525000,135423959056,0), (42751800,53923520806,0), 
  (43092000,290959146556,1), (43280039,14493148478,1), (43602300,287226302056,0), (44509500,320510832181,0), (44697539,208912132853,0), (45019800,316777987681,0), 
  (45870300,190794485806,1), (46115039,44044834103,0), (46437300,346329673306,1), (46795439,281080459853,1), (47816039,277347615353,0), (48478500,331398295306,1), 
  (49233539,112480316603,1), (49913939,349515942353,1), (50463000,157198885306,1), (51785039,103148205353,1), (51823800,27482538931,0), (52068539,142032002228,1), 
  (52731000,60767069056,1), (53581500,294069850306,0), (54432000,168086348431,0), (54999000,323621535931,1), (55509300,319888691431,1), (55583939,49333030478,1), 
  (56321039,6716389103,0), (56604539,45600185978,1), (56926800,349440377056,1), (57284939,282635811728,1), (57738539,201135373478,1), (58117500,101206217806,0), 
  (58344300,19705779556,0), (58684500,256741405306,1), (58702439,117768512978,0), (59439539,75151871603,0), (59535000,130757903431,1), (61140539,308454652853,0), 
  (61462800,156576744556,0), (62274539,104703557228,0), (62370000,189861274681,0), (62880300,186128430181,0), (62954939,341739182978,1), (63692039,299122541603,0), 
  (64297800,215680115806,0), (64655939,215755681103,1), (65393039,173139039728,0), (65488500,326732239681,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 271139066893, [
  (131339,261713126984,1), (755039,49563131234,1), (1190700,277671544768,1), (1417500,90718249393,1), (2268000,198037528768,0), (2551500,233810621893,0), 
  (3458700,204570006643,0), (3685500,17616711268,0), (4819500,160709083768,1), (4950839,26854993859,1), (5234339,224384681984,1), (5291039,335747876234,1), 
  (5801339,260157775109,0), (5858039,12234686234,0), (6425039,48007779359,1), (6708539,245537467484,0), (6860700,274560841018,0), (7371000,123380638768,0), 
  (8221500,230699918143,0), (8278200,94140023518,0), (8505000,266473011268,0), (9355500,14506007518,0), (9412200,237232396018,1), (10677539,136662836234,1), 
  (10773000,193371473143,0), (10904339,222829330109,0), (11187839,61072735109,1), (11471339,258602423234,1), (11811539,208209022484,0), (11907000,336463845643,0), 
  (12662039,82225520609,0), (12814200,307223230393,1), (14175000,263362307518,0), (14458500,299135400643,1), (15309000,47168396893,1), (15365700,269894785393,1), 
  (15592500,82941490018,0), (16574339,221273978234,1), (16631039,332637172484,1), (17141339,257047071359,0), (17481539,206653670609,0), (17633700,196793247268,0), 
  (17860500,9839951893,0), (18332039,80670168734,1), (18615539,278199856859,0), (19051200,16372429768,0), (20185200,159464802268,0), (21262500,79830786268,1), 
  (21319200,302557174768,1), (21546000,115603879393,0), (22868039,7568630609,0), (23151539,205098318734,0), (23435039,43341723734,0), (23718539,240871411859,0), 
  (24285539,276644504984,1), (24569039,114887909984,1), (25231500,221367806893,0), (26138700,192127191643,0), (26365500,5173896268,0), (27216000,112493175643,1), 
  (27272700,335219564143,0), (27499500,148266268768,1), (28481339,253936367609,1), (28538039,6013278734,1), (28764839,92179772609,1), (28821539,203542966859,0), 
  (29048339,289709460734,0), (29388539,239316059984,1), (29672039,77559464984,0), (29767500,75164730643,0), (30239039,113332558109,1), (30674700,45924115393,0), 
  (30958200,81697208518,0), (31185000,254030196268,1), (33169500,145155565018,0), (33453000,180928658143,0), (34434839,90624420734,1), (34587000,324021030643,1), 
  (34718339,288154108859,0), (35001839,126397513859,0), (35058539,237760708109,0), (35342039,76004113109,1), (35568839,162170606984,1), (35625539,273533801234,0), 
  (35721000,107827120018,0), (35852339,414011984,1), (36192539,309306894359,0), (36476039,147550299359,1), (37989000,34725581893,0), (38045700,257451970393,1), 
  (39406500,213591047518,0), (40313700,184350432268,0), (40540500,356683420018,1), (40728539,236205356234,0), (41295539,271978449359,0), (41447700,327442804768,0), 
  (41579039,110221854359,0), (41674500,140489509393,1), (42146039,145994947484,1), (42581700,111248894143,0), (42865200,147021987268,1), (43942500,67387971268,0), 
  (44226000,103161064393,1), (45076500,210480343768,1), (46494000,30059526268,1), (46908839,159059903234,0), (46965539,270423097484,0), (47192339,356589591359,0), 
  (47401200,818911018,1), (47475839,194832996359,1), (48099539,341969283734,0), (48818700,179684376643,1), (49896000,100050360643,1), (51030000,243142733143,1), 
  (51086700,106582838518,0), (52295339,319261146359,1), (52635539,268867745609,0), (53354700,33481300393,0), (53429339,31521049484,1), (53486039,142884243734,0), 
  (53581500,205814288143,1), (53712839,229050737609,1), (54336539,16900741859,0), (54999000,25393470643,0), (56983500,275805122518,0), (58174200,282337600393,0), 
  (58248839,155949199484,1), (58305539,267312393734,1), (58532339,353478887609,1), (58589039,105555798734,0), (58815839,191722292609,1), (58872539,303085486859,0), 
  (59308200,66143689768,1), (59382839,227495385734,0), (59439539,338858579984,0), (59535000,238476677518,1), (59666339,65738790734,0), (60290039,212875078109,1), 
  (60725700,245009155393,1), (61803000,165375139393,0), (61859700,28815244768,0), (62086500,201148232518,0), (62993700,171907617268,1), (64202339,351923535734,0), 
  (64259039,104000446859,0), (64542539,301530134984,1), (64826039,139773539984,0), (65488500,271139066893,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 631553452874, [
  (16200,725834439674,1), (22680,975286217249,1), (22799,348807999712,1), (38880,10870289774,0), (45360,260322067349,0), (61560,354603054149,0), 
  (84240,698335818524,1), (90839,335058689137,1), (106920,1042068582899,1), (129600,327104432999,0), (136080,576556210574,0), (152280,670837197374,0), 
  (158760,920288974949,1), (174960,1014569961749,1), (181440,205324825049,0), (181559,1022524217887,0), (197640,299605811849,0), (204120,549057589424,0), 
  (220320,643338576224,0), (243000,987071340599,0), (249480,177826203899,1), (249599,1008774907312,0), (265680,272107190699,0), (272160,521558968274,0), 
  (288360,615839955074,1), (294840,865291732649,1), (311040,959572719449,1), (317520,150327582749,1), (333720,244608569549,1), (340200,494060347124,1), 
  (340319,637543521787,1), (356400,588341333924,1), (362880,837793111499,1), (379080,932074098299,1), (385560,122828961599,1), (401760,217109948399,1), 
  (408240,466561725974,1), (408359,623794211212,1), (424440,560842712774,0), (430920,810294490349,1), (453600,95330340449,1), (469800,189611327249,0), 
  (476280,439063104824,0), (492480,533344091624,0), (498960,782795869199,1), (499079,252562825687,1), (515160,877076855999,1), (521640,67831719299,0), 
  (537840,162112706099,1), (544320,411564483674,1), (560520,505845470474,0), (567000,755297248049,1), (567119,238813515112,0), (583200,849578234849,1), 
  (589680,40333098149,1), (605880,134614084949,1), (612360,384065862524,1), (628560,478346849324,1), (635040,727798626899,1), (651240,822079613699,1), 
  (657720,12834476999,0), (657839,926279043862,1), (673920,107115463799,1), (680400,356567241374,0), (696600,450848228174,1), (703080,700300005749,1), 
  (725760,1044032770124,1), (725879,912529733287,0), (741960,79616842649,1), (748440,329068620224,1), (764640,423349607024,1), (771120,672801384599,1), 
  (787320,767082371399,1), (793800,1016534148974,1), (816480,301569999074,0), (816599,541298347762,1), (832680,395850985874,0), (839160,645302763449,0), 
  (855360,739583750249,0), (861840,989035527824,1), (884520,274071377924,0), (884639,527549037187,1), (907200,617804142299,1), (923400,712085129099,0), 
  (929880,961536906674,1), (946080,1055817893474,1), (952560,246572756774,1), (968760,340853743574,1), (975240,590305521149,0), (975359,156317651662,0), 
  (991440,684586507949,1), (997920,934038285524,0), (1014120,1028319272324,0), (1020600,219074135624,0), (1036800,313355122424,1), (1043280,562806899999,0), 
  (1043399,142568341087,0), (1059480,657087886799,1), (1065960,906539664374,0), (1082160,1000820651174,0), (1088640,191575514474,0), (1104840,285856501274,0), 
  (1111320,535308278849,1), (1127520,629589265649,1), (1134000,879041043224,0), (1134119,830033869837,1), (1150200,973322030024,0), (1156680,164076893324,1), 
  (1172880,258357880124,1), (1179360,507809657699,0), (1195560,602090644499,1), (1202040,851542422074,0), (1202159,816284559262,1), (1218240,945823408874,0), 
  (1224720,136578272174,1), (1240920,230859258974,1), (1270080,824043800924,0), (1286280,918324787724,1), (1292760,109079651024,1), (1292879,445053173737,1), 
  (1308960,203360637824,0), (1315440,452812415399,0), (1331640,547093402199,1), (1338120,796545179774,1), (1354320,890826166574,0), (1360800,81581029874,0), 
  (1360919,431303863162,1), (1377000,175862016674,1), (1383480,425313794249,1), (1399680,519594781049,1), (1406160,769046558624,0), (1422360,863327545424,0), 
  (1428840,54082408724,1), (1445040,148363395524,1), (1451520,397815173099,0), (1451639,60072477637,1), (1467720,492096159899,1), (1474200,741547937474,1), 
  (1490400,835828924274,1), (1496880,26583787574,1), (1513080,120864774374,1), (1519560,370316551949,0), (1519679,46323167062,1), (1535760,464597538749,0), 
  (1542240,714049316324,1), (1558440,808330303124,0), (1564920,1057782080699,0), (1581120,93366153224,1), (1587600,342817930799,1), (1603800,437098917599,0), 
  (1610280,686550695174,0), (1610399,733788695812,0), (1626480,780831681974,0), (1632960,1030283459549,1), (1649160,65867532074,0), (1655640,315319309649,1), 
  (1671840,409600296449,1), (1678320,659052074024,1), (1678439,720039385237,1), (1694520,753333060824,0), (1701000,1002784838399,0), (1717200,38368910924,1), 
  (1723680,287820688499,0), (1739880,382101675299,1), (1746360,631553452874,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 952824335149, [
  (218700,192523900024,1), (486119,406568327162,1), (860339,1061495894687,0), (1462979,828353092487,1), (1806300,621489947149,0), (2381519,1064082222662,0), 
  (2551500,1064809670149,1), (2770200,304509235024,1), (2993879,861948692987,1), (3411839,39629712812,1), (3912419,19818973787,0), (4357800,733475282149,1), 
  (5103000,98936155774,0), (5321700,416494570024,0), (5443200,113867533774,0), (5589119,518553662162,1), (5963339,95622380312,0), (6099419,529752195662,0), 
  (6463919,75811641287,0), (6565979,940338427487,1), (6909300,845460617149,0), (6983939,118019447312,1), (7873200,528479905024,0), (7994700,225852868774,1), 
  (8140619,574546329662,1), (8514839,151615047812,1), (8650919,585744863162,1), (9117479,996331094987,0), (9460800,957445952149,1), (9535439,174012114812,1), 
  (10036019,154201375787,1), (10546200,337838203774,0), (12587519,210194043287,1), (12757500,434892160774,0), (13097700,449823538774,1), (13199879,8060513612,1), 
  (13617839,263600382812,1), (14118419,243789643787,1), (14220479,30457580612,0), (14563800,103557772774,1), (14638439,285997449812,1), (15139019,266186710787,0), 
  (15309000,546877495774,0), (15527700,864435910024,1), (15649200,561808873774,0), (16669919,299782311287,1), (17860500,658862830774,1), (18079200,976421245024,0), 
  (18346619,798516999662,0), (18720839,375585717812,0), (18856919,809715533162,0), (19221419,355774978787,1), (19323479,142442915612,1), (19666800,327528442774,1), 
  (20242019,378172045787,0), (20412000,770848165774,0), (20630700,10547730649,1), (20752200,785779543774,0), (20854379,176038516112,1), (21272339,431578385312,0), 
  (21408419,865708200662,0), (22218300,439513777774,1), (22963500,882833500774,1), (23182200,122533065649,0), (23303700,897764878774,0), (23449619,910502334662,0), 
  (23823839,487571052812,1), (24324419,467760313787,1), (24769800,551499112774,1), (24844439,509968119812,1), (25345019,490157380787,1), (25733700,234518400649,1), 
  (25855200,1009750213774,0), (26375339,543563720312,1), (26977979,310420918112,0), (28066500,28945321399,0), (28552619,1022487669662,0), (29947439,621953454812,0), 
  (30958200,155862034399,1), (31060379,400009186112,0), (31478339,655549055312,1), (31978919,635738316287,0), (32424300,887455117774,1), (32498939,677946122312,0), 
  (33169500,252915991399,0), (33509700,267847369399,1), (33655619,56614155287,0), (34632479,478398920612,1), (34975800,999440452774,1), (35721000,364901326399,0), 
  (35939700,682459740649,0), (36061200,379832704399,1), (36207119,112606822787,0), (36717419,123805356287,1), (37081919,747723651287,0), (37527300,33566938399,0), 
  (38272500,476886661399,0), (38714879,567987188612,1), (40078800,145552273399,0), (40654019,826113385787,1), (40824000,588871996399,1), (41164200,603803374399,0), 
  (41266379,623979856112,1), (41310119,224592157787,1), (41684339,879519725312,1), (41820419,235790691287,0), (42630300,257537608399,0), (43205519,882106053287,1), 
  (43594200,1018415745649,0), (43715700,715788709399,1), (43861619,280584825287,0), (44235839,935512392812,1), (44736419,915701653787,1), (44838479,702369590612,0), 
  (45256439,957909459812,0), (45757019,938098720787,0), (45927000,812842666399,1), (46145700,52542231274,1), (46267200,827774044399,0), (46369379,735965191112,1), 
  (46787339,991505060312,1), (47287919,971694321287,1), (47807939,1013902127312,1), (48308519,994091388287,0), (48478500,924828001399,1), (48818700,939759379399,1), 
  (49338839,1047497727812,0), (49474919,403768693787,1), (49839419,1027686988787,1), (50284800,593493613399,0), (50860019,1050084055787,0), (51030000,1036813336399,1), 
  (51248700,276512901274,0), (51370200,1051744714399,0), (51516119,448562827787,1), (52390919,5820806912,1), (52492979,870347593112,0), (52836300,705478948399,0), 
  (53411519,28217873912,1), (53800200,388498236274,0), (53921700,85871200024,0), (54441839,81624213437,1), (54942419,61813474412,1), (55044479,926340260612,0), 
  (55387800,817464283399,1), (56351700,500483571274,0), (56473200,197856535024,0), (56575379,959935861112,1), (57129419,571746696287,1), (57939300,929449618399,0), 
  (58514519,140203208912,1), (58684500,294910492024,1), (58903200,612468906274,1), (59126879,1015928528612,1), (59544839,193609548437,1), (59680919,627739363787,1), 
  (60565439,216006615437,1), (61066019,196195876412,1), (61454700,724454241274,1), (61678379,1071921196112,0), (61722119,672533497787,0), (62096339,249602215937,0), 
  (62596919,229791476912,1), (63042300,75561439024,1), (63116939,271999282937,1), (63617519,252188543912,0), (64229879,50055014237,0), (64273619,728526165287,0), 
  (64647839,305594883437,1), (65148419,285784144412,1), (65668439,327991950437,0), (66339000,630866497024,0), (66557700,948424911274,1), (66679200,645797875024,0), 
  (66781379,106047681737,0), (67199339,361587550937,1), (67801979,128444748737,1), (68145300,299532109024,1), (69109200,1060410246274,0), (69886919,851710033787,0), 
  (70353479,184437416237,1), (71442000,854837167024,1), (71660700,94536731899,0), (71928119,896504167787,1), (72438419,907702701287,0), (73248300,523502779024,0), 
  (73322939,495969952937,0), (73823519,476159213912,0), (73993500,966822502024,0), (74212200,206522066899,1), (74333700,981753880024,0), (74435879,274025684237,1), 
  (74853839,529565553437,0), (74989919,963695368787,1), (76545000,948987649,1), (76763700,318507401899,0), (76987379,330018351737,0), (77541419,1019688036287,0), 
  (78007979,352415418737,1), (78351300,747473449024,1), (78926519,588144548912,0), (79436700,127865700649,1), (79582619,1064482170287,0), (79956839,641550888437,0), 
  (80092919,1075680703787,1), (80457419,621740149412,0), (80902800,859458784024,1), (80977439,663947955437,1), (81478019,644137216412,1), (81648000,224919657649,1), 
  (81866700,542478071899,1), (81988200,239851035649,1), (82090379,442003686737,1), (83008919,677732816912,1), (83454300,971444119024,0), (84199500,336904992649,1), 
  (84641879,497996354237,1), (85059839,753536223437,0), (85662479,520393421237,0), (86005800,5570604649,1), (86080439,775933290437,1), (86581019,756122551412,1), 
  (86751000,448890327649,1), (87091200,463821705649,0), (87747419,165799856912,1), (88631939,831925957937,0), (89302500,560875662649,1), (90298919,221792524412,0), 
  (90663419,845710819412,0), (90765479,632378756237,0), (91108800,229541274649,1), (91183439,887918625437,0), (91854000,672860997649,1), (92072700,990419411899,0), 
  (92194200,687792375649,1), (92714339,921514225937,0), (93214919,901703486912,1), (93660300,341526609649,1), (94405500,784846332649,1), (94891619,322579325912,0), 
  (95401919,333777859412,1), (96286439,999903960437,1), (96787019,980093221412,0), (96957000,896831667649,0), (97297200,911763045649,1), (97399379,777959691737,1), 
  (97817339,1033499560937,1), (98419979,800356758737,0), (98763300,565497279649,0), (98837939,1055896627937,1), (99338519,1036085888912,0), (99508500,1008817002649,1), 
  (99727200,248516567524,0), (99848700,1023748380649,1), (99994619,434564660912,0), (100869419,1069681489412,1), (100971479,856349426237,1), (101314800,677482614649,1), 
  (101389439,34030446062,0), (101890019,14219707037,1), (102278700,360501902524,0), (102400200,57874866274,0), (102502379,889945026737,1), (102920339,67626046562,1), 
  (103866300,789467949649,1), (104441519,70212374537,1), (104611500,154928823274,1), (104830200,472487237524,1), (107163000,266914158274,0), (107381700,584472572524,0), 
  (107503200,281845536274,0), (107605379,1001930361737,1), (108023339,179611381562,0), (108159419,613741196912,1), (108625979,1024327428737,0), (109714500,378899493274,1), 
  (109933200,696457907524,0), (110054700,393830871274,1), (111075419,215793310037,0), (111520800,47565105274,0), (112096019,238190377037,0), (112266000,490884828274,0), 
  (112484700,808443242524,0), (112606200,505816206274,0), (112708379,36056847362,1), (113126339,291596716562,0), (113262419,725726531912,1), (114072300,159550440274,1), 
  (114146939,313993783562,0), (114817500,602870163274,1), (115036200,920428577524,1), (115157700,617801541274,0), (115303619,770520665912,1), (115813919,781719199412,1), 
  (116280479,114446581862,1), (117199019,350175712037,1), (117587700,1032413912524,1), (118229339,403582051562,1), (119175300,383521110274,0), (119750519,406168379537,0), 
  (119920500,826840833274,0), (120362879,204034849862,1), (120780839,459574719062,1), (122472000,938826168274,1), (122812200,953757546274,0), (123468419,949697201912,0), 
  (123832919,495756647537,0), (123934979,282424584362,0), (124278300,607491780274,0), (125023500,1050811503274,1), (125242200,290511068149,0), (125363700,1065742881274,1), 
  (125465879,316020184862,0), (125509619,994491335912,0), (126486479,338417251862,1), (126829800,719477115274,0), (126904439,593957121062,1), (127575000,84937988899,1), 
  (127793700,402496403149,0), (128571419,1061682536912,1), (128935919,607741982537,0), (130345200,514481738149,1), (131487419,663734650037,1), (131589479,450402586862,0), 
  (131932800,943447785274,1), (132508019,686131717037,0), (132896700,626467073149,0), (133120379,483998187362,1), (133538339,739538056562,0), (133674419,95809022537,1), 
  (134140979,506395254362,1), (134484300,1055433120274,0), (135448200,738452408149,0), (135569700,435825371899,0), (135671879,539990854862,1), (135715619,140603156537,1), 
  (136089839,795530724062,1), (136590419,775719985037,0), (137035800,89559605899,0), (137999700,850437743149,0), (138121200,547810706899,0), (138223379,595983522362,0), 
  (138777419,207794357537,1), (139243979,618380589362,0), (139587300,201544940899,1), (140162519,854109719537,0), (140332500,644864663899,1), (140672700,659796041899,1), 
  (141328919,263787025037,1), (143370119,308581159037,0), (143880419,319779692537,1), (144764939,985905793562,0), (145435500,868835333899,1), (145654200,108534898774,0), 
  (145775700,883766711899,1), (146295839,1019501394062,0), (146431919,375772360037,1), (146796419,999690655037,0), (147241800,537500945899,1), (147987000,980820668899,1), 
  (148205700,220520233774,1), (148327200,995752046899,1), (148429379,819954192362,0), (148473119,420566494037,1), (148847339,1075494061562,1), (148983419,431765027537,1), 
  (149347919,1055683322537,1), (149449979,842351259362,1), (149793300,649486280899,1), (150368519,221540162,0), (150878700,29878532524,1), (151024619,476559161537,0), 
  (151534919,487757695037,0), (153308700,444490903774,0), (153430200,141863867524,0), (153532379,931939527362,0), (153950339,109620547187,0), (154450919,89809808162,0), 
  (154552979,954336594362,0), (154896300,873456950899,0), (155641500,238917824524,0), (155981700,253849202524,0), (156083879,987932194862,1), (156501839,165613214687,1), 
  (156637919,599743030037,1), (157104479,1010329261862,0), (157447800,985442285899,0), (158193000,350903159524,0), (158411700,668461573774,1), (158533200,365834537524,0), 
  (159999300,19568771524,0), (160073939,244002949187,0), (160574519,224192210162,0), (160744500,462888494524,1), (161084700,477819872524,1), (161186879,22058680487,0), 
  (161230619,700529831537,0), (161604839,277598549687,1), (162550800,131554106524,1), (162625439,299995616687,1), (163296000,574873829524,0), (163514700,892432243774,1), 
  (163636200,589805207524,0), (163738379,78051347987,0), (165102300,243539441524,1), (165847500,686859164524,1), (166187700,701790542524,0), (166707839,389583884687,1), 
  (167310479,156441082487,1), (167653800,355524776524,1), (168229019,392170212662,1), (168399000,798844499524,0), (168739200,813775877524,0), (168885119,868507834037,0), 
  (169259339,445576552187,1), (169395419,879706367537,1), (169861979,212433749987,0), (170205300,467510111524,0), (170279939,467973619187,0), (170780519,448162880162,0), 
  (170950500,910829834524,0), (171169200,150529399399,0), (171290700,925761212524,1), (171436619,924500501537,1), (171810839,501569219687,0), (172311419,481758480662,0), 
  (172413479,268426417487,1), (172831439,523966286687,1), (173332019,504155547662,1), (173502000,1022815169524,1), (173842200,1037746547524,0), (174862919,537751148162,0), 
  (175308300,691480781524,0), (175382939,579958954187,1), (175883519,560148215162,0), (176053500,56941655149,0), (176272200,374500069399,0), (176393700,71873033149,1), 
  (177516479,380411752487,1), (177859800,803466116524,1), (178435019,616140882662,0), (178605000,168926990149,0), (178823700,486485404399,0), (178945200,183858368149,0), 
  (179047379,414007352987,1), (179091119,14619654662,0), (180067979,436404419987,0), (181156500,280912325149,1), (181375200,598470739399,1), (181496700,295843703149,0), 
  (182016839,725539889687,0), (182152919,81810855662,0), (182517419,705729150662,1), (182962800,1027436786524,0), (183708000,392897660149,1), (184150379,525992687987,1), 
  (184194119,126604989662,1), (184704419,137803523162,1), (185068919,761721818162,0), (185170979,548389754987,1), (186259500,504882995149,1), (186478200,822441409399,1), 
  (186599700,519814373149,1), (187255919,193796190662,0), (187620419,817714485662,1), (187722479,604382422487,1), (188065800,173548607149,0), (188140439,859922291687,1), 
  (188641019,840111552662,0), (189029700,934426744399,0), (189253379,637978022987,0), (190171919,873707153162,1), (190273979,660375089987,1), (190691939,915914959187,0), 
  (191192519,896104220162,0), (191702700,743785043149,1), (192222839,949510559687,0), (192825479,716367757487,0), (193168800,397519277149,0), (193914000,840839000149,0), 
  (194132700,80538565024,0), (194254200,855770378149,0), (195376979,772360424987,1), (196295519,1008089555162,1), (196465500,952824335149,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1241891634376, [
  (441299,1996270931813,0), (635040,1131275009026,1), (951599,2125054067063,0), (2676359,2775899206238,1), (3016440,2333250938026,1), (3572100,3044855527876,0), 
  (4758059,67676082863,0), (6588659,529660028363,1), (7000560,2332172560726,1), (8096879,263570429588,0), (9593640,263699733151,1), (9861059,1355507435363,1), 
  (10031159,1398435147113,0), (10572660,901559906101,1), (11157599,1467140223938,0), (11691659,1817491380863,0), (12689579,1422618646838,1), (13199879,1551401782088,1), 
  (14356440,2667651591151,1), (15750299,2626188441188,1), (16794659,3105322733363,1), (17860500,555981457501,1), (18495540,445364832151,1), (20237159,740521303988,0), 
  (20876940,1647340761151,1), (21432600,2358945351001,0), (24861060,1646262383851,0), (25170059,1985424944738,1), (27454140,2811366104401,0), (28433160,215649729226,1), 
  (30443159,82607460863,0), (30742859,158242000613,1), (31060379,2825234967713,0), (32103659,501663694613,1), (32216940,1981741414276,0), (35845859,1446073353113,1), 
  (36163379,879489772088,1), (39224099,2083059566438,0), (39293100,1673035174126,0), (40756079,2038537989338,0), (40948859,2733904705613,0), (41266379,2167321124588,0), 
  (42721560,960352206976,1), (43816799,8531235563,1), (46051859,788159509988,0), (46293660,2763316100476,1), (48919799,1296362588063,1), (49430099,1425145723313,0), 
  (50077440,1295831237401,0), (50962079,1380624146213,1), (53581500,2417737651876,1), (54022799,2584193940563,1), (54216540,2307121026526,1), (56257859,130245666863,1), 
  (56597940,275520407401,1), (60582060,274442030101,0), (61360859,1418077019363,1), (63442559,1943430444113,0), (64154160,2077405923601,0), (64739099,2055063232688,1), 
  (65273159,2405414389613,1), (67937940,609921060526,0), (68545559,3231261796613,1), (69842099,109318037063,1), (70376159,459669193988,0), (71442000,1731827475001,0), 
  (72077040,1621210849651,0), (75014100,301214820376,0), (78442560,2822108401351,1), (78751559,2573347953488,1), (81035640,753635573776,0), (84024659,670530469613,0), 
  (84324359,746165009363,0), (84641879,179581428338,0), (85798440,3157587431776,1), (87702599,1383151222688,0), (89302500,1045917298126,0), (89744879,1467412780838,0), 
  (89937540,935300672776,1), (92318940,2137276601776,1), (92874600,2848881191626,0), (96303060,2136198224476,1), (97398299,596454244313,0), (99440579,680715802463,0), 
  (99875160,705585569851,1), (99950879,809498937713,0), (104543579,1968547154963,0), (104736359,2663913871238,1), (106988159,3232195007738,1), (107163000,360007121251,0), 
  (108114599,67323536438,0), (109646579,22801959338,0), (110179440,1451366424901,0), (110735100,2162971014751,1), (111921059,1243522100363,0), (113751659,1705506045863,1), 
  (114163560,1450288047601,0), (115259879,1439416447088,0), (117024059,2531353452863,0), (117194159,2574281164613,0), (117735660,19675392976,1), (118320599,2642986241438,0), 
  (118854659,2993337398363,1), (119852579,2598464664338,1), (121519440,1785767078026,1), (122127059,585608257238,1), (123957659,1047592202738,1), (125023500,2907673492501,0), 
  (125658540,2797056867151,1), (127400159,1916367321488,1), (128595600,1477060837876,1), (129060659,2335423555238,0), (132024060,764377870726,0), (132333059,3161270962238,1), 
  (134617140,1929481591276,0), (135596160,2567341764226,1), (137905859,1334088018113,1), (138223379,767504437088,1), (141284099,1971074231438,0), (142884000,2221763315626,0), 
  (143008859,2621919370613,1), (143326379,2055335789588,0), (143519040,2111146690276,1), (145900440,79546071151,1), (146387099,25329035813,0), (146456100,791150661001,0), 
  (148429379,109590593963,1), (149884560,78467693851,0), (150979799,1184377253063,1), (151490099,1313160388313,1), (152477640,1243571414401,1), (153532379,1397421946463,1), 
  (156593099,2600991740813,1), (157240440,413946724276,1), (158125079,2556470163713,1), (158317859,18260331863,1), (158635379,2685253298963,0), (160569659,586541468363,1), 
  (161379540,1425236513401,1), (163760940,2627212442401,1), (164316600,105240484126,1), (165672659,1874372820863,1), (167333159,2293429054613,1), (167745060,2626134065101,0), 
  (168331079,1898556320588,0), (170338140,557661237526,1), (170775659,3162204173363,0), (171317160,1195521410476,1), (171391799,3102126114938,1), (171902099,3230909250188,0), 
  (173434079,3186387673088,0), (175100940,2961613095526,1), (175878659,1216458977738,1), (177005099,1285164054563,1), (177539159,1635515211488,1), (179240040,739326336526,1), 
  (180981659,2504290330238,0), (181621440,1941302265526,1), (182642159,2923346563988,0), (185605560,1940223888226,1), (188198640,3105327608776,0), (191187659,1846376487113,0), 
  (191487359,1922011026863,1), (191804879,1355427445838,1), (192961440,2275702918651,1), (196465500,164032785001,0), (196907879,2643258798338,1), (197100540,53416159651,1), 
  (199481940,1255392088651,1), (199968599,613252044563,0), (200037600,1966996678501,1), (201500579,568730467463,1), (205071599,1901083397063,0), (206059140,2419417431901,0), 
  (206603579,1856561819963,0), (206796359,2551928536238,1), (210821940,1589792741776,1), (211706579,3144393172463,0), (214151159,1174464477113,0), (214326000,2711699156251,0), 
  (214961040,2601082530901,1), (215277599,1243169553938,0), (217002359,1894014693113,1), (217898100,1281086501626,0), (219084059,2419368117863,1), (219254159,2462295829613,1), 
  (219870299,2402217771188,1), (220914659,2881352063363,1), (221326560,568403534476,0), (222422879,2615262464588,1), (223919640,1733507255026,1), (224187059,473622922238,1), 
  (224898660,2371367427976,1), (224973299,456472575563,0), (226017659,935606867738,1), (227525879,669517268963,0), (229290059,1761454274738,1), (229460159,1804381986488,0), 
  (230586599,1873087063313,0), (232186500,2025788979376,1), (232821540,1915172354026,0), (235758600,595176324751,1), (236223659,277693024613,1), (239187060,3116069905726,0), 
  (241326659,1565524377113,0), (241780140,1047597078151,1), (242759160,1685457251101,1), (245386379,1943350454588,1), (246429659,2853355729613,1), (246542940,217972388026,1), 
  (248447099,3146920248938,0), (250047000,1339878802501,0), (250171859,564188839988,1), (250682040,1229262177151,1), (253063440,2431238106151,1), (253550099,1201175053313,0), 
  (253619100,3142842696001,1), (255082079,1156653476213,0), (258142799,2360223270563,0), (258653099,2489006405813,1), (260185079,2444484828713,1), (260377859,3139851544988,0), 
  (260619660,999547074226,1), (260695379,2573267963963,0), (264403440,2765638759276,1), (265288079,498739633088,0), (265798379,627522768338,0), (267732659,1762387485863,0), 
  (267907500,653968625626,1), (268348799,1702309427438,0), (268859099,1831092562688,0), (269393159,2181443719613,1), (270391079,1786570985588,1), (270583859,2481937701863,0), 
  (270923940,1745327929276,1), (271479600,2456932519126,1), (274908060,1744249551976,0), (277501140,2909353272526,1), (277938659,1104473642738,1), (278480160,313636897351,1), 
  (279599159,1523529876488,1), (281107379,1257440277713,0), (282263940,2079728582401,1), (283657799,2332226936813,1), (284168099,2461010072063,1), (284702159,2811361228988,1), 
  (285768000,3201634996876,1), (286403040,3091018371526,0), (292768560,1058339375101,0), (293077559,1691463440363,0), (295361640,2223443095651,1), (296340660,2861303268601,0), 
  (298650359,3097857044363,0), (300124440,1393818405526,0), (304263540,2405108194651,1), (306644940,373507575526,1), (307200600,1085112165376,0), (308663579,1744576484963,1), 
  (309173879,1873359620213,0), (312234599,3076929414563,1), (313766579,3032407837463,0), (314276879,3161190972713,0), (317337599,1131184218938,1), (317984940,707908228651,0), 
  (319062359,1782029358113,0), (321314159,2350310494613,1), (321489000,1829814643126,0), (321930299,2290232436188,1), (322440599,2419015571438,0), (322974659,2769366728363,0), 
  (323972579,2374493994338,0), (324165359,3069860710613,1), (325061100,399201988501,0), (326247059,361637587238,0), (326417159,404565298988,0), (328489560,2920095569476,1), 
  (329075579,428748798713,0), (329585879,557531933963,1), (331082640,851622741901,0), (331520159,1692396651488,0), (332136299,1632318593063,1), (332646599,1761101728313,1), 
  (334178579,1716580151213,1), (334688879,1845363286463,0), (335845440,21998051776,1), (336453059,2937300292238,0), (337749599,3048933080813,0), (338283659,165707689613,1), 
  (339349500,1143904466251,1), (339984540,1033287840901,1), (341726159,1034482808363,0), (342365940,2235263769901,0), (342921600,2946868359751,1), (343386659,1453539042113,1), 
  (346350060,2234185392601,0), (348943140,165712565026,0), (352231859,452203504988,1), (353705940,2569664423026,0), (357210000,457994289376,1), (357334859,1740034857488,0), 
  (357845040,347377664026,0), (360226440,1549353593026,1), (360782100,2260958182876,0), (362755379,2461282628963,1), (366803640,2713378936276,1), (367782660,117662561101,0), 
  (370408799,1590324092438,1), (371566440,1883754246151,0), (372961379,1803368785838,1), (374895659,2938233503363,1), (375070500,3005660660626,0), (375511799,2878155444938,0), 
  (375705540,2895044035276,0), (376022099,3006938580188,0), (378086940,863443416151,0), (378642600,1575048006001,1), (379998659,992488307738,0), (382071060,862365038851,0), 
  (382657079,1016671807463,0), (382849859,1712038523738,0), (384664140,2027468759401,1), (384931559,2237391948488,1), (385101659,2280319660238,1), (385643160,2665328932351,0), 
  (387760079,2304503159963,0), (390034559,291646752863,1), (390820799,274496406188,1), (391331099,403279541438,1), (391865159,753630698363,0), (392931000,2319750483751,0), 
  (393566040,2209133858401,1), (395307659,1622405817113,0), (395947440,177533239276,0), (396503100,889137829126,0), (399931560,176454861976,0), (402071159,95716855238,1), 
  (402524640,1341558582526,0), (403503660,1979418755476,0), (405513659,964491973988,1), (405813359,1040126513738,0), (407287440,511933892401,1), (410791500,1633840306876,1), 
  (410916359,2327957866238,1), (411426540,1523223681526,0), (413807940,2725199610526,1), (414294599,2964944079563,0), (414363600,203227652251,0), (416019359,382212670613,0), 
  (416336879,3049205637713,1), (417792060,2724121233226,0), (421122359,1670044023113,1), (421364160,1293508578601,1), (423990299,2178247101188,0), (426032579,2262508659338,0), 
  (428652000,947930130001,0), (429287040,837313504651,0), (429603599,361285040813,1), (430137659,711636197738,0), (431135579,316763463713,0), (431328359,1012130179988,0), 
  (432224100,2750894023501,0), (434196299,1520333258063,0), (435652560,2038211056351,1), (436238579,1604594816213,1), (436431359,2299961532488,0), (438513059,2825314957238,1), 
  (438683159,2868242668988,0), (439299299,2808164610563,0), (439809599,2936947745813,1), (441851879,3021209303963,1), (443008440,2373690086776,1), (443616059,879569761613,0), 
  (444402299,862419414938,0), (445446659,1341553707113,1), (446512500,262019953126,0), (449528940,1353379256776,1), (450084600,2064983846626,1), (453513060,1352300879476,0), 
  (453822059,221655918488,1), (455652659,683639863988,0), (457085160,3155264772976,1), (459095159,1552414982738,0), (459712379,1061465941463,1), (460868940,1687779909901,1), 
  (462773099,2265035735813,0), (464815379,2349297293963,1), (465008040,2699069699026,0), (467389440,667469079901,0), (467876099,319290540188,0), (467945100,1379073669751,1), 
  (469600859,970135679363,1), (472468799,1478338757438,0), (473966640,1831494423151,1), (474511079,1562600315588,0), (474703859,2257967031863,0), (474945660,2469354596101,0), 
  (478082099,2894953245188,1), (479614079,2850431668088,0), (482233500,2123776147501,0), (482674799,820424914313,0), (482868540,2013159522151,0), (483185099,949208049563,0), 
  (483719159,1299559206488,0), (484717079,904686472463,1), (484909859,1600053188738,0), (485249940,3215135451151,0), (485805600,693163492876,0), (486991559,2125406613488,0), 
  (489234060,3214057073851,0), (489820079,2192517824963,0), (490012859,2887884541238,1), (490330379,2321300960213,1), (492094559,179661417863,1), (492264659,222589129613,1), 
  (492806160,1783444419226,0), (492880799,162511071188,0), (493391099,291294206438,1), (497367659,1510420482113,1), (498494099,1579125558938,1), (500094000,1437865970626,1), 
  (500729040,1327249345276,0), (502300559,2755324122863,0), (502470659,2798251834613,0), (503110440,2529225274276,1), (503666100,7253316001,0), (507094560,2528146896976,0), 
  (509234159,1271562872738,1), (509687640,459674069401,0), (514337159,2559394225238,1), (514450440,2863625927401,0), (518079359,270227335613,1), (518589540,641339168401,0), 
  (520970940,1843315097401,1), (524955060,1842236720101,0), (526050299,2066261766188,1), (526560599,2195044901438,0), (527548140,3007340440651,1), (528092579,2150523324338,1), 
  (528285359,2845890040613,1), (528527160,411624065476,1), (531153299,120516570563,0), (532310940,2177715750526,0), (533195579,204778128713,0), (535815000,66045616876,1), 
  (536256299,1408347923063,1), (537300659,1887482215238,0), (538298579,1492609481213,1), (538491359,2187976197488,0), (538831440,1157404920526,0), (539387100,1869009510376,0), 
  (542815560,1156326543226,0), (543401579,2780440833713,1), (543911879,2909223968963,0), (545408640,2321430263776,0), (545676059,767584426613,0), (547506659,1229568372113,0), 
  (548504579,834695638088,0), (550171440,1491805573651,1), (550779059,2055415779113,1), (552075599,2167048567688,0), (553675500,2613711988126,0), (554310540,2503095362776,0), 
  (555882059,109670583488,1), (556691940,471494743651,1), (557247600,1183099333501,1), (560985059,1397501935988,1), (563269140,1635520086901,1), (566258159,2728261000238,1), 
  (566557859,2803895539988,0), (566875379,2237311958963,0), (568031940,805895396776,0), (569936099,207305205188,0), (571978379,291566763338,0), (572171040,1817185185901,0), 
  (574552440,3019161114901,0), (575108100,497189156626,1), (577081379,1579398115838,0), (578536560,3018082737601,1), (580142099,2782967910188,1), (581129640,949609910026,1), 
  (581674079,2738446333088,0), (582108660,1587470082976,1), (584734799,708439579313,1), (585245099,837222714563,0), (585892440,119985219901,0), (589221659,2056348990238,0), 
  (589396500,1241891634376,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 2218181881624, [
  (1202040,1213611212599,0), (2483579,713408263037,1), (2562959,1864866363137,0), (3073140,1449713627224,0), (6604740,145573299349,0), (7451460,637831798774,1), 
  (8176140,1211744790349,1), (11098199,796381101062,0), (11226600,401219821249,1), (11408040,737673538849,0), (13199879,948577466537,0), (13575060,2292415123399,1), 
  (15309000,1504275370999,1), (16329600,163250984374,1), (16511040,499704701974,0), (16810740,2903212173724,0), (17078159,1310850025262,0), (20344079,1105356935537,1), 
  (20423459,2256815035637,1), (21614040,261735865099,0), (21814499,1031550304562,0), (21913740,2665243336849,0), (25186259,205616982887,0), (26535600,2920889858749,1), 
  (26603759,442030467887,0), (28377540,1717100833849,1), (28958699,1188329773562,1), (30414960,1183760306899,0), (31060379,1340526139037,0), (31638600,2682921021874,0), 
  (35517960,945791470024,1), (36242640,1519704461599,0), (38204579,1497305608037,1), (38283959,2648763708137,0), (39674999,1423498977062,0), (41345640,1281735624724,1), 
  (43046759,597565655387,1), (44464259,833979140387,0), (46819199,1580278446062,1), (48789540,765225486349,0), (48920879,1732474811537,1), (50826960,231884959399,0), 
  (53581500,1336297368499,1), (53892540,527256649474,0), (55083240,2735234171224,0), (56065079,1889254280537,0), (56144459,3040712380637,0), (56654640,567829114099,0), 
  (56950560,1886468284024,1), (58995540,289287812599,0), (59886540,93757862599,1), (61757640,329860277224,0), (64679699,1972227118562,0), (64808100,2752911856249,0), 
  (65289240,2259296497474,0), (66135960,2751554996899,1), (66781379,2124423484037,1), (67156560,1410530610274,0), (68890500,622390857874,1), (69911100,2514943019374,1), 
  (70092540,2851396736974,0), (70659659,2486696042762,1), (73925579,2281202953037,0), (74004959,199084505012,1), (75014100,2276974182499,0), (75395999,2207396322062,0), 
  (75495240,1783358823724,1), (78767759,1381463000387,0), (80117100,2039005345624,1), (80185259,1617876485387,0), (81959040,835216320724,1), (85220100,1801036508749,0), 
  (89099460,63906956899,0), (89302500,2904092058499,1), (89824140,637819948474,1), (91786079,2673151625537,0), (91865459,591033177512,1), (93256499,2599344994562,1), 
  (94927140,399851111599,1), (96628259,1773411672887,1), (98045759,2009825157887,1), (100326060,1480521444649,1), (100400699,2756124463562,0), (102371040,3116917521349,0), 
  (102502379,2908320829037,0), (105133140,3157489985974,0), (105429060,1242552607774,1), (106380659,37016839637,0), (107163000,454412855374,0), (109511460,2345608157524,1), 
  (109646579,3065100298037,1), (109725959,982981850012,1), (110532060,1004583770899,0), (111116999,2991293667062,1), (112266000,216444018499,0), (114488759,2165360345387,0), 
  (115906259,2401773830387,0), (118261199,3148073136062,1), (118389600,1871027343124,1), (118571040,2207481060724,0), (118870740,1377411984349,0), (120362879,66692953412,0), 
  (123973740,1139443147474,1), (124241159,428965512137,1), (127507079,223472422412,1), (127586459,1374930522512,1), (128977499,149665791437,0), (132349259,2557309017887,0), 
  (133698600,1157120832499,1), (133766759,2793722502887,1), (135540540,3186908355724,1), (136121699,306445260437,1), (137577960,2653567828774,0), (137781000,2260176382249,0), 
  (138302640,3227480820349,0), (142101659,820914184637,1), (142884000,2022207545374,0), (143405640,2989511983474,0), (143904600,681183158749,0), (145367579,615421094912,0), 
  (145746540,2710970681974,1), (146837999,541614463937,0), (150209759,2949257690387,0), (151627259,3185671175387,0), (152886960,1939661318149,1), (153982199,698393932937,0), 
  (155952540,2235033008224,1), (156083879,850590298412,0), (156843540,2039503058224,1), (158714640,2275605472849,0), (159010560,360668094649,0), (159962159,1212862857137,0), 
  (162246240,971465144974,1), (163228079,1007369767412,1), (163307459,2158827867512,0), (164113560,122699257774,1), (165847500,2568136053499,0), (166158540,1759095334474,1), 
  (168920640,1799667799099,0), (169216560,3118306969024,1), (169487759,344043299762,1), (171842699,1090342605437,1), (171971100,989142829999,1), (172152540,1325596547599,0), 
  (172452240,495527471224,1), (173298960,987785970649,0), (177255540,1087627710724,0), (177555240,257558634349,0), (177822659,1604811529637,1), (181088579,1399318439912,1), 
  (181156500,1854229542874,1), (181167959,2550776540012,1), (182177100,513205156249,1), (182358540,849658873849,1), (182558999,1325511808937,1), (185930759,499578487262,0), 
  (186259500,1616260705999,0), (187348259,735991972262,0), (189122040,2305023842599,1), (189703199,1482291277937,0), (191884140,2345596307224,1), (195683159,1996760202137,0), 
  (196262460,1533714478774,0), (198949079,1791267112412,0), (199028459,2942725212512,1), (199328040,1829086168849,0), (200419499,1717460481437,0), (202090140,1869658633474,1), 
  (203791259,891527159762,1), (204431040,1591117331974,0), (206468460,1057776805024,1), (207193140,1631689796599,1), (207563699,1874239950437,1), (209665379,2026436315912,0), 
  (211571460,819807968149,0), (213543659,2388708874637,1), (214326000,1924220377249,1), (216809579,2183215784912,1), (216888959,101097336887,1), (218279999,2109409153937,0), 
  (219429000,1686251540374,0), (219740040,877210821349,1), (220631040,681680871349,1), (221777460,343870294399,0), (222502140,917783285974,1), (223069259,1519889317262,1), 
  (225424199,2266188622937,0), (225552600,107258316874,1), (225734040,443712034474,1), (227525879,2418384988412,0), (230655600,3102866028124,1), (234670079,2575164457412,0), 
  (234749459,493046009387,1), (235758600,2864897191249,0), (236140499,2501357826437,1), (239512259,1675424504762,1), (240861600,2626928354374,0), (240929759,1911837989762,0), 
  (241043040,2963382071974,0), (244740960,889798802524,1), (244944000,496407355999,0), (245964600,2388959517499,0), (249843960,651829965649,0), (250047000,258438519124,1), 
  (250568640,1225742957224,0), (251067600,2150990680624,1), (252530579,2967113129912,0), (252609959,884994681887,0), (252909540,947201655724,0), (254000999,2893306498937,0), 
  (257372759,2067373177262,0), (258790259,2303786662262,1), (260049960,175892291899,1), (260774640,749805283474,0), (261070560,2068444453399,0), (263115540,471263981974,0), 
  (263246879,3202282333412,1), (265877640,511836446599,0), (267125159,330978344012,1), (269109540,37765195099,1), (270255960,2933531166274,1), (270391079,125485254287,0), 
  (270980640,273867609724,1), (271276560,1592506779649,1), (271861499,51678623312,0), (273010500,804367027249,0), (275233259,2459321849762,0), (276083640,35898772849,1), 
  (276379560,1354537942774,1), (279134100,2458950351874,0), (281107379,360654457787,0), (284418540,2557435232599,1), (284718240,1727366156224,1), (288251579,517433926787,0), 
  (288319500,90460516624,0), (289340100,1983012678124,1), (289521540,2319466395724,0), (289721999,443627295812,1), (289821240,1489397319349,1), (293093759,2851270522262,1), 
  (293422500,3086068227874,0), (294443100,1745043841249,1), (294511259,3087684007262,1), (296285040,541254816349,1), (298322460,7914289399,0), (298525500,2848099390999,1), 
  (298967879,752603130287,1), (299047140,581827280974,0), (299546100,1507075004374,0), (303425460,3003522000649,1), (303628500,2610130554124,1), (304150140,343858444099,0), 
  (304649100,1269106167499,1), (306112079,909382599287,0), (307582499,835575968312,1), (309549060,1424528777149,0), (310954259,9642646637,1), (312371759,246056131637,1), 
  (313631460,2527584326899,0), (314356140,3101497318474,0), (314652060,1186559940274,0), (314726699,992355437312,0), (316828379,1144551802787,0), (318734460,2289615490024,1), 
  (320706659,1506824361512,0), (322990740,1559388153724,1), (323837460,2051646653149,0), (323972579,1301331271787,1), (324051959,2452789371887,1), (324562140,2625559644724,0), 
  (324858060,710622266524,0), (325442999,1227524640812,0), (326903040,2347018343224,1), (328814759,401591319137,0), (329665140,2387590807849,0), (329961060,472653429649,1), 
  (330232259,638004804137,1), (332897040,1913519556349,0), (333196740,1083450479974,0), (334688879,1536500475287,1), (335064060,234684592774,1), (336798000,2680121388499,1), 
  (338567159,1898773034012,1), (341833079,1693279944287,0), (341901000,2442152551624,0), (341912459,2844738044387,1), (342921600,1101128164999,1), (343103040,1437581882599,1), 
  (343303499,1619473313312,1), (343402740,607512806224,1), (347004000,2204183714749,0), (348092759,1029953476637,0), (348206040,1199613045724,0), (349866540,2892946851349,1), 
  (350447699,1776252782312,1), (351903960,2359606324399,1), (352549379,1928449147787,1), (356427659,2290721706512,1), (357210000,1728246040999,1), (359693579,2085228616787,1), 
  (360072540,2417009177599,0), (361163999,2011421985812,0), (363130560,542644264024,1), (365175540,2179040340724,0), (367937640,2219612805349,1), (370278540,1941071503849,1), 
  (370409879,2320397820287,0), (374288159,2682670379012,0), (375070500,2512143385999,0), (375381540,1703102666974,1), (376272540,1507572716974,0), (377418960,1169762140024,0), 
  (377554079,2477177289287,1), (377633459,395058841262,1), (378143640,1743675131599,1), (379024499,2403370658312,1), (380484540,1465133830099,0), (382396259,1577437336637,0), 
  (382521960,931793303149,0), (383246640,1505706294724,1), (383813759,1813850821637,1), (386168699,2560150127312,0), (386478540,1031635043224,1), (386778240,201565966849,1), 
  (387624960,693824466274,1), (388270379,2712346492787,1), (388645560,2586376627774,1), (391400100,457212488749,1), (391881240,3197173678099,1), (392148659,3074619051512,1), 
  (395414579,2869125961787,1), (395493959,787007513762,1), (396503100,219243651874,0), (396884999,2795319330812,0), (400256759,1969386009137,1), (400585500,1322299201624,1), 
  (401674259,2205799494137,0), (401787540,317728532599,0), (405688500,1084330364749,1), (406130879,3104295165287,1), (410588460,1239752974399,0), (410791500,846361527874,0), 
  (413275079,27498086162,1), (413354459,1178956186262,0), (413654040,1535124664474,1), (414745499,3187268003312,1), (418117259,2361334681637,1), (419534759,2597748166637,0), 
  (420794460,763815300649,0), (421519140,1337728292224,0), (421889699,110470924187,1), (423860040,1059186990724,0), (423991379,262667289662,1), (425897460,525846463774,0), 
  (427869659,624939848387,0), (429854040,625688203849,1), (430153740,3029195675599,1), (431214959,1570904858762,0), (432021060,2180429788399,1), (432605999,345640127687,0), 
  (433755000,1392290035999,0), (434066040,583249316974,1), (435256740,2791226838724,1), (435977759,2753283354137,1), (436103460,49908790024,1), (436828140,623821781599,0), 
  (437124060,1942460951524,1), (437395259,2989696839137,0), (440359740,2553258001849,0), (441206460,3045516501274,0), (441851879,654615962162,1), (442227060,1704492114649,1), 
  (445163040,3145358241349,0), (445462740,2315289164974,1), (448996079,811395431162,0), (449064000,678383525374,0), (449075459,1962853531262,0), (455187600,2332966849999,1), 
  (455255759,148068963512,0), (457610699,894368269187,0), (459066960,595837298149,1), (459712379,1046564634662,0), (460290600,2094998013124,1), (463590659,1408837193387,1), 
  (464894640,931781452849,1), (465393600,1857029176249,1), (466856579,1203344103662,0), (466935959,2354802203762,1), (467235540,653240151349,0), (468326999,1129537472687,0), 
  (470293560,2012451785899,1), (471698759,303604151012,1), (474375960,3115507335649,1), (475396560,1774482949024,0), (477441540,177302477599,0), (477572879,1438513307162,1), 
  (478332540,3215349075724,0), (481451159,1800785865887,0), (482544540,3172910188849,1), (483735240,2147311162474,0), (484581960,2639569661899,0), (484717079,1595292776162,1), 
  (484796459,2746750876262,0), (485602560,1298545275274,1), (487336500,510405522874,1), (487647540,2934941351974,1), (488538540,2739411401974,0), (489559259,695552823512,0), 
  (489684960,2401600825024,0), (490705560,1060576438399,0), (490976759,931966308512,0), (493331699,1678265614187,0), (493641540,2501442565099,1), (494787960,2163631988149,0), 
  (495433379,1830461979662,0), (495808560,822607601524,1), (498563100,1927020010624,0), (498744540,2263473728224,1), (499044240,1433404651849,0), (502656959,3138699548762,1), 
  (504047999,1913434817687,1), (507419759,1087501496012,0), (507748500,2792106723499,1), (508769100,1451082336874,0), (508950540,1787536054474,0), (512648460,2947529333149,0), 
  (512851500,2554137886624,1), (513872100,1213113499999,0), (517172159,2584683210887,1), (517751460,2709560496274,0), (518476140,49896939724,1), (520438079,2379190121162,1), 
  (520517459,297071673137,0), (521908499,2305383490187,0), (525280259,1479450168512,0), (526697759,1715863653512,0), (527957460,2233622822524,1), (529052699,2462162959187,0), 
  (531023040,2528994512599,0), (531154379,2614359324662,0), (531914040,2333464562599,0), (533060460,1995653985649,1), (535032659,2976631883387,0), (536126040,2291025675724,0), 
  (537316740,1265426649349,0), (538163460,1757685148774,0), (538377959,689020345637,0), (538888140,2331598140349,1), (542120040,1857526888849,1), (543140759,1871398841012,1), 
  (543266460,1519716311899,0), (544558259,2107812326012,0), (546913199,2854111631687,1), (547223040,1619558051974,1), (547522740,789488975599,1), (549014879,3006307997162,0), 
  (552144600,1045135497499,0), (552625740,551520138724,0), (552893159,135004007762,0), (556159079,3163087466162,1), (556238459,1080969018137,0), (557629499,3089280835187,1), 
  (557728740,313551301849,0), (561330000,1910222210374,1), (562350600,569197823749,1), (562418759,2499760998512,0), (562532040,905651541349,0), (564773699,12483756062,0), 
  (566229960,2065644820024,0), (566433000,1672253373499,1), (566875379,164680121537,0), (566954640,2639557811599,1), (567453600,331228986874,1), (570753659,526952680262,0), 
  (571536000,1434284536624,1), (572057640,2401588974724,0), (575489999,247652959562,1), (577456560,248682759649,1), (578861759,2655296186012,0), (579501540,1885078836349,1), 
  (580279259,2891709671012,0), (581538960,1351738309399,1), (582263640,1925651300974,1), (582559560,10713922774,1), (582634199,404432428562,1), (588614159,918901352762,1), 
  (589396500,2218181881624,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 13600942807849, [
  (191160,2932864286749,0), (253379,13596245801837,1), (464879,8671014240587,0), (680400,12678930216349,0), (685379,13970789346212,0), (820379,13212073888712,1), 
  (1041660,1780348547374,0), (1240740,10540636408699,0), (2521379,12059558149337,0), (3520379,12049929780587,0), (4252500,7838364110974,1), (5783400,5763835780099,0), 
  (6071879,3315073650587,0), (6717060,5432773948999,1), (6922379,9744898301837,1), (7654500,3228301153474,1), (8214840,1090007345824,0), (8623379,8592382562462,0), 
  (9065340,13949656648324,1), (9155160,2128895496124,0), (10035900,1257083224,1), (10648379,11223815741837,0), (11498879,3641475351212,1), (12349379,10071300002462,1), 
  (12467340,9339593690824,0), (13175460,13362120749374,0), (13199879,2488959611837,0), (13222379,7033228716212,1), (13407660,10378481841124,1), (13799160,12516942540499,1), 
  (13861379,4376119886837,1), (13998240,7265065359949,0), (14050379,8918784263087,0), (14900879,1336443872462,1), (14923379,5880712976837,1), (15222060,7919781597124,0), 
  (15562379,3223604147462,0), (15773879,12310537628087,0), (16072560,6767265857749,0), (16129379,2839432234337,0), (16624379,4728197237462,0), (16844879,10027972343087,1), 
  (17427960,7599542052499,1), (17474879,11158021888712,0), (17660160,4615903144249,0), (17695379,2445631952462,0), (17830379,1686916494962,0), (17860500,3410277322849,0), 
  (18113879,8500913059337,1), (18250740,1502486663074,1), (18540900,2488264731349,1), (18680879,8116741146212,0), (18964379,918572668712,0), (19396379,1293116213087,1), 
  (19474560,2157202900249,1), (19531379,534400755587,0), (20972340,11826601338949,0), (21232379,13394050058087,1), (21680460,1836963355624,0), (21822840,10674085599574,1), 
  (22113000,11659863667849,0), (22530960,684447616249,1), (22763160,11712973749874,0), (22793400,10737851076349,1), (23081879,5802081298712,1), (24577560,9254273505874,0), 
  (25515000,7049800710349,0), (25957379,851174087462,1), (26075340,4911506902699,0), (26483879,3497049819962,1), (26807879,7280998738712,0), (27045900,4975272379474,0), 
  (27606240,2836978571824,1), (27866160,4797879313624,0), (27896400,3822756640099,1), (28257660,6936340012999,0), (28508879,6128482999337,0), (29767500,1287222013474,0), 
  (30209879,4975967259962,1), (30618000,134706274099,0), (31035960,3171455264374,1), (31178340,12008577508324,1), (31268160,187816356124,0), (31659660,2326277055499,0), 
  (31721879,13292952186212,0), (31858740,11086564916824,0), (31933379,8367720624962,0), (32148900,12072342985099,1), (32572379,5710611795587,0), (32709240,9934049177449,0), 
  (32761379,10253276171837,1), (33634379,7215204885587,0), (33989879,11756264533712,1), (34484879,13645029536837,1), (34580340,7398514550824,1), (34870500,8384292619099,0), 
  (35123879,10987920707462,1), (35335379,6062689146212,0), (35555879,11362464251837,0), (35721000,7231776879724,0), (35912160,10575863400499,1), (35974379,3405580316837,0), 
  (36111240,5323986219949,1), (36371160,7284886961749,0), (36401400,6309764288224,1), (36541379,3021408403712,1), (36961740,4171470480574,1), (37036379,4910173406837,0), 
  (37335060,5978702457124,1), (37886879,11339998058087,1), (38107379,2627608121837,0), (38242379,1868892664337,0), (39123000,2621713922224,0), (39683340,483420114574,0), 
  (40391460,4505947173124,1), (41792879,7136573207462,0), (42967379,3338181735587,1), (43375500,10871300267224,1), (43817879,9768006386837,1), (44643960,12755533518124,0), 
  (44668379,2185665996212,0), (45267660,11910355309249,0), (45756900,7644256196974,0), (46690560,7313194365874,0), (47219879,7462974908087,0), (47541060,6160678626499,1), 
  (47628000,5108721570349,0), (48070379,13892799559337,1), (48188340,2970427762699,1), (48896460,6992954821249,1), (48920879,6310459168712,1), (48943379,10854728273087,0), 
  (49771379,12740283819962,0), (49979160,2856800173624,1), (50009400,1881677500099,1), (50432879,615279053087,1), (50621879,5157943429337,0), (50943060,1550615668999,1), 
  (51494879,2119872143087,0), (51793560,398099929624,0), (52440840,11220014107699,1), (52700879,13090756442462,0), (52731000,12205792175974,1), (53381160,12258902257999,0), 
  (53416379,6267131509337,0), (53551379,5508416051837,0), (53772660,385197915499,0), (53834879,12322412616212,0), (54046379,7397181054962,1), (54266879,12696956160587,0), 
  (54623160,13244847217999,0), (54822240,7992970037449,0), (55195560,9800202013999,0), (56102879,10785724963712,1), (56693340,5457435410824,1), (57101879,10776096594962,0), 
  (57834000,5290697739724,1), (57952379,3193756204337,0), (58251960,8327446729999,0), (58484160,5343807821749,0), (58514400,4368685148224,0), (58802879,9623580855587,0), 
  (58875660,7482268521124,1), (59074740,2230391340574,0), (60503879,8471065116212,0), (60827879,12255014034962,0), (61678379,4672673644337,0), (62528879,11102498295587,1), 
  (62646840,11401990277074,1), (63128160,1719689824249,0), (63327240,10479977685574,0), (63379379,3520157904962,1), (65080379,2367642165587,1), (65930879,8797466816837,1), 
  (65953379,13341735921212,1), (66803879,5759395530587,1), (67442879,3102286701212,0), (67579740,4717398988699,0), (67631879,7644951077462,1), (67654379,12189220181837,1), 
  (67869900,5703177056974,0), (68803560,5372115225874,0), (69355379,11036704442462,1), (69994379,8379595613087,0), (70301340,1029348622699,1), (70426379,8754139157462,0), 
  (70561379,7995423699962,1), (71009460,5051875681249,0), (71056379,9884188703087,0), (71276879,1171798766837,0), (71411879,413083309337,1), (71832240,12966985333699,1), 
  (71906879,2301848312462,0), (72122400,13952763401974,1), (72262379,6842907960587,1), (72682740,11814469594324,0), (72757379,8731672963712,1), (74553840,9278934967699,0), 
  (74813879,12120216872462,1), (74844000,10264713035974,1), (74962379,5680763852462,0), (75261960,13301462026249,1), (75404340,8126419228324,1), (75812879,12110588503712,1), 
  (76112460,12148946286874,0), (76374900,8190184705099,0), (76663379,4528248113087,1), (77225400,7037668965724,1), (77513879,10958072764337,0), (78364379,3375732373712,1), 
  (79096500,4502134339099,1), (80065379,2223216634337,1), (80389379,6007165553087,0), (80597160,3402728681749,1), (80988660,5541189381124,0), (81187740,289312200574,1), 
  (81239879,12436990204337,1), (81447660,2250212942374,1), (81477900,1275090268849,1), (81839160,4388673641749,0), (83349000,12751720684099,0), (83791379,3702134074337,1), 
  (83813879,8246403178712,1), (83909340,10613426876449,0), (84199500,11599204944724,1), (84617460,623788893124,1), (84641879,10131958725587,1), (84664379,664062788087,1), 
  (84849660,11652315026749,0), (85303379,12019119000587,1), (85492379,2549618334962,0), (85514879,7093887439337,1), (85730400,9524676613849,1), (86153879,4436778609962,1), 
  (87215879,5941371699962,1), (87514560,8041099043374,0), (87854879,3284262870587,0), (88869960,8873375238124,1), (89137379,10088631066212,1), (89272379,9329915608712,0), 
  (89493660,8028197029249,1), (89555879,2131747131212,0), (89767379,11218680611837,0), (89952660,4737220590499,0), (89982900,3762097916974,0), (89987879,2506290675587,1), 
  (90344160,6875681289874,0), (90406379,8561571782462,1), (90617879,3636340221212,0), (90916560,3431036085874,0), (90973379,8177399869337,1), (91468379,10066164872462,1), 
  (91688879,1353774936212,0), (91767060,2278520346499,1), (93264840,11947918785199,0), (93555000,12933696853474,0), (93972960,1958280801874,1), (94205160,12986806935499,0), 
  (94523879,13445080412462,1), (94596660,1113102592999,1), (95085900,10859168522599,0), (96019560,10528106691499,1), (96224879,12292564673087,1), (96548879,2064348549962,0), 
  (96957000,8323633895974,0), (98367840,5032824348949,1), (98487900,6249105565099,0), (98849160,9362688937999,0), (99699660,8210173198624,1), (99950879,13771482113087,0), 
  (100801379,6189141722462,0), (101209500,2561055199099,1), (101651879,12618966373712,0), (102502379,5036625983087,1), (102620340,13282410693949,0), (103163879,6923786258087,0), 
  (103375379,1998554696837,0), (104203379,3884110243712,1), (104524560,13015114339624,0), (105076379,846038957462,1), (105375060,11862598600249,0), (105431879,5387098605587,0), 
  (105715379,12201095169962,1), (105926879,7275863608712,0), (106022340,8672347736449,1), (106147379,12575638714337,0), (106565879,4618754779337,1), (106777379,13705688259962,0), 
  (107163000,8505610065349,1), (107354160,11849696586124,0), (107627879,6123347869337,1), (107843400,7583597473849,0), (107848379,11423122974962,0), (107983379,10664407517462,0), 
  (108266879,3466239039962,0), (108403740,5445303666199,1), (108478379,12553172520587,1), (108777060,7252535642749,1), (108833879,3082067126837,1), (109328879,4970832129962,1), 
  (109549379,10270607235587,0), (109627560,6100019903374,0), (110274840,2909769039574,0), (110534879,1929551387462,0), (110565000,3895547107849,0), (110683379,9502263409337,1), 
  (111125340,1757253300199,1), (111415500,2743031368474,0), (112065660,2796141450499,0), (112095900,1821018776974,1), (112384379,8349747669962,1), (112946400,668503037599,1), 
  (113880060,337441206499,1), (114085379,7197231930587,0), (114409379,10981180849337,1), (115259879,3398840458712,1), (115786379,6044716191212,0), (116085960,17201661874,0), 
  (116110379,9828665109962,0), (116228340,8854323905824,1), (116318160,11045727795499,0), (116709660,13184188494874,0), (116908740,7932311314324,1), (117560160,12031672755499,1), 
  (118983060,7434511812124,0), (119534879,12067902735587,0), (120362879,13953458282462,0), (120480840,3091745208949,0), (121421160,4130633359249,1), (122063879,12800942543087,1), 
  (122725379,675937776212,1), (122936879,9762871256837,1), (123235560,1671933115249,1), (124007879,7480305971837,1), (124426379,13535587078712,1), (124590960,2504209309999,1), 
  (124823160,13532735443624,1), (124858379,13910130623087,0), (124993379,13151415165587,0), (125276879,5953246688087,0), (125413740,10419318962449,0), (125488379,1028015126837,0), 
  (125708879,6327790232462,1), (126637560,11074035199624,0), (127189379,13887664429337,1), (127409879,5175274493087,0), (127544879,4416559035587,0), (128135340,6731268596449,1), 
  (128425500,7717046664724,1), (128543879,4406930666837,0), (128843460,10753795654999,1), (128985840,5578752857074,1), (129394379,10836755318087,1), (129926160,6617641007374,1), 
  (130244879,3254414927462,0), (130317660,8756101706749,0), (133646879,949383448712,1), (134088840,12675823462699,0), (134178660,855062310499,1), (134570160,2993523009874,1), 
  (134769240,11753810871199,0), (134821379,11163157018712,0), (135059400,12739588939474,1), (136522379,10010641279337,0), (137372879,2428300888712,1), (137395379,6972569993087,0), 
  (137490840,8065760505199,1), (137781000,9051538573474,1), (138198960,12088287563749,0), (138223379,8858125539962,0), (138341340,6913244765824,1), (138431160,9104648655499,1), 
  (138822660,11243109354874,0), (138884879,10745285814962,0), (139021740,5991232174324,0), (139073879,1275785149337,1), (139281660,7952132916124,0), (139735379,3162945424337,1), 
  (139872240,4838716434949,0), (139924379,7705609800587,0), (139946879,12249878904962,1), (141096060,5493432672124,0), (141152879,9208598162462,1), (141436379,2010429684962,1), 
  (141647879,11097363165587,0), (141743340,2303181808324,1), (142003379,1626257771837,0), (142451460,6325708866874,1), (142498379,3515022774962,0), (142683660,3342069958624,1), 
  (142718879,8814797880587,1), (143137379,857913945587,1), (143274240,228653477449,0), (143348879,9944847426212,1), (143534160,2189554219249,0), (143564400,1214431545724,1), 
  (143569379,1232457489962,1), (143704379,473742032462,1), (143925660,4328014918624,1), (143987879,7287738596837,0), (144199379,2362507035587,0), (144419879,7662282141212,0), 
  (144498060,883369714624,0), (145270379,79941750587,0), (146286000,11538546221599,1), (147136500,10386030482224,1), (147254879,5741422575587,1), (147554460,13422779472499,1), 
  (147786660,10439140564249,1), (147816900,9464017890724,0), (148105379,12171247226837,1), (148377240,7325724083074,1), (149601060,7980440320249,0), (150130379,790515364337,0), 
  (150538500,5775967524724,0), (151098840,3637673717074,1), (151831379,13650164666837,0), (151949340,2485157977699,1), (152039160,4676561867374,0), (152430660,6815022566749,1), 
  (152629740,1563145386199,0), (152681879,6067824276212,0), (152919900,2548923454474,1), (153532379,12497648927462,1), (153853560,2217861623374,1), (154382879,4915308536837,1), 
  (154704060,1065345883999,1), (154791000,13388827849,1), (155233379,11345133188087,0), (155351340,11887260062074,0), (156106379,8307061901837,0), (156201840,10734744322699,1), 
  (156683160,1052443869874,1), (156882240,9812731731199,1), (156934379,10192617448712,0), (156956879,724721511212,1), (157172400,10798509799474,1), (157732740,8660215991824,1), 
  (157807379,7154546162462,1), (158106060,10467447968374,1), (158657879,13584370813712,1), (159013379,4113265419962,1), (159508379,6002030423087,1), (159603840,6124681365199,1), 
  (159728879,11301805528712,1), (159894000,7110459433474,0), (160311960,10147208423749,1), (160358879,12431855074337,0), (160744500,5957943694099,0), (160935660,9302030214874,1), 
  (160997879,9774746244962,0), (161134740,4050153034324,1), (161209379,4849514683712,0), (161394660,6011053776124,1), (161429879,10149289789337,1), (161564879,9390574331837,1), 
  (161786160,8149514475499,0), (162415379,1808233941212,0), (163130879,8996774049962,0), (164146500,1347880736599,1), (164264879,8228430223712,1), (164564460,4384629726874,0), 
  (164706840,13221751970824,1), (165647160,248475079249,1), (165677400,13285517447599,1), (165965879,7075914484337,0), (166527900,12133001708224,0), (167666879,5923398744962,0), 
  (167990879,9707347663712,1), (168841379,2125007273087,0), (168959340,7459173273949,1), (169809840,6306657534574,0), (169929900,7522938750724,0), (171141660,9484006384249,0), 
  (171392879,7402316184962,1), (171714060,6039361180249,1), (172243379,13832140836212,0), (172564560,4886845440874,1), (172651500,3834888384724,0), (173093879,6249800445587,0), 
  (173116379,10794069549962,1), (173211840,1696594577074,1), (173919960,5719121635624,0), (173944379,12679625096837,0), (173966879,3211729159337,1), (174062340,544078837699,1), 
  (174605879,554620329962,1), (175002660,1582966987999,1), (175032900,607844314474,1), (175456379,6984444981212,0), (175593240,12481715548699,1), (175667879,2059213419962,1), 
  (176518379,8489038071212,0), (176817060,13136431785874,1), (177157379,5831929241837,0), (177754500,10931958990349,0), (178172460,13968707980624,0), (178219379,7336522331837,0), 
  (178796160,13123529771749,1), (179285400,8857430659474,0), (179425379,4295241589337,0), (179646660,11971014032374,0), (180219060,8526368828374,0), (181069560,7373853088999,0), 
  (182125379,3133097481212,1), (182424960,8206129283749,0), (182567340,3031086485824,1), (183507660,4069974636124,1), (183537900,3094851962599,0), (184388400,1942336223224,0), 
  (185322060,1611274392124,1), (185851379,4612014921212,1), (186701879,11041839572462,1), (186819840,11280672830824,1), (187228379,13687715304962,0), (187670340,10128157091449,0), 
  (187760160,12319560981124,1), (187790400,11344438307599,1), (188151660,445856638624,1), (188350740,9206144499949,1), (188610660,11167045241749,1), (189002160,13305505941124,1), 
  (190512000,7656387941599,0), (190954379,1154467703087,0), (191780460,9540621192499,1), (191804879,7584292354337,1), (191922840,4365578394574,1), (192466379,9471452629337,1), 
  (192677879,4546221068087,0), (193316879,1889112238712,0), (193528379,10976045719337,0), (193827060,4098282040249,0), (194167379,8318936889962,1), (194378879,3393705328712,1), 
  (194677560,2945766300874,0), (195017879,736596499337,1), (195584879,352424586212,1), (196032960,3778042495624,1), (196079879,2241189589337,0), (196265160,794403587374,0), 
  (196300379,7540964694962,1), (196435379,6782249237462,0), (196465500,13600942807849,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 11831919391778, [
  (621900,5475719666903,0), (850500,9526887913028,1), (1376939,766120476364,0), (1398600,8041423182278,1), (1547039,535617328489,0), (1701000,7221856434278,0), 
  (1960319,9628404857314,0), (2017019,9551570474689,1), (2022419,4873531233814,0), (2227439,13625769778864,0), (2249100,5736391703528,1), (2419319,4335690555439,1), 
  (2551500,4916824955528,0), (2867519,8399054735314,1), (2872919,3721015494439,0), (3099600,3431360224778,1), (3163979,2392454660839,0), (5151600,11882179476653,1), 
  (5629439,9015706821364,0), (5724900,5657695836278,1), (5799539,8785203673489,0), (5934600,9760087004153,1), (6002100,9577147997903,0), (6274919,13123117578814,1), 
  (6285600,8808804171653,0), (6575400,3352664357528,1), (6785100,7455055525403,1), (7246379,10872544153714,0), (7416479,10642041005839,0), (7425900,1047632878778,0), 
  (8266979,9489525266464,1), (8276400,12754766441903,1), (8505000,2793769646153,1), (9355500,488738167403,1), (9903600,13015438478528,0), (10052039,3022624976614,0), 
  (10206000,12195871730528,0), (10754100,10710406999778,0), (11056500,9890840251778,0), (11315819,10962896766064,0), (11372519,10886062383439,1), (11907000,7585808773028,0), 
  (13199879,2804933978089,0), (13940100,2075685904778,1), (14304539,11272211321614,1), (14507100,538998252278,1), (14984939,10350198730114,0), (15080400,8326679653778,1), 
  (15155039,10119695582239,0), (15290100,12429070821653,1), (15625019,5123483686564,0), (15641100,11477787989153,0), (15835439,9197682990739,1), (15930900,6021648175028,1), 
  (16027319,13919768809189,0), (17010000,7767784942403,1), (17452379,11054520323089,0), (17860500,5462753463653,1), (18711000,3157721984903,0), (19237439,4587620033239,0), 
  (19259100,1672257254153,1), (19429319,9309705851689,0), (19820819,13449904414189,0), (19882919,8695030790689,0), (20087939,3435104293864,1), (20109600,13379390817278,0), 
  (20412000,12559824069278,1), (20671319,12297388674814,1), (20728019,12220554292189,1), (20733419,7542515051314,1), (20854379,6444457365589,1), (22944600,5695952554778,0), 
  (23012100,5513013548528,1), (23489939,12837206378239,1), (23660039,12606703230364,0), (23795100,3390921076028,1), (23862600,3207982069778,1), (24146100,2439638243528,0), 
  (24435900,10995663471278,1), (24532319,2394611415439,0), (24713100,902950591028,1), (24923819,6534809977939,1), (24985919,1779936354439,0), (26365500,10436768759903,0), 
  (26987400,4080569035028,1), (28066500,5826705802403,1), (28387919,11182038438814,1), (28592939,5922111941989,0), (28614600,4341241071653,0), (29176319,772231281064,1), 
  (29238419,10029522699439,0), (30379979,7548446126464,1), (31060379,6626433534964,1), (31800600,9718685018528,1), (32845439,159533245114,0), (33490919,4266944002564,1), 
  (33695939,13019182547614,0), (33791400,13664647288778,0), (34001100,3754873414778,0), (34641900,11359615810028,1), (34870500,1398619014278,1), (35312879,863854838089,0), 
  (35492400,9054584331278,0), (36269100,11620287846653,0), (36342900,6749552852528,0), (36571500,10800721098653,0), (37097939,8409119590114,0), (37422000,8495689619903,1), 
  (37948439,7256603850739,0), (38272500,6190658141153,0), (38714879,10265956922464,0), (38820600,4705193410403,1), (38884979,10035453774589,1), (40805100,13338951668528,1), 
  (41655600,11033920189778,1), (41723100,10850981183528,0), (41995919,6753951650689,0), (42506100,8728888711028,0), (42841019,10279475152189,0), (42846419,5601435911314,0), 
  (42967379,4503378225589,1), (43137479,4272875077714,0), (43146900,2321466064403,0), (43817879,3350862486214,0), (44226000,4067602831778,1), (44847900,11723568148778,1), 
  (45076500,1762571353028,1), (46453439,9743611498864,0), (46645319,453532275439,0), (46777500,11164673437403,0), (47036819,4593730837939,0), (47495819,13313181577939,1), 
  (47628000,8859641958653,0), (47887319,3441215098564,1), (48070379,11600448831214,1), (48240479,11369945683339,1), (48920879,10447933091839,1), (49310100,4300801922903,1), 
  (50511600,1044487611653,1), (50705939,3981032801989,0), (50876039,3750529654114,1), (50897819,8703118620439,1), (51078600,13519965001028,0), (51346019,12766482800314,1), 
  (51351419,8088443559439,0), (51362100,12751621174778,0), (51556439,2828517062614,0), (51651900,7295481360653,1), (51861600,11397872528528,0), (52322879,5837870134339,0), 
  (52492979,5607366986464,0), (52502400,4990449881903,0), (53352900,2685418403153,0), (53581500,6736586649278,0), (54203400,380386924403,0), (55282500,2126523691778,1), 
  (55541819,7080738486064,0), (55598519,7003904103439,0), (55808939,11078103407614,1), (56000819,1788024184189,1), (56392319,5928222746689,0), (56575379,75291437464,1), 
  (56681100,12348192524153,0), (58665600,6969785740403,0), (58733100,6786846734153,0), (59381039,6237537302239,1), (59856419,10575451207564,1), (60156900,12269496656903,0), 
  (60253319,10037610529189,1), (60434100,2176783776653,0), (60644819,165644049814,0), (60706919,9422935468189,0), (60827879,8324877782464,1), (60997979,8094374634589,1), 
  (61007400,9964465178153,0), (61848479,6941858895214,0), (61857900,7659433699403,1), (62086500,11710601945528,1), (62708400,5354402220653,0), (62937000,9405570466778,1), 
  (63787500,7100538988028,0), (64108919,4812872510689,1), (64638000,4795507509278,0), (64897319,8415230394814,1), (64954019,8338396012189,0), (65250479,2331795937714,0), 
  (65747819,7262714655439,1), (65930879,1409783346214,1), (67886039,8724544950364,1), (68372100,8687486725403,1), (68566439,7802532358864,1), (69206519,2575817315314,1), 
  (69211919,11909943116314,1), (69416939,6650016619489,1), (69722100,5028706600403,0), (70073100,4077423767903,1), (70353479,9428866543339,0), (70362900,12633448995653,0), 
  (71033879,8506853951839,1), (71213400,10328417516903,1), (71442000,367420721153,1), (72292500,12074554284278,0), (72818939,2039953661989,1), (73402319,10902238042939,0), 
  (73993500,7464491326778,0), (74309519,9672887920939,0), (74605979,3666287846464,0), (76526100,600619812278,1), (77241539,10059036859114,1), (77444100,12124814369153,1), 
  (78113819,13859110086064,0), (78227100,10002721896653,0), (78858479,11915874191464,0), (79708979,10763358452089,1), (79947000,5341436017403,1), (80797500,3036404538653,0), 
  (81323939,4526961310114,0), (81494039,4296458162239,1), (81969419,8634372067564,1), (82174439,3374445570739,1), (82196100,13258073371028,1), (82344539,3143942422864,1), 
  (82366319,8096531389189,1), (82757819,12236729951689,0), (83110979,6153295494589,0), (83608319,11084214212314,1), (85746539,12546044507239,1), (86426939,11624031915739,1), 
  (86799600,781633144778,0), (87067019,6397316872189,0), (87083100,13289318528,1), (87372900,8569314546278,1), (87469319,1181436952939,1), (87582600,12671705714153,1), 
  (87933600,11720422881653,0), (88043879,13480869248089,1), (88223400,6264283067528,0), (88452000,10315451313653,1), (89073900,3959251588778,0), (89302500,8010419834903,0), 
  (89924400,1654220110028,1), (90849539,5630950070989,1), (90871319,10583539037314,0), (91319519,634738175314,0), (91324919,9968863976314,0), (91529939,4708937479489,0), 
  (92175419,8816348236939,0), (92296379,7718290551214,0), (92466479,7487787403339,1), (94386600,8243618926028,1), (94931939,98874521989,0), (95027400,1836196279403,1), 
  (95102039,13880536415989,1), (95237100,5938587447278,1), (95577419,4206285279439,1), (95877900,13543329842528,1), (95974319,3668444601064,1), (96155100,3450616962278,0), 
  (96365819,7808643163564,0), (96427919,3053769540064,1), (96438600,2682273136028,0), (96548879,1955711854339,0), (97399379,803196114964,1), (97569479,572692967089,1), 
  (98429400,6628235406278,0), (98658000,10679403652403,0), (99354539,8117957719114,0), (99829919,12455871624439,0), (100034939,7195945127614,0), (100056600,6888907442903,0), 
  (100205039,6965441979739,1), (100226819,11918030946064,0), (100618319,2046064466689,0), (100675019,1969230084064,1), (100907100,4583875964153,1), (101821979,8822279312089,0), 
  (102891600,13217634222278,1), (103242600,12266351389778,1), (103607039,2355379022239,1), (103742100,10912602743528,1), (104093100,9961319911028,0), (104382900,4505180096903,0), 
  (104479319,6155452249189,1), (104660100,8424632258528,0), (104870819,10295650811689,0), (104927519,10218816429064,1), (104943600,7656288432278,1), (105233400,2200148618153,1), 
  (105329819,5002936509814,0), (105443100,6302539786028,0), (105794100,5351256953528,1), (106083900,13907282181278,1), (106312500,3946285385528,1), (106754879,2137688023714,1), 
  (107163000,1641253906778,1), (107711100,155789176028,0), (108013500,13348387469903,0), (108539939,9682952775739,0), (108731819,392873552314,0), (109180019,4456237732189,1), 
  (109412100,9557891260403,0), (109582319,13252522854814,1), (109973819,3380556375439,0), (110156879,11539790108089,1), (110326979,11309286960214,0), (112314600,1691513991653,0), 
  (112792439,3920374078864,0), (113097600,13581586561028,1), (113165100,13398647554778,0), (113437919,8027784836314,1), (113448600,12630303728528,0), (113738400,7174163914403,1), 
  (113834819,7489944157939,1), (113948100,11276555082278,1), (114299100,10325272249778,1), (114409379,5777211411214,0), (114579479,5546708263339,1), (115439400,2564100956903,0), 
  (116518500,4310237724278,1), (117044939,12169960423864,1), (117066600,2824772993528,0), (117917100,519741514778,1), (118065539,10786941536614,0), (118087319,1727365461064,1), 
  (118219500,13712339808653,0), (118478819,5867564023564,1), (118535519,5790729640939,0), (118767600,12226875077903,1), (118831979,13796294608339,0), (119070000,11407308329903,0), 
  (119682479,12643778868964,1), (120362879,11721766277464,0), (120752100,6848468294153,0), (122243400,12148179210653,0), (122520600,2055466330403,1), (122731319,104985326689,0), 
  (122788019,28150944064,1), (122804100,1287122504153,0), (122998439,4102350248239,1), (123093900,9843147731903,1), (123654600,12994256067278,0), (123764879,7111703319964,1), 
  (123934979,6881200172089,0), (123944400,7538116253153,1), (124615379,5959187580589,1), (125023500,9284253020528,1), (125645400,2928053295653,0), (125874000,6979221541778,0), 
  (126983819,8354571671689,1), (127272600,3188725332278,0), (127442819,3061857369814,1), (127834319,7202055932314,1), (128187479,1118621475214,1), (130107600,9517452111653,0), 
  (130652939,7741873635739,0), (130823039,7511370487864,0), (131025600,7029481626653,0), (131695319,11311443714814,0), (131876100,4724450147903,0), (132148919,10696768653814,1), 
  (133528500,246103274903,1), (134379000,11953236838028,1), (134905439,1979294938864,0), (134927100,10467772107278,1), (135550919,6086705696314,0), (135755939,826779199489,0), 
  (135777600,8162740628528,0), (136080000,7343173880528,1), (136396019,9612229197814,1), (136401419,4934189956939,0), (136628100,5857709149778,1), (136930500,5038142401778,1), 
  (137189819,8536547841064,1), (137542979,2453113383964,1), (138612600,479302366028,0), (138963600,13540184575403,1), (139814100,11235153096653,0), (140178539,8845862396614,0), 
  (140313600,9881404450403,1), (140381100,9698465444153,0), (140648519,3849650500939,0), (140653919,13183776301939,0), (140664600,8930121617903,1), (140954400,3473981803778,0), 
  (141050819,12645935623564,1), (141515100,6625090139153,1), (141625379,10933202876839,0), (141795479,10702699728964,1), (141804900,1168950325028,1), (142655400,12876083888153,1), 
  (143432100,1429622361653,1), (143734500,610055613653,0), (144260939,3313786847614,1), (144282600,13136755924778,0), (144844319,12176071228564,1), (144901019,12099236845939,0), 
  (145694819,11023555489189,0), (145751519,10946721106564,0), (147968100,3148286183528,1), (148608900,10753028578778,1), (149158919,1658618908189,1), (149459400,8447997100028,0), 
  (149555819,1120778229814,1), (149669100,12550388267903,0), (150009419,506103168814,1), (150020100,11599105435403,1), (150300479,13189707377089,1), (150980879,12267694785589,1), 
  (151160400,3837934142528,1), (152010900,1532902663778,0), (152239500,5584070909903,1), (152787600,4098606179153,1), (152936039,5570291347864,0), (153411419,9908205253189,1), 
  (153616439,4648278756364,1), (153808319,9370364574814,0), (153940500,974007952403,0), (154199819,13510563137314,0), (154256519,13433728754689,1), (154261919,8755689513814,0), 
  (154658819,8217848835439,1), (154791000,12681141515528,0), (155050319,12358047397939,1), (156824100,7171018647278,1), (157188539,13819877692864,1), (157323600,5817270001028,0), 
  (157964400,13422012396278,1), (158241600,3329299516028,1), (158514419,2993110816939,1), (158525100,2560955689778,0), (158719439,11745349361989,1), (159024600,1207207043528,0), 
  (159375600,255924211028,0), (159485879,742537391839,1), (159655979,512034243964,0), (159665400,8811949438778,0), (159894000,12863117684903,0), (160336379,13602186694339,0), 
  (160515900,6506917960028,1), (162313319,11857372222939,1), (162704819,1985405743564,1), (162971939,5982770665114,1), (162993600,4462558517903,0), (163296000,3642991769903,1), 
  (163555319,832890004189,0), (163612019,756055621564,1), (163617419,10090181422564,1), (163738379,8992123736839,0), (163844100,2157527039153,1), (163908479,8761620588964,1), 
  (165828600,10791285297278,1), (165896100,10608346291028,0), (166373939,1372707707614,1), (166469400,4383862650653,1), (166544039,1142204559739,0), (166679100,8486253818528,1), 
  (166746600,8303314812278,1), (167319900,2078831171903,0), (167864519,9005641966564,0), (167869919,4327602725689,0), (167880600,5229939507278,0), (167990879,3229545039964,1), 
  (168160979,2999041892089,1), (168170400,13785964735028,0), (169011479,1846526152714,0), (169020900,11480933256278,1), (169871400,9175901777528,0), (170100000,13227070023653,1), 
  (170626439,9622294052614,0), (170796539,9391790904739,0), (170950500,10922038544903,1), (171271919,13729704810064,0), (171476939,8469778313239,1), (171498600,9436573814153,0), 
  (171647039,8239275165364,0), (171668819,13191864131689,1), (172117019,3243063269689,0), (172349100,7131542335403,0), (172651500,6311975587403,1), (173093879,10326615645589,0), 
  (173263979,10096112497714,1), (173944379,9174099906214,0), (174684600,801852719153,0), (175049039,3629212207864,0), (175184100,13460269114778,0), (175535100,12508986282278,0), 
  (175899539,2476696468489,1), (175921319,7429285434814,0), (176102100,10972298629778,0), (176312819,11569483997314,0), (176579939,1554683876989,1), (176885100,8850206157278,0), 
  (177346379,4564036948714,1), (177516479,4333533800839,1), (177525900,2442783510653,1), (177754500,6493951756778,0), (178605000,4188920278028,0), (180003600,398424068528,0), 
  (180173819,1666706737939,1), (180306000,13591022362403,1), (180832439,9804270221989,1), (180854100,12105557631653,1), (181156500,11285990883653,0), (181472519,4577555178439,0), 
  (181704600,9800526152903,1), (181768979,12583120145839,1), (183756600,4239180362903,1), (185180400,9721830285653,1), (185276819,8763777343564,1), (185390100,13824221453528,1), 
  (185457600,13641282447278,1), (185730419,8149102282564,0), (185851379,7051044596839,0), (186030900,7416798806903,1), (186871979,5668025709589,0), (187960500,6857904095528,1), 
  (188486939,13443793609489,0), (188811000,4552872616778,0), (189132419,3539039325064,0), (189337439,12291277870114,0), (189359100,3067407886028,0), (190273979,1057962752089,1), 
  (190379819,1848682907314,1), (190512000,13954974701153,1), (190771319,5988881469814,0), (190954379,135950160589,1), (193112100,6908164180403,0), (193395600,6139820354153,0), 
  (193685400,683680540028,0), (193760039,6298196025364,0), (193781819,11250784991689,1), (193895100,4786071707903,0), (193962600,4603132701653,1), (194173319,1378818512314,1), 
  (194230019,1301984129689,1), (194235419,10636109930689,0), (194246100,3834788875403,0), (194440439,5376183433864,1), (194535900,12390814103153,1), (194745600,2481040229153,1), 
  (195096600,1529757396653,1), (195386400,10085782624403,1), (196465500,11831919391778,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 23533833388297, [
  (1837080,2308132992397,0), (3367980,18249245429647,0), (4014479,809887223261,0), (4898880,8968460791522,0), (6429780,24909573228772,0), (13199879,23411327459636,0), 
  (19629659,11488248842186,0), (21432600,19712333831422,1), (22963500,10431549193297,0), (23916179,3539529763886,0), (26025300,17091876992422,1), (26977979,19480642201136,1), 
  (30039779,10199857563011,0), (30618000,14471420153422,1), (40109580,22507487793022,1), (41640480,13226703154897,1), (42593159,4937106744686,0), (45654959,20878219181936,1), 
  (48716759,11597434543811,1), (51778559,2316649905686,0), (53581500,1369135958422,1), (55112400,17310248395672,0), (57902159,8976977704811,0), (59126879,10309043264636,1), 
  (62188679,1028258626511,0), (62766900,21350119355797,1), (64297800,12069334717672,1), (67665780,6784746759022,1), (69196680,22725859196272,1), (70727580,13445074558147,0), 
  (72258480,4164289920022,0), (74435879,14348914224761,1), (74742059,20987404883561,1), (77803859,11706620245436,0), (80865659,2425835607311,0), (83927459,18366948044561,1), 
  (86989259,9086163406436,1), (88792200,14908162959922,1), (90051059,25027275843686,0), (90323100,5627378321797,0), (94915800,3006921482797,0), (96446700,18948033920047,0), 
  (97399379,7797772127261,0), (99814680,13663445961397,0), (105938280,1762204484272,0), (106584779,5177315288261,0), (116076359,9195349108061,0), (120362879,1246630029761,1), 
  (120941100,21786862162297,0), (122199959,15855676907186,0), (123424679,17187742467011,1), (126486479,7906957828886,0), (128595600,604836047047,1), (131963580,20542145163772,1), 
  (133494480,11261360525647,0), (135025380,1980575887522,0), (138087180,8640903686647,0), (139039859,2644207010561,0), (141795479,11946828789011,0), (145163459,9304534809686,0), 
  (152511779,17296928168636,1), (154348859,6684077970686,0), (158635379,23957255967761,1), (159213600,16764319887547,0), (161697179,14676471329636,0), (162581580,11479731928897,1), 
  (164112480,2198947290772,1), (164758979,5395686691511,1), (165643380,18140059728022,0), (174250559,9413720511311,1), (177312359,132935873186,1), (180374159,16074048310436,1), 
  (182177100,3662035692547,1), (183435959,6793263672311,1), (183708000,19603148129797,0), (184660679,8125329232136,1), (185238900,10322363491672,0), (186497759,22734376109561,1), 
  (187722479,24066441669386,0), (190784279,14785657031261,1), (193846079,5504872393136,0), (194730480,18358431131272,1), (196261380,9077646493147,0), (199323180,15737974292272,1), 
  (200854080,6457189654147,0), (202384980,22398302091397,0), (203031479,2884415554136,1), (206399459,242121574811,1), (209461259,16183234012061,1), (214326000,10540734894922,0), 
  (215584859,22843561811186,1), (215856900,1259950256797,0), (216809579,24175627371011,0), (217387800,17201062694047,0), (218646659,13562777173061,0), (218918700,7920278055922,0), 
  (219871379,14894842732886,0), (220449600,23861390493172,1), (229941180,6675561057397,1), (231472080,22616673494647,1), (233002980,13335888856522,1), (235180379,18934713693011,1), 
  (238242179,9653929054886,1), (238548359,16292419713686,0), (241610159,7011635075561,0), (246474900,17419434097297,1), (247733759,13671962874686,0), (251067600,14798977258297,1), 
  (252598500,5518192620172,1), (255082079,21664356233636,1), (257191200,2897735781172,1), (258143879,12383571595511,1), (260559180,22835044897897,1), (262090080,13554260259772,1), 
  (263620980,4273475621647,0), (265151880,20214588058897,0), (266682780,10933803420772,1), (267329279,9763114756511,0), (270697259,7120820777186,1), (273759059,23061933214436,0), 
  (279882659,4500363938186,1), (281107379,5832429498011,1), (281685600,5736564023422,1), (284169179,21773541935261,0), (284747400,12396891822547,1), (291177180,13772631663022,0), 
  (294238980,20432959462147,0), (299478179,591515820011,1), (299784359,7230006478811,1), (302539979,16532628257261,0), (302846159,23171118916061,1), (305907959,13890334277936,1), 
  (310772700,5954935426672,0), (312303600,21896047863922,0), (313256279,21882727636886,0), (319958100,714021748672,1), (325503479,9981486159761,0), (326387880,2089761589147,1), 
  (329449680,8750089388272,0), (330980580,24691201825522,1), (334688879,7361029320761,1), (341118659,20659847778686,0), (342921600,12833634629047,1), (344180459,11379063140561,1), 
  (344452500,3552849990922,0), (345983400,19493962428172,0), (352107000,7592720951047,1), (353637900,23533833388297,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 24479624199262, [
  (126479,5661475885181,0), (879660,23790887725837,1), (2347499,8577600671756,0), (5127419,21609867369206,0), (5613419,20537074523081,1), (6250079,12321803684306,0), 
  (8675219,11256289884956,1), (12373679,18982131483431,0), (14555700,19911155794762,0), (14594580,9987042070237,1), (16086600,10630371156637,0), (16125480,706257432112,1), 
  (16125599,4646915413256,0), (17617500,1349586518512,1), (17656380,16647369869362,1), (19148400,17290698955762,0), (19187280,7366585231237,1), (20679300,8009914317637,0), 
  (22249080,14026913030362,0), (22249199,11307243212381,0), (23741100,14670242116762,1), (23779980,4746128392237,1), (24494400,2096555366137,1), (25029119,24339509909831,1), 
  (26025300,18037667803387,0), (27556200,8756883165262,1), (28090919,15058725271706,0), (29966760,24009259129087,1), (31152719,5777940633581,1), (31434599,8686786373381,0), 
  (31497660,14728474490962,1), (31638719,4705147787456,1), (32148900,6136426326262,1), (32275379,21711774024056,0), (34214519,21719053070831,1), (34496399,24627898810631,1), 
  (34559460,21388802290087,1), (34700519,20646260224706,0), (35337179,12430989385931,0), (37276319,12438268432706,0), (37762319,11365475586581,1), (43399919,19098596231831,1), 
  (46704600,1567957921762,0), (46947719,8745018747581,0), (48274380,7584956634487,1), (49766400,8228285720887,0), (51336180,14245284433612,0), (54397980,20905612232737,1), 
  (54398099,2135644275881,1), (56643300,8975254568512,0), (57178019,15167910973331,0), (58174200,24916367005762,1), (59705100,15635582367637,1), (60521699,8795972075006,1), 
  (61236000,6354797729512,1), (62115660,5666061256087,1), (63583499,24737084512256,1), (63646560,21607173693337,0), (68239260,18986716854337,1), (69911219,2193876650081,0), 
  (75548819,9926997295331,0), (78853500,8446657124137,1), (78892380,23744440474987,0), (80384400,24387769561387,0), (80423280,14463655836862,0), (80423399,11525614615631,0), 
  (81915300,15106984923262,0), (81954180,5182871198737,1), (83485080,21123983635987,0), (83485199,2244829977506,0), (84977100,21767312722387,1), (86546880,2562414359737,1), 
  (88038900,3205743446137,1), (88077780,18503526796987,0), (88792200,15853953770887,1), (90323100,6573169132762,1), (92670599,24846270213881,0), (93384900,13233496931887,0), 
  (94264560,12544760458462,0), (94915800,3952712293762,0), (95450519,12656639835956,0), (95732399,15565485575756,0), (95795460,3263975820337,1), (96446700,19893824731012,0), 
  (97326360,19205088257587,0), (98998319,2303062351706,0), (99634979,19309688588306,0), (100388160,643518981337,1), (101574119,19316967635081,1), (102696779,10028903950181,1), 
  (105121919,8963390150831,1), (108820379,16689231749306,1), (111041280,5401242601987,1), (112572180,21342355039237,0), (112572299,2354015679131,1), (114064200,21985684125637,0), 
  (115595100,12704899487512,1), (115634099,18295128116381,0), (117126000,3424114849387,1), (117164880,18721898200237,1), (119410200,6791540536012,1), (121475819,22046610175706,0), 
  (121757699,24955455915506,1), (124002900,4171083697012,0), (125533800,20112196134262,1), (126413460,19423459660837,1), (127881299,6393886639256,0), (127944360,10142675022712,0), 
  (128085419,2412248053331,0), (129475260,861890384587,0), (130661219,19426153336706,1), (130943099,22334999076506,1), (131147219,18353360490581,1), (131783879,10138089651806,0), 
  (133723019,10145368698581,1), (134209019,9072575852456,0), (134845679,857305013681,0), (139846619,16805696497706,1), (140332619,15732903651581,0), (143151300,22204055528887,0), 
  (144721080,2999157166237,1), (146213100,3642486252637,1), (147782880,9659484965362,1), (147782999,9123529179881,0), (149274900,10302814051762,1), (150844680,16319812764487,1), 
  (151559100,13670239738387,1), (152336700,16963141850887,0), (153624719,12875011239206,1), (156151800,11049782899387,0), (157172519,2521433754956,0), (158562360,1080261787837,0), 
  (159213600,17710110698512,1), (159748319,19535339038331,0), (160030199,22444184778131,1), (160870979,10247275353431,1), (161624160,7740589586962,1), (165871919,973769762081,0), 
  (166357919,25122873991331,0), (166994579,16907603152556,1), (169419719,15842089353206,1), (171995519,7634097561206,0), (173118179,23567930951681,1), (175300200,3860857655887,1), 
  (175339080,19158641006737,0), (175543319,22502417152331,0), (176869980,9877856368612,1), (178362000,10521185455012,1), (181423800,17181513254137,0), (183708000,20548938940762,1), 
  (184524480,13917727328737,1), (186769800,1987369664512,1), (189321419,18571731893831,0), (191897219,10363740101831,0), (192179099,13272585841631,0), (192242160,23900073427462,0), 
  (193019879,1075676416931,1), (193773060,14619288789337,1), (195445019,10162617581,0), (196081679,17016788854181,1), (196834860,21279616588462,0), (198506819,15951275054831,0), 
  (201568619,6670490416706,1), (202205279,23677116653306,1), (204144419,23684395700081,1), (207449100,10739556858262,1), (207692219,13330818215831,0), (208980000,1458772220137,0), 
  (209018999,61115945006,1), (210549780,7475770932862,1), (212041800,8119100019262,1), (212080680,23416883370112,0), (215142480,4855314093862,1), (216673380,20796426531112,1), 
  (217922519,19753710441581,0), (218204399,22662556181381,1), (218918700,8866068866887,1), (220449600,24807181304137,0), (220984319,10472925803456,0), (224046119,1192141165331,1), 
  (224391060,5556875554462,1), (225168779,17125974555806,1), (225921960,21497987991712,0), (227452860,12217203353587,1), (227593919,16060460756456,1), (228230579,7845189917681,1), 
  (228983760,2936418715462,1), (231292379,23786302354931,0), (236293319,14512796763581,1), (236779319,13440003917456,0), (237415979,5224733078681,0), (239598000,17618256060637,1), 
  (239636880,7694142336112,0), (241128900,8337471422512,1), (241167899,16111414083881,0), (242659800,24278583859762,0), (244229699,6830629445756,0), (245721600,5717014583512,1), 
  (247291380,11734013296237,0), (249536700,25025552707387,0), (250353299,13490957244881,0), (252598500,6463983431137,0), (253619219,228534020831,0), (254129400,22405095868387,0), 
  (256539960,12435574756837,1), (258070860,3154790118712,1), (259256819,7961654666081,0), (260379479,23895488056556,0), (261132660,9815117917837,1), (262804619,22829974257206,1), 
  (268928219,4268404980956,1), (269564879,21275031217556,0), (271785780,14572841538487,0), (273316799,6939815147381,0), (274808700,5935385986762,0), (276378599,22880927584631,0), 
  (277909380,2671600061362,1), (280154700,15963139472512,1), (280932300,19256041585012,0), (282502199,4319358308381,0), (283216500,22623467271637,0), (284747400,13342682633512,1), 
  (285282119,17351625005831,0), (285768119,16278832159706,0), (288343919,8070840367706,1), (288625799,10979686107506,0), (288829919,6998047521581,1), (291687599,1698901469381,1), 
  (292528379,14723889120056,0), (294953519,13658375320706,1), (295590179,5443104481931,1), (298651979,21384216919181,1), (301713779,12103432281056,1), (303934680,21451540740862,1), 
  (305465699,22990113286256,1), (308527380,18831083901862,1), (308527499,13709328648131,0), (311589180,269514625612,0), (311589299,4428544010006,0), (313081200,912843712012,0), 
  (314369219,17460810707456,1), (314651099,20369656447256,1), (316896300,20221381835887,0), (317431019,8180026069331,0), (319958100,1659812559637,1), (320492819,24121138506581,0), 
  (320774699,1808087171006,0), (320978819,23048345660456,0), (324040619,13767561022331,1), (324677279,5552290183556,1), (325430460,23572516322587,1), (326616419,5559569230331,0), 
  (327739079,21493402620806,1), (333226019,11147104183331,1), (336083580,3108342867862,1), (337614599,13818514349756,0), (342207180,16428998466112,1), (343738080,7148213827987,1), 
  (344452500,4498640801887,0), (345230100,7791542914387,1), (346518119,8289211770956,0), (346799999,11198057510756,1), (349861799,1917272872631,0), (350065919,23157531362081,0), 
  (352107000,8538511762012,1), (352641719,14949539570081,1), (352986660,7849775288587,1), (353637900,24479624199262,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 2494984967707, [
  (3061800,9155312766832,0), (4667339,23795684237441,0), (6429780,3870724808182,1), (13852739,21175227398441,0), (24569039,1303429702691,0), (27630839,17244542139941,0), 
  (29087100,2713356370957,1), (33754439,23904869939066,0), (36741600,6753227331082,1), (36816239,14624085300941,1), (42939839,21284413100066,0), (43171380,8128967171557,1), 
  (44702280,24070079608807,1), (46307819,18642119120741,1), (49369619,9361334482616,1), (52431419,80549844491,0), (56717939,17353727841566,1), (59705100,18872840211457,0), 
  (59779739,8072943203441,1), (62766900,311270935207,1), (62841539,24014055640691,1), (67359600,22912711171582,0), (68890500,13631926533457,1), (73789380,24288451012057,0), 
  (76851180,5726881735807,1), (78150539,2832029525441,0), (81518519,189735546116,0), (84580319,16130847983366,1), (87642119,6850063345241,1), (90323100,9810426976582,1), 
  (91854000,529642338457,1), (93384900,16470754775707,0), (94915800,7189970137582,0), (94990439,14842456704191,0), (98052239,5561672066066,1), (99508500,4569513298582,1), 
  (101039400,20510625735832,0), (101114039,21502784503316,0), (104407380,15226037777182,1), (107237639,2941215227066,0), (107469180,21886365576307,1), (107543819,9579705885866,1), 
  (109000080,12605580938182,0), (110299439,18882327664316,1), (110530980,3324796300057,1), (113667419,16240033684991,1), (122472000,16689126178957,1), (124002900,7408341540832,0), 
  (125533800,23349453978082,1), (127139339,5670857767691,0), (128595600,4787884701832,1), (133188300,2167427862832,1), (133262939,12331185566816,0), (135025380,6163624542307,1), 
  (136556280,22104736979557,1), (138087180,12823952341432,0), (139386539,18991513365941,0), (139692719,408106949366,0), (142448339,9710728727816,1), (151939919,13728762547616,1), 
  (155001719,4447977909491,1), (156226439,5780043469316,0), (160744500,11666583904207,1), (162350039,12440371268441,1), (165337200,9046127065207,0), (165411839,3159586630316,0), 
  (167174280,13042323744682,1), (168705180,3761539106557,1), (170236080,19702651543807,0), (171535439,9819914429441,0), (185313539,5889229170941,0), (186769800,5224627508332,1), 
  (188300700,21165739945582,1), (191362500,2604170669332,0), (192893400,18545283106582,1), (195955200,25205610905707,0), (197486100,15924826267582,1), (197560739,19209884769191,0), 
  (199323180,19921022947057,1), (203990519,7286806151741,1), (205446780,8019781469932,0), (206746139,16589427930191,1), (207052319,23227918588991,0), (210114119,13947133950866,1), 
  (216237719,20607461749991,0), (218918700,12103326710707,0), (219299519,11326677111866,1), (221980500,18763654509832,1), (223511400,9482869871707,1), (223586039,3377958033566,1), 
  (225042300,202085233582,0), (228104100,6862413032707,0), (231472080,1577825074057,0), (234533880,8238152873182,0), (235833239,16698613631816,0), (236139419,23337104290616,1), 
  (239126580,5617696034182,1), (239201219,14056319652491,0), (242263019,4775535014366,0), (249611339,12767928373316,1), (251067600,18982025913082,1), (257191200,7080784435957,0), 
  (258796739,10147471534316,0), (260253000,13741112235082,0), (265151880,24397636713682,1), (266682780,15116852075557,0), (267982139,7527014695316,0), (268288319,14165505354116,0), 
  (271043939,23468127132566,0), (271275480,12496395236557,0), (283597319,18205376314241,0), (284747400,16579940477332,0), (284822039,19537441874066,1), (286278300,7299155839207,0), 
  (289340100,13959483638332,0), (293932800,11339026799332,1), (294007439,16916985035066,0), (295769880,15335223478807,1), (298831680,21995551277932,1), (300437219,4993906417616,0), 
  (301893480,3433982001682,0), (303192839,14296528196066,1), (303499019,20935018854866,0), (306560819,11654234216741,0), (312684419,18314562015866,1), (315746219,9033777377741,1), 
  (316970939,10365842937566,0), (318427200,14177855041582,0), (319958100,4897070403457,1), (320032739,1085058299441,1), (321489000,20838182840707,0), (323094539,17026170736691,1), 
  (324550800,2276613564457,0), (326081700,18217726001707,0), (326156339,7745386098566,0), (329449680,12933138043057,1), (330980580,3652353404932,1), (332279939,14405713897691,1), 
  (335341739,5124929259566,0), (335573280,1031896565932,0), (335647919,11763419918366,1), (338709719,2482635280241,1), (344833319,9142963079366,0), (346058039,10475028639191,1), 
  (349045200,5115441806707,1), (349119839,1194244001066,0), (352181639,17135356438316,1), (353637900,2494984967707,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 19155532525508, [
  (1530900,41211044253758,1), (1777140,10862502980708,1), (3308040,32918014708958,1), (5035079,31197678651829,1), (5764079,24438563789329,1), (7537860,8849442155933,1), 
  (11037179,34398726126454,0), (11668860,16319130632183,1), (13199879,5939386342579,0), (13418579,37540847984329,0), (15192360,35054010545933,1), (15309000,29528174179883,0), 
  (20344079,15365751916204,1), (21073079,8606637053704,0), (24740640,5403217899458,1), (26346179,18566799390829,0), (26977860,26691772286558,0), (27998579,28468036111204,0), 
  (28508879,32143954732579,0), (28727579,21708921248704,1), (30501360,3390157074683,0), (31060260,1433479977308,0), (32148900,19919832436883,0), (33926040,11626802892083,0), 
  (34000679,31669083585829,1), (35653079,41570320306204,1), (36163379,3209743801954,1), (36382079,34811205443704,1), (40049640,15775859553833,0), (41580540,37831371282083,0), 
  (41655179,2734872655204,0), (42286860,37064413940933,1), (43307579,12636109375579,1), (46320660,21114635971808,1), (46369260,11806121631683,1), (47457900,30292474091258,0), 
  (47704140,41980427943833,1), (49309679,15837156850204,1), (50962079,25738393570579,0), (51472379,29414312191954,0), (54023760,38010690021683,0), (57595860,5400560469683,1), 
  (58616579,38840677765579,0), (59126879,480101261329,0), (59345579,32081562903079,0), (61678260,22178763286058,1), (62766900,40665115745633,0), (64618679,5230114579,0), 
  (67000079,3147351972454,0), (68773860,8303513647808,0), (68890500,2777677281758,0), (70421400,24833189010008,0), (70667640,36521142862583,0), (72273179,13107514309579,0), 
  (73925579,23008751029954,0), (74654579,16249636167454,0), (76428360,34508082037808,0), (76987260,32551404940433,1), (78322140,20689216126958,0), (80559360,41977770514058,1), 
  (82309079,29351920362454,1), (84199500,13150318936133,0), (84593160,26027992544933,0), (84641760,16719478204808,1), (85730400,35205830664383,0), (85976640,4857289391333,0), 
  (88213860,26145843778433,0), (89234579,7176824294329,0), (89744879,10852742915704,1), (89963579,417709431829,0), (92296260,887551469183,1), (93631140,31061857781333,1), 
  (95236679,10377871768954,1), (97399379,23955027110704,1), (99391860,29048796956558,1), (99508500,23522960590508,0), (101285640,15229931045708,1), (102816540,37285442773958,0), 
  (102891179,23480155963954,1), (104543579,33381392684329,1), (105053879,37057311305704,1), (105272579,26622277821829,0), (107046360,13216870220933,1), (107163000,7691033854883,1), 
  (107605260,11260193123558,0), (108693900,29746545583133,1), (108940140,41434499435708,0), (110471040,21453516038333,0), (110545679,36582440158954,0), (111177360,20686558697183,1), 
  (112198079,4447181753704,1), (112708379,8123100375079,1), (112927079,39724562016829,0), (114817500,33895602244883,0), (115211160,4736780728058,0), (118200179,7648229228329,0), 
  (119852579,17549465948704,0), (120362879,21225384570079,0), (120581579,10790351086204,0), (122355360,23589511875308,1), (122472000,18063675509258,0), (122865660,30941349118058,0), 
  (125854679,20750513423329,1), (127507079,30651750143704,1), (128017379,34327668765079,0), (128236079,23892635281204,0), (130520160,15109422382433,0), (130568760,5800908042308,0), 
  (133434540,15994230957083,0), (135161579,1717539213079,0), (135671879,5393457834454,0), (137664360,33962153529683,1), (137781000,28436317163633,0), (138174660,41313990772433,1), 
  (138223260,32005476432308,0), (139558140,20143287618833,1), (141163679,4918586687704,0), (141795360,41431842005933,0), (143545079,8060708545579,1), (147212640,4311360883208,1), 
  (148743540,26366872611458,1), (148818179,18020870882704,1), (151199579,21162992740579,1), (152973360,2298300058433,1), (154867140,30515929273208,0), (156472679,31123155077704,1), 
  (158125079,41024391798079,1), (158635379,2663815293829,1), (158854079,34265276935579,0), (160627860,28502868448433,1), (160744500,22977032082383,1), (161186760,26546191351058,0), 
  (162521640,14684002537583,1), (164052540,36739514265833,1), (165779579,12090180867454,1), (166508579,5331066004954,0), (168282360,12670941712808,0), (168399000,7145105346758,1), 
  (168841260,10714264615433,0), (169929900,29200617075008,0), (172413360,20140630189058,1), (173944379,28868383683829,0), (176053500,33349673736758,0), (176447160,4190852219933,0), 
  (176495760,36918833005433,1), (177584400,13368690339383,1), (177830640,25056644191958,1), (179436179,28393512537079,1), (181088579,38294749257454,1), (181598879,41970667878829,1), 
  (184101660,30395420609933,1), (184150260,21086906269808,0), (185485140,9224717456333,1), (187016040,31280229184583,1), (187722360,30513271843433,1), (188743079,9360538326829,0), 
  (189253379,13036456948204,1), (189472079,2601423464329,1), (191756160,14563493874308,1), (194670540,15448302448958,1), (194745179,12561585801454,0), (195376860,14681345107808,0), 
  (196907879,26138741143204,0), (200794140,19597359110708,0), (202399679,25663869996454,1), (204052079,35565106716829,1), (206671500,12058461919883,1), (207065160,24936135528683,0), 
  (208448640,3765432375083,0), (210054179,38766154191454,0), (210685860,25053986762183,0), (212216879,10306814407579,0), (212435579,41908276049329,0), (214209360,1752371550308,1), 
  (214326000,38263030309883,0), (216103140,29970000765083,0), (219361079,19733179981204,1), (221980500,22431103574258,0), (222422760,26000262842933,1), (225363179,22934227455829,1), 
  (225994860,35426628416558,1), (227015579,32835464176204,0), (227525879,36511382797579,0), (227744579,26076349313704,1), (230028660,19476850447433,1), (231165900,28654688566883,0), 
  (231412140,40342642419458,1), (232943040,20361659022083,0), (234670079,3901253245579,1), (235399079,39178633508704,0), (237731760,36372904497308,0), (239066640,24510715683833,0), 
  (240597540,4529732286458,1), (240672179,7102300720204,0), (241303860,3762774945308,1), (242324579,17003537440579,0), (242834879,20679456061954,0), (244944000,16971818493008,0), 
  (245386260,20540977761683,0), (246474900,39027330221258,1), (249979079,30105821635579,1), (250489379,33781740256954,1), (252598500,1139891757383,1), (254129400,23195403485633,0), 
  (254375640,34883357338208,0), (255981179,33306869110204,0), (256612860,14135416599683,1), (257633579,1171610704954,0), (258143879,4847529326329,0), (260646660,40222133756183,0), 
  (261783900,7363476750008,0), (262030140,19051430602583,1), (264267360,40339984989683,1), (265288079,14273894899954,0), (266017079,7514780037454,1), (267790860,17038369777808,0), 
  (268349760,15081692680433,0), (269438400,33568045140008,0), (271215540,25275015595208,1), (271290179,17474942374579,1), (271921860,24508058254058,0), (272942579,27376179094954,0), 
  (276004260,41286261070433,1), (277092900,17736118404383,1), (278944679,30577226569579,1), (280597079,40478463289954,1), (281107379,2117886785704,1), (281326079,33719348427454,1), 
  (283610160,34762848674933,1), (283658760,25454334334808,0), (286599179,1643015638954,0), (288251579,11544252359329,1), (290754360,11579084696558,0), (291313260,9622407599183,1), 
  (294179040,19815730513958,0), (295906079,24646536554329,0), (296416379,28322455175704,1), (300302640,23964787175708,0), (301908179,27847584028954,0), (304070879,41424739370704,1), 
  (306180000,16425889984883,0), (307710900,38481401713133,0), (311215079,8814609818704,1), (311944079,2055494956204,0), (313717860,6119799615308,0), (314228160,13471636858058,1), 
  (314276760,4163122517933,1), (315365400,22649474977508,1), (317142540,14356445432708,0), (317848860,13589488091558,1), (318869579,21916894013704,1), (319379879,25592812635079,0), 
  (319598579,15157779151204,0), (321489000,26798531639258,0), (323266140,18505502094458,1), (324797040,40561013822708,0), (324871679,25117941488329,0), (326524079,35019178208704,1), 
  (327253079,28260063346204,0), (329026860,16492441269683,1), (329585760,14535764172308,1), (333157860,23962129745933,1), (334688879,9760885899454,0), (334907579,41362347541204,1), 
  (336681360,660514534058,1), (337191660,8012351776808,0), (338328900,17190189896258,0), (338575140,28878143748833,0), (340106040,8897160351458,1), (341833079,19187251473079,1), 
  (342562079,12428136610579,0), (344846160,34216920166808,0), (344894760,24908405826683,0), (346229640,13046217013208,0), (347835179,22388298947704,1), (348466860,34334771400308,1), 
  (349487579,32289535668079,1), (349997879,35965454289454,0), (351990360,11033156188433,0), (352107000,5507319822383,1), (352500660,18384993431183,0), (352549260,9076479091058,1), 
  (353637900,27562831550633,1), (353884140,39250785403208,0), (355415040,19269802005833,0), (355489679,35490583142704,0), (356121360,18502844664683,1), (357142079,3355324737454,0), 
  (357652379,7031243358829,1), (357871079,38632705000579,1), (359761500,31711888212383,0), (360203760,35281047481058,0), (363069540,3437875270208,1), (363144179,6556372212079,1), 
  (365306879,20133527553829,0), (367299360,21405797842808,1), (367809660,28757635085558,1), (368946900,37935473205008,0), (370798679,19658656407079,1), (372451079,29559893127454,0), 
  (372961379,33235811748829,1), (373180079,22800778264954,0), (374953860,5573871107183,1), (375070500,48034741133,1), (375512760,3617194009808,1), (376601400,22103546469383,1), 
  (378378540,13810516924583,0), (379084860,13043559583433,0), (380615879,4301600818204,0), (380834579,35903062459954,0), (383118660,39130276739933,0), (383167260,29821762399808,1), 
  (384255900,6271619733758,0), (386107679,3826729671454,0), (387760079,13727966391829,1), (388270379,17403885013204,0), (388489079,6968851529329,1), (390262860,15946512761558,0), 
  (390379500,10420676395508,1), (391910400,32476188123758,1), (393762179,16929013866454,1), (394393860,23416201237808,1), (395924879,30506169208204,1), (396143579,20071135724329,1), 
  (397917360,114586025933,0), (398427660,7466423268683,1), (399811140,28332215240708,1), (401342040,8351231843333,0), (402048360,7584274502183,0), (403579379,1571958277579,1), 
  (403798079,33173419919329,0), (405571860,26319154415933,1), (406082160,33670991658683,0), (406130760,24362477318558,1), (409071179,1097087130829,0), (410723579,10998323851204,0), 
  (411233879,14674242472579,0), (411452579,4239208988704,0), (413343000,4961391314258,0), (415120140,38704856895083,0), (416651040,18723873497708,1), (416725679,14199371325829,1), 
  (418888379,27776526667579,1), (420880860,36691796070308,1), (420997500,31165959704258,0), (421391160,2007138187433,0), (421439760,34735118972933,0), (424380179,27301655520829,1), 
  (426032579,37202892241204,1), (426542879,40878810862579,0), (426761579,30443777378704,1), (428652000,15334032968633,0), (430182900,37389544696883,1), (431960040,29096515152083,0), 
  (433687079,8268681310579,0), (434197379,11944599931954,0), (437837400,21557617961258,1), (439689179,11469728785204,1), (441341579,21370965505579,1), (441851879,25046884126954,1), 
  (442070579,14611850643079,1), (443844360,31232510989058,0), (443961000,25706674623008,0), (445491900,5725691225633,1), (445738140,17413645078208,1), (447343679,24572012980204,1), 
  (447975360,38702199465308,1), (448996079,34473249700579,0), (449725079,27714134838079,1), (451498860,15400584253433,1), (452009160,22752421496183,1), (456650579,5539038769954,1), 
  (457160879,9214957391329,0), (457379579,40816419033079,1), (459663660,6920494760558,0), (460800900,16098332880008,1), (462652679,8740086244579,1), (463284360,7038345994058,1), 
  (464815379,22317241586329,0), (465034079,11882208102454,1), (466924500,20247389541758,0), (467366760,23816548810433,0), (468455400,266406144383,1), (468701640,11954359996958,1), 
  (470232540,34009871725208,0), (470307179,21842370439579,0), (472469879,35419525781329,0), (472688579,24984492297454,1), (474462360,9941299172183,0), (474579000,4415462806133,1), 
  (474972660,17293136414933,1), (476109900,26470974534383,0), (476356140,38158928386958,1), (477961679,34944654634579,0), (479614079,2809396229329,1), (480124379,6485314850704,0), 
  (480343079,38086776492454,0), (482116860,36145867562183,1), (482233500,30620031196133,1), (483764400,10639047798758,1), (484010640,22327001651333,0), (485616179,6010443703954,0), 
  (487268579,15911680424329,0), (487778879,19587599045704,1), (487997579,9152565561829,1), (490330260,18357263729183,1), (493902360,27783629302808,1), (494923079,29013964619329,1), 
  (495433379,32689883240704,1), (497984760,2525336993558,1), (499073400,21011689453133,0), (499319640,32699643305708,1), (502577579,79753688704,0), (503087879,3755672310079,0), 
  (505080360,30686582480933,0), (508505040,38923228298333,1), (508579679,3280801163329,1), (509211360,38156270957183,1), (510742379,16857956505079,0), (510961079,6422923021204,1), 
  (512851500,9328819379258,0), (513245160,22206492988058,1), (513293760,12897978647933,0), (514628640,1035789834458,0), (516159540,23091301562708,1), (516234179,16383085358329,1), 
  (517886579,26284322078704,1), (518396879,29960240700079,1), (518615579,19525207216204,1), (522283140,27240358224458,1), (523888679,29485369553329,0), (524520360,6492417485933,1), 
  (525541079,39386606273704,0), (526051379,1026029769454,0), (528043860,25227297399683,0), (529937640,11408431488833,1), (531468540,33463943217083,0), (531543179,551158622704,0), 
  (533705879,14128313964454,0), (533924579,3693280480579,0), (536257260,7438693566683,0), (537345900,25925046026258,0), (539197679,13653442817704,1), (541579079,16795564675579,0), 
  (543911760,33643261956683,0), (545000400,10093119290633,0), (546852179,26755727012704,0), (547483860,1033132404683,0), (551007360,19768012318433,0), (552654900,36297687680633,0), 
  (554506679,39858011207704,1), (555138360,27237700794683,1), (558661860,3936085582808,0), (559172160,11287922825558,1), (560555640,32153714797583,0), (562161179,10923800277079,1), 
  (562792860,11405774059058,1), (563813579,20825036997454,0), (564323879,24500955618829,1), (564542579,14065922134954,1), (566433000,24614817606758,0), (566826660,37492491215558,1), 
  (566875260,28183976875433,1), (567963900,4633834209383,1), (569741040,38377299790208,1), (571468079,33927321192454,0), (571978379,37603239813829,1), (574087500,8782890871133,0), 
  (575618400,30838402599383,0), (575864640,489861326333,0), (577470179,37128368667079,1), (578101860,21778415713433,0), (579122579,4993110261829,1), (579632879,8669028883204,1), 
  (581625360,40513295627183,0), (582184260,38556618529808,1), (583272900,15006475863758,0), (583519140,26694429716333,1), (585050040,6713446318958,1), (585124679,8194157736454,0), 
  (585756360,5946488977808,1), (586777079,18095394456829,1), (587287379,21771313078204,0), (587506079,11336279594329,0), (589396500,19155532525508,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 38924583989041, [
  (2880360,37368796615516,0), (4441079,14405859845483,0), (5387040,872284151566,0), (7983360,2149408758016,1), (9544079,51766967234858,0), (10490040,20623697612191,0), 
  (13086360,21900822218641,1), (13199879,41769002440733,1), (15309000,43208023052791,0), (18302879,24159308511983,0), (18529679,23376655448483,1), (23794679,20913866850983,1), 
  (29597400,54535339688041,1), (29881440,51702427708066,0), (29956079,36298992837983,1), (32299679,46535178287858,0), (34700400,19315951830541,0), (34984440,16483039850566,0), 
  (35539679,19648477004108,1), (37920960,15412205266516,1), (38941679,7908681051608,0), (39103679,23055586382858,1), (39686760,8460493403266,0), (39803400,39067365291166,0), 
  (43023960,35163618727141,1), (44789760,28211906863891,1), (50368079,20831018441108,1), (51314040,13722601342816,1), (53634960,22135769229016,0), (54023879,10833053646983,0), 
  (55951679,4180502607233,0), (56133000,36306926783416,0), (56417040,33474014803441,1), (59353679,47411507972858,1), (61520040,53225428264066,1), (64618679,44948719375358,0), 
  (66339000,20838952386541,1), (66623040,18006040406566,1), (69219360,19283165013016,1), (75808440,9581943581191,0), (76363679,43683329528483,1), (79538879,32726186639483,1), 
  (80627400,32166269021791,1), (81466679,26073635599733,0), (84641879,15116492710733,1), (90833400,16698294624916,0), (94458960,15234672959641,0), (95819760,5842836197641,1), 
  (99561960,34986086420266,0), (99950879,17258212242608,1), (102344040,46324331994691,0), (104664960,54737499880891,0), (105280679,53836666568483,1), (105442679,14012770581608,1), 
  (109767960,19518112023391,0), (116707079,11788202639858,0), (117653040,50607771058441,1), (120362879,1790237845733,1), (122472000,18221295180916,0), (125465879,39151345235108,1), 
  (125692679,38368692171608,0), (130957679,35905903574108,1), (137044440,26715699836191,0), (140774879,41293064766983,1), (141746760,18693153388891,0), (141863400,49300025276791,0), 
  (142147440,46467113296816,0), (145877879,23683370838233,1), (146266679,38047623105983,0), (150186960,10176890855266,0), (151369679,20437929177233,0), (151952760,3225178992016,1), 
  (155289960,29928304315891,1), (157531079,35823055164233,1), (161073360,44983799395516,1), (161186879,25825090370108,1), (163580040,8487286931566,1), (164977679,28449546685358,0), 
  (168399000,31071612372166,1), (171619679,44793850767233,0), (171781679,4969954780358,1), (178605000,15603637975291,1), (183526679,3704564933483,1), (185389679,12981572288483,0), 
  (186701879,47718223362608,0), (187790400,7179541149916,0), (188629679,41065672322858,0), (191804879,30108529433858,1), (192031679,29325876370358,0), (192893400,26930954610541,0), 
  (193177440,24098042630566,1), (197879760,16075496183266,1), (198355079,4887106370483,1), (201216960,42778621507141,1), (203458079,42248213759858,0), (206319960,7559233649641,1), 
  (207113879,32250248965733,1), (209507040,21337604122816,1), (211827960,29750772009016,1), (212216879,14640555036983,1), (214326000,43921929563416,1), (216930960,49502185469641,0), 
  (217206360,42366142189891,0), (222309360,7146754332391,1), (224532000,28453955166541,0), (227412360,26898167793016,1), (227525879,16782274568858,0), (232628879,54143381958233,1), 
  (238120679,50897940297233,0), (239104440,36948359821816,1), (239179079,28921958894858,0), (244207440,1728971964316,1), (246625679,21548450415983,0), (249026400,24313297404916,0), 
  (249310440,21480385424941,1), (249865679,49632550450358,0), (253267679,37892754497858,0), (254012760,13457838977641,0), (254129400,44064710865541,1), (257349960,40160964301516,1), 
  (259591079,13453984497983,0), (262452960,4941576444016,1), (264694079,50815091887358,0), (265640040,18719946917191,0), (270459000,41304272357791,0), (272140679,43441583408483,1), 
  (273452879,23207433164483,1), (273679679,22424780100983,1), (275846040,3251972520316,1), (278442360,4529097126766,1), (278944679,19961991503483,0), (280665000,25836297960916,1), 
  (280949040,23003385980941,1), (283545360,24280510587391,1), (285106079,35347117490483,0), (285768000,45587711421541,0), (290689679,18696601656608,0), (292552679,27973609011608,1), 
  (293864879,7739458767608,1), (294091679,6956805704108,1), (295792679,1086907727858,0), (298967879,45100566156983,0), (300056400,1944226738666,0), (300340440,54082116076816,0), 
  (305159400,21695640199291,0), (305518079,19879143093608,0), (311101679,3228627259733,0), (312964679,12505634614733,0), (313482960,37543307095891,1), (313887960,39983431994641,1), 
  (314276879,47242285688858,1), (316204679,40589734649108,0), (318990960,4764044137141,0), (319606679,28849938696608,0), (324369360,17379414318016,1), (325930079,4411168696733,0), 
  (331033079,41772276086108,0), (331695000,3467227294666,0), (331979040,634315314691,1), (334688879,31774311291983,1), (336616679,25121760252233,1), (339791879,14164617363233,1), 
  (346342079,43913995617983,0), (351086400,34545957390541,1), (353788679,36540487139108,1), (354306960,30642210826516,1), (355100879,16306336895108,0), (359409960,50393624287141,0), 
  (360592679,13060895234108,0), (361292400,19077982993666,0), (365695679,50422002623483,0), (366278760,8222524566391,0), (371857079,10836327292358,1), (372803040,48704020363441,0), 
  (375123960,2146386931516,1), (375512879,838362498233,0), (377440679,49156612776608,1), (377906040,13484632505941,0), (380615879,38199469887608,0), (385945679,19807122895358,1), 
  (386107679,34954028226608,1), (390708360,54264584033641,0), (397297440,44563362601816,0), (397372079,32729460284858,0), (397852679,33688638379733,1), (399715679,42965645734733,1), 
  (401027879,22731495490733,0), (402955679,16078944450983,1), (407219400,31928300184916,0), (410439960,28024553620891,1), (412322400,51679713645541,1), (412681079,34871179816733,1), 
  (415542960,47775967081516,1), (415947960,50216091980266,0), (417308760,40824255218266,0), (417784079,17261485887983,0), (420127679,27497671337858,0), (421439879,7263521093858,1), 
  (423367679,610970054108,1), (423833040,26334949697191,0), (426153960,34748117583391,0), (426542879,44624628483233,0), (426769679,43841975419733,1), (431256960,54499531044016,0), 
  (431532360,47363487764266,1), (433093079,19403205419858,0), (436635360,12144099906766,1), (443961000,53202714201541,1), (452446679,25911212425358,1), (453430440,41945705396191,1), 
  (453505079,3935231022983,1), (458249400,9559229518666,1), (458533440,6726317538691,1), (458608079,41296338412358,1), (460951679,51532523862233,0), (463235760,53674572409516,0), 
  (463352400,29310642979291,0), (467593679,12906026625983,0), (467755679,28052931957233,0), (471675960,45158309875891,0), (473917079,43438057944233,1), (477183960,12379046917141,0), 
  (479020079,25828364015483,1), (479966040,23717292491566,1), (482286960,32130460377766,1), (484785000,46301617932166,1), (485069040,43468705952191,1), (489888000,11082230074666,1), 
  (490172040,8249318094691,1), (494991000,30833643535291,0), (497871360,29277856161766,0), (499432079,10360389618608,0), (500094000,50585056995916,1), (504460440,19576634729941,1), 
  (504535079,47721497007983,1), (505015679,48680675102858,0), (508190879,37723532213858,0), (510118679,31070981174108,0), (513293879,20113838285108,1), (514382400,6941572313041,1), 
  (519844079,49863216539858,1), (522705960,22789239209641,1), (524471760,15837527346391,1), (524947079,32253522611108,0), (525427679,33212700705983,1), (527290679,42489708060983,0), 
  (528602879,22255557816983,0), (533932679,3863210824733,1), (534094679,19010116155983,1), (535815000,23932547265916,0), (538419960,29512803172141,1), (538695360,22376759892391,0), 
  (540256079,34395242142983,0), (543798360,42128173353016,0), (546305040,5631660889066,0), (548901360,6908785495516,0), (550942679,135032380358,0), (554344679,43366037745983,1), 
  (560593440,16958977524316,0), (560668079,18927267746108,1), (565696440,36710390984941,1), (565771079,1317573817358,1), (570398760,28687844537641,1), (570799440,1491003127441,0), 
  (571354679,39637859301608,1), (574529879,28680716412608,0), (575501760,48439257998266,0), (587129040,53701365937816,0), (589725360,7689226141,1), (591948000,21314890060291,0), 
  (593629679,33446892259733,1), (594828360,19759102686766,0), (594941879,13212742015733,0), (597335040,38233391540941,0), (600433679,9967300354733,1), (606595079,25352426341733,0), 
  (607257000,25598329124041,1), (611623440,49560708176191,1), (612178679,8701910507858,0), (614041679,17978917862858,1), (615353879,52715568936983,1), (615580679,51932915873483,0), 
  (616442400,17174232298666,0), (616726440,14341320318691,1), (620683679,34323221944733,1), (621829440,34092733779316,0), (624765960,33021899195266,0), (626648400,1706257901791,1), 
  (627007079,9884451944858,1), (629868960,52773312655891,0), (630273960,242636236516,1), (631634760,45821600792641,1), (632110079,47245559334233,0), (634453679,2510943465983,0), 
  (635376960,19994049697141,0), (635765879,37247594540108,1), (640868879,19637900611358,1), (641095679,18855247547858,0), (641257679,34002152879108,1), (653468040,35615734335316,0), 
  (656177879,21779620143233,1), (661507679,3387273150983,0), (666772679,924484553483,1), (667756440,46943050970566,0), (672934079,16309610540483,1), (675795960,10652828529016,0), 
  (676589879,6311645746358,0), (677561760,3701116665766,1), (677678400,34307988553666,0), (680898960,30404241989641,0), (682081679,3066204085358,0), (687184679,40427311474733,0), 
  (687767760,43203943587016,1), (691104960,14936267592766,0), (691509960,17376392491516,0), (693346079,841636143608,1), (694292040,28714638065941,1), (696888360,29991762672391,1), 
  (697001879,45814472667608,1), (699395040,48466051526566,1), (700792679,48438928982858,0), (704498040,13246663669066,0), (707094360,14523788275516,1), (707596679,24959337077858,1), 
  (712197360,34275201736141,0), (721204679,32970954585983,1), (722743679,11954151278483,1), (723605400,47158305744916,0), (727619879,50097911731358,0), (728008679,9491362680983,0), 
  (728992440,9106005907441,0), (731928960,8035171323391,0), (734170079,24876488667983,1), (737031960,27786584784016,1), (737436960,30226709682766,1), (738797760,20834872920766,1), 
  (739273079,7266794739233,1), (739753679,8225972834108,0), (741616679,17502980189108,0), (742134960,47537998244641,1), (742539960,49978123143391,1), (742928879,52239631263233,1), 
  (744856679,45587080223483,0), (745322040,6345567399691,0), (747642960,14758735285891,1), (752745960,34510148746516,0), (753021360,27374105466766,0), (754582079,9408514271108,1), 
  (755528040,45848394320941,0), (760631040,10629006463441,1), (762028679,2035005792233,1), (763227360,11906131069891,1), (765450000,33213331904041,0), (768670679,18379309874108,0), 
  (779738400,44540648539291,0), (780022440,41707736559316,1), (784724760,33685190112016,0), (784841400,9321260681791,1), (785125440,6488348701816,0), (788855879,3693988540733,0), 
  (789082679,2911335477233,1), (789827760,53436603572641,1), (789944400,29072674142416,1), (795406079,33443366795483,0), (800509079,15833672866733,1), (801455040,3727910194066,1), 
  (806558040,23479323654691,0), (809267879,43196815461983,1), (814257360,44507861721766,0), (814597679,24804468469733,0), (814759679,39951373800983,1), (816764040,8011349257816,1), 
  (820921079,365698469858,0), (821583000,30595674698416,1), (826024079,37726805859233,0), (826504679,38685983954108,1), (828367679,47962991309108,1), (830768400,22171577873041,0), 
  (831607679,21076290025358,1), (835171679,24483399404108,0), (835871400,41922991333666,1), (840974400,6703603476166,1), (841333079,39868525391108,0), (844194960,2799856912141,0), 
  (845960760,50818946367016,1), (846916679,23218009557233,1), (849702960,24991395271516,0), (850091879,12260866668233,1), (852019679,5608315628483,0), (852485040,36329640845941,0), 
  (855583679,9015425007233,0), (859908960,9523420874641,0), (861745079,24400550994233,1), (862691040,20861666449066,1), (866848079,6790857065483,1), (870390360,41890204516141,0), 
  (870503879,51763693589483,0), (872431679,45111142549733,1), (872613000,8226604032166,1), (875606879,34153999660733,0), (875833679,33371346597233,0), (881098679,30908557999733,0), 
  (882082440,51940396544941,1), (889603679,1559068118483,0), (890121960,15650174103391,0), (890915879,36295719192608,0), (891887760,8698462240141,0), (892004400,39305334128041,1), 
  (892288440,36472422148066,1), (892843679,29643168152858,1), (896407679,33050277531608,0), (896990760,28449875700766,0), (900327960,182199706516,1), (901510679,15440583602858,1), 
  (902569079,48435403518608,0), (905430960,19933613167141,0), (905835960,22373738065891,0), (907672079,30825709589858,1), (911214360,34989108246766,1), (911327879,20827744795733,0), 
  (913437000,1325507762791,0), (913721040,53463397100941,1), (916657679,2435397803483,0), (923643000,40828334684041,1), (923927040,37995422704066,1), (926523360,39272547310516,0), 
  (928746000,5608946826541,0), (933187079,52718842582358,0), (935530679,7984226714108,0), (936842879,42720877788233,1), (941945879,25111183859483,1), (942172679,24328530795983,0), 
  (942334679,39475436127233,1), (943034400,16936263461791,0), (948020760,6080805034516,1), (948137400,36687676922416,0), (948496079,54860562114233,1), (951357960,32783930358391,0), 
  (953123760,25832218495141,0), (956865960,4667399641,0), (959648040,11342912974066,0), (961968960,19756080860266,0), (962357879,9643209462608,1), (962746679,24007461730358,1), 
  (964467000,33927238414666,1), (967071960,39507494320891,1), (967347360,32371451041141,1), (968908079,39392587717358,1), (969854040,50845739895316,1), (972450360,52122864501766,1), 
  (974011079,21782893788608,1), (974673000,18459264017791,0), (976354679,32019079238483,1), (977666879,11784928994483,0), (982769879,49146036383858,0), (982996679,48363383320358,0), 
  (988261679,45900594722858,1), (989320079,23924613320483,0), (994064400,49537994113666,0), (994348440,46705082133691,1), (996766679,16551104841608,1), (998078879,51287755915733,1), 
  (1000006679,44635204875983,0), (1004153760,3463147828891,0), (1007490960,30166273152766,1), (1009256760,23214561289516,1), (1012593960,49917686613391,1), (1014835079,45817746312983,0), 
  (1018490879,35819781518858,1), (1020418679,29167230479108,1), (1020884040,28476669229066,0), (1022281679,38444237834108,0), (1023480360,29753793835516,1), (1023593879,18210087590108,1), 
  (1023820679,17427434526608,1), (1025703000,51060994669666,1), (1025987040,48228082689691,0), (1028923679,54788541915983,0), (1030806000,15841606812166,0), (1033686360,14285819438641,0), 
  (1035247079,30349771916108,1), (1035909000,35593020272791,0), (1045933679,51060363471608,1), (1049108879,40103220582608,0), (1055300400,11700949050541,0), (1058925960,10237327385266,1), 
  (1060762079,52242904908608,1), (1063105679,7508289040358,1), (1063623960,27548615947141,1), (1064417879,42244940114483,1), (1066345679,35592389074733,0), (1066811040,41326986420316,1), 
  (1069131960,49740154306516,0), (1069520879,24635246185733,0), (1069747679,23852593122233,0), (1071630000,8940510542791,0), (1074510360,7384723169266,1), (1076071079,54384624440483,0), 
  (1077017040,25859012023441,0), (1079613360,27136136629891,1), (1081174079,36774930511733,1), (1081836000,48443337464041,0), (1084716360,46887550090516,0), (1084829879,26776965717608,1), 
  (1086939000,13223949606541,0), (1090159679,8384618725358,0), (1101227400,24551266241791,0), (1101586079,21306956114858,1), (1105241879,11308991320733,1), (1106330400,44302679702416,0), 
  (1107169679,4656440280983,0), (1109550960,40398933138391,1), (1110344879,48670098710108,0), (1111316760,33447221275141,0), (1121998079,5838981717983,0), (1125264960,47122497100891,1), 
  (1127763000,6322853337166,1), (1130643360,4767065963641,0), (1136086679,14809777320983,1), (1136248679,29956682652233,1), (1137969000,45825680258416,0), (1138253040,42992768278441,1), 
  (1140849360,44269892884891,0), (1147513079,27732114710483,1), (1147993679,28691292805358,0), (1149856679,37968300160358,0), (1152257400,2182195575541,1), (1152541440,54320084913691,0), 
  (1153096679,11081598876608,1), (1156498679,54312604242233,0), (1157644440,19100697056191,0), (1160580960,18029862472141,1), (1165683960,37781275932766,1), (1166088960,40221400831516,1), 
  (1167449760,30829564069516,1), (1170268679,22500325763483,0), (1171580879,2266175519483,0), (1173508679,50584425797858,1), (1173974040,16340258548441,1), (1176294960,24753426434641,0), 
  (1176683879,39627282908858,0), (1177072679,53991535176608,1), (1178793000,38924583989041,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 51839951867329, [
  (272160,41692960662979,0), (680400,26472473856454,1), (952560,16325482652104,0), (1292879,49881587895452,1), (1535879,42515885801702,1), (2653560,72010190480854,0), 
  (2993879,77723941809827,0), (3236879,70358239716077,0), (3402000,4404830383579,0), (4182840,30118005346054,1), (4863240,4750527335179,0), (4937879,18798325059827,1), 
  (5883840,6400444604179,1), (6395879,54006381067952,1), (6564240,60435235163929,0), (6638879,46640678974202,1), (7221960,49147051181854,1), (8096879,2446466411702,0), 
  (8339879,74483032888577,0), (8777160,2507425524229,0), (9185400,66689207288329,1), (9285840,38367591691054,0), (10040879,22923118232327,1), (10478160,58192133352979,1), 
  (10964160,28729324977979,1), (10986840,14650030949179,1), (11158560,32824655342104,0), (11498879,58131174240452,0), (11667240,68684821508929,1), (11741879,50765472146702,0), 
  (11907000,44621563815454,0), (12179160,34474572611104,1), (12324960,57396637526854,0), (12587400,19254085804579,0), (12665160,5011764236104,1), (12687840,70334738777929,1), 
  (12859560,9107094600229,0), (13199879,6571259584202,1), (13442879,78607826061077,0), (13880160,10757011869229,0), (14025960,33679076784979,0), (14366160,60696472064854,1), 
  (14900879,34413613498577,0), (15143879,27047911404827,0), (15726960,9961516043104,0), (16067160,36978911322979,1), (16089840,22899617294179,1), (16601879,62255967412952,0), 
  (16844879,54890265319202,1), (17010000,52871150160454,1), (17962560,17356680945229,1), (18302879,10696052756702,1), (18545879,3330350662952,0), (18711000,29153589418579,1), 
  (18983160,19006598214229,0), (19128960,41928663129979,1), (19469160,68946058409854,1), (19491840,54866764381054,1), (20003879,38538406671077,0), (20172240,29499286370179,1), 
  (20246879,31172704577327,1), (21364560,49323828032104,1), (21704879,66380760585452,1), (21873240,5781725628304,1), (21947879,59015058491702,1), (22385160,50973745301104,1), 
  (22793400,35753258494579,1), (22871160,21510936926104,0), (23405879,14820845929202,1), (23648879,7455143835452,0), (23814000,37403175763579,0), (24494400,12035697752704,0), 
  (24572160,77195644754854,1), (24594840,63116350726054,0), (24766560,1888706548354,1), (25106879,42663199843577,1), (25349879,35297497749827,1), (25515000,13685615021704,1), 
  (25932960,26460688733104,1), (26195400,67720405581454,0), (26273160,53478084012979,0), (26467560,57573414377104,1), (26807879,70505553757952,0), (26976240,14031311973304,1), 
  (27050879,63139851664202,1), (27633960,2743127991229,0), (27896400,44002844839579,0), (27996840,15681229242304,1), (28168560,33855853635229,1), (28508879,18945639101702,1), 
  (28677240,69716019802054,0), (28751879,11579937007952,1), (28917000,45652762108579,0), (29334960,58427835819979,0), (29675160,6042962529229,0), (29697840,71365937071054,1), 
  (29869560,10138292893354,1), (30209879,46787993016077,0), (30378240,45998459060179,1), (30452879,39422290922327,0), (31035960,34710275078104,0), (31398840,47648376329179,1), 
  (32153879,67264644836702,1), (32999400,52252431184579,1), (33099840,23930815587304,0), (33271560,42105439980229,1), (33611879,23070432274202,0), (33854879,15704730180452,1), 
  (34020000,53902348453579,0), (34700400,28534870442704,0), (34972560,18387879238354,0), (35312879,50912786188577,0), (35555879,43547084094827,0), (35993160,20037796507354,0), 
  (36501840,55897962674179,0), (37013879,78755140102952,1), (37256879,71389438009202,0), (37839960,19242300681229,1), (38102400,60502017529579,0), (38714879,27195225446702,1), 
  (38883240,6812923921429,0), (38957879,19829523352952,1), (39395160,52004943594229,1), (39540960,74927008509979,1), (39803400,36784456787704,0), (40075560,26637465583354,1), 
  (40415879,55037579361077,1), (41504400,13066896045829,1), (41604840,64147549019179,1), (41776560,2919904841479,0), (42116879,3477664704827,1), (42285240,38780071008304,1), 
  (42359879,75514231181702,1), (43817879,31320018619202,0), (44060879,23954316525452,1), (44498160,60254529939229,0), (45178560,34887051928354,1), (45518879,59162372533577,1), 
  (45687240,70747218095179,0), (45761879,51796670439827,1), (45927000,46683960401704,1), (46199160,36536969197354,0), (46685160,7074160822354,1), (46879560,11169491186479,1), 
  (47219879,7602457877327,1), (47462879,236755783577,0), (48045960,35741473371229,0), (48308400,77001190219579,0), (48408840,48679574622304,1), (48580560,66854199015229,0), 
  (48920879,35444811791702,0), (49163879,28079109697952,0), (49601160,68504116284229,1), (49746960,12023912629354,0), (50621879,63287165706077,0), (50864879,55921463612327,0), 
  (51030000,54933546746704,0), (51302160,44786555542354,1), (51447960,67708620458104,1), (51710400,29566068735829,0), (51788160,15323747167354,0), (51810840,1244453138554,0), 
  (52322879,11727251049827,1), (52565879,4361548956077,1), (53003160,21068994800479,1), (53411400,5848507993954,0), (53489160,71008454996104,0), (54023879,39569604964202,1), 
  (54192240,31561682956429,1), (54432000,7498425262954,0), (55190160,47290894254229,1), (55384560,51386224618354,0), (55724879,67411958878577,1), (55967879,60046256784827,0), 
  (56913840,9494039483554,1), (57085560,27668663876479,1), (57425879,15852044222327,0), (57594240,63528830043304,0), (58106160,29318581145479,0), (58514400,14098094338954,1), 
  (59126879,43694398136702,0), (59369879,36328696042952,0), (59535000,15748011607954,1), (59807160,5601020403604,1), (60293160,55540480599229,1), (60487560,59635810963354,1), 
  (60827879,71536752051077,1), (61236000,71432719436704,0), (61653960,4805524577479,1), (61994160,31822919857354,0), (62188560,35918250221479,0), (62528879,19976837394827,0), 
  (62697240,71778416388304,0), (62771879,12611135301077,1), (63354960,60490232406229,1), (63695160,8105359115479,1), (64229879,47819191309202,0), (64472879,40453489215452,1), 
  (65318400,78032388512704,0), (65418840,49710772915429,1), (65930879,75661545223577,0), (66173879,68295843129827,0), (66611160,69535314577354,1), (66756960,13055110922479,1), 
  (67097160,40072506202354,1), (67291560,44167836566479,1), (67631879,24101630567327,0), (67874879,16735928473577,1), (69332879,51943984481702,1), (69501240,56310441991429,1), 
  (69575879,44578282387952,1), (69741000,32247184297954,1), (71033879,384069825452,1), (71442000,8529623556079,0), (71859960,21304697267479,0), (72122400,62564414115829,0), 
  (72200160,48322092547354,1), (72222840,34242798518554,1), (72394560,52417422911479,1), (72734879,28226423739827,1), (72977879,20860721646077,1), (73143000,64214331384829,1), 
  (73560960,76989405096229,1), (73823400,38846853373954,1), (73901160,24604531805479,0), (74678879,48703075560452,0), (74844000,40496770642954,1), (75116160,30349779438604,0), 
  (75524400,15129292632079,0), (75602160,886971063604,0), (76305240,40842467594554,1), (76379879,76545429474827,1), (76817160,6632218696729,1), (76962960,29554283612479,1), 
  (77303160,56571678892354,0), (77325840,42492384863554,0), (77837879,32351216912327,1), (78006240,17124906852679,0), (78080879,24985514818577,1), (78518160,62316926525479,1), 
  (79004160,32854118150479,1), (79026840,18774824121679,1), (79538879,60193570826702,1), (79781879,52827868732952,0), (80627400,23378878977079,1), (80727840,74459531950429,0), 
  (80899560,13231887772729,1), (81239879,8633656170452,0), (81482879,1267954076702,0), (82328400,79063586805829,0), (82406160,64821265237354,0), (82940879,36476010084827,0), 
  (83109240,25374493197679,1), (83183879,29110307991077,0), (83349000,1311235504204,0), (83621160,70566512870479,0), (83766960,14086309215604,0), (84029400,55346026063954,0), 
  (84107160,41103704495479,0), (84129840,27024410466679,1), (84301560,45199034859604,0), (84641879,64318363999202,0), (84884879,56952661905452,1), (85050000,56995943332954,0), 
  (85322160,46848952128604,1), (85730400,31628465322079,1), (86002560,21481474117729,0), (86342879,12758449342952,0), (86585879,5392747249202,1), (87168960,46053456302479,0), 
  (87509160,73070851582354,0), (87703560,77166181946479,0), (88043879,40600803257327,0), (88212240,33624079542679,1), (88286879,33235101163577,1), (89232840,35273996811679,0), 
  (89404560,53448621204604,0), (89744879,68443157171702,0), (89987879,61077455077952,1), (90911160,25635730098604,1), (90933840,11556436069804,0), (91445879,16883242515452,0), 
  (91614240,65591226629554,1), (91688879,9517540421702,0), (92126160,31380977731729,1), (92806560,6013499720854,1), (93146879,44725596429827,1), (93315240,41873665887679,1), 
  (93389879,37359894336077,1), (93555000,17810408194204,0), (94235400,71845198753954,1), (94313160,57602877185479,0), (94335840,43523583156679,1), (94507560,61698207549604,1), 
  (94847879,72567950344202,0), (95016240,18156105145804,0), (95090879,65202248250452,1), (95528160,63348124818604,0), (95936400,48127638012079,1), (96548879,21008035687952,0), 
  (96791879,13642333594202,1), (97229160,39630564076729,1), (97637400,24410077270204,0), (97909560,14263086065854,0), (98249879,48850389602327,1), (98418240,50123252232679,0), 
  (98492879,41484687508577,1), (98658000,26059994539204,1), (99416160,65852463530479,1), (99438840,51773169501679,1), (99950879,76692743516702,0), (100193879,69327041422952,1), 
  (100359000,2342433797329,0), (101039400,56377224357079,0), (101139840,28055608759804,0), (101311560,46230233152729,0), (101651879,25132828860452,0), (101820240,2688130748929,0), 
  (101894879,17767126766702,1), (102840840,4338048017929,0), (103352879,52975182774827,0), (103595879,45609480681077,0), (104033160,24162589679854,0), (104713560,78197380239604,1), 
  (105053879,1415268118577,0), (105296879,73451834595452,0), (105462000,10592020142329,0), (105734160,445028937979,1), (106142400,64626810702079,0), (106220160,50384489133604,1), 
  (106242840,36305195104804,0), (106754879,29257622032952,0), (106923240,10937717093929,0), (106997879,21891919939202,0), (107163000,66276727971079,0), (107435160,56129736766729,1), 
  (107580960,79051801682479,1), (107843400,40909249960204,1), (107921160,26666928391729,1), (107943840,12587634362929,0), (108115560,30762258755854,1), (108455879,57099975947327,0), 
  (108698879,49734273853577,1), (108864000,42559167229204,1), (109281960,55334240940604,0), (109544400,17191689218329,1), (110156879,5540061291077,0), (110325240,42904864180804,1), 
  (110399879,77576627767952,0), (110565000,18841606487329,1), (111245400,72876397047079,0), (111323160,58634075478604,0), (111345840,44554781449804,1), (111857879,33382415205452,1), 
  (112100879,26016713111702,1), (112266000,74526314316079,0), (112538160,64379323111729,0), (112946400,49158836305204,0), (113046840,20837220707929,0), (113558879,61224769119827,0), 
  (113801879,53859067026077,0), (113967000,50808753574204,0), (114239160,40661762369854,1), (114384960,63583827285604,0), (114919560,15294284358979,0), (115259879,9664854463577,0), 
  (115502879,2299152369827,0), (116448840,52804367794804,0), (116960879,37507208377952,1), (117203879,30141506284202,1), (118149840,29086807052929,1), (118661879,65349562292327,0), 
  (118904879,57983860198577,0), (119070000,59058339919204,1), (119342160,48911348714854,0), (119828160,19448540339854,0), (119850840,5369246311054,1), (120362879,13789647636077,1), 
  (120771000,35340779177329,1), (121188960,48115852888729,1), (121723560,79228578532729,1), (122063879,41632001550452,1), (122232240,35686476128929,0), (122306879,34266299456702,0), 
  (122472000,11623218435454,0), (122744160,1476227231104,1), (122889960,24398292146854,0), (123152400,65658008995204,1), (123230160,51415687426729,0), (123252840,37336393397929,1), 
  (123764879,69474355464827,0), (123933240,11968915387054,0), (124007879,62108653371077,1), (124853400,41940448253329,1), (124953840,13618832656054,1), (125125560,31793457048979,1), 
  (125465879,17914440808577,0), (125634240,67653623215804,0), (125708879,10548738714827,1), (126146160,33443374317979,1), (126291960,56365439233729,0), (126632160,3980565942979,1), 
  (126654840,69303540484804,0), (127166879,45756794722952,1), (127409879,38391092629202,0), (128255400,73907595340204,1), (128355840,45585979742929,1), (128527560,63760604135854,1), 
  (128867879,73599148637327,0), (129110879,66233446543577,0), (129276000,75557512609204,0), (129548160,65410521404854,0), (129956400,50190034598329,0), (130056840,21868419001054,1), 
  (130568879,22039233981077,1), (130811879,14673531887327,1), (130977000,51839951867329,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 106327454342227, [
  (3061800,85145428226977,0), (11953980,77808264618202,1), (13199879,44446421811851,1), (13559519,40399965047501,1), (13593539,80917565746076,0), (22744919,8626925874626,0), 
  (24018239,65875935517451,1), (27262980,98007619418827,0), (30652020,17578889712502,1), (36265320,20781670293502,1), (36523019,24022109803751,0), (42923520,2743499142502,0), 
  (45348779,122405012772101,0), (45708419,118358556007751,1), (45927000,40816033367227,0), (50226480,65251908931327,1), (59520539,48161855258576,0), (61236000,61015388167852,1), 
  (65887020,96097274031877,1), (69945239,33120225029951,0), (73189980,32496198443827,1), (77113620,102502835193877,0), (82090379,121422341457476,0), (84199500,28259677680352,1), 
  (88498980,52695553244452,0), (91888020,98376308915002,0), (92908739,16742369786201,0), (94731239,115529433161201,0), (102570300,27277006365727,0), (104159520,83540918345002,1), 
  (105413519,100998029449376,0), (105447539,15406144771076,0), (107163000,121613452569727,0), (109748639,21546540657701,0), (114524280,124867302018577,1), (114851520,65620598427502,0), 
  (115386120,89946479507002,0), (117694739,99151577917451,1), (120464820,68823379008502,1), (125533800,120630781255102,0), (128017379,88666630969976,1), (128377019,84620174205626,1), 
  (129833280,18957171442327,0), (132712139,5168685413951,1), (137562419,52847135032751,1), (138349620,57190769019502,0), (138835739,110096144675576,0), (140658239,82773722673701,0), 
  (142432020,70984562658127,0), (145435500,109057096882852,0), (150980879,72288775726226,1), (151340519,68242318961876,0), (153124020,53064242740627,1), (155675639,114900315547076,0), 
  (158737320,56267023321627,0), (163806300,108074425568227,0), (172698480,100737261959452,1), (173944379,55910920482476,1), (174304019,51864463718126,0), (180704520,58428206971252,1), 
  (181700820,23511312834127,0), (183129779,24137881309601,1), (186769800,75318715080727,0), (188007480,120936616760077,1), (191069280,99754590644827,0), (191396520,40507887053752,0), 
  (197009820,43710667634752,1), (197267519,35486608474376,0), (206452919,3713569301501,1), (206671500,63745030708477,0), (210970980,88180906272577,1), (214032780,66998880157327,1), 
  (214360020,7752176566252,0), (219871379,23155209994976,1), (221980500,83944385509102,0), (226631520,119026271373127,0), (229669020,27951531366877,0), (230689739,44584723700576,0), 
  (232512239,17262301698701,0), (237858120,125431832535127,0), (243194519,2730897986876,1), (243228539,43248498685451,0), (244944000,51188675021602,0), (247529639,49388894572076,1), 
  (252379919,97067344190876,0), (252632520,121305306256252,0), (265798379,116508984884351,0), (266158019,112462528120001,0), (266192039,26870643441701,1), (267907500,18432964534102,0), 
  (274983779,84735945711476,0), (275268780,21686813982952,1), (276130620,112875476848252,1), (276616739,11829013213076,0), (278439239,110616076588076,1), (289121519,96084672876251,1), 
  (290577780,41886168783577,1), (295170480,10113129610702,0), (298306919,64311633703376,0), (299094120,80119766360752,0), (312085019,79706817632501,0), (312119039,120224418331076,1), 
  (313541280,9130458296077,0), (313868520,75993240081877,0), (316420139,255328840826,0), (320910779,51980235223976,1), (321489000,26075963647852,1), (326140020,61157849511877,1), 
  (334688879,67375419153101,0), (335048519,63328962388751,1), (335082539,103846563087326,1), (342445320,46440310175377,1), (344233919,31555923215876,1), (344452500,119429738537227,0), 
  (345507239,88804932858701,0), (347514300,98247712421977,1), (348751980,17756128724452,1), (352141020,63436884395002,1), (357754320,66639664976002,1), (358012019,46951107145001,0), 
  (362347139,93609103730201,0), (366837779,19224524736476,1), (367416000,86674028049727,1), (371715480,111109903613827,0), (374777280,89927877498577,1), (381009539,71090852599826,1), 
  (385786800,85691356735102,0), (387376020,15845783337502,0), (389801279,2846669492726,0), (390413520,50880528708127,0), (391434239,56049222371201,0), (393256739,28726800369326,0), 
  (394678980,78354193126327,0), (398602620,22251344499502,1), (403579379,18241853421851,0), (403939019,14195396657501,1), (403973039,54712997356076,0), (408274139,60853393242701,0), 
  (408750300,52935646247602,0), (413049780,77371521811702,0), (416220239,12348945125576,0), (424059300,73135001048227,0), (426542879,1863998178101,0), (426902519,123927026790626,0), 
  (431237639,44475537998951,0), (432951480,65797837439452,0), (436013280,44615811324202,0), (436340520,111478593110002,0), (437361239,23293511883701,0), (439183739,122080575258701,0), 
  (447022800,40379290560727,0), (449866019,107549171546876,1), (451649520,5568462533752,0), (454201139,28097682755201,0), (455914980,33042126951952,0), (458691779,79822589138351,1), 
  (459051419,75776132374001,1), (460324739,6915656639951,1), (462147239,105702720014951,1), (463921020,116842557340627,1), (466924500,28805606188477,0), (480226320,102125018004127,1), 
  (481655279,63444733894601,0), (482014919,59398277130251,0), (482233500,49004960989102,0), (483288239,116647286773076,0), (485295300,27822934873852,0), (494187480,20485771265077,0), 
  (495433379,78839917823726,1), (495827039,115311061757951,0), (500128139,121451457644576,1), (502193520,104286201653752,0), (503189820,69369307516627,1), (504978419,43020421886501,1), 
  (505197000,16249250501602,1), (508258800,121176709763227,1), (509496480,40685126065702,1), (518498820,89568662317252,0), (518756519,58415605815626,0), (528160500,109603025390977,1), 
  (529215239,83891576285576,1), (531037739,56569154283701,0), (532459980,7929415578202,0), (535521780,112856874839827,0), (541462320,56812951829752,1), (543469500,3692894814727,1), 
  (546055139,88695747157076,1), (550545779,14311168163351,1), (552178739,67513721041826,1), (555423480,101283190467577,0), (559347120,45180341840752,0), (564717539,66177496026701,1), 
  (569018639,72317891913326,0), (569494800,75864643588852,1), (570732480,121482545268202,0), (573868919,119996341532126,1), (574121520,41053815561877,1), (576964739,23813443796201,0), 
  (579734820,44256596142877,1), (586393020,26218424991877,0), (587287379,13328496848726,1), (587647019,9282040084376,1), (591982139,55940036669576,1), (596472779,107664943052726,1), 
  (596757780,67544808665452,0), (599928239,7435588552451,1), (612066780,87744163466077,1), (614945639,39562181425826,0), (618007320,31700240456002,1), (619795919,87240631044626,0), 
  (633574019,102635814973751,1), (633608039,17043930295451,1), (635030280,54988452978577,1), (635357520,121851234764377,0), (642978000,71933958330352,1), (644032739,2002300066826,1), 
  (647629020,107015844194377,0), (656571539,666075051701,1), (658855620,113421405356377,0), (660872639,6806470938326,1), (663934320,92298304857877,0), (665363279,58531377321476,1), 
  (665941500,39178247842852,1), (666996239,111733930199951,1), (669003300,17996221727602,1), (670240980,63614123406952,0), (673302780,42432097291702,1), (679243320,112497659658502,0), 
  (679501019,69880104486251,1), (681819120,80665694868877,1), (688326779,42153522077726,1), (688686419,38107065313376,0), (693204480,30858412919452,1), (702104879,57548706006851,1), 
  (702498539,94019849941076,1), (707275800,5439866040727,0), (708865020,61703778020002,0), (711290279,25775666833976,0), (711902520,96738523390627,1), (712923239,78978219712451,1), 
  (716167980,124212187808827,1), (725068379,41170850763101,1), (725462039,77641994697326,0), (729763139,83782390583951,1), (731476980,18302057232577,1), (734538780,123229516494202,1), 
  (734613419,5351354825876,1), (734866020,63982812903127,0), (735886739,62600364468701,0), (745548300,118992995730727,0), (747137520,49147422333127,1), (748425539,61264139453576,0), 
  (752726639,67404535340201,1), (758364120,55552983495127,0), (768511800,86237285243227,1), (770995379,8415140275601,1), (771355019,4368683511251,1), (773138520,51426457216252,1), 
  (775690139,51026680096451,0), (777403980,78900121634452,1), (780180779,102751586479601,0), (781327620,22797273007627,1), (783636239,2522231979326,0), (794318519,114100313644376,0), 
  (795774780,77917450319827,1), (798653639,34648824852701,1), (801715320,21873527309752,0), (803503919,82327274471501,1), (804777239,13466798737451,1), (806784300,73680929556352,0), 
  (815676480,66343765947577,0), (816922379,101768915164976,0), (824678820,115227302199127,0), (826467419,65949419227751,0), (827740739,123198428870576,1), (829747800,40925219068852,0), 
  (830985480,86543120748202,0), (834047280,65361094632952,1), (840245519,81344603156876,1), (842563620,103594692210127,1), (844580639,1893114365201,1), (846646020,117388485848752,1), 
  (849071279,53618020748351,1), (850704239,106820573626826,1), (852526739,79498151624951,0), (853948980,53787410260702,0), (857338020,99468165931252,1), (863243039,105484348611701,0), 
  (869609520,84632775361252,0), (872034779,37240165504601,1), (873667739,90442718383076,0), (875490239,63120296381201,1), (886206539,89106493367951,1), (887922000,16795179009727,0), 
  (890507639,95246889254576,0), (892221480,41231054573827,1), (895610520,86911810244377,0), (907882020,72076419674377,0), (908776379,36257494189976,1), (909136019,32211037425626,0), 
  (910885500,110148953899102,0), (913471139,78869034010826,0), (915184980,8475344086327,1), (917961779,4484455017101,1), (918246780,113402803347952,0), (919108620,78481980836377,0), 
  (919594739,57687007895576,1), (929256300,109166282584477,1), (932099519,15833182181876,0), (936434639,62491178767076,1), (938148480,101829118975702,1), (939496320,77558235138502,1), 
  (940925279,114216085150226,1), (942072120,45726270348877,0), (949158000,97592598212227,1), (954703379,3501783702476,0), (955063019,125564812315001,1), (959398139,46113323523326,1), 
  (964248419,93791773142126,0), (965521739,24931297408076,0), (967528800,96609926897602,1), (976420980,89272763288827,0), (977666879,113233413835601,0), (978060539,23595072392951,0), 
  (982361639,29735468279576,0), (986852279,81460374662726,0), (987211919,77413917898376,1), (994791780,88290091974202,1), (995119020,29043388383127,0), (1000732320,32246168964127,0), 
  (1003308120,414204174502,1), (1010175419,61036062654626,0), (1017755280,55534381486702,0), (1018082520,122397163272502,1), (1023593879,80477703348101,0), (1028288639,123089243168951,0), 
  (1028764800,51297860723227,1), (1030354020,107561772702502,0), (1032779279,48704664175226,0), (1033138919,44658207410876,0), (1034412239,101907217053701,0), (1037656980,43960697114452,1), 
  (1041580620,113967333864502,1), (1046557379,64099848104351,1), (1046917019,60053391340001,0), (1051252139,106711387925201,0), (1051728300,18542150235727,1), (1056102419,28280352167126,0), 
  (1056355020,109840807585627,0), (1057375739,85529361809951,1), (1067037300,38741505036352,1), (1068626520,95005417015627,0), (1069520879,47721992860601,0), (1071630000,6968465863477,1), 
  (1074215639,90333532681451,1), (1075929480,31404341427577,1), (1078706279,15948953687726,0), (1079318520,77085097098127,0), (1079853120,101410978177627,1), (1082161739,41829084564326,0), 
  (1084931820,80287877679127,0), (1092844019,27297680852501,0), (1098892980,124758116316952,1), (1101669779,125680583820851,0), (1102816620,68655267690127,0), (1103302739,52773651322451,1), 
  (1105125239,25451229320576,1), (1106899020,82449061328752,0), (1109902500,120521595553477,1), (1115447879,14966282373101,0), (1117263780,123775445002327,1), (1117591020,64528741411252,1), 
  (1124992919,105256271812751,1), (1138771019,120651455741876,1), (1145171520,69892705641877,1), (1146167820,34975811504752,1), (1147596779,92924873333351,1), (1149229739,20017940834951,1), 
  (1151236800,86783213751352,1), (1161734519,104273600498126,0), (1164052620,23343201515752,1), (1166069639,24822111706451,0), (1170560279,76547018089601,1), (1171138500,75209529379102,0), 
  (1172193239,3640085591201,1), (1178827020,19216675236877,0), (1191098520,4381284666877,0), (1193523779,60169162845851,0), (1196979239,86049293722451,1), (1207301879,75564346774976,0), 
  (1207661519,71517890010626,1), (1209411000,62653173692227,0), (1211996639,118175886595826,1), (1213710480,87089049256327,1), (1219942739,69671438478701,1), (1229371020,117934414356877,1), 
  (1230659039,95657635465451,0), (1232374500,29897463204727,1), (1234960139,101798031352076,1), (1239450779,27413452358351,1), (1239735780,33151312653577,1), (1240063020,100014094439377,1), 
  (1242906239,53293583234951,1), (1245676320,103216875020377,1), (1250745300,28914791890102,0), (1253588519,38762179523126,1), (1255044780,53350667454202,1), (1262414279,11035597114601,1), 
  (1262773919,6989140350251,0), (1263561120,91584265031377,1), (1265869739,36915727991201,1), (1276192379,26430781043726,1), (1276552019,22384324279376,0), (1278008280,20594956966702,1), 
  (1278335520,87457738752502,1), (1283948820,90660519333502,1), (1285737419,116720770483376,0), (1285956000,37540462318477,0), (1287010739,47860294749326,1), (1290607020,72622348182502,0), 
  (1299155879,10052925799976,1), (1299549539,46524069734201,1), (1303850639,52664465620826,1), (1305916020,92821702983127,1), (1306912320,57904808846002,0), (1311796739,4160017503701,0), 
  (1313218980,29220627395077,0), (1322221320,78104163646627,1), (1322479019,115738099168751,0), (1324797120,46272198857002,1), (1328879520,60065992495627,0), (1331883000,98138526720352,1), 
  (1332937739,15104584261826,0), (1334760239,113891647636826,1), (1339244280,101392376169202,1), (1345184820,45348453159127,0), (1347192000,118337881520977,1), (1349777639,19908755133326,1), 
  (1350253800,97155855405727,0), (1368046379,87028845445601,1), (1368406019,82982388681251,0), (1368440039,123499989379826,1), (1373217300,64400144918227,0), (1374454980,110018046597577,0), 
  (1377844020,29589316891252,1), (1378864739,108458359151201,1), (1380687239,81135937149326,1), (1383457320,32792097472252,0), (1388526300,84599499718852,0), (1390115520,14753926321252,0), 
  (1391369519,66604533437501,0), (1391403539,107122134136076,1), (1395704639,113262530022701,0), (1400807520,122943091780627,1), (1401342120,21159487483252,0), (1403650739,64758081905576,0), 
  (1406420820,36386984752,0), (1411489800,51843789231352,0), (1413973379,54273134958101,1), (1418668139,96884674778951,0), (1421729820,20235741785377,1), (1423158779,22500095785226,1), 
  (1424305620,114513262372627,1), (1426614239,48380226661826,0), (1428388020,2197570634377,0), (1431391500,40270104859102,0), (1436936879,37895279714351,0), (1437296519,33848822950001,1), 
  (1438752780,43523954307952,0), (1439080020,110386736093752,1), (1441631639,80506819535201,1), (1446122279,6122240541476,0), (1446481919,2075783777126,1), (1451351520,95551345523752,0), 
  (1458654480,31950269935702,0), (1460260019,17470967706251,0), (1460294039,57988568404826,0), (1462578120,101956906685752,0), (1466660520,115750700324377,0), (1469085779,115853870674601,1), 
  (1469445419,111807413910251,0), (1472541239,15624516174326,0), (1473963480,52149624736327,1), (1477025280,30967598621077,0), (1482965820,101033160987877,1), (1483223519,1093112462501,1), 
  (1496926980,19393914248827,1), (1506221039,25232857917326,0), (1507936500,15157393485352,1), (1510998300,120084852746977,0), (1515372419,79051703422751,0), (1518468239,108978291063701,0), 
  (1519890480,112747689138202,0), (1523814120,56644840511377,0), (1529184539,8855002673576,0), (1533485639,14995398560201,1), (1538588520,52518314232502,0), (1549270800,107528497060102,0), 
  (1551754379,82115488872476,0), (1553863500,75755457887227,1), (1558162980,100191333451327,1), (1560939779,50342449699601,1), (1567165320,22965384326002,1), (1572234300,74772786572602,1), 
  (1576861020,39961958545627,0), (1582474320,43164739126627,1), (1583903279,33964594455851,1), (1585536239,87167147334326,0), (1589132520,25126567975627,0), (1592136000,63199102200352,0), 
  (1599497280,66452951649202,0), (1602376139,91971318205826,1), (1605437820,10409028639127,0), (1607226419,13540282447751,0), (1608499739,70789292090576,0), (1610506800,62216430885727,0), 
  (1620644879,32981923141226,1), (1621004519,28935466376876,0), (1621038539,69453067075451,0), (1627405020,12570212288752,1), (1628401320,103762803528502,0), (1629830279,1208883968351,0), 
  (1633285739,27089014844951,0), (1633470300,29460720398227,0), (1652793779,110940514101476,1), (1656249239,10711159601201,1), (1657671480,42322911590077,0), (1666571879,226212653726,0), 
  (1666673820,91206447841627,0), (1666965539,36697356587951,0), (1668681000,38086390826602,0), (1671742800,16904364711352,1), (1675757279,94562658857726,1), (1677390239,21655726359326,1), 
  (1679212739,120442789734326,0), (1684558620,79573837852627,1), (1695943980,29766555903202,1), (1699080419,74138346849626,0), (1702176239,104064934490576,1), (1704946320,78650092154752,0), 
  (1711604520,60611921003752,1), (1714608000,98684455228477,1), (1718907480,123120330792577,1), (1725139739,87687079246826,1), (1727909820,45894381667252,0), (1732978800,97701783913852,0), 
  (1737605520,62890955886877,1), (1744647779,45429093126476,1), (1745794620,34261771678252,1), (1748103239,71309224003076,1), (1749877020,48055565316877,0), (1758425879,60824277055601,0), 
  (1758785519,56777820291251,1), (1766182320,33338025980377,1), (1767611279,29051237882726,1), (1768189500,106327454342227,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 88085441230264, [
  (7051860,121980149227414,0), (10188299,32115088398632,0), (13199879,744360985607,1), (13778100,113634895410514,0), (16237260,12903633304039,0), (17842799,39212159004257,0), 
  (19945440,42199370224489,1), (23007240,47877026708989,1), (25447079,12099673954607,1), (25497299,46309229609882,1), (29495340,83929105521739,0), (33151799,53406300215507,1), 
  (42908940,84781793858239,0), (45927000,47140803120889,1), (45970740,90459450342739,1), (49397159,115576176559082,1), (51851459,13761376346957,0), (52978860,81035511118039,1), 
  (53989740,3240872020864,1), (55933859,101619470921207,0), (60707999,78955754395757,1), (62164260,98068480571539,1), (63588359,108716541526832,0), (65872440,1254732115114,0), 
  (66781379,50423855224982,0), (68890500,89723226754639,1), (72360659,10757902999082,1), (75422340,42984467412364,0), (82090379,64617996436232,1), (85127760,14541418828414,0), 
  (88835940,43837155748864,0), (89744879,71715067041857,0), (94387799,110182865060507,1), (101992079,83070380010857,1), (108091260,57123842462164,1), (114861240,92097235867114,1), 
  (117301079,97264521222107,1), (117351299,5364591500507,1), (121869360,82673296642414,0), (121943999,9622833863882,0), (123900959,16508349951332,1), (128396459,84732082403207,1), 
  (131054760,99706266095914,0), (132478859,46480691600582,1), (133596659,67534467844082,1), (141251159,74631538449707,0), (143705459,98926223614457,0), (144312840,44622252936739,0), 
  (145843740,47461081178989,0), (147787859,60674832811832,0), (148905659,81728609055332,1), (150980879,2382146509982,1), (158635379,9479217115607,0), (160788240,51152597757739,0), 
  (167276340,87204676570489,0), (167796360,41728658533039,0), (174522600,33383404716139,0), (180689940,88057364906989,0), (183751740,93735021391489,1), (186191579,35028671295857,0), 
  (190759860,84311082166789,0), (193896299,76335297556757,1), (197486100,75965828349889,1), (206715240,10207959648364,1), (210141659,12395688523457,0), (212595959,36690373688207,1), 
  (214734240,49098866703364,1), (216678359,124548468262457,0), (222908760,17816989877164,0), (227525879,73352852566232,1), (229635000,9471736060264,0), (236166840,88842462094864,0), 
  (236686860,43366444057414,0), (237697740,91681290337114,0), (245872260,60399413510914,1), (250489379,94644064383107,0), (252642240,95372806915864,1), (262786799,14099447630507,1), 
  (268835760,102981837144664,1), (275605740,11845745172739,1), (278045579,120193518563357,0), (278095799,28293588841757,0), (281486459,100564009138832,0), (282093840,47897823985489,1), 
  (282613860,2421805948039,0), (282688499,32551831205132,0), (284645459,39437347292582,1), (289140959,107661079744457,1), (290342999,39648901810757,0), (291799260,19454775401539,0), 
  (295507440,48750512321989,1), (296795459,114758150350082,1), (297997499,46745972416382,1), (300877859,76506759547457,1), (301995659,97560535790957,1), (305057340,90480247619239,1), 
  (305577360,45004229581789,1), (306588240,93319075861489,0), (307608959,60728559109457,1), (308532359,83603830153082,1), (309650159,104657606396582,0), (311725379,25311143851232,1), 
  (314762760,62037199035289,0), (321489000,53691945218389,1), (321532740,97010592440239,1), (331677299,77973083081132,0), (337726260,104619622669039,0), (344452500,96274368852139,0), 
  (346936079,57957668637107,0), (346986299,92167224292382,1), (352515240,52374437752114,0), (354590579,65054739242732,1), (354640799,99264294898007,0), (367416000,12747307109014,1), 
  (367459740,56065954330864,1), (373947840,92118033143614,1), (374467860,46642015106164,1), (376499459,124602194560082,0), (377422859,21367980226832,1), (378540659,42421756470332,0), 
  (381194100,38296761289264,1), (388270379,96281849907482,0), (390423240,98648377964614,0), (395924879,103378920513107,1), (398442240,11429799642739,1), (406616760,106257408193414,1), 
  (423481079,2818889316482,0), (429580260,22730346450289,0), (431135579,9915959922107,0), (436306500,14385092633389,0), (436350240,57703739855239,0), (438840299,51222586183007,0), 
  (443358360,48279800630539,0), (443432999,55480828546382,0), (444369240,96594646910239,1), (450084600,39934546813639,1), (451087499,62577899152007,1), (453044459,69463415239457,1), 
  (455085659,113392462526582,1), (457539959,11577662314457,0), (458741999,69674969757632,1), (460698959,76560485845082,1), (462740159,120489533132207,1), (465194459,18674732920082,1), 
  (475507260,107895193717789,1), (482233500,99549939900889,0), (490296240,55650008800864,0), (496011600,125099394081139,1), (500026079,73789595372732,1), (502178940,53663868895114,0), 
  (505197000,16022878157764,0), (505240740,59341525379614,1), (507680579,80886665978357,0), (511728840,95393604192364,1), (513259740,98232432434614,0), (515335079,87983736583982,1), 
  (518975100,41572332338014,1), (525142440,96246292528864,0), (526430459,75451297765082,1), (528160500,58605301791514,1), (531630659,58253683205957,1), (535212360,92500009788664,1), 
  (535286999,14536190437007,0), (537243959,21421706524457,0), (538167359,44296977568082,0), (539285159,65350753811582,0), (542941499,21633261042632,0), (544397760,109532979242164,1), 
  (544898459,28518777130082,0), (549014879,119210847248732,0), (556669379,198432477482,0), (557655840,54448966082989,1), (558175860,8972948045539,1), (559186740,57287794325239,1), 
  (564902100,627694228639,0), (567361260,26005917499039,0), (571978379,14392573688732,1), (574131240,60979310903989,1), (576621299,52860371707382,0), (582150240,99870217958989,1), 
  (584275799,59957442313007,1), (590324760,68588341132789,0), (591880079,32844957263357,0), (597051000,60243087315889,1), (599584799,74151583524257,1), (602975459,20312518444457,0), 
  (605113740,16343156215864,0), (606134459,85295341975082,1), (610629959,27409589050082,0), (610829100,85792541496139,1), (611831999,85506896493257,0), (613788959,92392412580707,1), 
  (614712359,115267683624332,0), (615830159,10211974490957,1), (621443459,99489483186332,0), (622366859,122364754229957,1), (625938959,41603730261332,0), (626546340,56086751607364,0), 
  (636251760,27643703023414,1), (642978000,19298449206514,0), (649509840,98669175241114,1), (656177879,92460350350607,1), (660820799,4818662992382,1), (662923440,99521863577614,0), 
  (668425079,103815663319607,0), (668475299,11915733598007,0), (672993360,95775580837414,1), (674004240,17980941740239,0), (676079579,110912733925232,0), (687174959,98380295106332,1), 
  (688905000,104463296474014,1), (692375159,81182680547207,1), (695436840,57724537131739,1), (695956860,12248519094289,0), (697988459,44350703865707,1), (698911859,67225974909332,0), 
  (702683100,3903265277389,0), (707684159,95376821758457,0), (709759379,16030359213107,0), (711868500,20936234730889,1), (717413879,23127429818732,0), (718400340,100306960765489,1), 
  (719931240,103145789007739,0), (725646600,46485688911139,0), (728105760,71863912181539,1), (734875740,106837305586489,1), (737365799,75789369048632,0), (741363840,16779899022364,0), 
  (744970079,48676883998982,1), (745020299,82886439654257,1), (748610100,89068112544889,1), (751069260,114446335815289,0), (760279079,62871025210232,1), (760329299,97080580865507,1), 
  (763719959,43241515785707,1), (764847360,13886304618664,1), (764921999,101338823228882,1), (765858240,62201150898364,0), (766878959,108224339316332,1), (771374459,50338586391332,0), 
  (771573600,5541050801764,0), (774032760,30919274072164,1), (774533459,115321409921957,1), (777740940,60215010992614,1), (779028959,57435656996957,0), (782187959,122418480527582,0), 
  (783111359,19184266194332,0), (784229159,40238042437832,1), (786683459,64532727602582,1), (787290840,101944746289864,1), (790765859,26281336799957,0), (791883659,47335113043457,0), 
  (803722500,65156443889014,1), (810774360,99051151886164,1), (816922379,115389347691857,1), (817500600,90705898069264,0), (819959760,116084121339664,1), (821565299,27747660333632,1), 
  (823667940,19270372883239,1), (833217840,61000108180489,0), (836824079,7732245889607,0), (836874299,41941801544882,0), (840464100,7178836326139,0), (846631440,61852796516989,1), 
  (849121499,53297114513882,1), (849649500,24211805779639,0), (851078459,60182630601332,0), (853119659,104111677888457,0), (856701360,58106513776789,1), (857712240,106421360056489,0), 
  (858732959,67279701206957,1), (859656359,90154972250582,0), (863427600,49761259959889,1), (865886760,75139483230289,0), (868428659,118305819099707,1), (872656740,110112876635239,1), 
  (888850260,117721906864039,1), (893467379,60250568371232,0), (895620240,26585814892114,0), (902108340,62637893704864,0), (903639240,65476721947114,1), (905714579,71605881340232,1), 
  (911813760,34194845120914,1), (913369079,78702951945857,1), (918583740,69168238525864,0), (921023579,85800022551482,0), (924464459,66170513126957,0), (925071840,105220317338614,0), 
  (925591860,59744299301164,1), (927623459,5043851280707,0), (932118959,73267583732582,0), (933320999,5255405798882,0), (935277959,12140921886332,0), (936201359,35016192929957,0), 
  (937319159,56069969173457,0), (938485440,106073005675114,1), (948035340,21693255595489,1), (948555360,102326722934914,0), (952628159,70264110384707,1), (964510740,28223600416489,1), 
  (970998840,64275679229239,1), (974655299,43579587069257,1), (977666879,12208859656232,1), (978245100,10454407374889,0), (980704260,35832630645289,1), (982259579,16467102019607,1), 
  (984412440,65128367565739,0), (989964299,57773728280507,0), (997568579,30661243230857,1), (1007375940,107710791199489,1), (1008663959,18128804411957,0), (1009865999,76226111855132,1), 
  (1010394000,70069800462139,1), (1010437740,113388447683989,1), (1016318459,25225875017582,0), (1020400859,113083969591832,1), (1021518659,8028260458457,1), (1024172100,95619254642389,1), 
  (1027131959,97305769153832,0), (1033357500,112652224095889,0), (1036827659,22222401669707,0), (1039889340,65913464753614,0), (1041420240,68752292995864,0), (1047135600,12092192899264,1), 
  (1053302940,66766153090114,1), (1056364740,72443809574614,0), (1062852840,108495888387364,0), (1064383740,111334716629614,1), (1066459079,94534878681482,0), (1066509299,2634948959882,1), 
  (1070099100,54674616533014,0), (1072558260,80052839803414,0), (1074113579,101631949287107,1), (1079328240,115026233208364,0), (1081818299,16829090171132,1), (1085208959,89099510468207,0), 
  (1092863459,96196581073832,1), (1093062600,97257040166764,1), (1094065499,28184403140132,1), (1099229940,25821514980739,1), (1100517959,103293651679457,1), (1102248000,114290009620264,1), 
  (1103676959,42166989833207,1), (1104600359,65042260876832,0), (1108172459,110390722285082,0), (1108779840,67551250277989,1), (1110310740,70390078520239,1), (1111331459,49264060438832,0), 
  (1113372659,93193107725957,0), (1115447879,13846645180607,0), (1118485260,39108201694039,0), (1125211500,30762947877139,1), (1132263360,64657655874289,1), (1138989600,56312402057389,0), 
  (1143004079,39396099360857,0), (1145156940,110986362248239,1), (1148175000,73345371510889,0), (1148218740,116664018732739,0), (1150658579,46493169966482,1), (1150708799,80702725621757,0), 
  (1155226860,107240079508039,1), (1158363299,87799796227382,0), (1161953100,98894825691139,1), (1168120440,27459300505114,1), (1169408459,41057801753207,1), (1171182240,33136956989614,0), 
  (1172567459,106040625283832,0), (1179201240,72027864044614,1), (1180221959,113137695889457,1), (1184916600,15367763948014,0), (1187876459,120234766495082,0), (1191083940,70041724138864,1), 
  (1197572159,45151399010957,1), (1199647379,91914421842482,1), (1202164740,114610287678364,1), (1207301879,99011492448107,1), (1214956379,106108563053732,1), (1219599299,18466875695507,0), 
  (1223597340,28244397692989,1), (1234858079,124560946628357,1), (1240029000,117565580669014,1), (1242512579,5548531857107,0), (1242562799,39758087512382,1), (1245953459,112028507809457,0), 
  (1246560840,70826821326739,1), (1247080860,25350803289289,1), (1248091740,73665649568989,0), (1253607959,119125578415082,0), (1254809999,51113400481382,0), (1256266260,42383772742789,0), 
  (1256766959,57998916568832,0), (1257690359,80874187612457,1), (1258808159,101927963855957,1), (1259974440,71679509663239,1), (1262464499,58210471087007,1), (1262992500,34038518925889,1), 
  (1266462659,109025034461582,0), (1269524340,113409244960489,0), (1270044360,67933226923039,1), (1272999359,95068328823707,0), (1279229760,84966196376539,0), (1283846879,43872713127482,0), 
  (1285956000,76620942559639,0), (1285999740,119939589781489,0), (1292487840,29882183217364,0), (1294018740,32721011459614,1), (1296144299,89437581751757,0), (1299155879,58066854338732,0), 
  (1299734100,102170396739889,0), (1302193260,1439134633414,0), (1303748579,62325096702107,1), (1303798799,96534652357382,0), (1311403079,69422167307732,1), (1311453299,103631722963007,0), 
  (1315971360,26988588813664,0), (1319107799,110728793568632,1), (1322697600,18643334996764,0), (1331354999,122084106537632,1), (1331926740,78994951672114,0), (1333311959,2860137248207,1), 
  (1335353159,46789184535332,0), (1340966459,9957207853832,1), (1341889859,32832478897457,0), (1345661100,61225758630514,1), (1346663999,10168762372007,1), (1348120260,86603981900914,0), 
  (1348620959,17054278459457,0), (1350662159,60983325746582,0), (1351828440,115899718821364,1), (1352737379,107746348578107,0), (1354846500,78258728084014,1), (1354890240,121577375305864,0), 
  (1358316659,68080396352207,1), (1360391879,114843419183732,1), (1361378340,31519968741739,0), (1368624600,103808182264264,1), (1384341840,74102392375489,0), (1400773500,37314089974639,1), 
  (1400817240,80632737196489,0), (1403257079,28477529198357,0), (1406697959,8848019773832,1), (1407899999,66945327217007,1), (1414551600,62863544154889,0), (1415554499,74042397822632,1), 
  (1417010760,88241767425289,0), (1417511459,80927913910082,1), (1420718940,117537504345739,0), (1422006959,23042160985082,1), (1423208999,81139468428257,1), (1423737000,79896513608389,0), 
  (1426089359,110900255559332,1), (1427207159,5844546425957,0), (1430788860,113791221605539,0), (1431799740,35996582508364,0), (1432820459,95122055121332,1), (1434861659,12941617031582,1), 
  (1436936879,59704639863107,0), (1444591379,66801710468732,1), (1446700500,122478937242139,1), (1453232340,75740177899864,0), (1454763240,78579006142114,1), (1460478600,21918906045514,0), 
  (1464543299,119463649698632,0), (1469664000,38951875499014,0), (1469707740,82270522720864,1), (1472147579,92351164648982,1), (1472197799,451234927382,1), (1476715860,72846583496164,1), 
  (1477726740,121161429775864,0), (1492099499,18903618502007,1), (1492671240,124852946354614,0), (1494056459,25789134589457,0), (1496097659,69718181876582,1), (1499159340,34795539790489,1), 
  (1499679360,115429007129914,0), (1501710959,32886205195082,0), (1512572940,35648228126989,1), (1515591000,124116722766514,1), (1522122840,77377963424239,1), (1523653740,80216791666489,1), 
  (1528790879,18760001753732,0), (1529369100,23556691569889,0), (1531828260,48934914840289,0), (1541088299,64324870378007,0), (1545086340,119960387057989,0), (1548692579,37212385328357,1), 
  (1548742799,71421940983632,1), (1552332600,66139115203639,0), (1554791760,91517338474039,0), (1561518000,83172084657139,0), (1561561740,381246502114,1), (1564051799,85616082194882,0), 
  (1568644499,89874324558257,0), (1569580740,39272153557114,1), (1575096959,38874087720707,1), (1579179359,622696918082,0), (1580297159,21676473161582,1), (1581463440,37286013651364,0), 
  (1582751459,45971158326332,1), (1586833859,7719767523707,0), (1591013340,79015748948614,1), (1594488359,14816838129332,0), (1595606159,35870614372832,0), (1597681379,82633637204357,1), 
  (1600718760,50572700364664,1), (1613976840,121598172582364,0), (1614496860,76122154544914,0), (1615507740,124437000824614,1), (1617633299,9186091057382,0), (1623682260,93155123998414,1), 
  (1625287799,16283161663007,0), (1627390440,122450860918864,0), (1630452240,2019032026489,0), (1632942299,23380232268632,1), (1636940340,38071110839239,1), (1640546579,122377232595857,1), 
  (1640596799,30477302874257,1), (1644186600,110359324361764,0), (1650353940,38923799175739,1), (1652843999,41832615843257,0), (1656842159,92647179217832,1), (1660498499,48929686448882,1), 
  (1661434740,83492362715239,1), (1662455459,55815202536332,0), (1667150100,26832262618639,0), (1668152999,56026757054507,0), (1669609260,52210485889039,0), (1671033359,85787544185582,0), 
  (1673317440,81506222809489,0), (1674226379,27494857883732,0), (1681880879,34591928489357,1), (1682867340,123235958106739,1), (1684398240,126074786348989,0), (1690113600,69414686252389,1), 
  (1692572760,94792909522789,1), (1697189879,48786069700607,1), (1699342740,3656817550864,0), (1701832799,87253867719257,1), (1709437079,60141382669607,1), (1713077100,111997109886139,0), 
  (1715536260,11265847779664,1), (1717091579,67238453275232,0), (1722262500,2920593962764,0), (1722306240,46239241184614,1), (1729314360,36815301959914,0), (1730325240,85130148239614,1), 
  (1736040600,28470048143014,0), (1744697999,887977733882,0), (1747578359,30648764864957,0), (1751150459,75997226273207,1), (1755232859,37745835470582,1), (1756350659,58799611714082,0), 
  (1758425879,105562634545607,1), (1761463260,96430695047164,0), (1766080379,112659705151232,0), (1768189500,88085441230264,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 55319430932567, [
  (2891819,4958636703421,1), (4422719,83463156171796,1), (8950500,67829570449442,0), (10556039,61287366861121,0), (13199879,45932390999896,0), (15309000,112095995777567,1), 
  (23959919,28412765276296,1), (24259500,124606135294442,1), (25855319,47541060337171,1), (26977979,121925639330896,1), (27021719,59312318836171,1), (33519539,103869790494871,1), 
  (39568500,55273214762567,0), (45927000,99539640090692,0), (46923419,70995188910046,1), (47297639,53753553448996,0), (50349719,42518518062421,1), (59126879,4987752890521,0), 
  (69886919,113577612543796,1), (70186500,42716859075692,1), (71782319,6596422227796,0), (74722500,50198101594442,1), (76545000,86983284403817,1), (79446539,62925152385496,1), 
  (82090379,47570176524271,1), (85495500,99493423920692,0), (90153000,109427011960067,1), (93224639,12808915339621,1), (94745819,49178845861546,1), (95912219,60950104360546,0), 
  (96276719,1573879953046,0), (100804500,30160503388817,0), (102410039,105507576019246,1), (105340500,37641745907567,0), (107163000,74426928716942,1), (116113500,86937068233817,1), 
  (117709319,91761269495296,1), (118875719,103532527994296,1), (120649500,94418310752567,1), (131422500,17604147701942,0), (133407000,99695619664442,0), (135958500,25085390220692,1), 
  (139151639,97973762607121,1), (142203719,86738727220546,1), (148337039,64562937909871,1), (151389000,84314300586317,1), (160744500,20925934920692,0), (163636319,50816631385921,0), 
  (164025000,87139263977567,1), (165167219,3211665477421,1), (166698000,14981380054442,1), (169695000,33436074437567,0), (171300539,107145361543621,0), (176053500,77702499765692,0), 
  (184704419,74270759958796,0), (185004000,90212639282567,0), (187722479,41674148636521,0), (187766219,105170313518671,1), (194264039,23618299800496,1), (200313000,20879718750692,1), 
  (204849000,28360961269442,0), (207667919,116853183592546,1), (208042139,99611548131496,1), (210685979,84256572270271,1), (210729719,21643251775546,0), (211094219,88376512744921,0), 
  (215622000,77656283595692,1), (217227539,66200723434246,1), (217728000,36090615701942,1), (230631419,33326121849421,0), (230931000,8323363063817,0), (237289500,52589788391942,0), 
  (242834879,93428171206771,0), (246240000,65099927908817,1), (253594919,75908545483171,0), (253969139,58666910022121,1), (261549000,121876492753817,0), (263533500,77858479339442,0), 
  (266206500,5700595416317,1), (267907500,40033432705067,1), (276858000,52543572221942,0), (276932639,101249333655871,1), (278453819,11509778800921,0), (278842500,8525558807567,1), 
  (279620219,23281037299921,0), (281515500,62477160261317,0), (290871000,125198279972567,0), (302948219,6487236526171,1), (306180000,55865359440692,1), (309081539,110420932592371,0), 
  (309460500,122078688497567,1), (312133500,49920804574442,1), (321489000,112641924285692,0), (322859639,60304695546496,1), (324380819,96674626068421,0), (325547219,108445884567421,0), 
  (330439500,125152063802567,1), (332045039,26893870849246,0), (334688879,11538894988021,0), (336798000,43309003753817,1), (345448919,120128754641296,1), (345748500,55819143270692,0), 
  (348510719,24918822824296,1), (352107000,100085568598817,1), (355008539,69476294482996,1), (357652379,54121318621771,0), (361057500,112595708115692,0), (365593500,120076950634442,0), 
  (367416000,30752648066942,1), (368786639,19360057437121,1), (371474219,67501246458046,1), (377972039,112058718116746,1), (380615879,96703742255521,1), (382725000,87529212911942,1), 
  (391675500,100039352428817,0), (391750139,61942481070871,0), (393271319,98312411592796,0), (393781500,58473684535067,1), (394393979,46587505209646,1), (394802219,50707445684296,0), 
  (396211500,107520594947567,1), (396333000,109972940468192,1), (400935539,28531656373621,0), (411642000,40640019936317,0), (413343000,74972857225067,0), (416234819,14785349849671,0), 
  (417401219,26556608348671,0), (422293500,87482996741942,1), (423899039,71114080007371,0), (424278000,43464983327567,1), (428652000,5639936693192,1), (437602500,18150076210067,1), 
  (440364719,69139031982421,1), (442138500,25631318728817,0), (449506379,98341527779896,1), (452911500,74926641055067,0), (457447500,82407883573817,0), (460266419,80821902056296,0), 
  (460640639,63580266595246,0), (463284479,48225290734021,1), (463692719,52345231208671,1), (466924500,21471863428817,1), (470205000,87685192485692,0), (482233500,78248428273817,0), 
  (485125319,16423135374046,0), (486291719,28194393873046,0), (486656219,94927654842421,0), (488187000,72303873407567,1), (492789539,72751865531746,0), (493290000,49192899896942,0), 
  (495433379,57396889670521,0), (497542500,8915507741942,0), (506493000,21425647258817,0), (508599000,105969464741942,0), (509211479,7280652624646,0), (512851500,65692072586942,0), 
  (515753039,115334289165496,1), (518396879,99979313304271,1), (521802000,78202212103817,0), (523908000,36636544210067,0), (529531139,65218052119621,0), (531052319,101587982641546,1), 
  (532174979,49863076258396,0), (532218719,113359241140546,1), (537111000,8869291571942,1), (541360379,16452251561146,1), (552420000,65645856416942,1), (554015819,18060920898421,0), 
  (555182219,29832179397421,0), (555546719,96565440366796,1), (556956000,73127098935692,0), (561680039,74389651056121,1), (574087500,40579361213192,0), (578101979,8918438149021,1), 
  (585022500,9071487315692,1), (587574000,60570743248817,0), (598347000,109866065575067,0), (600331500,65848052160692,0), (601109219,114997026664921,0), (601473719,55620802257421,0), 
  (610250879,18090037085521,0), (615640500,122624617005692,1), (618192000,48014387561942,1), (621385139,109438261277746,1), (622906319,19698706422796,1), (623416500,27355759571942,0), 
  (624028979,94083285416521,1), (627669000,113187852793817,0), (630570539,76027436580496,1), (630949500,53291696473817,0), (636619500,125697992310692,1), (644348639,25911199534621,0), 
  (646258500,110068261318817,0), (647400719,14676164148046,0), (648931500,37910377395692,0), (653534039,118609860214246,1), (656177879,103254884353021,1), (666937919,85735258629421,0), 
  (669343500,71575968730067,1), (669999719,116634812189296,1), (673596000,31298576575067,0), (676497539,35082798471121,0), (682546500,43808716091942,1), (687082500,51289958610692,0), 
  (688905000,88075141420067,1), (689901419,2208196886296,1), (693327719,99841011415546,1), (702104879,62310246243646,0), (704214000,18742220888192,1), (713164500,31252360405067,1), 
  (715270500,115796177888192,1), (715882979,12194009197771,1), (717822000,41185948444442,1), (722424539,120247645738621,0), (725068379,104892669877396,0), (733009500,95510167768817,1), 
  (734832000,6185865201317,1), (738846479,54776432831521,1), (738890219,118272597713671,0), (739254719,58896373306171,1), (743782500,18696004718192,0), (748318500,26177247236942,0), 
  (748440000,28629592757567,0), (750141000,62962430046317,1), (759166139,112713832326496,1), (760687319,22974277471546,1), (761809979,97358856465271,0), (762218219,101478796939921,1), 
  (763749000,85406157602567,1), (773104500,22017791936942,0), (776385000,88231120993817,0), (782129639,29186770583371,0), (784773479,13831794722146,0), (791694000,18898200461942,1), 
  (794367000,72849801915692,0), (799470000,49738828405067,1), (806614319,108139124739046,1), (807003000,75674765306942,0), (808145219,60534158830546,1), (809676000,3516881383817,0), 
  (814278539,38358369519871,1), (814779000,106515393250067,0), (816922379,23003393658646,0), (819031500,66238001095067,0), (827682419,5483767935046,0), (830088000,37182472718192,1), 
  (830700479,98996641989646,1), (831108719,103116582464296,0), (834340500,123014565940067,0), (837242039,80940793153621,1), (843291000,9415220080067,0), (845397000,93959037563192,0), 
  (847827000,16896462598817,0), (851020139,30824556107746,0), (853663979,15469580246521,0), (854072219,19589520721171,0), (860205539,123523216787371,1), (860706000,24626117031317,0), 
  (862849379,108168240926146,0), (875504819,109776910263421,0), (876015000,81402681876317,0), (876627479,58052003880271,1), (889218000,53635429238192,0), (893754000,61116671756942,1), 
  (893875500,63569017277567,1), (896947139,115989403375246,0), (898468319,26249848520296,0), (899634719,38021107019296,0), (906132539,82578578677996,0), (909063000,117893236601942,0), 
  (922962719,21227306245546,0), (924372000,48560316070067,0), (924493500,51012661590692,0), (937129500,53837624981942,0), (939681000,105336880915067,1), (939802500,107789226435692,0), 
  (942499919,92286400726921,0), (942874139,75044765265871,1), (944395319,111414695787796,0), (949158000,44400860770067,0), (952059539,41633940568621,0), (955111500,38456305903817,0), 
  (958108500,56911000286942,0), (960214500,15345332393192,0), (964467000,101177425615067,1), (967358819,27887634044671,1), (968889719,106392153513046,1), (970420500,95232870748817,0), 
  (973417500,113687565131942,1), (975023039,84216364202371,1), (979776000,31844505083192,1), (988426919,51341762617546,1), (988726500,44354644600067,1), (990322319,70470057678421,1), 
  (990832500,2788976706317,1), (991444979,18745151295271,0), (995085000,88621069928192,1), (997986539,689302459246,0), (1004035500,101131209445067,1), (1010394000,19288149396317,0), 
  (1011390419,93924186251296,0), (1011764639,76682550790246,0), (1014816719,65447515403671,1), (1023593879,27916750231771,0), (1034653500,88574853758192,1), (1034728139,119264974423996,0), 
  (1036249319,29525419569046,1), (1037371979,103909998562771,1), (1037415719,41296678068046,0), (1039311000,98508441797567,0), (1041012000,6731793709442,0), (1046557379,70499173865521,0), 
  (1049962500,19241933226317,0), (1054498500,26723175745067,1), (1054620000,29175521265692,1), (1056321000,63508358554442,1), (1060335479,20382936819646,1), (1060379219,83879101701796,1), 
  (1066877039,2327087983621,0), (1069807500,83499740590067,0), (1071630000,120284923399442,0), (1080580500,6685577539442,1), (1082176319,114690266836546,0), (1083298979,62965360453396,0), 
  (1083342719,352039958671,0), (1085238000,16619165578817,1), (1094593500,79340285290067,1), (1095889500,63462142384442,1), (1097874000,19444128970067,1), (1100425500,70943384903192,0), 
  (1103244419,12034910032546,1), (1105650000,50284756913192,0), (1106262479,105547784087146,1), (1106670719,109667724561796,1), (1113183000,76220693815067,1), (1115447879,72136959389896,1), 
  (1129269719,85516887226171,1), (1131165000,60839374736942,1), (1136268000,37728401226317,1), (1138411379,114719383023646,1), (1140520500,123560494448192,0), (1149171419,97199757300046,0), 
  (1149471000,9961148588192,1), (1151066819,116328052360921,1), (1151577000,94504966071317,0), (1152189479,64603145977771,1), (1152597719,68723086452421,0), (1155829500,54227573916317,0), 
  (1158731039,46547297141746,1), (1161374879,31192321280521,1), (1164780000,66737713433192,1), (1166886000,25172045539442,0), (1169316000,74218955951942,0), (1172134919,13672695556921,0), 
  (1174030319,32800990617796,1), (1175152979,107185569611521,0), (1175196719,44572249116796,1), (1180089000,123514278278192,0), (1195398000,54181357746317,1), (1196993819,75383414251546,1), 
  (1197504000,12615689852567,0), (1198116479,23658507868396,1), (1199934000,61662600265067,0), (1200055500,64114945785692,1), (1201756500,98447783074442,1), (1204658039,5602659032371,0), 
  (1215364500,120891510630692,0), (1218061919,98837542824421,0), (1218436139,81595907363371,0), (1219957319,117965837885296,0), (1221123719,3627611007421,0), (1228000500,123716474021942,0), 
  (1230552000,49106244578192,1), (1241399639,124178330997121,1), (1244087219,46210034641171,0), (1245861000,105882809423192,1), (1245982500,108335154943817,1), (1253228879,75412530438646,1), 
  (1255338000,44946789278192,0), (1256634000,29068646372567,0), (1258618500,111160118335067,1), (1261170000,36549888891317,1), (1261291500,39002234411942,0), (1263988919,57892904715046,0), 
  (1266394500,15891260901317,0), (1270647000,101723354123192,0), (1276192379,117994954072396,1), (1276600500,95778799256942,1), (1281703500,72667825746317,1), (1285956000,32390433591317,1), 
  (1288847819,119603623409671,0), (1289236500,98603762648192,0), (1290378719,71998657501171,0), (1291909500,26445878725067,0), (1299155879,34467892329271,0), (1301265000,89166998436317,0), 
  (1309915919,16948266605671,0), (1310215500,101677137953192,1), (1311811319,36076561666546,0), (1312321500,60111470059442,1), (1312933979,110461140660271,0), (1312977719,47847820165546,1), 
  (1313342219,114581081134921,1), (1327630500,116888034904442,1), (1332879419,59530690239421,0), (1333253639,42289054778371,0), (1335897479,26934078917146,1), (1335941219,90430243799296,1), 
  (1342439039,8878230081121,0), (1342939500,47555114372567,0), (1347192000,7277722217567,1), (1355842919,102113113873171,1), (1356142500,19787861734442,0), (1356217139,84871478412121,0), 
  (1357738319,121241408934046,1), (1358860979,69516502550896,0), (1359269219,73636443025546,1), (1360678500,27269104253192,0), (1365402539,51460653714871,1), (1368046379,36105677853646,1), 
  (1376109000,86498014618817,0), (1377810000,120830851907567,1), (1381824479,112098926184646,0), (1388366039,94043077348621,0), (1388745000,89322978010067,0), (1393119000,51497931375692,0), 
  (1402144139,43926840302746,1), (1413973379,121270525121146,1), (1424733419,103750899397546,0), (1427751479,71154288075271,1), (1428159719,75274228549921,1), (1434293039,53098439239246,0), 
  (1434672000,7433701791317,0), (1436936879,37743463378021,1), (1437345000,61385303245067,0), (1440342000,79839997628192,0), (1446700500,124106422956317,0), (1449981000,64210266636317,0), 
  (1450758719,51123391214296,0), (1451123219,117856652183671,0), (1452654000,118161868090067,0), (1459900379,80325887011771,0), (1462009500,54773502424442,0), (1472555819,81934556349046,1), 
  (1473066000,25717974047567,0), (1473678479,30209649965896,1), (1482863879,122908310645521,0), (1488375000,82494538892567,0), (1490805000,5431963928192,1), (1495519319,124516979982796,1), 
  (1496685719,10178753104921,0), (1497050219,76912014074296,0), (1501578000,54727286254442,1), (1503183539,54736224763621,1), (1516587419,21861623178796,1), (1516887000,111503851099442,1), 
  (1516961639,4619987717746,0), (1518482819,40989918239671,0), (1518993000,69938183205692,0), (1519649219,52761176738671,1), (1523245500,29660791050692,1), (1528790879,81963672536146,1), 
  (1536853500,52104518606942,1), (1541446319,83572341873421,0), (1542568979,31847435490271,0), (1542977219,35967375964921,1), (1547505000,98947495412567,0), (1552041000,106428737931317,0), 
  (1553863500,17104435363817,1), (1562814000,29614574880692,1), (1562888639,89784834985246,1), (1565532479,74429859124021,0), (1565576219,11816538629296,1), (1567471500,39548162920067,0), 
  (1574717879,41019034426771,0), (1576827000,102269282631317,1), (1582659000,93872382244442,1), (1585477919,23499408703171,0), (1585852139,6257773242121,0), (1595416500,99149691156317,1), 
  (1601086500,45446501616317,1), (1603192500,3880833722567,1), (1607445000,89712926944442,1), (1610336819,85210127397796,0), (1616395500,102223066461317,0), (1618001039,15429372178621,1), 
  (1618501500,60657398567567,1), (1622754000,20380006412567,0), (1631704500,32890145929442,0), (1633300319,1683065654671,0), (1633810500,117433963412567,1), (1634466719,13454324153671,1), 
  (1638063000,77156571257567,1), (1640964539,58011795812371,0), (1649119500,48101042880692,0), (1653372000,7823650725692,1), (1657386479,118650068282146,1), (1657430219,56036747787421,0), 
  (1662322500,20333790242567,1), (1664428500,104877607725692,0), (1668681000,64600215570692,0), (1677331919,67719617861296,1), (1677631500,77110355087567,1), (1680349979,35123006539021,1), 
  (1680758219,39242947013671,1), (1682167500,84591597606317,0), (1683990000,121376780415692,1), (1686891539,17067157702996,0), (1692940500,7777434555692,0), (1697598000,17711022595067,0), 
  (1699299000,52043859883817,0), (1700669639,93060406033996,0), (1702190819,3320851179046,0), (1703313479,77705430172771,0), (1703721719,81825370647421,0), (1708249500,64553999400692,1), 
  (1709855039,59649581336746,0), (1710234000,20535985986317,0), (1712785500,72035241919442,0), (1712907000,74487587440067,1), (1726276979,120287853806521,1), (1726320719,57674533311796,1), 
  (1726685219,124407794281171,0), (1735462379,86877029109271,0), (1737571500,67875786619442,1), (1738867500,51997643713817,0), (1740852000,7979630299442,1), (1743525000,61931231753192,1), 
  (1746222419,69357403385671,1), (1748117819,88485698446546,1), (1749240479,36760792063396,1), (1752880500,124652351464442,1), (1755782039,18704943227371,1), (1756161000,64756195144442,0), 
  (1768189500,55319430932567,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 186648729142583, [
  (272279,165677281970554,0), (836039,175889091353329,1), (965520,147700860658058,1), (1292879,23990636495179,0), (1360800,47024480253458,1), (1867320,218702955196433,0), 
  (2207639,140497711204204,1), (2345519,123372835761529,0), (4821120,188811299277308,0), (5042520,210522115404308,1), (6463800,59398859770958,0), (6846239,214937133386329,1), 
  (8444520,218771701749308,0), (9470520,168324826520558,0), (10095480,128904025400858,0), (10206000,211397488177583,0), (10712639,150809694135454,0), (10850519,133684818692779,0), 
  (11456280,227486582223608,1), (12551519,135747215279029,0), (12867239,169302516858829,0), (13199879,38427412598929,0), (13547520,231146081266808,0), (14568239,171364913445079,0), 
  (14858280,235736168568608,1), (17282279,186301247833054,1), (17975520,188948792383058,0), (18600480,149527991263358,0), (18711000,232021454040083,1), (19547039,198575453802079,0), 
  (19961280,9903742374233,1), (20003879,46676998943929,0), (20071800,92397205150958,0), (21056519,146059198210279,1), (21704879,48739395530179,1), (22757519,148121594796529,0), 
  (23703480,161902370780858,0), (23814000,6189027845708,1), (26839919,57788624318779,0), (27488279,198675627350554,0), (28052039,208887436733329,0), (28508879,56988981875179,1), 
  (28540919,59851020905029,1), (28576800,113021171013458,1), (31262519,158433577727779,1), (31583520,221947137763058,1), (32319000,26812993708208,0), (32361239,7666276468204,1), 
  (33569280,42902087754233,1), (34186320,58867219762058,1), (35993279,208987610281804,1), (37013879,67300964806429,0), (37081800,133645136875958,1), (37311480,194900716160858,1), 
  (37588320,67116806107058,1), (37928639,183808039515454,1), (38258039,221261816250829,0), (39629639,185870436101704,1), (40866239,17978259399454,1), (41784239,204363258825079,0), 
  (42184800,146019516393458,0), (44498279,219299593213054,0), (45645120,49599529705433,1), (46433639,194120022446704,0), (47177280,75900433134233,1), (47219879,79675344323929,1), 
  (48272519,179057543590279,1), (49218480,223774268368358,0), (49329000,68060925433208,1), (49371239,28290242330704,1), (50289239,214675241756329,0), (50689800,166643482255958,1), 
  (53003279,229611576144304,0), (53696520,37362643293683,0), (54055919,90786969698779,0), (54321480,236148647885858,1), (55682280,96524398996733,1), (55792800,179017861773458,0), 
  (56639639,206494401964204,0), (57093239,222924828101329,1), (58478519,191431923107779,0), (59535000,92809684468208,1), (59577239,40664621848204,0), (59701320,120739117349558,1), 
  (62826480,18565808036483,0), (62876520,112558277557433,0), (63209279,3779149949929,0), (63773039,13990959332704,0), (64187280,117148364859233,0), (64229879,100299310186429,1), 
  (65282519,199681509452779,0), (66845639,218868781481704,0), (67299239,235299207618829,1), (67758120,103221840947933,0), (67929480,30940187553983,1), (68040000,113433650330708,0), 
  (69907320,145487876384558,1), (71381520,133182243419933,1), (71714279,14091132881179,1), (72278039,24302942263954,0), (72407520,82735368191183,1), (72802800,220265793498458,1), 
  (73309320,153737462729558,1), (75350639,229180764412954,1), (76587239,61288587710704,0), (77905800,232640173015958,0), (78288239,63350984296954,1), (79886520,153806209282433,0), 
  (80912520,103359334053683,1), (81366120,136220186327933,1), (81648000,146431995710708,0), (81920279,26465512398679,1), (82154639,237430350757954,0), (82292519,220305475315279,1), 
  (82898280,162521089756733,1), (82940879,122985672635179,0), (83993519,222367871901529,0), (84309239,17716367769454,0), (84939480,72188119278983,0), (84989520,166180588799933,0), 
  (85050000,154681582055708,0), (85092239,71600570641954,1), (86010239,19778764355704,0), (86300280,170770676101733,0), (86410800,15057333166583,0), (89776919,134097298010029,1), 
  (90042480,84562498796483,1), (90153000,167055961573208,1), (90425279,36777495329929,0), (90989039,46989304712704,1), (91513800,27431712684083,1), (92020320,199110187627058,1), 
  (92498519,232679854832779,1), (92814239,28028350700704,0), (93146879,135360052152679,0), (93494520,186804554662433,0), (93597239,81912553573204,0), (94199519,234742251419029,0), 
  (94515239,30090747286954,1), (94974120,169218531707933,1), (95256000,179430341090708,0), (95298239,83974950159454,0), (97922520,144607265778683,0), (98281919,144409280941279,0), 
  (98547480,105186464658983,0), (99494039,57301287643954,0), (99950879,143609638497679,0), (99982919,146471677527529,1), (100525320,219734153489558,0), (101003519,4785032052154,0), 
  (102704519,6847428638404,1), (103020239,40402730218204,0), (103479120,189842497570433,1), (103761000,200054306953208,1), (105011280,216143400999233,1), (105121800,60430058064083,0), 
  (105628320,232108533007058,1), (107102520,219802900042433,1), (108128520,169356024813683,0), (108523800,68679644409083,1), (108753480,129935223693983,0), (109030320,2151313640183,0), 
  (109370639,32221890426079,1), (109508519,15097014983404,1), (109700039,69675667161454,1), (110156879,155984018015179,1), (111071639,34284287012329,0), (111525239,50714713149454,0), 
  (111984120,210466463432933,1), (112266000,220678272815708,1), (113626800,81054023926583,1), (114009239,106661312608204,0), (115940279,67713444123679,1), (116992919,167095643390029,1), 
  (117258480,150559189556483,1), (117369000,233052652333208,1), (117641279,69775840709929,1), (117875639,42533873357329,0), (119714519,27471394500904,1), (120030239,61026696080704,1), 
  (120660480,158808775901483,0), (122131800,101677989789083,1), (125138520,210603956538683,0), (125763480,171183155418983,1), (125874000,15469812483833,1), (126710039,90299633023954,1), 
  (127124280,31558906529858,0), (127166879,176607983877679,1), (127198919,179470022907529,1), (127234800,114052369306583,0), (127741320,47524038537683,0), (128219519,37783377432154,0), 
  (130236239,73401075598204,0), (130695120,17632382618558,1), (133643520,231227922401183,1), (134002919,187719609252529,0), (134268480,191807121281483,0), (134651279,90399806572429,1), 
  (135215039,100611615955204,0), (135671879,186919966808929,0), (135703919,189782005838779,1), (136246320,68148004400183,1), (136724519,48095360363404,1), (138425519,50157756949654,0), 
  (138741239,83713058529454,0), (138746520,5395496206808,1), (139200120,38256348481058,1), (140732280,64557251909858,1), (141349320,80522383917683,0), (142823520,68216750953058,0), 
  (142884000,56717744208833,1), (143156279,100711789503679,0), (143720039,110923598886454,0), (145229519,58407343294654,0), (145421039,112985995472704,0), (147246239,94025041460704,1), 
  (148029239,147909244333204,1), (149347800,167674680549083,0), (149730239,149971640919454,0), (151661279,111023772434929,0), (152354520,38393841586808,1), (152713919,210405971701279,0), 
  (152808120,71254693861058,1), (153596639,85844201668579,0), (153734519,68719326225904,1), (155435519,70781722812154,0), (155751239,104337024391954,0), (156083879,211668725843929,0), 
  (156431520,101215096333058,0), (157742280,105805183634858,0), (157852800,188298646411583,0), (160859520,59017807449308,1), (161218919,220717954632529,1), (162431039,133609961335204,0), 
  (162845280,118179563152358,0), (162887879,219918312188929,0), (163462320,134144695160183,1), (163802639,98218581186079,1), (164256239,114649007323204,1), (165039239,168533210195704,0), 
  (165641519,83156102329654,0), (165957239,116711403909454,1), (166416120,104253039241058,1), (166587480,31971385847108,0), (166698000,114464848623833,1), (166740239,170595606781954,1), 
  (169723919,231029937563779,1), (170039520,134213441713058,1), (170372279,133710134883679,1), (170936039,143921944266454,1), (171350280,138803529014858,1), (171967320,154768661022683,1), 
  (172307639,108530564117329,0), (172445519,91405688674654,1), (173441520,142463028058058,0), (174146519,93468085260904,0), (174462239,127023386840704,0), (175092480,52595351709608,0), 
  (175203000,135088814486333,0), (177070320,167143040540183,1), (178877279,144022117814929,0), (179570520,104390532346808,0), (179897879,2335472339554,0), (180812639,118842547048579,0), 
  (181142039,156296323783954,0), (181598879,4397868925804,1), (182513639,120904943634829,0), (182967239,137335369771954,1), (183426120,145500970966058,1), (183647520,167211787093058,1), 
  (183750239,191219572644454,1), (185575320,187767006402683,0), (187382279,154334100746179,1), (188075520,125014498209308,0), (188434919,15509494300654,1), (188529120,157875350483558,0), 
  (188811000,168087159866333,0), (189083279,156396497332429,1), (189455519,112029654537154,0), (191804879,16772248443304,0), (192102480,93843283434608,1), (192152520,187835752955558,1), 
  (192213000,176336746211333,0), (193463280,192425840257358,0), (196580520,145638464071808,0), (196939919,25821477231904,1), (197034120,178499316346058,0), (197316000,188711125728833,0), 
  (197588279,166708480263679,1), (198640919,27883873818154,0), (199523639,141528909497329,0), (199661519,124404034054654,1), (199977239,157959335634454,1), (200309879,27084231374554,1), 
  (200657520,208459718818058,1), (200760239,211843538506954,0), (201362519,126466430640904,1), (201683520,158012843589308,0), (202308480,118592042469608,1), (202419000,201085505246333,0), 
  (205085520,166262429934308,0), (205710480,126841628814608,0), (206093279,177020463194929,1), (206657039,187232272577704,1), (207071280,225424185637358,1), (207181800,69710842702208,0), 
  (207688320,3182511933308,0), (208028639,151840892428579,0), (209867519,136778413572154,0), (210642120,211497661726058,0), (210966239,224217918024454,1), (212174280,237798565154858,0), 
  (212284800,82085222219708,1), (212791320,15556891450808,0), (214265520,3251258486183,1), (214598279,187332446126179,0), (215162039,197544255508954,1), (215650919,48507839680654,0), 
  (215916480,151590387849608,1), (216193320,23806477795808,1), (216863039,199606652095204,0), (218234639,164215271946079,1), (218688239,180645698083204,0), (219368520,15625638003683,0), 
  (219471239,234529900955704,1), (220389239,182708094669454,0), (221172239,236592297541954,0), (223796520,211635154831808,0), (224250120,6289201394183,0), (224421480,172214353712108,1), 
  (224804279,199706825643679,1), (225038639,172464858291079,0), (226739639,174527254877329,0), (226877519,157402379434654,0), (227525879,60082576754554,1), (227934000,24750597121958,1), 
  (229294800,123333153944708,1), (232660919,69131805543154,0), (232926480,192838319574608,1), (233309279,210018808574929,0), (233873039,220230617957704,0), (234287280,53214070685483,0), 
  (234329879,68332163099554,1), (234361919,71194202129404,0), (234397800,135707533462208,1), (235698239,201269663945704,0), (236030879,70394559685804,0), (236481239,16947061106329,0), 
  (237399239,203332060531954,1), (238029480,205212699092108,1), (238182239,19009457692579,0), (238306320,77428789038308,1), (240806520,14676280844933,1), (241165919,79443788474404,0), 
  (241431480,213462285437108,0), (242902800,156331499324708,0), (243409320,89803168555808,0), (246534480,225836664954608,1), (246687239,29321440623829,0), (248005800,168705878842208,1), 
  (249986520,89871915108683,1), (250047000,78372908364458,1), (250319279,230642774437429,1), (251339879,88956128962054,0), (251637480,4238760233,0), (251914320,110427134418308,0), 
  (252254639,205463203671079,0), (252392519,188338328228404,0), (253040879,91018525548304,0), (253955639,207525600257329,0), (254868120,80535478499183,0), (255192239,39633423555079,1), 
  (256400280,106836381927983,1), (256510800,189329844704708,1), (257017320,122801513935808,0), (258491520,110495880971183,1), (259876919,102130150923154,0), (259971120,92909858016683,0), 
  (260142480,20628204622733,1), (260759639,215775186602329,0), (260897519,198650311159654,0), (261503280,119210761445483,1), (262460639,217837583188579,0), (263544480,28877790967733,0), 
  (263594520,122870260488683,1), (263655000,111371253744458,1), (265522320,143425479798308,0), (267329279,13059934588054,0), (268647480,41252170485233,0), (269030279,15122331174304,1), 
  (270008280,139834727307983,0), (270118800,222328190084708,1), (271751879,113704887997054,1), (272099520,143494226351183,1), (272202239,60257389417579,0), (272804519,213087087263404,0), 
  (273125520,93047351122433,1), (273750480,53626550002733,1), (273861000,136120012779458,1), (276527520,101296937467433,0), (278099039,35646123488329,1), (278623800,4745350235333,1), 
  (281171639,2317139925454,1), (281625239,18747566062579,1), (281630520,113671316984933,1), (282084120,146532169259183,0), (284233320,188798204695808,0), (285707520,176492571731183,0), 
  (286040279,35746297036804,1), (286733520,126045696502433,1), (287060879,132266457273304,1), (287358480,86624895382733,0), (289676639,12629122856704,0), (290130239,29059548993829,1), 
  (290589120,167156135121683,0), (290810520,188866951248683,0), (290871000,177367944504458,1), (290913239,82943751866329,0), (291831239,31121945580079,1), (292121280,193457038550483,0), 
  (292231800,37743695615333,0), (292738320,209422170558308,1), (294545279,46058279968054,1), (295238520,146669662364933,1), (295597919,145440479234404,0), (295692120,179530514639183,0), 
  (295974000,189742324021958,1), (296480639,20878709201704,1), (297224280,205831418067983,0), (298319519,5816230345279,0), (298967879,146703233377054,1), (299265480,115498447590233,1), 
  (299315520,209490917111183,0), (299376000,197991910366958,0), (300336239,41433928511329,0), (304197120,200154480501683,0), (304368480,127872827107733,1), (304751279,58432659485554,1), 
  (305315039,68644468868329,0), (305729280,226455383930483,0), (306346320,4213710226433,0), (306686639,33253088719204,0), (306824519,16128213276529,0), (307820520,230114882973683,0), 
  (307923239,103567717728829,1), (308846520,179668007744933,0), (309300120,212528860019183,1), (309471480,140247206625233,0), (309624239,105630114315079,1), (309748320,12463296571433,0), 
  (312248520,187917594089933,0), (312873480,148496792970233,1), (313256279,68744642416804,1), (314234280,8872544081108,0), (314276879,165264802653304,1), (314308919,168126841683154,0), 
  (314344800,91366006857833,1), (315191639,43565071650454,1), (315329519,26440196207779,0), (316325520,12532043124308,1), (316892639,45627468236704,1), (317030519,28502592794029,1), 
  (317346239,62057894373829,0), (317805120,233152825881683,0), (317976480,160871172487733,1), (318087000,5157829552583,0), (319447800,103740386375333,1), (319954320,37212055606433,0), 
  (321489000,13407415897583,1), (322325039,89268434730829,0), (322454520,212666353124933,0), (322781879,175576785584554,1), (322849800,111989972720333,1), (323356320,45461641951433,1), 
  (323696639,53877054581704,0), (323834519,36752179139029,0), (324026039,91330831317079,0), (325397639,55939451167954,0), (325851239,72369877305079,0), (326310120,15569986032308,1), 
  (326531520,37280802159308,1), (326592000,25781795415083,1), (330266279,89368608279304,1), (330959520,233290318987433,1), (331318919,188750807545654,1), (331584480,193869517867733,1), 
  (331695000,38156174932583,0), (331967279,91431004865554,0), (332531039,101642814248329,0), (332987879,187951165102054,1), (334986480,202119104212733,0), (335139239,136566063108829,1), 
  (336457800,144988318100333,1), (336964320,78459987331433,1), (340089480,214493483730233,0), (340472279,101742987796804,1), (341036039,111954797179579,0), (341492879,198263148033304,0), 
  (341524919,201125187063154,1), (342067320,90834366848933,0), (342407639,76563417030454,1), (343193879,200325544619554,1), (343644239,146878046040079,0), (344246519,61500938174029,1), 
  (345021120,60942710929808,1), (345345239,148940442626329,0), (345469320,99083953193933,1), (348644520,90903113401808,1), (350029919,211437169994404,1), (350065800,177986663480333,0), 
  (351050519,69750524519029,0), (352046520,99152699746808,0), (352613639,88937796547954,1), (353067239,105368222685079,1), (353526120,81566676792308,1), (353808000,91778486175083,1), 
  (357149520,111527079264308,0), (357210000,100028072520083,0), (358175520,61080204035558,1), (358502879,218887113895804,1), (358534919,221749152925654,1), (358570800,198610629342833,1), 
  (359077320,132082298573933,1), (359555519,80062507450279,1), (362355239,169564408488829,1), (363673800,210985008860333,0), (364056239,171626805075079,0), (365654520,132151045126808,0), 
  (365987279,132678936590554,1), (366680520,81704169898058,0), (367039919,232061135856904,1), (367134120,114565022172308,1), (367305480,42283368778358,0), (367688279,134741333176804,0), 
  (368252039,144953142559579,0), (368666280,140865925601108,1), (368708879,231261493413304,0), (369623639,109561762410454,1), (369761519,92436886967779,0), (370707480,50532955123358,1), 
  (370860239,179876391420079,0), (372685320,165080643953933,0), (374492279,142990919521804,1), (375185520,102328135760558,0), (377213879,3366670632679,0), (377281800,5776548528458,0), 
  (377788320,177455023471433,1), (378128639,119873745341704,0), (379967519,104811266485279,1), (380288520,114702515278058,1), (381024000,157775176935083,1), (384049919,14478296007529,1), 
  (384315480,83531300503358,0), (384365520,177523770024308,0), (385262039,165577108422079,0), (385676280,182113857326108,0), (385718879,13678653563929,0), (386293320,198078989333933,1), 
  (388472519,115123249416529,0), (388788239,148678550996329,1), (389418480,95905680020858,1), (390779280,194488236843608,0), (392870520,198147735886808,1), (392931000,186648729142583,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1370952240917606, [
  (13199879,1035359670124453,1), (21908880,142093858966406,1), (22602359,442153522114978,0), (27556200,1716197429455856,1), (30618000,1278144394536356,1), (36197399,2010502024035178,1), 
  (40973159,1271855668763353,0), (52040999,400713100041928,0), (64774199,1395495362015428,0), (74435879,942551823743203,0), (84943080,2081276980592156,0), (97433399,1917694177653928,1), 
  (102134520,1844953830429056,0), (102209159,1179047822382103,1), (111721680,870326093571281,1), (120505320,1360496872318931,1), (126010199,1302687515634178,0), (132752520,1752145984047806,0), 
  (138733679,630717459902203,0), (146179080,1895661287829656,1), (153090000,906913009011356,0), (158669399,1824886331272678,0), (178595399,1352302884937678,1), (187246199,1209879669252928,1), 
  (190307880,1775511955276406,0), (199969679,537909613520953,0), (203332680,1579495891157531,1), (214326000,721297316248856,0), (219905399,1732078484891428,1), (224606520,1473722444904056,0), 
  (226573200,1112946427977731,0), (227668320,1035669409984556,0), (236928359,117326059780603,1), (239831399,1259495038556428,1), (239990159,2042160793727728,1), (248482199,1117071822871678,1), 
  (257191200,1020138581596481,1), (261205679,445101767139703,0), (263791199,21939235572928,1), (264568680,1393880198395031,0), (276514679,1493830431247828,1), (281141399,1639270638510178,1), 
  (287809200,927330735215231,1), (295186680,1301072352013781,1), (298164359,24518213399353,1), (310738680,267075092093156,1), (312293999,1078210378625053,0), (312779880,1404280569751406,1), 
  (316376399,71554604876428,0), (318427200,834522888833981,0), (319379879,571320438218203,0), (321489000,396469853914481,1), (325804680,1208264505632531,1), (334688879,1620049102326328,0), 
  (341356680,174267245711906,1), (342377399,1546462792128928,1), (343397880,1311472723370156,1), (345196080,1292410286351531,0), (352107000,303662007533231,1), (362462159,1856545100965228,0), 
  (371974680,81459399330656,0), (375814080,1199602439970281,1), (420636359,1982763772043728,1), (437050080,1013986747207781,1), (441851879,385704745455703,0), (454241520,777663597044681,0), 
  (463585680,790629196916906,1), (474579000,2076291873415106,1), (484859520,684855750663431,1), (508735199,1794569101454803,0), (511796880,801029568273281,0), (515477520,592047904282181,0), 
  (518396879,1341625563182578,0), (521458679,1122599045722828,1), (524044199,699436514156053,0), (535815000,1890676180652606,0), (548062200,138464040974606,0), (569971199,1701761255073553,1), 
  (570991680,1622069649259406,0), (572546999,1755707657208178,1), (573032880,615413875510781,0), (576713520,406432211519681,1), (585280199,606628667774803,0), (598003679,2078519863449703,0), 
  (604344359,1704340232899978,0), (622715159,390181128141478,1), (633782999,1662899810826928,1), (637865399,656244037078303,1), (639916200,2003901753237731,0), (640868879,1156009870420078,0), 
  (641011320,1926624735244556,1), (656177879,60877283121328,0), (659239679,1985712017068453,0), (662845680,1343646110115656,0), (666685080,317927899348406,0), (670534200,1911093906856481,1), 
  (673596000,1473040871936981,1), (679175399,1036019637032053,1), (695018999,1570091964445678,1), (702104879,1063202024038828,0), (702247320,1741009042482056,1), (707752199,421012975012303,1), 
  (717413879,2111930688146953,1), (720475679,1892904170687203,0), (732865320,1648201196100806,0), (734832000,1287425179174481,1), (742125359,423591952838728,1), (754699680,1065222570971906,0), 
  (758539080,39504360204656,0), (760337399,470628344315803,1), (763340879,970394177657578,1), (765450000,1194617332793231,1), (771563999,382151530765678,1), (775730520,1947042461448431,0), 
  (781711679,1800096324305953,1), (785074680,1960008061320656,1), (801647399,850403944269553,0), (806423159,111757588997728,1), (826686000,1009001640030731,1), (833285880,1970408432677031,1), 
  (836882399,1426549162042678,1), (836966520,1761426768685931,0), (838933200,1400650751759606,1), (846310680,1774392368558156,0), (857304000,916193793649481,0), (863903880,1877600586295781,1), 
  (864597359,237976260076228,1), (867584520,1668618922304681,1), (870646320,1230565887385181,1), (882809399,285012651553303,1), (891460199,142589435868553,1), (894035999,196535838003178,1), 
  (898202520,1575811075923431,0), (904183679,1614480631543453,0), (923098680,554779415875031,0), (925139880,1691984893533281,0), (925833359,145168413694978,0), (938164680,1495968829414406,1), 
  (953716680,461971569493781,1), (955271999,103727991621928,0), (961405200,1029419366234606,0), (962357879,1740699302621953,0), (962500320,952142348241431,0), (964467000,591366331315106,0), 
  (968005199,1098510253595428,0), (968782680,1403160983033156,0), (980728679,426540197863453,0), (984334680,369163723112531,0), (988174080,1487306763752156,0), (993118320,859334501860181,0), 
  (1005440159,882062713962103,1), (1014952680,276355876731281,1), (1018792080,1394498917370906,1), (1023736320,766526655478931,0), (1029241199,1005702407214178,0), (1041964679,333732351482203,1), 
  (1045570680,183548030350031,1), (1049410080,1301691070989656,0), (1063614359,1008281385040603,0), (1066676159,789254867580853,0), (1076188680,90740183968781,0), (1080028080,1208883224608406,0), 
  (1081826399,1055317776517678,0), (1084829879,1555083609859453,0), (1084972320,580910962716431,1), (1097219520,972560074445306,0), (1103200679,240924505100953,0), (1110646080,1116075378227156,0), 
  (1127912159,696447021199603,0), (1143221159,1745175685307728,1), (1148175000,34519253027606,1), (1151713199,820086714451678,1), (1154774880,995926045673906,1), (1158371399,2011238594244553,1), 
  (1158455520,786944381682806,1), (1164436679,148116658719703,0), (1167022199,1868815378559803,0), (1167799680,799909981555031,0), (1186086359,822665692278103,1), (1191040200,333360518375231,0), 
  (1192135320,256083500382056,0), (1201395359,1871394356386228,0), (1204298399,869702083755178,0), (1215524999,781225270205053,0), (1221658200,240552671993981,1), (1222753320,163275654000806,0), 
  (1228258199,1776007532178553,0), (1229035680,614294288792531,1), (1244587680,1724158280278781,1), (1245608399,1249477683708928,1), (1252276200,147744825612731,0), (1260917399,154345096410178,0), 
  (1277246880,624694660148906,0), (1282894200,54936979231481,1), (1283846879,181527483416953,0), (1283989320,2121521212645181,0), (1290271680,428678596030031,1), (1305823680,1538542587516281,0), 
  (1307864880,531886813767656,0), (1314607320,2028713366263931,1), (1342079399,1732815055100803,1), (1345225320,1935905519882681,0), (1350730199,1590391839416053,0), (1360391879,1137448301143828,0), 
  (1370899080,327208683986531,1), (1375843320,1843097673501431,1), (1383389399,2112590655054553,0), (1385103359,1592970817242478,0), (1388165159,1373944299782728,0), (1401517080,234400837605281,0), 
  (1403315399,1640007208719553,0), (1406461320,1750289827120181,0), (1408428000,1389513810193856,0), (1411966199,1497583993034803,1), (1424689679,825613937302828,0), (1428052680,11043287314406,1), 
  (1432135080,141592991224031,0), (1444625399,2019782808673303,0), (1446339359,1500162970861228,0), (1464710159,186003866102728,1), (1469664000,1203898117431356,1), (1473202199,1404776146653553,1), 
  (1479944520,1956323246086556,0), (1481911200,1595547229160231,1), (1482863879,951832608381328,0), (1488511199,309643559354803,0), (1500282000,1111090271050106,1), (1505861399,1926974962292053,1), 
  (1506881880,2072497063696406,1), (1507575359,1407355124479978,1), (1510562520,1863515399705306,1), (1513624320,1425462364785806,1), (1519906680,1876480999577531,1), (1534438199,1311968300272303,1), 
  (1535458680,842483739656906,1), (1537013999,1365914702406928,1), (1537499880,1979689217315156,0), (1541180520,1770707553324056,1), (1544099879,859024762000078,0), (1544242320,1332654518404556,0), 
  (1549747199,216835712973553,0), (1550524680,1783673153196281,1), (1562470679,1688726908648453,0), (1573765200,1317123690016481,1), (1584120359,219414690799978,1), (1596694680,656868046894406,0), 
  (1598735880,1794073524552656,1), (1602332399,266451082277053,1), (1604383200,1224315843635231,1), (1627312680,564060200513156,1), (1628333399,1741359269529553,1), (1630047359,1221739431717478,1), 
  (1636096320,1054230979260806,1), (1638063000,693454962334481,0), (1648418159,2051441578365853,0), (1657930680,471252354131906,1), (1659485999,1180299009644428,1), (1666571879,673409069237578,0), 
  (1666714320,961423132879556,1), (1681880879,1722137733345703,0), (1692388080,1496587548390281,0), (1697332320,868615286498306,0), (1709579520,1260264398227181,0), (1719166680,285636661369406,1), 
  (1724804399,80835389514553,0), (1727807879,580601222856328,1), (1746178679,1410303369504703,1), (1749541680,1180422151718156,0), (1767134880,1283630369455781,1), (1767828359,2084852403063103,0), 
  (1770890159,1865825885603353,0), (1786199159,770693298304603,1), (1797752880,1190822523074531,0), (1801349399,1036756207241428,1), (1801433520,981840859083431,0), (1803400200,621064842157106,0), 
  (1807414679,1317495523123453,0), (1834018200,528256995775856,1), (1835113320,450979977782681,1), (1841395680,901998612574406,0), (1844373359,896911969383103,0), (1847435159,677885451923353,0), 
  (1855927199,1896657732474178,0), (1856947680,2011862604060656,0), (1858502999,1950604134608803,1), (1862669520,796225166320931,1), (1864636200,435449149394606,0), (1865588879,1443714194201953,0), 
  (1865731320,358172131401431,0), (1871236199,801525145175428,0), (1872013680,809190766193156,1), (1883959679,129555089443453,1), (1887565680,1919054757679406,0), (1895254200,342641303013356,1), 
  (1902631680,716382919811906,1), (1903895399,1323723960813928,1), (1905609359,804104123001853,1), (1919738999,1857796288227553,0), (1926967320,172556438638931,1), (1928934000,1955641673119481,1), 
  (1933249680,623575073430656,0), (1942133879,255773760521953,1), (1945195679,36747243062203,0), (1948801680,1733439064916906,0), (1949822399,182187450324553,0), (1950842880,726783291168281,1), 
  (1965131399,1230916114432678,1), (1979419680,1640631218535656,1), (1985057399,758332668097678,0), (1988060879,1258098501439453,0), (1988203320,2130801997283306,1), (2006431679,2087800648087828,0), 
  (2010037680,1547823372154406,1), (2013877080,522105161387156,1), (2018821320,2037994150902056,0), (2020788000,1677218133975731,1), (2028081359,618488430239353,1), (2031143159,399461912779603,0), 
  (2044495080,429297315005906,0), (2046293399,665524821716428,0), (2049296879,1165290655058203,0), (2049439320,1945186304520806,1), (2057519999,577048008166303,0), (2082024000,1491602441213231,1), 
  (2087603399,1045300421670178,1), (2089317359,525680583858103,1), (2107529399,572716975335178,0), (2112642000,1398794594831981,1), (2116180199,430293759650428,0), (2118755999,484240161785053,1), 
  (2122922520,7358472080306,0), (2128903679,1902184955325328,1), (2143260000,1305986748450731,0), (2148839399,952492575288928,0), (2150553359,432872737476853,0), (2156602320,1620358842186431,1), 
  (2162884680,2071377476978156,0), (2165862359,1481601401584978,1), (2168765399,479909128953928,0), (2177416199,337485913269178,0), (2186125200,1604828013798356,0), (2187220320,1527550995805181,0), 
  (2190139679,1809377108944078,1), (2193502680,1978569630596906,0), (2205448679,714244521645328,0), (2210075399,859684728907678,0), (2211789359,340064891095603,1), (2216743200,1512020167417106,0), 
  (2227098359,1388793555203728,1), (2241227999,298624469022553,0), (2245310399,1435829946680803,1), (2248456320,1341935303042681,1), (2254738680,1792953937834406,0), (2266684679,621436675264078,1), 
  (2270290680,758956677913781,0), (2272331880,1896162155572031,1), (2273025359,247257044714353,0), (2274130080,1877099718553406,0), (2291396159,1076959191362728,0), (2300908680,666148831532531,1), 
  (2309549879,1842787933641328,1), (2324858879,747655346342578,1), (2327920679,528628828882828,1), (2335366080,1691484025790906,0), (2340310320,1063511763898931,1), (2347856399,1722797700253303,1), 
  (2349570359,1203177862441228,0), (2352557520,1455160875627806,1), (2362144680,480533138770031,0), (2367782399,1250214253918303,1), (2379008999,1161737440368178,0), (2383175520,1362353029246556,0), 
  (2389156679,435820982501578,1), (2392519680,1375318629118781,1), (2396602080,1505868333028406,1), (2403513000,517120054210106,0), (2409092399,1629989853872053,0), (2410112880,1478526846856406,0), 
  (2410806359,1110370016059978,1), (2429018399,1157406407537053,1), (2446378200,815961319557731,0), (2453755680,1189702936356281,1), (2470328399,1537182007490803,0), (2471348880,1292911154093906,0), 
  (2487351359,2066290833786853,0), (2490254399,1064598561155803,1), (2490413159,1847264316327103,1), (2498905199,922175345471053,1), (2501480999,976121747605678,1), (2501966880,1200103307712656,1), 
  (2505647520,991121643721556,1), (2514214199,1970904009579178,0), (2514991680,1004087243593781,0), (2530543680,2113951235080031,0), (2533278359,924754323297478,0), (2538232200,537537780413981,1), 
  (2545609680,911279397212531,0), (2548587359,1973482987405603,0), (2551649159,1754456469945853,0), (2561161680,2021143388698781,0), (2563202880,1014487614950156,0), (2568850200,444729934032731,1), 
  (2569802879,376423960817578,1), (2569945320,367452916039556,0), (2576227680,818471550831281,1), (2588173679,1206126107465953,0), (2591779680,1928335542317531,1), (2593820880,921679768568906,1), 
  (2594514359,831946476916228,1), (2595619080,902617331550281,1), (2599468200,351922087651481,0), (2602530000,2057730304138856,1), (2612885159,1661648623564603,0), (2622397680,1835527695936281,1), 
  (2623952999,790506054843178,0), (2628035399,1927711532501428,1), (2631181320,181837223277056,1), (2636686199,1785288316816678,1), (2649409679,1113318261084703,1), (2653015680,1742719849555031,1), 
  (2687473080,624193792406531,1), (2689271399,1834903686120178,1), (2692274879,190808268055078,1), (2694384000,1779306764995106,0), (2700497999,1746426872570053,0), (2710645679,1020510414703453,1), 
  (2718091080,531385946025281,0), (2730581399,70818034667053,0), (2732295359,1695059448261853,1), (2735357159,1476032930802103,0), (2750666159,380900343503353,0), (2755620000,1593691072232606,0), 
  (2762219880,411236613472031,0), (2765816399,646963252440178,1), (2765900520,202254949480931,1), (2767867200,1985340183961481,0), (2771881679,927702568322203,0), (2774467199,504540036755428,1), 
  (2775244680,215220549353156,1), (2786238000,1500883225851356,0), (2791817399,2121871439692678,1), (2793531359,1602251601880603,1), (2796518520,109447103099681,0), (2798485200,1892532337580231,0), 
  (2808840359,507119014581853,0), (2811743399,1649287993357678,0), (2811902159,288092497122103,0), (2823455880,225620920709531,1), (2829103200,1799724491198981,0), (2830055879,1053921239400703,1), 
  (2830198320,1722447473205806,1), (2854073880,132813074328281,0), (2854767359,1509443755499353,1), (2859721200,1706916644817731,0), (2868362399,933931006012678,1), (2870076359,414311168200603,0), 
  (2884205999,1468003333426303,1), (2884691880,40005227947031,1), (2896939199,318924343992928,0), (2906600879,2009842057127578,1), (2914289399,1936255746930178,0), (2915309880,2091058632972656,1), 
  (2920957200,1521300952055231,1), (2922052320,1444023934062056,0), (2924019000,1083247917135731,1), (2952527879,868305546638203,1), (2958175199,226116497611678,1), (2970898679,1698007693286578,1), 
  (2992548359,228695475438103,1), (3008962080,1793572656810281,1), (3013763879,775497700256953,1), (3021986999,187255053365053,1), (3032134679,1605199846905328,0), (3035497680,1570215106519406,1), 
  (3046491000,712016531610731,1), (3052070399,655507466868928,1), (3053090880,1673423324257031,0), (3056771520,1464441660265931,1), (3056846159,2060722363003978,1), (3080647199,40500804849178,1), 
  (3083708880,1580615477875781,0), (3087305399,1231652684642053,1), (3090308879,1731418517983828,1), (3107727000,526400838848231,1), (3121069320,840772932583931,0), (3130329359,1091808446783728,0), 
  (3133391159,872781929323978,1), (3141883199,2091554209874803,0), (3144944880,1394999785113281,0), (3148625520,1186018121122181,0), (3151544879,1638610671602578,1), (3151687320,747965086202681,1), 
  (3157192199,996421622576053,1), (3157969680,1198983720994406,1), (3181210200,732434257814606,1), (3191565359,999000600402478,0), (3205694999,2052692765628178,1), (3209777399,1046036991879553,0), 
  (3212780879,1545802825221328,1), (3212923320,562349393440181,1), (3214890000,201573376513856,1), (3218428199,903613776194803,0), (3219205680,1013368028231906,0), (3231151679,231643720462828,1), 
  (3235778399,377083927725178,1), (3236798880,1116576245969531,1), (3237492359,2001325341319978,1), (3238597080,1097513808950906,0), (3243541320,469541547058931,0), (3251087399,1425812591833303,1), 
  (3255863159,687166236561478,1), (3266930999,1959884919246928,1), (3274016879,1452994978840078,0), (3289325879,357862391541328,1), (3295993680,1937616326955656,1), (3299833080,911898116188406,0), 
  (3304777320,283925854296431,1), (3306744000,2067011088776981,0), (3312323399,1333004745452053,0), (3314037359,813384907639978,1), (3317024520,675574966025306,0), (3317099159,594358390180228,0), 
  (3330451080,819090269807156,0), (3332249399,860421299117053,0), (3335395320,191118007915181,0), (3337362000,1974203242395731,0), (3340900199,717998083432303,0), (3343475999,771944485566928,1), 
  (3367980000,1881395396014481,1), (3373559399,1240196899070803,0), (3374579880,698940937253906,0), (3378335159,501550543798978,0), (3393485399,767613452735803,1), (3398598000,1788587549633231,0), 
  (3404711999,679136639185678,0), (3405197880,606133090872656,0), (3408794399,1816342116843928,0), (3410845200,36375409955231,0), (3414859679,2097081432725953,1), (3418222680,410117026753781,0), 
  (3434795399,1147389052689553,1), (3436509359,627769214877478,0), (3439496520,304343580500306,0), (3441463200,2087428814980856,1), (3442558320,2010151796987681,1), (3451818359,1676497878985603,1), 
  (3454721399,674805606354553,1), (3465947999,586328792804428,0), (3466433880,420517398110156,0), (3472081200,1994620968599606,0), (3473176320,1917343950606431,0), (3476095679,2004273586344703,1), 
  (3478681199,1581111054777928,0), (3479458680,224501333991281,1), (3491404679,909140999045953,0), (3496031399,1054581206308303,1), (3497051880,327709551728906,0), (3497745359,534961368496228,1), 
  (3527183999,493520946423178,0), (3527669880,234901705347656,0), (3531266399,1630726424081428,0), (3533317200,1809005275837106,1), (3534412320,1731728257843931,0), (3536379000,1370952240917606,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (13199879,2100988728175838,1), (43817879,2008180881794588,0), (46947719,1112564540249663,1), (51807719,2118719446255913,1), (77565719,1019756693868413,1), (80559479,1468039215855713,1), 
  (101114039,406627794835763,0), (104878919,1100308011965663,1), (138801719,834141001105913,0), (143661719,1840295907112163,1), (162350039,221012102073263,0), (166114919,914692319203163,0), 
  (166289879,1636949496269588,1), (168473639,1917539533922513,1), (169419719,741333154724663,0), (172413479,1189615676711963,0), (174279719,1747488060730913,1), (192968039,128204255692013,0), 
  (200037719,648525308343413,0), (203031479,1096807830330713,0), (204897719,1654680214349663,0), (226573319,139319591198288,0), (227350919,729076626440663,0), (227525879,1451333803507088,0), 
  (235515719,1561872367968413,0), (330749039,1854430198383263,0), (334688879,1126506341172713,1), (364354319,1865545533889538,0), (365306879,1033698494791463,0), (398108639,1221480686063138,1), 
  (402048479,493556828852588,0), (422603039,1576006659239513,1), (425590319,1679929841127038,1), (426367919,125825624962538,1), (428726639,1128672839681888,0), (432666479,400748982471338,0), 
  (453221039,1483198812858263,0), (456208319,1587121994745788,0), (460290719,2003519865509663,1), (463284479,307941136090088,1), (465150719,865813520109038,0), (483839039,1390390966477013,0), 
  (487778879,662467109266463,0), (490908719,1910712019128413,1), (493902479,215133289708838,0), (495768719,773005673727788,0), (517444319,1401506301983288,0), (518221919,1991263337225663,1), 
  (545075039,1204775273714513,0), (548062319,1308698455602038,0), (548839919,1898455490844413,0), (549014879,476851416503963,1), (551198639,757441454156888,0), (552144719,1725096326365913,1), 
  (557004719,587389980965288,0), (652238039,879947811380138,0), (682856039,787139964998888,0), (686795879,59216107788338,1), (694785719,169754672249663,0), (716461319,798255300505163,0), 
  (720543719,1214653171269038,0), (744092039,601524272236388,0), (748031879,2017461666432713,1), (751161719,1121845324887788,0), (756021719,2128000230894038,0), (774710039,508716425855138,0), 
  (777697319,612639607742663,0), (778649879,1924653820051463,1), (781779719,1029037478506538,1), (784773479,1477320000493838,1), (805328039,415908579473888,1), (808315319,519831761361413,0), 
  (811451639,2112436011323138,0), (812397719,936229632125288,1), (815391479,1384512154112588,1), (817257719,1942384538131538,1), (835946039,323100733092638,1), (838933319,427023914980163,1), 
  (839710919,1016780950222538,1), (839885879,1739038127288963,1), (842069639,2019628164941888,1), (843015719,843421785744038,0), (847875719,1849576691750288,1), (866564039,230292886711388,0), 
  (869551319,334216068598913,1), (870503879,1646230280907713,0), (878493719,1756768845369038,0), (973727039,2049326675783888,0), (977666879,1321402818573338,0), (1004345039,1956518829402638,1), 
  (1007332319,2060442011290163,0), (1037950319,1967634164908913,0), (1045026479,688453306253213,1), (1069345919,320722102363163,1), (1077510719,1153517843890913,0), (1096199039,1678095290258888,0), 
  (1099186319,1782018472146413,0), (1102322639,1230761470701263,1), (1126817039,1585287443877638,0), (1130581919,135106409600663,0), (1136880479,410029767109463,0), (1157435039,1492479597496388,1), 
  (1161199919,42298563219413,0), (1161374879,764555740285838,0), (1167498479,317221920728213,1), (1191040319,1503594933002663,0), (1194176639,952337931557513,0), (1198116479,224414074346963,0), 
  (1295216039,1074844288780763,1), (1325834039,982036442399513,0), (1328821319,1085959624287038,1), (1337763719,364651149650288,0), (1359439319,993151777905788,1), (1362575639,441894776460638,1), 
  (1366515479,1857832170656963,0), (1387070039,796420749637013,0), (1397133479,1765024324275713,1), (1420675319,807536085143288,1), (1421627879,2119550297452088,1), (1427751479,1672216477894463,1), 
  (1448306039,610805056874513,0), (1451293319,714728238762038,1), (1452070919,1304485274004413,0), (1458369479,1579408631513213,1), (1460235719,2137281015532163,0), (1478924039,517997210493263,0), 
  (1481911319,621920392380788,0), (1482863879,1933934604689588,1), (1485047639,70663390935638,0), (1485993719,1038318263144663,1), (1509542039,425189364112013,0), (1512529319,529112545999538,0), 
  (1513306919,1118869581241913,1), (1513481879,1841126758308338,1), (1519605479,1393792938750713,1), (1521471719,1951665322769663,0), (1616705039,100361901777638,0), (1647323039,7554055396388,0), 
  (1651262879,1423491449592713,0), (1680928319,18669390902663,1), (1684064639,1611273640864388,1), (1708559039,1965799614040763,0), (1712323919,515618579763788,1), (1714682639,1518465794483138,1), 
  (1720488719,1348414321291538,1), (1742941919,422810733382538,1), (1779858479,604926244510088,1), (1781724719,1162798628529038,1), (1800413039,1687376074897013,1), (1803400319,1791299256784538,1), 
  (1804177919,237195040620038,0), (1806536639,1240042255339388,0), (1834018319,1698491410403288,0), (1838100719,2114889281167163,0), (1942133879,541816908970838,0), (2002417319,1188048255306413,1), 
  (2009493479,2052728648057588,1), (2030048039,991317227037638,0), (2033812919,1684997444167538,1), (2033987879,263393369827088,0), (2036171639,543983407480013,1), (2037117719,1511638279689038,0), 
  (2040111479,1959920801676338,1), (2041977719,373931934288413,1), (2063653319,1002432562543913,0), (2066789639,451175561098763,1), (2067735719,1418830433307788,0), (2070729479,1867112955295088,0), 
  (2091284039,805701534275138,0), (2095223879,77777677064588,1), (2097407639,358367714717513,1), (2098353719,1326022586926538,1), (2103213719,188316241525913,1), (2125666919,1406573905023788,1), 
  (2125841879,2128831082090213,1), (2131965479,1681497262532588,1), (2133831719,95508395144663,1), (2156459879,2036023235708963,0), (2158643639,172752021955013,1), (2162583479,1588689416151338,1), 
  (2164449719,2700548763413,1), (2290301039,202450532797013,1), (2297370719,722771585448413,0), (2302230719,1728926491454663,1), (2323906319,213565868303288,0), (2354524319,120758021922038,1), 
  (2355301919,710515057164413,0), (2357660639,1713362271883763,1), (2361600479,985438414673213,0), (2382155039,2067888245060138,1), (2385919919,617707210783163,1), (2389224719,444348046304663,1), 
  (2392218479,892630568291963,1), (2415760319,2079003580566413,1), (2416537919,524899364401913,1), (2416712879,1247156541468338,1), (2418896639,1527746579121263,0), (2422836479,799822721910713,1), 
  (2447155919,432091518020663,1), (2449514639,1434938732740013,1), (2453454479,707014875529463,1), (2477773919,339283671639413,1), (2480132639,1342130886358763,0), (2481078719,165924507160913,0), 
  (2581172039,1464637243582013,1), (2611790039,1371829397200763,0), (2615729879,643905539990213,1), (2623719719,754444104451538,0), (2645395319,1382944732707038,1), (2649477719,1799342603470913,0), 
  (2673026039,1186213704438263,1), (2679149639,738879884880638,0), (2680095719,1706534757089663,1), (2683089479,10956027670088,1), (2684955719,568828411689038,0), (2703644039,1093405858057013,0), 
  (2707583879,365482000846463,0), (2710713719,1613726910708413,0), (2738026919,1694278228805663,1), (2740385639,553264192118138,0), (2741331719,1520919064327163,1), (2764880039,907790165294513,0), 
  (2767867319,1011713347182038,1), (2768644919,1601470382424413,0), (2768819879,179866308083963,0), (2771949719,1428111217945913,1), (2774943479,1876393739933213,0), (2776809719,290404872545288,0), 
  (2795498039,814982318913263,0), (2798485319,918905500800788,1), (2799262919,1508662536043163,1), (2799437879,87058461702713,0), (2802567719,1335303371564663,0), (2805561479,1783585893551963,1), 
  (2807427719,197597026164038,0), (2902661039,490154856578888,0), (2933279039,397347010197638,0), (2937218879,1813284404393963,0), (2970966719,824860216467788,0), (2973960479,1273142738455088,1), 
  (2994515039,211731317435138,0), (2997502319,315654499322663,1), (3006444719,1738207276092788,0), (3028120319,222846652941413,1), (3032202719,639244523705288,1), (3059515919,719795841802538,1), 
  (3059690879,1442053018868963,1), (3061874639,1722643056521888,0), (3067680719,1552591583330288,0), (3089356319,37230960178913,0), (3092492639,1629835210140638,1), (3096432479,901911352930088,1), 
  (3116987039,1984361183317013,0), (3120926879,1256437326106463,0), (3123110639,1537027363759388,1), (3128916719,1366975890567788,1), (3224150039,1659533720982638,1), (3228089879,931609863772088,0), 
  (3257755319,1670649056488913,1), (3261837719,2087046927252788,1), (3266697719,949340581852163,1), (3288373319,1577841210107663,1), (3291509639,1026584208662513,1), (3319943879,653186324628338,0), 
  (3323073719,1901431234490288,0), (3326067479,205852505070713,0), (3350561879,560378478247088,0), (3353691719,1808623388109038,1), (3356685479,113044658689463,0), (3358551719,670917042708413,1), 
  (3381004919,1889174706206288,1), (3381179879,467570631865838,1), (3383363639,748160669518763,0), (3384309719,1715815541727788,1), (3387303479,20236812308213,1), (3389169719,578109196327163,1), 
  (3411622919,1796366859825038,1), (3411797879,374762785484588,0), (3417921479,2071290217333838,1), (3441463319,1113801978201413,0), (3444599639,562544976756263,1), (3445545719,1530199848965288,1), 
  (3536379000,1,1)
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

private def list22_0 : List ℕ := [4074, 13524, 14490, 15990, 23940, 24864, 31208, 32370, 42840, 44340, 50108, 51270, 51324, 51998, 52290, 53214, 53790, 59558, 61740, 62664, 63240, 69930, 70170, 70224, 72690, 201308, 210758, 211974, 214440, 221130, 222390, 229658, 230874, 231840, 233340, 239108, 240030, 240324, 241290, 242214]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,0,90),(18,0,38),(8,0,36),(16,0,9),(19,0,3),(13,0,6),(3,0,86),(4,0,85),(9,0,18),(10,0,11),(20,0,3),(21,0,5),(11,0,27),(12,0,43),(17,0,8),(22,0,22),(23,0,1),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,135,152),(18,141,278),(8,43,154),(16,468,19),(19,186,201),(13,64,87),(3,256,127),(4,325,199),(9,420,453),(10,226,263),(20,14,32),(21,6,18),(11,61,174),(12,516,102),(17,226,247),(22,283,347),(23,5,10),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,50,31),(18,233,391),(8,407,46),(16,322,359),(19,77,94),(14,0,44),(3,124,403),(4,105,403),(9,388,429),(10,129,169),(20,328,348),(21,385,403),(11,74,199),(12,391,523),(17,306,327),(22,255,326),(23,284,296),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,137,82),(18,143,307),(8,146,274),(16,174,215),(19,479,492),(14,260,42),(3,215,137),(4,68,394),(9,35,72),(10,294,337),(20,226,249),(21,253,268),(11,76,212),(12,376,525),(17,194,219),(22,143,219),(23,268,274),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,21,90),(18,386,209),(8,450,163),(16,308,372),(19,258,284),(14,133,190),(3,359,19),(4,24,99),(9,315,380),(10,356,422),(20,347,371),(21,389,417),(11,134,347),(12,364,55),(17,532,34),(22,528,71),(23,293,307),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,70,90),(18,314,155),(8,282,478),(16,357,428),(19,498,522),(13,57,95),(3,146,237),(4,401,80),(9,39,104),(10,9,76),(20,363,382),(21,327,356),(11,467,137),(12,496,176),(17,378,420),(22,160,278),(23,224,243),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,69,53),(18,74,399),(8,433,204),(16,212,294),(19,286,317),(15,0,38),(5,0,84),(6,0,84),(9,276,357),(10,259,346),(20,483,514),(21,456,486),(11,255,534),(12,152,415),(17,422,468),(22,28,179),(23,91,107),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,132,143),(18,401,312),(8,109,364),(16,272,369),(19,254,288),(14,161,233),(3,232,65),(4,118,361),(9,296,379),(10,357,443),(20,364,400),(21,372,405),(11,115,404),(12,165,446),(17,357,404),(22,480,57),(23,358,371),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,131,46),(18,256,282),(8,45,378),(16,276,403),(19,26,78),(14,104,210),(3,29,81),(4,277,316),(9,169,288),(10,323,435),(20,375,422),(21,400,440),(11,258,106),(12,322,169),(17,438,506),(22,517,152),(23,304,325),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,54,97),(18,167,202),(8,261,128),(16,137,244),(19,431,482),(14,97,207),(3,143,213),(4,231,311),(9,298,418),(10,480,110),(20,276,315),(21,264,309),(11,260,116),(12,311,171),(17,315,380),(22,405,48),(23,280,309),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,12,8),(18,368,49),(8,29,425),(16,187,321),(19,57,110),(15,128,50),(5,30,107),(6,91,12),(9,128,260),(10,221,360),(20,510,6),(21,467,517),(11,367,277),(12,103,3),(17,322,395),(22,15,254),(23,101,127),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,77,97),(18,270,384),(8,190,111),(16,246,397),(19,22,82),(14,137,253),(3,311,136),(4,362,169),(9,146,286),(10,324,459),(20,394,451),(21,381,429),(11,226,150),(12,116,41),(17,267,339),(22,464,130),(23,364,389),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,24,62),(18,308,7),(8,195,120),(16,421,69),(19,315,370),(13,38,110),(3,5,235),(4,3,222),(9,120,259),(10,157,297),(20,71,124),(21,23,73),(11,305,213),(12,417,342),(17,37,108),(22,259,498),(23,21,51),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,139,53),(18,398,103),(8,231,165),(16,88,225),(19,213,268),(15,56,124),(5,50,135),(6,143,80),(9,306,445),(10,271,412),(20,289,339),(21,251,302),(11,171,98),(12,98,21),(17,261,333),(22,187,425),(23,331,359),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,103,106),(18,412,116),(8,79,11),(16,262,413),(19,214,269),(14,221,86),(3,278,121),(4,189,20),(9,93,241),(10,61,196),(20,387,446),(21,404,452),(11,321,240),(12,301,223),(17,120,203),(22,229,479),(23,308,334),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,151,106),(18,338,52),(8,388,331),(16,320,459),(19,458,507),(13,114,35),(3,60,316),(4,147,415),(9,303,443),(10,197,343),(20,409,466),(21,341,401),(11,105,24),(12,411,353),(17,510,50),(22,421,99),(23,244,267),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,25,159),(18,309,30),(8,297,241),(16,124,259),(19,30,95),(14,215,81),(3,376,244),(4,143,13),(9,225,367),(10,216,368),(20,285,337),(21,270,325),(11,322,259),(12,287,224),(17,540,81),(22,109,372),(23,291,320),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,150,68),(18,102,289),(8,69,60),(16,176,335),(19,241,300),(15,48,127),(5,121,115),(6,59,51),(9,56,216),(10,451,122),(20,527,33),(21,470,533),(11,444,431),(12,85,74),(17,6,95),(22,299,8),(23,105,137),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,75,3),(18,136,360),(8,119,129),(16,250,427),(19,386,446),(14,75,227),(3,129,147),(4,106,130),(9,25,188),(10,288,450),(20,406,472),(21,410,466),(11,372,387),(12,275,283),(17,340,432),(22,508,227),(23,313,346),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,122,3),(18,67,295),(8,430,447),(16,306,474),(19,63,129),(13,28,119),(3,303,349),(4,70,109),(9,236,394),(10,428,105),(20,424,486),(21,348,416),(11,161,173),(12,392,407),(17,191,281),(22,131,423),(23,249,277),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,164,53),(18,42,275),(8,327,349),(16,112,271),(19,217,285),(14,64,223),(3,219,270),(4,69,124),(9,152,317),(10,444,124),(20,300,365),(21,272,337),(11,373,407),(12,261,285),(17,225,312),(22,397,122),(23,295,327),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,74,31),(18,261,151),(8,341,411),(16,312,13),(19,273,346),(14,10,195),(3,329,118),(4,330,117),(9,156,340),(10,320,19),(20,198,268),(21,195,260),(11,403,487),(12,432,519),(17,426,529),(22,97,428),(23,356,388),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,20,53),(18,147,39),(8,268,336),(16,229,420),(19,381,452),(14,106,1),(3,393,178),(4,204,396),(9,480,185),(10,290,474),(20,429,496),(21,392,455),(11,351,445),(12,81,158),(17,172,271),(22,447,213),(23,375,415),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,133,16),(18,183,76),(8,269,342),(16,399,98),(19,90,169),(13,21,122),(3,92,284),(4,254,31),(9,461,164),(10,117,307),(20,104,170),(21,35,99),(11,428,512),(12,372,462),(17,482,45),(22,245,4),(23,28,65),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,134,113),(18,185,108),(8,361,464),(16,100,290),(19,387,464),(14,192,102),(3,54,292),(4,399,230),(9,75,266),(10,182,379),(20,314,384),(21,275,357),(11,450,10),(12,235,349),(17,446,12),(22,101,445),(23,301,339),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,63,143),(18,200,194),(8,150,303),(16,470,38),(19,8,229),(15,9,139),(5,123,118),(6,60,56),(9,409,460),(10,426,477),(20,182,383),(21,8,202),(11,266,453),(12,256,431),(17,98,393),(22,491,297),(23,181,281),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,34,38),(18,353,19),(8,186,408),(16,455,48),(19,195,406),(15,76,70),(5,71,127),(6,33,99),(9,335,417),(10,163,238),(20,199,416),(21,13,214),(11,328,44),(12,232,501),(17,317,93),(22,197,45),(23,186,297),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,45,90),(18,290,397),(8,347,103),(16,203,278),(19,437,87),(13,136,128),(3,108,300),(4,259,44),(9,330,412),(10,95,174),(20,313,536),(21,100,304),(11,256,524),(12,34,294),(17,32,342),(22,434,294),(23,97,204),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,47,22),(18,292,8),(8,449,228),(16,398,484),(19,172,389),(14,128,118),(3,61,310),(4,406,242),(9,430,31),(10,159,243),(20,537,197),(21,353,30),(11,269,18),(12,424,187),(17,534,311),(22,301,172),(23,374,482),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,122,3),(18,106,295),(8,463,296),(16,115,214),(19,228,453),(14,72,82),(3,177,156),(4,265,236),(9,432,54),(10,32,135),(20,435,101),(21,265,484),(11,281,102),(12,72,405),(17,205,525),(22,6,478),(23,433,553),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,96,31),(18,123,325),(8,278,113),(16,42,156),(19,505,181),(14,245,254),(3,214,216),(4,354,358),(9,235,336),(10,220,335),(20,98,319),(21,482,170),(11,329,154),(12,412,233),(17,332,128),(22,108,24),(23,394,510),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,144,159),(18,218,100),(8,265,162),(16,436,73),(19,527,211),(15,63,78),(5,99,147),(6,121,29),(9,189,314),(10,125,255),(20,225,467),(21,20,241),(11,463,332),(12,198,88),(17,227,27),(22,184,117),(23,196,317),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,156,46),(18,170,48),(8,421,328),(16,178,309),(19,223,459),(13,125,137),(3,187,358),(4,91,271),(9,180,309),(10,59,190),(20,342,29),(21,109,336),(11,368,270),(12,518,408),(17,476,273),(22,417,369),(23,106,225),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,70,90),(18,265,155),(8,312,229),(16,32,166),(19,118,366),(14,105,141),(3,48,245),(4,283,61),(9,158,294),(10,449,96),(20,111,343),(21,487,180),(11,395,299),(12,394,302),(17,20,361),(22,394,349),(23,400,519),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,157,143),(18,171,77),(8,44,452),(16,370,20),(19,509,198),(14,99,138),(3,152,367),(4,239,52),(9,285,423),(10,121,258),(20,8,245),(21,363,58),(11,399,314),(12,377,303),(17,440,249),(22,285,246),(23,382,498),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,116,53),(18,371,334),(8,299,273),(16,424,89),(19,146,391),(15,129,8),(5,37,13),(6,93,68),(9,113,263),(10,354,21),(20,242,487),(21,26,257),(11,514,492),(12,177,140),(17,449,262),(22,465,443),(23,200,326),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,67,120),(18,396,369),(8,58,33),(16,85,236),(19,554,259),(14,47,103),(3,264,212),(4,96,45),(9,290,439),(10,483,152),(20,460,143),(21,273,513),(11,413,384),(12,22,536),(17,104,463),(22,558,548),(23,448,9),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,126,106),(18,313,287),(8,461,445),(16,167,323),(19,392,74),(13,40,65),(3,17,388),(4,14,375),(9,108,262),(10,285,440),(20,357,53),(21,114,350),(11,446,422),(12,500,480),(17,158,513),(22,128,116),(23,112,239),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,41,152),(18,1,404),(8,348,338),(16,17,177),(19,297,534),(14,222,5),(3,290,272),(4,200,165),(9,80,246),(10,189,347),(20,125,369),(21,491,194),(11,464,456),(12,367,358),(17,242,61),(22,98,93),(23,407,530),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,87,152),(18,346,342),(8,182,181),(16,65,227),(19,532,231),(13,115,142),(3,74,67),(4,156,148),(9,293,447),(10,333,2),(20,136,380),(21,437,140),(11,233,227),(12,497,494),(17,90,454),(22,306,303),(23,341,468),(24,0,70),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [248558, 249480, 250448, 250740, 251664, 252240, 258008, 258930, 259170, 259224, 259898, 260190, 261690, 267458, 268380, 268674, 271140, 399758, 409208, 410130, 412890, 419580, 420548, 421764, 428108, 431214, 438480, 438774, 440664, 447008, 447930, 448170, 450114, 450690, 456458, 457380, 457674, 458348, 458640, 465908]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,86,113),(18,105,164),(8,332,377),(16,412,103),(19,322,4),(15,49,90),(5,124,21),(6,62,107),(9,43,220),(10,90,272),(20,257,511),(21,32,269),(11,25,87),(12,153,203),(17,129,501),(22,175,203),(23,202,335),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,40,16),(18,126,192),(8,92,151),(16,71,243),(19,185,438),(14,170,239),(3,98,243),(4,18,153),(9,214,391),(10,218,403),(20,474,166),(21,276,530),(11,476,533),(12,532,64),(17,323,161),(22,272,308),(23,452,17),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,49,159),(18,132,208),(8,54,115),(16,307,7),(19,469,164),(15,119,15),(5,142,58),(6,115,27),(9,223,400),(10,136,322),(20,39,292),(21,351,63),(11,361,448),(12,148,209),(17,63,437),(22,342,377),(23,435,7),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,13,46),(18,142,220),(8,382,453),(16,8,189),(19,470,166),(14,76,159),(3,142,294),(4,115,286),(9,5,195),(10,418,108),(20,135,391),(21,495,207),(11,517,47),(12,350,416),(17,465,298),(22,385,414),(23,414,541),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,61,46),(18,72,168),(8,223,295),(16,52,237),(19,151,408),(13,29,71),(3,317,95),(4,75,266),(9,217,398),(10,69,254),(20,148,413),(21,443,155),(11,292,365),(12,468,17),(17,309,151),(22,11,51),(23,348,473),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,100,97),(18,46,146),(8,118,198),(16,344,45),(19,298,544),(14,67,154),(3,234,13),(4,73,280),(9,134,323),(10,84,277),(20,36,291),(21,373,85),(11,519,65),(12,338,418),(17,345,181),(22,274,325),(23,393,524),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,60,8),(18,242,410),(8,369,10),(16,401,117),(19,493,202),(15,112,19),(5,73,31),(6,34,146),(9,451,170),(10,319,35),(20,274,538),(21,36,281),(11,95,228),(12,126,251),(17,350,196),(22,448,524),(23,206,347),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,11,76),(18,267,18),(8,134,266),(16,58,258),(19,361,54),(14,12,124),(3,347,268),(4,337,272),(9,139,343),(10,448,165),(20,485,194),(21,282,9),(11,532,136),(12,510,117),(17,7,389),(22,547,56),(23,458,24),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,123,97),(18,154,322),(8,48,184),(16,462,184),(19,463,170),(14,108,208),(3,407,337),(4,210,132),(9,467,192),(10,419,132),(20,150,423),(21,480,198),(11,497,99),(12,143,286),(17,292,138),(22,329,401),(23,470,47),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,72,62),(18,188,366),(8,56,192),(16,143,350),(19,180,440),(13,22,79),(3,112,33),(4,261,182),(9,444,167),(10,246,456),(20,381,102),(21,125,378),(11,16,167),(12,444,71),(17,59,443),(22,111,200),(23,119,258),(24,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,20,53),(18,274,39),(8,89,232),(16,293,16),(19,72,348),(15,39,98),(5,88,69),(6,90,65),(9,148,353),(10,367,83),(20,56,312),(21,358,76),(11,434,41),(12,123,267),(17,286,135),(22,49,126),(23,443,14),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,151,106),(18,285,52),(8,423,82),(16,481,201),(19,73,350),(14,200,32),(3,375,324),(4,28,393),(9,424,143),(10,154,364),(20,147,420),(21,500,220),(11,29,187),(12,328,488),(17,149,530),(22,86,180),(23,420,556),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,73,159),(18,190,393),(8,159,306),(16,332,56),(19,474,182),(14,194,27),(3,66,44),(4,408,383),(9,62,275),(10,310,38),(20,54,311),(21,376,96),(11,30,204),(12,315,490),(17,29,414),(22,550,70),(23,397,533),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,32,68),(18,395,226),(8,405,127),(16,384,126),(19,98,380),(15,30,100),(5,7,45),(6,4,39),(9,378,119),(10,56,289),(20,283,2),(21,40,298),(11,155,366),(12,105,320),(17,38,428),(22,161,279),(23,212,357),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,149,136),(18,3,262),(8,174,370),(16,46,270),(19,521,244),(14,145,256),(3,179,291),(4,267,376),(9,67,297),(10,185,420),(20,501,212),(21,288,21),(11,55,276),(12,492,182),(17,231,87),(22,260,380),(23,462,36),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,43,120),(18,335,187),(8,90,302),(16,131,360),(19,354,58),(13,90,10),(3,352,62),(4,173,296),(9,375,118),(10,475,217),(20,403,122),(21,131,395),(11,78,315),(12,422,121),(17,277,142),(22,399,520),(23,125,266),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,44,53),(18,339,211),(8,196,416),(16,318,70),(19,76,367),(14,43,175),(3,312,73),(4,318,81),(9,471,228),(10,50,292),(20,64,336),(21,382,111),(11,101,350),(12,291,7),(17,251,109),(22,262,395),(23,405,547),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,137,82),(18,359,307),(8,454,264),(16,205,299),(19,277,120),(15,77,26),(5,76,38),(6,35,2),(9,318,419),(10,296,390),(20,489,335),(21,102,494),(11,472,243),(12,312,97),(17,441,498),(22,68,241),(23,279,486),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,109,143),(18,88,135),(8,5,365),(16,192,314),(19,444,309),(15,1,107),(5,14,49),(6,5,44),(9,249,369),(10,31,155),(20,505,362),(21,107,508),(11,527,389),(12,288,159),(17,124,192),(22,355,559),(23,289,496),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,61,46),(18,111,168),(8,254,139),(16,347,466),(19,312,171),(14,74,3),(3,193,309),(4,274,389),(9,421,57),(10,161,286),(20,154,27),(21,364,226),(11,427,295),(12,138,15),(17,318,386),(22,450,92),(23,531,177),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,121,127),(18,25,122),(8,277,185),(16,130,253),(19,424,292),(14,240,189),(3,322,87),(4,323,90),(9,341,468),(10,26,158),(20,279,144),(21,449,318),(11,474,357),(12,483,373),(17,335,411),(22,451,107),(23,474,121),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,33,106),(18,247,415),(8,292,251),(16,334,482),(19,485,355),(14,199,155),(3,24,339),(4,183,87),(9,344,4),(10,385,47),(20,172,51),(21,367,237),(11,494,451),(12,114,83),(17,1,83),(22,162,413),(23,536,187),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,42,82),(18,253,12),(8,249,221),(16,78,231),(19,207,69),(15,140,111),(5,119,94),(6,32,1),(9,352,20),(10,303,453),(20,298,167),(21,436,306),(11,379,345),(12,252,222),(17,278,364),(22,230,499),(23,521,170),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,55,136),(18,199,382),(8,406,386),(16,313,467),(19,449,326),(13,45,23),(3,253,197),(4,250,195),(9,347,17),(10,230,387),(20,417,286),(21,525,407),(11,312,278),(12,56,31),(17,527,76),(22,473,177),(23,436,84),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,54,97),(18,377,202),(8,83,112),(16,169,342),(19,233,101),(15,131,117),(5,44,75),(6,98,120),(9,97,269),(10,482,167),(20,535,414),(21,115,4),(11,114,139),(12,237,269),(17,33,123),(22,339,67),(23,299,520),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,26,31),(18,351,207),(8,448,20),(16,298,483),(19,56,502),(13,116,107),(3,85,229),(4,163,307),(9,273,452),(10,457,150),(20,436,309),(21,532,423),(11,363,435),(12,33,92),(17,212,307),(22,182,496),(23,444,93),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,142,62),(18,130,63),(8,355,475),(16,305,18),(19,267,154),(14,172,176),(3,123,395),(4,22,309),(9,201,395),(10,350,64),(20,201,95),(21,377,267),(11,66,184),(12,76,193),(17,450,19),(22,149,501),(23,549,203),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,37,46),(18,50,409),(8,290,396),(16,390,105),(19,83,528),(13,108,112),(3,281,166),(4,342,226),(9,22,224),(10,151,353),(20,108,555),(21,209,106),(11,96,217),(12,6,135),(17,502,68),(22,288,66),(23,213,450),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,0,90),(18,80,38),(8,0,137),(16,283,9),(19,236,122),(13,30,36),(3,334,255),(4,84,2),(9,202,404),(10,194,402),(20,443,333),(21,0,430),(11,437,27),(12,0,151),(17,434,8),(22,457,249),(23,449,104),(24,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,164,53),(18,246,275),(8,164,337),(16,147,366),(19,2,476),(15,114,130),(5,77,93),(6,37,52),(9,434,173),(10,446,180),(20,5,463),(21,128,33),(11,224,436),(12,200,393),(17,477,56),(22,330,150),(23,311,542),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,115,120),(18,272,305),(8,395,100),(16,292,33),(19,436,336),(14,15,49),(3,357,12),(4,347,7),(9,123,348),(10,86,314),(20,213,120),(21,383,279),(11,124,331),(12,50,245),(17,130,257),(22,422,253),(23,557,214),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,63,143),(18,159,194),(8,319,25),(16,210,440),(19,536,442),(14,110,140),(3,10,83),(4,214,290),(9,454,197),(10,55,283),(20,447,344),(21,41,478),(11,81,293),(12,210,419),(17,412,536),(22,207,30),(23,11,236),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,135,152),(18,216,278),(8,43,248),(16,267,19),(19,405,313),(13,99,120),(3,169,279),(4,1,113),(9,126,354),(10,424,164),(20,462,359),(21,6,446),(11,500,174),(12,516,207),(17,114,247),(22,171,1),(23,454,115),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,10,38),(18,196,254),(8,422,156),(16,75,310),(19,541,456),(14,196,225),(3,78,204),(4,414,125),(9,49,280),(10,439,186),(20,334,240),(21,468,375),(11,170,411),(12,383,90),(17,153,275),(22,424,271),(23,494,163),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,134,113),(18,403,108),(8,200,451),(16,133,377),(19,190,88),(15,31,62),(5,15,104),(6,6,94),(9,363,125),(10,184,434),(20,22,484),(21,132,45),(11,285,28),(12,179,453),(17,159,293),(22,37,476),(23,315,558),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,85,16),(18,6,134),(8,438,222),(16,273,43),(19,39,512),(14,147,197),(3,198,42),(4,276,120),(9,53,300),(10,315,77),(20,228,139),(21,388,294),(11,182,490),(12,27,310),(17,352,491),(22,132,7),(23,560,222),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,147,3),(18,344,59),(8,353,148),(16,363,128),(19,432,344),(13,92,124),(3,365,225),(4,177,32),(9,355,122),(10,114,371),(20,130,52),(21,217,135),(11,211,513),(12,503,248),(17,399,541),(22,277,147),(23,221,466),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,95,159),(18,11,152),(8,391,187),(16,30,275),(19,333,247),(15,105,141),(5,29,130),(6,58,10),(9,59,307),(10,229,485),(20,353,265),(21,453,369),(11,86,385),(12,175,470),(17,91,232),(22,208,75),(23,543,209),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,61,46),(18,20,168),(8,254,38),(16,213,466),(19,334,249),(14,50,109),(3,233,105),(4,363,241),(9,333,96),(10,20,274),(20,461,367),(21,69,515),(11,229,537),(12,371,142),(17,489,89),(22,248,118),(23,515,190),(24,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,107,8),(18,129,349),(8,238,81),(16,120,394),(19,363,279),(15,101,144),(5,106,113),(6,124,128),(9,295,76),(10,414,195),(20,35,509),(21,136,59),(11,348,175),(12,155,517),(17,372,524),(22,319,225),(23,322,3),(24,0,131),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [466830, 467070, 467124, 469014, 469590, 599424, 618030, 620214, 626558, 627720, 627774, 628448, 628740, 629664, 630240, 636930, 637898, 638190, 639114, 645458, 646674, 647348, 647640, 649140, 656070, 656124, 658014, 658590, 665574, 666248, 667464, 668040, 796658, 806108, 807324, 809790, 816480, 817740, 825008, 826898]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,59,76),(18,150,378),(8,476,326),(16,261,55),(19,221,138),(14,255,66),(3,26,72),(4,187,227),(9,462,253),(10,52,332),(20,250,161),(21,394,307),(11,250,85),(12,540,365),(17,39,188),(22,407,332),(23,2,234),(24,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,7,97),(18,33,263),(8,389,255),(16,185,460),(19,331,252),(14,79,157),(3,97,150),(4,50,93),(9,305,95),(10,22,298),(20,477,392),(21,49,502),(11,202,42),(12,170,8),(17,313,472),(22,194,100),(23,20,257),(24,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,117,62),(18,71,300),(8,394,263),(16,352,142),(19,33,517),(13,8,48),(3,206,252),(4,102,140),(9,289,74),(10,342,128),(20,146,70),(21,224,151),(11,272,117),(12,479,316),(17,82,239),(22,551,472),(23,227,471),(24,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,80,106),(18,104,354),(8,117,473),(16,242,44),(19,194,106),(13,82,129),(3,257,338),(4,253,326),(9,465,258),(10,386,178),(20,488,411),(21,14,472),(11,72,475),(12,471,329),(17,24,179),(22,156,73),(23,463,134),(24,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,118,159),(18,73,326),(8,14,373),(16,50,338),(19,338,263),(14,166,241),(3,165,262),(4,248,335),(9,384,179),(10,406,198),(20,366,287),(21,477,408),(11,290,156),(12,341,204),(17,55,209),(22,410,348),(23,503,183),(24,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,59,76),(18,31,378),(8,442,383),(16,175,316),(19,215,272),(13,53,130),(3,377,241),(4,188,47),(9,229,370),(10,89,231),(20,352,408),(21,285,340),(11,48,526),(12,154,93),(17,496,301),(22,469,431),(23,300,54),(24,0,155),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,108,46),(18,408,112),(8,110,209),(16,64,251),(19,178,253),(14,48,226),(3,288,126),(4,111,343),(9,255,448),(10,252,447),(20,479,552),(21,463,1),(11,140,242),(12,164,260),(17,347,185),(22,320,370),(23,71,392),(24,0,156),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,129,76),(18,358,83),(8,239,344),(16,47,240),(19,142,222),(13,117,62),(3,104,382),(4,170,41),(9,257,457),(10,99,300),(20,157,233),(21,87,163),(11,510,91),(12,101,214),(17,328,176),(22,53,112),(23,538,292),(24,0,157),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,128,38),(18,115,319),(8,387,74),(16,393,122),(19,487,553),(15,51,10),(5,137,136),(6,70,69),(9,9,231),(10,349,78),(20,277,360),(21,210,290),(11,307,493),(12,292,473),(17,367,223),(22,495,20),(23,404,159),(24,0,158),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,27,127),(18,17,232),(8,72,240),(16,454,190),(19,455,530),(14,251,191),(3,191,218),(4,306,322),(9,29,250),(10,445,176),(20,158,251),(21,130,206),(11,159,346),(12,306,504),(17,308,165),(22,371,477),(23,95,425),(24,0,159),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,140,90),(18,54,273),(8,76,246),(16,138,356),(19,175,256),(13,109,68),(3,296,320),(4,350,378),(9,0,227),(10,282,11),(20,396,481),(21,300,387),(11,225,424),(12,86,263),(17,79,474),(22,170,266),(23,316,73),(24,0,160),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,88,82),(18,139,370),(8,107,289),(16,285,25),(19,65,157),(15,121,85),(5,5,19),(6,118,134),(9,193,416),(10,394,126),(20,61,141),(21,3,82),(11,107,297),(12,282,487),(17,304,163),(22,89,201),(23,66,387),(24,0,161),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,55,136),(18,153,382),(8,444,143),(16,472,208),(19,66,158),(14,78,7),(3,161,205),(4,129,167),(9,464,203),(10,183,408),(20,155,246),(21,150,228),(11,244,458),(12,498,160),(17,168,21),(22,136,242),(23,46,366),(24,0,162),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,101,136),(18,87,321),(8,276,460),(16,36,252),(19,321,400),(13,31,144),(3,350,408),(4,89,151),(9,184,410),(10,328,63),(20,175,261),(21,89,174),(11,21,231),(12,84,276),(17,13,406),(22,337,438),(23,544,303),(24,0,163),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,141,22),(18,57,301),(8,179,357),(16,325,61),(19,465,539),(14,71,4),(3,261,330),(4,88,161),(9,105,332),(10,345,81),(20,59,140),(21,22,103),(11,247,468),(12,486,161),(17,49,444),(22,27,142),(23,27,351),(24,0,164),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,52,3),(18,277,177),(8,191,429),(16,41,277),(19,513,44),(14,17,242),(3,373,170),(4,353,155),(9,109,351),(10,214,461),(20,506,46),(21,474,29),(11,262,536),(12,115,382),(17,254,116),(22,307,442),(23,81,418),(24,0,165),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,63,143),(18,283,194),(8,150,392),(16,269,38),(19,246,340),(15,41,16),(5,98,28),(6,92,28),(9,116,362),(10,131,380),(20,73,163),(21,8,94),(11,164,453),(12,256,5),(17,528,393),(22,373,521),(23,69,399),(24,0,166),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,26,31),(18,298,207),(8,482,256),(16,457,222),(19,248,341),(14,202,162),(3,402,236),(4,46,288),(9,388,155),(10,413,169),(20,174,271),(21,154,239),(11,309,52),(12,474,211),(17,384,258),(22,408,560),(23,55,377),(24,0,167),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,74,31),(18,224,151),(8,310,88),(16,23,263),(19,490,13),(13,100,72),(3,184,23),(4,10,268),(9,111,359),(10,65,313),(20,190,284),(21,93,187),(11,88,370),(12,58,343),(17,240,107),(22,44,198),(23,550,312),(24,0,168),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,73,159),(18,407,393),(8,467,298),(16,365,148),(19,271,374),(15,32,21),(5,18,8),(6,8,147),(9,350,130),(10,312,94),(20,305,412),(21,221,319),(11,430,232),(12,239,60),(17,274,157),(22,486,91),(23,417,179),(24,0,169),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,83,46),(18,350,347),(8,152,471),(16,113,379),(19,510,51),(13,94,80),(3,383,379),(4,194,186),(9,342,127),(10,241,29),(20,431,531),(21,311,420),(11,349,168),(12,39,387),(17,521,400),(22,154,343),(23,324,90),(24,0,170),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,34,38),(18,15,19),(8,186,30),(16,256,48),(19,414,514),(15,106,99),(5,36,42),(6,61,67),(9,46,312),(10,359,142),(20,85,191),(21,13,110),(11,216,44),(12,232,75),(17,213,93),(22,77,275),(23,72,413),(24,0,171),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,0,90),(18,24,38),(8,35,358),(16,448,232),(19,415,515),(14,52,38),(3,247,263),(4,372,395),(9,315,103),(10,147,422),(20,187,293),(21,160,256),(11,359,191),(12,443,272),(17,70,495),(22,120,323),(23,61,383),(24,0,172),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,84,143),(18,352,373),(8,253,106),(16,296,93),(19,251,360),(14,46,29),(3,342,389),(4,328,387),(9,442,239),(10,306,97),(20,80,189),(21,34,133),(11,360,207),(12,430,273),(17,493,371),(22,14,217),(23,40,370),(24,0,173),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,109,143),(18,41,135),(8,183,93),(16,422,228),(19,410,519),(14,83,87),(3,122,297),(4,57,246),(9,296,99),(10,148,443),(20,204,316),(21,143,245),(11,336,239),(12,229,144),(17,439,326),(22,63,304),(23,109,457),(24,0,174),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,57,106),(18,78,173),(8,189,98),(16,101,396),(19,123,242),(13,9,12),(3,222,405),(4,108,298),(9,267,78),(10,470,280),(20,438,553),(21,316,428),(11,415,316),(12,13,448),(17,208,100),(22,427,90),(23,328,100),(24,0,175),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,18,152),(18,110,213),(8,381,315),(16,1,295),(19,276,388),(13,83,88),(3,271,84),(4,260,71),(9,450,261),(10,30,331),(20,217,329),(21,104,212),(11,206,125),(12,2,463),(17,145,42),(22,33,273),(23,562,332),(24,0,176),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,58,38),(18,81,198),(8,291,225),(16,279,106),(19,420,526),(14,168,179),(3,174,3),(4,258,83),(9,371,186),(10,44,348),(20,105,210),(21,39,146),(11,433,353),(12,406,336),(17,175,71),(22,298,541),(23,44,380),(24,0,177),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,28,3),(18,214,4),(8,227,217),(16,84,409),(19,301,421),(13,73,93),(3,57,20),(4,25,411),(9,200,33),(10,204,41),(20,459,25),(21,321,442),(11,479,469),(12,524,513),(17,427,329),(22,141,411),(23,333,111),(24,0,178),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,144,159),(18,306,100),(8,265,259),(16,235,73),(19,205,327),(15,93,108),(5,72,65),(6,3,144),(9,381,219),(10,327,160),(20,117,237),(21,20,139),(11,341,332),(12,198,189),(17,115,27),(22,65,354),(23,82,430),(24,0,179),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,156,46),(18,245,48),(8,421,427),(16,469,309),(19,443,555),(13,1,17),(3,111,125),(4,172,179),(9,377,218),(10,253,91),(20,231,355),(21,109,227),(11,267,270),(12,518,522),(17,363,273),(22,313,26),(23,4,343),(24,0,180),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,29,97),(18,217,23),(8,322,330),(16,265,119),(19,19,159),(14,9,51),(3,11,34),(4,168,197),(9,298,138),(10,273,110),(20,115,235),(21,42,164),(11,499,505),(12,386,395),(17,392,303),(22,3,296),(23,53,386),(24,0,181),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,121,127),(18,236,122),(8,99,176),(16,164,348),(19,226,486),(15,65,109),(5,114,23),(6,125,45),(9,144,328),(10,28,210),(20,541,234),(21,293,12),(11,320,394),(12,402,491),(17,51,156),(22,384,138),(23,485,338),(24,0,205),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,93,22),(18,390,367),(8,145,286),(16,153,358),(19,394,96),(15,133,40),(5,55,34),(6,102,87),(9,69,282),(10,250,462),(20,554,262),(21,299,24),(11,371,539),(12,384,10),(17,268,383),(22,85,462),(23,492,349),(24,0,206),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,105,76),(18,327,317),(8,304,456),(16,381,111),(19,75,353),(13,41,102),(3,68,40),(4,27,8),(9,66,278),(10,181,396),(20,114,377),(21,396,113),(11,308,480),(12,180,345),(17,517,97),(22,336,135),(23,412,260),(24,0,207),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,107,8),(18,330,349),(8,402,94),(16,83,302),(19,375,79),(14,219,61),(3,18,52),(4,174,207),(9,165,382),(10,244,466),(20,326,47),(21,108,371),(11,324,515),(12,44,226),(17,486,69),(22,195,12),(23,116,537),(24,0,208),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,18,152),(18,137,213),(8,413,166),(16,282,39),(19,428,145),(14,173,30),(3,149,299),(4,33,203),(9,168,405),(10,118,358),(20,222,503),(21,27,286),(11,333,49),(12,208,460),(17,155,279),(22,474,322),(23,173,39),(24,0,209),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,158,16),(18,158,248),(8,235,465),(16,221,458),(19,153,433),(14,80,211),(3,171,360),(4,134,320),(9,449,205),(10,311,68),(20,454,169),(21,236,505),(11,377,112),(12,35,289),(17,287,423),(22,13,435),(23,135,6),(24,0,210),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,39,143),(18,260,16),(8,220,26),(16,125,386),(19,183,468),(15,115,53),(5,85,59),(6,43,14),(9,409,182),(10,213,477),(20,30,308),(21,305,53),(11,507,280),(12,344,128),(17,178,316),(22,76,539),(23,500,367),(24,0,211),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,1,22),(18,288,65),(8,410,242),(16,24,286),(19,328,45),(15,43,125),(5,105,90),(6,96,83),(9,101,368),(10,261,39),(20,361,93),(21,97,374),(11,296,108),(12,334,141),(17,110,260),(22,251,148),(23,166,35),(24,0,212),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [827190, 828114, 828690, 834458, 835674, 836640, 845070, 845798, 846090, 853358, 854280, 854520, 854574, 855540, 856464, 857040, 862808, 863730, 863970, 864024, 864990, 865914, 866490, 995108, 996324, 1005480, 1006740, 1008240, 1014930, 1015898, 1024674, 1025640, 1026564, 1034124, 1035090, 1036014, 1036590, 1043520, 1043574, 1044248]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,129,76),(18,302,83),(8,271,95),(16,207,473),(19,329,47),(14,204,91),(3,7,390),(4,54,23),(9,376,159),(10,51,318),(20,469,195),(21,242,523),(11,454,251),(12,4,351),(17,512,117),(22,295,193),(23,139,12),(24,0,213),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,11,76),(18,229,18),(8,97,409),(16,248,40),(19,1,304),(13,101,37),(3,200,186),(4,19,5),(9,94,364),(10,191,460),(20,482,209),(21,188,465),(11,219,33),(12,125,481),(17,355,509),(22,493,390),(23,77,504),(24,0,214),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,51,127),(18,205,5),(8,481,320),(16,57,331),(19,160,447),(14,198,89),(3,116,114),(4,17,16),(9,19,291),(10,209,481),(20,358,92),(21,121,402),(11,457,263),(12,528,352),(17,387,542),(22,183,83),(23,124,561),(24,0,215),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,10,38),(18,414,254),(8,258,142),(16,116,402),(19,356,81),(15,33,132),(5,22,70),(6,9,53),(9,335,133),(10,442,238),(20,43,330),(21,313,68),(11,17,439),(12,318,191),(17,394,15),(22,358,292),(23,509,379),(24,0,216),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,21,90),(18,356,209),(8,412,313),(16,345,150),(19,24,335),(13,96,43),(3,394,139),(4,202,331),(9,330,132),(10,376,174),(20,151,458),(21,411,158),(11,496,362),(12,108,526),(17,105,266),(22,29,537),(23,424,288),(24,0,217),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,101,136),(18,32,321),(8,305,214),(16,195,4),(19,497,240),(14,53,230),(3,260,4),(4,384,131),(9,302,107),(10,278,80),(20,480,215),(21,246,2),(11,508,398),(12,521,403),(17,193,354),(22,563,514),(23,148,22),(24,0,218),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,47,22),(18,45,8),(8,449,414),(16,168,484),(19,494,243),(14,85,6),(3,138,47),(4,67,400),(9,279,106),(10,279,104),(20,498,247),(21,231,529),(11,483,455),(12,309,274),(17,23,197),(22,515,497),(23,205,80),(24,0,219),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,109,143),(18,169,135),(8,5,468),(16,3,314),(19,103,417),(15,24,142),(5,129,112),(6,36,11),(9,440,268),(10,224,53),(20,386,137),(21,107,406),(11,421,389),(12,288,253),(17,14,192),(22,235,222),(23,175,60),(24,0,220),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,74,31),(18,179,151),(8,341,321),(16,181,13),(19,104,419),(14,177,113),(3,94,35),(4,303,243),(9,235,61),(10,15,335),(20,494,243),(21,252,17),(11,20,542),(12,502,476),(17,413,53),(22,282,268),(23,152,29),(24,0,221),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,118,159),(18,281,326),(8,325,356),(16,87,426),(19,133,451),(15,18,146),(5,57,89),(6,103,130),(9,189,38),(10,409,255),(20,69,378),(21,322,90),(11,141,176),(12,265,307),(17,300,487),(22,350,368),(23,517,395),(24,0,222),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,72,62),(18,304,366),(8,86,131),(16,234,91),(19,545,318),(14,121,70),(3,307,2),(4,122,228),(9,356,213),(10,48,388),(20,280,45),(21,46,344),(11,36,89),(12,118,167),(17,503,152),(22,441,475),(23,193,70),(24,0,223),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,19,82),(18,189,244),(8,1,49),(16,159,10),(19,100,422),(14,205,160),(3,371,76),(4,397,95),(9,206,58),(10,16,355),(20,512,272),(21,234,7),(11,538,46),(12,284,337),(17,243,429),(22,223,250),(23,210,87),(24,0,224),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,131,46),(18,222,282),(8,7,59),(16,319,172),(19,384,135),(13,75,51),(3,70,182),(4,29,141),(9,180,37),(10,339,190),(20,184,504),(21,422,181),(11,67,119),(12,67,111),(17,9,202),(22,16,42),(23,432,310),(24,0,225),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,45,90),(18,323,397),(8,375,432),(16,171,26),(19,287,27),(14,23,248),(3,341,64),(4,217,349),(9,158,8),(10,237,96),(20,508,267),(21,258,31),(11,83,142),(12,478,531),(17,96,285),(22,554,21),(23,157,42),(24,0,226),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,92,90),(18,250,332),(8,216,275),(16,218,74),(19,524,290),(13,2,131),(3,132,274),(4,176,327),(9,361,221),(10,383,234),(20,525,282),(21,201,504),(11,410,477),(12,59,122),(17,485,139),(22,190,220),(23,89,539),(24,0,227),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,132,143),(18,225,312),(8,109,180),(16,21,369),(19,108,434),(14,11,244),(3,22,194),(4,175,339),(9,285,142),(10,399,258),(20,404,159),(21,134,439),(11,84,158),(12,461,534),(17,516,171),(22,446,492),(23,138,23),(24,0,228),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,91,53),(18,13,156),(8,359,477),(16,72,438),(19,311,68),(15,86,71),(5,141,100),(6,74,24),(9,113,472),(10,146,21),(20,79,407),(21,328,105),(11,198,326),(12,241,363),(17,522,184),(22,54,114),(23,525,409),(24,0,229),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,43,120),(18,37,187),(8,126,243),(16,223,104),(19,173,496),(14,234,214),(3,151,32),(4,35,332),(9,290,163),(10,275,152),(20,297,65),(21,51,360),(11,109,230),(12,99,219),(17,182,379),(22,157,224),(23,199,78),(24,0,230),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,157,143),(18,337,77),(8,44,168),(16,144,20),(19,280,32),(14,56,34),(3,211,110),(4,312,209),(9,131,7),(10,239,116),(20,529,294),(21,238,19),(11,59,186),(12,258,396),(17,466,126),(22,505,2),(23,217,99),(24,0,231),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,103,106),(18,374,116),(8,47,175),(16,304,183),(19,542,323),(13,143,135),(3,315,217),(4,360,263),(9,108,470),(10,74,440),(20,200,530),(21,426,197),(11,127,264),(12,42,173),(17,233,431),(22,300,364),(23,440,321),(24,0,232),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,18,152),(18,55,213),(8,413,68),(16,162,39),(19,454,224),(14,150,131),(3,173,93),(4,135,53),(9,80,446),(10,467,347),(20,523,290),(21,261,44),(11,144,282),(12,449,62),(17,314,519),(22,270,346),(23,161,56),(24,0,233),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,66,152),(18,406,163),(8,252,379),(16,204,92),(19,139,472),(13,66,58),(3,364,298),(4,101,30),(9,293,172),(10,119,2),(20,540,306),(21,205,521),(11,473,77),(12,37,186),(17,170,368),(22,467,543),(23,96,552),(24,0,234),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,104,38),(18,376,140),(8,153,294),(16,11,380),(19,289,48),(14,144,129),(3,276,226),(4,98,43),(9,210,89),(10,138,25),(20,419,186),(21,137,451),(11,147,306),(12,433,63),(17,204,402),(22,159,240),(23,146,34),(24,0,235),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,32,68),(18,395,226),(8,405,127),(16,384,126),(19,483,380),(15,134,4),(5,62,96),(6,104,138),(9,56,287),(10,381,122),(20,283,185),(21,398,298),(11,516,193),(12,458,147),(17,390,253),(22,540,81),(23,32,546),(24,0,257),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,43,120),(18,335,187),(8,90,302),(16,131,360),(19,165,58),(13,42,59),(3,79,201),(4,36,157),(9,51,284),(10,309,57),(20,403,303),(21,483,395),(11,449,131),(12,240,482),(17,101,504),(22,211,335),(23,501,460),(24,0,258),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,119,31),(18,144,98),(8,212,484),(16,35,288),(19,506,423),(14,174,228),(3,158,51),(4,42,345),(9,156,411),(10,248,19),(20,515,433),(21,122,37),(11,478,248),(12,277,70),(17,269,147),(22,352,513),(23,269,226),(24,0,259),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,94,62),(18,165,127),(8,15,307),(16,452,226),(19,239,149),(14,84,146),(3,190,117),(4,137,66),(9,433,209),(10,441,211),(20,180,99),(21,332,248),(11,521,304),(12,104,421),(17,405,282),(22,460,60),(23,235,192),(24,0,260),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,17,113),(18,68,44),(8,234,51),(16,303,82),(19,60,535),(14,73,142),(3,283,242),(4,104,56),(9,75,339),(10,111,379),(20,77,550),(21,204,127),(11,522,317),(12,94,423),(17,291,169),(22,353,527),(23,216,174),(24,0,261),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,92,90),(18,286,332),(8,245,116),(16,22,300),(19,119,34),(14,19,107),(3,399,77),(4,367,49),(9,79,360),(10,476,269),(20,532,456),(21,124,48),(11,535,392),(12,250,120),(17,497,376),(22,55,267),(23,273,241),(24,0,262),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,102,68),(18,296,355),(8,207,84),(16,249,54),(19,407,332),(15,45,87),(5,109,143),(6,100,137),(9,85,373),(10,391,187),(20,97,21),(21,191,116),(11,438,300),(12,400,271),(17,234,121),(22,124,344),(23,263,220),(24,0,263),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,124,136),(18,362,90),(8,210,160),(16,94,404),(19,114,41),(13,98,3),(3,409,282),(4,208,79),(9,311,137),(10,13,326),(20,450,376),(21,496,434),(11,80,22),(12,181,124),(17,228,127),(22,482,166),(23,518,483),(24,0,264),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,40,16),(18,40,192),(8,92,52),(16,432,243),(19,9,508),(14,55,163),(3,273,167),(4,392,289),(9,292,112),(10,407,227),(20,208,142),(21,339,271),(11,104,56),(12,61,12),(17,310,218),(22,444,139),(23,246,207),(24,0,265),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,85,16),(18,388,134),(8,401,368),(16,477,301),(19,270,204),(13,15,74),(3,50,372),(4,348,270),(9,6,319),(10,60,375),(20,224,156),(21,280,218),(11,423,376),(12,178,136),(17,164,64),(22,72,340),(23,180,147),(24,0,266),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,96,31),(18,93,325),(8,244,272),(16,76,414),(19,294,234),(13,11,81),(3,249,314),(4,126,192),(9,247,86),(10,235,85),(20,464,402),(21,501,447),(11,143,172),(12,156,188),(17,452,360),(22,185,490),(23,526,491),(24,0,267),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,11,76),(18,184,18),(8,134,170),(16,418,258),(19,197,131),(14,178,41),(3,115,196),(4,310,398),(9,215,65),(10,144,479),(20,223,164),(21,345,287),(11,160,195),(12,38,80),(17,533,456),(22,158,463),(23,250,218),(24,0,268),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,59,76),(18,119,378),(8,442,483),(16,464,316),(19,439,383),(13,84,7),(3,293,397),(4,278,374),(9,425,271),(10,287,134),(20,241,183),(21,285,233),(11,489,526),(12,154,197),(17,381,301),(22,356,87),(23,185,156),(24,0,269),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,98,127),(18,95,361),(8,340,385),(16,260,123),(19,12,523),(14,171,35),(3,209,321),(4,275,388),(9,341,198),(10,304,158),(20,123,66),(21,216,169),(11,163,209),(12,25,82),(17,417,330),(22,46,359),(23,233,201),(24,0,270),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,121,127),(18,195,122),(8,277,372),(16,391,253),(19,191,137),(14,206,90),(3,386,239),(4,405,249),(9,191,63),(10,145,17),(20,244,196),(21,329,277),(11,130,246),(12,357,477),(17,362,294),(22,94,439),(23,314,285),(24,0,271),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,70,90),(18,227,155),(8,282,376),(16,62,428),(19,466,412),(13,77,13),(3,82,345),(4,39,300),(9,166,42),(10,464,340),(20,478,434),(21,507,462),(11,200,319),(12,130,236),(17,132,60),(22,466,236),(23,529,499),(24,0,272),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,19,82),(18,318,244),(8,316,419),(16,219,96),(19,371,319),(15,94,27),(5,80,25),(6,7,106),(9,352,230),(10,93,453),(20,133,89),(21,203,161),(11,73,189),(12,340,455),(17,356,289),(22,391,174),(23,275,255),(24,0,273),(0,0,0)]
] = true := by decide +kernel

private def list22_4 : List ℕ := [1044540, 1045464, 1046040, 1052970, 1053024, 1054914, 1062180, 1063148, 1063440, 1193558, 1194774, 1203930, 1204224, 1214348, 1215564, 1221908, 1222830, 1223070, 1223798, 1225014, 1231358, 1232280, 1233540, 1234464, 1235040, 1240808, 1242024, 1242990, 1243914, 1244490, 1251180, 1251420, 1259708, 1260630, 1260870, 1260924, 1261598, 1261890, 1263390, 1392008]
private lemma col22_ok_4 : checkRows22 orbitTable list22_4 [
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,149,136),(18,328,262),(8,174,279),(16,407,270),(19,372,320),(14,25,185),(3,354,227),(4,224,92),(9,140,16),(10,373,240),(20,238,192),(21,352,303),(11,214,339),(12,11,129),(17,220,154),(22,433,216),(23,256,228),(24,0,274),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,30,136),(18,258,201),(8,480,114),(16,450,330),(19,40,548),(13,4,89),(3,144,16),(4,190,74),(9,347,226),(10,24,387),(20,256,205),(21,291,247),(11,4,128),(12,127,249),(17,66,537),(22,61,409),(23,191,167),(24,0,275),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,71,22),(18,230,182),(8,374,18),(16,245,136),(19,200,150),(14,14,180),(3,41,351),(4,184,86),(9,264,147),(10,40,411),(20,131,88),(21,222,179),(11,215,355),(12,537,131),(17,99,36),(22,328,105),(23,242,211),(24,0,276),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,93,22),(18,345,367),(8,311,2),(16,375,264),(19,365,324),(14,58,229),(3,228,265),(4,315,352),(9,115,12),(10,374,265),(20,259,216),(21,335,292),(11,188,391),(12,335,535),(17,48,526),(22,378,199),(23,319,298),(24,0,277),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,41,152),(18,379,404),(8,318,9),(16,51,439),(19,70,23),(13,145,97),(3,328,370),(4,365,413),(9,90,473),(10,201,102),(20,490,457),(21,511,475),(11,265,470),(12,110,304),(17,353,297),(22,176,557),(23,534,513),(24,0,278),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,5,31),(18,413,28),(8,34,230),(16,442,343),(19,225,188),(13,67,18),(3,380,49),(4,107,181),(9,273,175),(10,249,150),(20,273,229),(21,297,262),(11,64,271),(12,106,317),(17,288,237),(22,345,173),(23,194,176),(24,0,279),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,117,62),(18,186,300),(8,431,201),(16,445,368),(19,425,393),(14,93,13),(3,400,224),(4,370,193),(9,201,117),(10,139,64),(20,48,16),(21,148,117),(11,298,31),(12,149,414),(17,523,483),(22,314,178),(23,306,283),(24,0,280),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,128,38),(18,193,319),(8,387,171),(16,193,122),(19,147,113),(15,79,42),(5,111,48),(6,101,38),(9,207,129),(10,58,468),(20,162,134),(21,210,184),(11,192,493),(12,292,45),(17,264,223),(22,382,247),(23,286,271),(24,0,281),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,92,90),(18,203,332),(8,245,19),(16,378,300),(19,148,115),(14,259,203),(3,21,277),(4,65,313),(9,475,403),(10,338,257),(20,270,239),(21,361,334),(11,337,93),(12,505,243),(17,122,80),(22,416,293),(23,264,251),(24,0,282),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,107,8),(18,129,349),(8,238,81),(16,120,394),(19,177,279),(15,52,44),(5,2,12),(6,75,88),(9,451,245),(10,245,35),(20,35,132),(21,489,59),(11,169,3),(12,508,339),(17,200,348),(22,119,36),(23,129,182),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,117,62),(18,71,300),(8,394,263),(16,352,142),(19,418,517),(13,111,103),(3,343,385),(4,371,11),(9,444,242),(10,177,456),(20,146,255),(21,47,151),(11,100,484),(12,295,137),(17,445,58),(22,362,280),(23,52,92),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,30,136),(18,294,201),(8,32,441),(16,247,68),(19,209,325),(14,22,36),(3,1,240),(4,379,205),(9,67,365),(10,115,420),(20,260,373),(21,213,323),(11,126,53),(12,333,247),(17,75,245),(22,507,461),(23,378,438),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,89,120),(18,212,131),(8,436,363),(16,339,157),(19,18,143),(13,26,32),(3,176,413),(4,295,121),(9,375,190),(10,405,217),(20,160,278),(21,54,166),(11,157,79),(12,266,199),(17,125,296),(22,69,35),(23,59,103),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,12,8),(18,29,49),(8,29,41),(16,479,321),(19,97,232),(15,110,126),(5,53,67),(6,72,86),(9,482,327),(10,256,98),(20,399,526),(21,283,414),(11,90,110),(12,454,475),(17,40,221),(22,284,290),(23,368,431),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,24,62),(18,394,7),(8,195,219),(16,224,69),(19,351,480),(13,16,39),(3,63,134),(4,357,6),(9,476,325),(10,188,33),(20,518,81),(21,379,497),(11,12,34),(12,238,264),(17,283,469),(22,522,534),(23,276,345),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,23,22),(18,149,239),(8,345,415),(16,77,431),(19,124,264),(15,102,135),(5,122,43),(6,136,54),(9,237,91),(10,437,302),(20,75,206),(21,503,98),(11,352,441),(12,436,520),(17,320,515),(22,389,430),(23,143,208),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,140,90),(18,172,273),(8,102,188),(16,230,97),(19,540,121),(14,257,54),(3,89,289),(4,216,12),(9,401,265),(10,79,433),(20,288,428),(21,223,355),(11,254,335),(12,280,370),(17,518,177),(22,494,538),(23,384,459),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,86,113),(18,56,164),(8,23,104),(16,151,14),(19,93,235),(14,88,143),(3,157,361),(4,77,294),(9,251,114),(10,45,398),(20,519,100),(21,425,15),(11,205,301),(12,452,14),(17,263,461),(22,269,321),(23,410,472),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,150,68),(18,178,289),(8,69,157),(16,465,335),(19,278,409),(15,25,60),(5,139,78),(6,42,119),(9,415,281),(10,484,351),(20,415,548),(21,289,427),(11,152,249),(12,427,530),(17,259,458),(22,556,43),(23,372,447),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,163,120),(18,125,243),(8,233,324),(16,211,81),(19,516,91),(13,85,121),(3,308,154),(4,284,119),(9,407,277),(10,417,284),(20,534,112),(21,386,514),(11,75,179),(12,215,331),(17,507,167),(22,231,289),(23,278,354),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,162,82),(18,293,70),(8,380,50),(16,66,443),(19,303,441),(15,20,64),(5,68,54),(6,105,95),(9,160,48),(10,175,66),(20,90,230),(21,509,112),(11,416,35),(12,409,47),(17,3,214),(22,95,192),(23,150,219),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,112,152),(18,316,107),(8,147,300),(16,217,110),(19,162,310),(14,123,201),(3,336,319),(4,133,123),(9,331,222),(10,305,193),(20,301,452),(21,229,370),(11,313,495),(12,254,429),(17,207,410),(22,202,291),(23,390,467),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,85,16),(18,336,134),(8,438,122),(16,155,43),(19,445,20),(14,26,116),(3,368,381),(4,234,245),(9,124,21),(10,10,392),(20,533,118),(21,445,50),(11,354,6),(12,89,257),(17,334,11),(22,315,404),(23,355,428),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,133,16),(18,266,76),(8,269,439),(16,200,98),(19,127,283),(13,5,47),(3,153,175),(4,201,225),(9,334,233),(10,153,46),(20,547,129),(21,390,531),(11,135,327),(12,201,388),(17,189,397),(22,510,40),(23,287,363),(24,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,9,68),(18,235,53),(8,173,343),(16,6,388),(19,282,426),(14,16,111),(3,59,100),(4,198,237),(9,254,153),(10,170,70),(20,432,17),(21,314,460),(11,356,13),(12,78,259),(17,222,433),(22,206,311),(23,337,416),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,132,143),(18,22,312),(8,418,169),(16,53,451),(19,475,59),(15,88,147),(5,4,66),(6,76,132),(9,82,479),(10,401,316),(20,107,258),(21,516,129),(11,482,180),(12,390,107),(17,229,451),(22,379,511),(23,154,230),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,145,31),(18,385,268),(8,101,335),(16,280,202),(19,161,316),(13,146,52),(3,346,131),(4,377,144),(9,77,477),(10,336,247),(20,220,374),(21,72,215),(11,405,121),(12,183,434),(17,479,162),(22,47,188),(23,68,142),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,59,76),(18,66,378),(8,476,237),(16,141,55),(19,53,216),(14,152,249),(3,208,406),(4,146,351),(9,55,456),(10,232,156),(20,546,138),(21,448,66),(11,419,146),(12,66,324),(17,25,248),(22,23,168),(23,360,441),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,105,76),(18,2,317),(8,304,75),(16,186,111),(19,308,462),(13,69,132),(3,392,210),(4,116,329),(9,257,178),(10,378,300),(20,4,153),(21,396,10),(11,194,480),(12,180,450),(17,408,97),(22,218,363),(23,294,373),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,146,127),(18,389,297),(8,211,458),(16,475,405),(19,450,38),(14,148,246),(3,301,140),(4,112,341),(9,177,100),(10,395,321),(20,439,42),(21,320,473),(11,420,162),(12,52,326),(17,442,131),(22,484,59),(23,344,422),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,57,106),(18,191,173),(8,224,42),(16,191,135),(19,503,105),(14,94,216),(3,6,378),(4,381,334),(9,181,121),(10,270,208),(20,327,497),(21,235,399),(11,440,234),(12,212,24),(17,106,343),(22,191,367),(23,401,480),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,6,127),(18,79,61),(8,140,446),(16,114,49),(19,46,218),(14,181,39),(3,75,37),(4,244,212),(9,29,455),(10,233,176),(20,7,165),(21,433,55),(11,388,190),(12,380,192),(17,385,84),(22,532,146),(23,421,497),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,77,97),(18,315,384),(8,12,384),(16,29,480),(19,260,429),(15,72,5),(5,35,86),(6,18,64),(9,426,385),(10,370,334),(20,128,302),(21,526,157),(11,57,481),(12,347,217),(17,133,375),(22,365,18),(23,165,252),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,28,3),(18,341,4),(8,262,158),(16,179,149),(19,112,295),(14,213,95),(3,258,404),(4,301,38),(9,109,73),(10,7,461),(20,346,521),(21,240,415),(11,503,374),(12,195,87),(17,325,44),(22,468,113),(23,408,488),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,141,22),(18,215,301),(8,179,77),(16,102,61),(19,230,397),(14,28,182),(3,318,69),(4,160,314),(9,437,408),(10,463,429),(20,24,193),(21,438,70),(11,462,334),(12,359,244),(17,72,321),(22,243,470),(23,427,512),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,87,152),(18,255,342),(8,182,80),(16,254,227),(19,500,109),(13,133,61),(3,14,172),(4,213,366),(9,420,383),(10,299,263),(20,253,430),(21,80,243),(11,523,414),(12,133,28),(17,374,88),(22,38,263),(23,76,164),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,39,143),(18,348,16),(8,220,123),(16,416,386),(19,401,6),(15,3,80),(5,56,116),(6,73,127),(9,116,83),(10,416,380),(20,475,86),(21,305,479),(11,393,280),(12,344,227),(17,67,316),(22,536,196),(23,391,479),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,5,31),(18,363,28),(8,73,459),(16,118,80),(19,402,7),(14,127,264),(3,286,58),(4,402,162),(9,388,358),(10,199,169),(20,19,188),(21,459,88),(11,540,442),(12,16,440),(17,467,180),(22,10,239),(23,369,461),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,88,82),(18,259,370),(8,283,205),(16,449,429),(19,237,411),(14,120,261),(3,387,183),(4,355,154),(9,35,486),(10,362,337),(20,471,83),(21,330,498),(11,1,461),(12,541,441),(17,346,62),(22,471,137),(23,353,446),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,17,113),(18,276,44),(8,62,37),(16,340,170),(19,427,179),(15,116,82),(5,101,82),(6,48,31),(9,363,199),(10,113,434),(20,332,82),(21,56,349),(11,358,342),(12,26,538),(17,539,448),(22,281,549),(23,232,385),(24,0,88),(0,0,0)]
] = true := by decide +kernel

private def list22_5 : List ℕ := [1393224, 1401458, 1402380, 1411830, 1414014, 1421520, 1424040, 1429808, 1430730, 1431698, 1439258, 1440420, 1442364, 1448708, 1449870, 1449924, 1451814, 1459080, 1460048, 1461264, 1590458, 1599908, 1601124, 1610280, 1611248, 1618808, 1619970, 1620698, 1622490, 1629420, 1640814, 1641390, 1647158, 1648080, 1648320, 1649048, 1657530, 1658790, 1798358, 1800540]
private lemma col22_ok_5 : checkRows22 orbitTable list22_5 [
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,28,3),(18,214,4),(8,227,217),(16,84,409),(19,107,421),(13,27,141),(3,192,163),(4,302,279),(9,355,196),(10,43,371),(20,459,202),(21,144,442),(11,289,274),(12,346,332),(17,250,160),(22,518,228),(23,144,302),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,155,8),(18,10,284),(8,96,155),(16,327,180),(19,25,362),(15,36,11),(5,39,92),(6,19,71),(9,295,150),(10,341,195),(20,351,113),(21,60,366),(11,432,498),(12,539,65),(17,224,146),(22,553,309),(23,240,398),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,105,76),(18,27,317),(8,334,393),(16,476,336),(19,461,220),(14,151,112),(3,267,9),(4,308,51),(9,462,320),(10,472,332),(20,11,321),(21,310,83),(11,325,400),(12,375,447),(17,419,338),(22,84,403),(23,477,75),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,78,136),(18,176,145),(8,371,31),(16,463,349),(19,67,399),(14,258,247),(3,109,39),(4,220,159),(9,387,272),(10,205,92),(20,28,349),(21,315,95),(11,382,2),(12,354,512),(17,103,41),(22,366,167),(23,481,83),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,99,3),(18,128,120),(8,13,177),(16,446,337),(19,29,377),(13,86,78),(3,323,305),(4,291,273),(9,390,283),(10,54,432),(20,263,37),(21,476,255),(11,208,380),(12,293,465),(17,86,30),(22,102,488),(23,381,555),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,164,53),(18,204,275),(8,327,66),(16,371,271),(19,359,126),(14,209,212),(3,414,148),(4,4,136),(9,161,70),(10,400,308),(20,264,50),(21,518,301),(11,408,111),(12,507,206),(17,65,16),(22,415,265),(23,508,113),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,111,113),(18,241,343),(8,437,194),(16,233,158),(19,368,141),(14,18,40),(3,71,259),(4,206,390),(9,243,157),(10,301,212),(20,152,499),(21,418,200),(11,502,210),(12,139,397),(17,341,299),(22,74,506),(23,439,49),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,71,22),(18,26,182),(8,215,3),(16,284,220),(19,543,345),(15,89,103),(5,10,120),(6,78,41),(9,69,484),(10,42,462),(20,390,181),(21,74,409),(11,69,381),(12,466,228),(17,349,305),(22,258,133),(23,253,429),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,21,90),(18,51,209),(8,450,260),(16,441,372),(19,416,208),(14,236,262),(3,188,99),(4,60,382),(9,248,176),(10,172,106),(20,55,397),(21,326,126),(11,511,283),(12,308,96),(17,4,511),(22,357,238),(23,489,102),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,32,68),(18,60,226),(8,405,226),(16,188,126),(19,140,491),(15,12,28),(5,26,1),(6,126,108),(9,252,187),(10,87,27),(20,173,522),(21,398,192),(11,412,193),(12,458,242),(17,284,253),(22,420,318),(23,478,86),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,42,82),(18,175,12),(8,249,121),(16,268,231),(19,168,518),(15,7,34),(5,103,128),(6,50,81),(9,478,436),(10,267,225),(20,410,203),(21,77,424),(11,129,529),(12,439,298),(17,35,5),(22,533,459),(23,259,442),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,107,8),(18,86,349),(8,402,293),(16,346,302),(19,134,495),(14,183,231),(3,88,199),(4,256,356),(9,11,459),(10,369,330),(20,296,94),(21,527,331),(11,525,397),(12,457,327),(17,514,488),(22,406,341),(23,516,132),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,15,16),(18,148,14),(8,132,28),(16,411,373),(19,546,364),(13,138,19),(3,248,391),(4,37,185),(9,171,135),(10,242,207),(20,304,109),(21,488,296),(11,396,273),(12,216,113),(17,217,198),(22,374,316),(23,396,19),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,14,143),(18,320,249),(8,288,236),(16,255,239),(19,342,144),(15,73,113),(5,41,138),(6,21,117),(9,409,389),(10,6,477),(20,426,227),(21,81,432),(11,185,132),(12,410,355),(17,255,244),(22,244,214),(23,262,453),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,79,68),(18,223,174),(8,443,397),(16,333,317),(19,314,111),(14,31,114),(3,335,230),(4,164,59),(9,428,413),(10,103,88),(20,307,119),(21,534,342),(11,43,541),(12,428,381),(17,195,186),(22,110,88),(23,523,140),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,26,31),(18,264,207),(8,448,404),(16,12,483),(19,15,390),(13,134,24),(3,25,333),(4,219,110),(9,399,386),(10,427,415),(20,543,350),(21,173,524),(11,118,68),(12,205,162),(17,505,494),(22,487,455),(23,171,361),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,154,76),(18,291,252),(8,172,144),(16,400,387),(19,176,533),(13,54,104),(3,80,8),(4,364,297),(9,94,84),(10,473,460),(20,318,127),(21,493,308),(11,465,426),(12,202,174),(17,436,430),(22,78,62),(23,402,26),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,103,106),(18,75,116),(8,79,108),(16,406,413),(19,376,193),(14,63,169),(3,113,181),(4,223,305),(9,23,32),(10,366,377),(20,96,473),(21,338,168),(11,153,177),(12,234,268),(17,134,141),(22,50,64),(23,506,131),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,114,82),(18,84,133),(8,40,78),(16,154,165),(19,92,481),(15,67,120),(5,145,33),(6,46,77),(9,30,44),(10,281,295),(20,214,40),(21,413,232),(11,50,92),(12,389,425),(17,409,418),(22,115,144),(23,490,118),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,124,136),(18,21,90),(8,210,257),(16,383,404),(19,347,163),(13,126,33),(3,327,38),(4,292,410),(9,26,40),(10,206,222),(20,331,149),(21,496,324),(11,518,22),(12,181,225),(17,119,127),(22,360,388),(23,411,38),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,91,53),(18,13,156),(8,359,477),(16,72,438),(19,117,68),(15,37,122),(5,46,144),(6,22,123),(9,276,154),(10,469,346),(20,79,38),(21,153,105),(11,19,149),(12,79,194),(17,344,2),(22,432,504),(23,336,33),(24,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,65,113),(18,162,405),(8,399,105),(16,59,447),(19,296,257),(15,104,57),(5,132,6),(6,140,15),(9,204,102),(10,203,107),(20,103,62),(21,159,123),(11,82,288),(12,54,246),(17,28,241),(22,145,256),(23,342,45),(24,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,75,3),(18,109,360),(8,85,285),(16,291,197),(19,531,499),(13,14,118),(3,287,374),(4,138,232),(9,200,98),(10,137,41),(20,211,177),(21,244,208),(11,11,222),(12,362,57),(17,270,490),(22,386,502),(23,254,514),(24,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,154,76),(18,324,252),(8,202,469),(16,199,127),(19,330,302),(14,126,57),(3,363,231),(4,142,15),(9,301,234),(10,75,3),(20,322,299),(21,421,391),(11,39,340),(12,399,172),(17,447,137),(22,523,104),(23,25,290),(24,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,164,53),(18,333,275),(8,164,434),(16,437,366),(19,43,14),(15,97,61),(5,97,51),(6,17,122),(9,306,244),(10,478,412),(20,453,425),(21,481,457),(11,491,252),(12,20,323),(17,183,415),(22,25,189),(23,13,272),(24,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,9,68),(18,36,53),(8,479,329),(16,37,471),(19,71,52),(15,91,66),(5,17,27),(6,85,97),(9,56,3),(10,171,122),(20,126,110),(21,167,149),(11,203,38),(12,542,366),(17,471,173),(22,127,334),(23,352,63),(24,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,73,159),(18,364,393),(8,159,16),(16,107,56),(19,37,17),(14,59,8),(3,266,325),(4,333,404),(9,71,28),(10,266,219),(20,13,551),(21,78,62),(11,62,459),(12,18,398),(17,407,113),(22,9,215),(23,58,323),(24,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,134,113),(18,64,108),(8,200,70),(16,425,377),(19,227,210),(15,13,143),(5,32,64),(6,133,13),(9,240,194),(10,215,173),(20,468,449),(21,485,471),(11,8,401),(12,529,378),(17,403,111),(22,305,509),(23,18,282),(24,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,20,53),(18,402,39),(8,268,149),(16,453,420),(19,49,28),(14,149,115),(3,332,28),(4,127,238),(9,152,110),(10,166,124),(20,465,448),(21,506,492),(11,151,15),(12,190,68),(17,150,391),(22,232,449),(23,540,248),(24,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,44,53),(18,94,211),(8,196,135),(16,95,70),(19,219,212),(14,184,164),(3,107,353),(4,262,100),(9,480,463),(10,5,474),(20,31,23),(21,84,75),(11,120,54),(12,527,459),(17,92,351),(22,287,535),(23,62,330),(24,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,89,120),(18,299,131),(8,436,466),(16,146,157),(19,255,261),(13,55,60),(3,96,168),(4,373,34),(9,81,87),(10,109,120),(20,57,60),(21,54,57),(11,51,79),(12,266,305),(17,17,296),(22,526,261),(23,495,215),(24,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,130,8),(18,271,113),(8,333,366),(16,435,444),(19,396,403),(14,122,134),(3,415,91),(4,368,48),(9,485,13),(10,127,141),(20,491,495),(21,519,522),(11,268,311),(12,146,184),(17,52,324),(22,221,525),(23,554,265),(24,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,88,82),(18,58,370),(8,107,193),(16,2,25),(19,21,31),(15,145,6),(5,134,63),(6,142,66),(9,318,346),(10,365,390),(20,168,179),(21,177,189),(11,386,485),(12,467,19),(17,57,337),(22,398,164),(23,365,85),(24,0,149),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,41,152),(18,82,404),(8,348,435),(16,152,177),(19,457,471),(14,65,98),(3,135,344),(4,233,40),(9,2,36),(10,4,34),(20,379,393),(21,435,444),(11,279,378),(12,314,401),(17,256,538),(22,500,264),(23,48,329),(24,0,150),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,155,8),(18,380,284),(8,270,350),(16,63,99),(19,549,5),(14,156,186),(3,185,410),(4,94,317),(9,337,366),(10,458,486),(20,58,68),(21,91,101),(11,238,338),(12,489,51),(17,535,280),(22,276,41),(23,64,350),(24,0,151),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,51,127),(18,91,5),(8,309,400),(16,385,417),(19,184,196),(15,68,83),(5,3,95),(6,47,129),(9,14,47),(10,410,438),(20,507,520),(21,499,512),(11,178,284),(12,464,36),(17,531,276),(22,562,338),(23,30,318),(24,0,152),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,13,46),(18,219,220),(8,382,71),(16,139,189),(19,61,84),(14,193,235),(3,366,369),(4,145,149),(9,421,469),(10,228,286),(20,398,421),(21,441,458),(11,344,528),(12,290,472),(17,480,238),(22,209,17),(23,57,340),(24,0,153),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,154,76),(18,240,252),(8,202,367),(16,67,127),(19,358,378),(14,101,153),(3,396,15),(4,252,282),(9,215,270),(10,425,479),(20,67,87),(21,118,141),(11,390,40),(12,112,299),(17,73,370),(22,324,134),(23,15,305),(24,0,154),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,139,53),(18,310,103),(8,231,67),(16,274,225),(19,537,152),(15,22,95),(5,83,79),(6,113,111),(9,113,60),(10,73,21),(20,401,12),(21,251,419),(11,275,98),(12,98,442),(17,366,333),(22,302,204),(23,451,245),(24,0,182),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,66,152),(18,357,163),(8,284,136),(16,367,315),(19,130,307),(14,33,167),(3,411,31),(4,257,293),(9,80,34),(10,397,347),(20,281,455),(21,186,347),(11,218,58),(12,296,132),(17,166,140),(22,512,419),(23,79,455),(24,0,183),(0,0,0)]
] = true := by decide +kernel

private def list22_6 : List ℕ := [1802040, 1808730, 1818180, 1818420, 1819148, 1820364, 1826708, 1827870, 1828890, 1829814, 1837080, 1837320, 1837374, 1838048, 1839264, 1846770, 1847498, 1848714, 1856220, 1856948, 1857240, 1987358, 1996808, 1998024, 2008440, 2009364, 2015708, 2016630, 2019390, 2026080, 2027340, 2035770, 2035824, 2036498, 2038290, 2044980, 2045948, 2047164, 2053508, 2054724]
private lemma col22_ok_6 : checkRows22 orbitTable list22_6 [
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,153,38),(18,251,85),(8,8,351),(16,216,173),(19,520,132),(14,21,165),(3,102,164),(4,215,285),(9,210,162),(10,71,25),(20,178,345),(21,61,219),(11,220,70),(12,278,134),(17,47,22),(22,400,327),(23,67,434),(24,0,184),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,64,16),(18,62,372),(8,24,420),(16,423,395),(19,10,203),(14,238,135),(3,220,412),(4,72,281),(9,214,183),(10,431,403),(20,72,252),(21,510,145),(11,236,148),(12,451,360),(17,252,236),(22,103,58),(23,120,493),(24,0,185),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,35,76),(18,206,197),(8,65,55),(16,410,408),(19,199,382),(14,100,263),(3,55,27),(4,407,386),(9,139,136),(10,168,165),(20,84,275),(21,520,162),(11,302,287),(12,426,420),(17,473,470),(22,387,383),(23,126,502),(24,0,186),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,148,97),(18,101,92),(8,462,457),(16,326,324),(19,306,488),(14,187,92),(3,128,106),(4,269,255),(9,467,466),(10,133,132),(20,310,502),(21,175,354),(11,257,253),(12,73,69),(17,216,215),(22,169,165),(23,149,528),(24,0,187),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,44,53),(18,210,211),(8,21,22),(16,160,161),(19,484,99),(15,81,29),(5,125,126),(6,109,110),(9,148,149),(10,82,83),(20,207,395),(21,52,225),(11,196,197),(12,48,49),(17,210,211),(22,454,456),(23,114,487),(24,0,188),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,57,106),(18,160,173),(8,189,199),(16,392,396),(19,167,357),(13,139,91),(3,275,295),(4,55,78),(9,141,145),(10,14,18),(20,324,516),(21,142,317),(11,123,133),(12,361,374),(17,459,462),(22,125,129),(23,31,406),(24,0,189),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,56,68),(18,331,416),(8,339,398),(16,238,257),(19,501,136),(15,74,35),(5,52,110),(6,25,82),(9,378,397),(10,264,289),(20,445,78),(21,263,454),(11,471,531),(12,32,95),(17,499,508),(22,561,34),(23,464,270),(24,0,190),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,118,159),(18,234,326),(8,14,87),(16,311,338),(19,478,102),(14,37,232),(3,362,141),(4,178,359),(9,393,422),(10,363,384),(20,325,528),(21,178,368),(11,318,402),(12,46,119),(17,435,453),(22,436,489),(23,153,535),(24,0,191),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,147,3),(18,375,59),(8,390,472),(16,329,355),(19,86,291),(14,130,60),(3,331,133),(4,9,211),(9,345,374),(10,100,123),(20,323,524),(21,199,393),(11,409,501),(12,221,313),(17,290,302),(22,210,257),(23,94,476),(24,0,192),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,28,3),(18,303,4),(8,227,308),(16,376,409),(19,337,525),(13,56,20),(3,120,326),(4,385,191),(9,68,92),(10,236,268),(20,338,542),(21,144,333),(11,181,274),(12,346,435),(17,143,160),(22,402,453),(23,37,419),(24,0,193),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,145,31),(18,89,268),(8,141,281),(16,382,433),(19,529,187),(14,68,20),(3,145,90),(4,240,196),(9,474,41),(10,130,179),(20,116,317),(21,528,185),(11,425,37),(12,379,9),(17,369,398),(22,375,458),(23,136,527),(24,0,194),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,91,53),(18,387,156),(8,57,203),(16,297,351),(19,80,293),(14,158,117),(3,202,160),(4,103,63),(9,321,372),(10,101,149),(20,340,549),(21,182,384),(11,369,5),(12,23,185),(17,118,148),(22,153,234),(23,158,548),(24,0,195),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,40,16),(18,9,192),(8,63,213),(16,461,27),(19,369,552),(13,49,25),(3,306,269),(4,150,114),(9,299,349),(10,423,471),(20,26,221),(21,365,25),(11,460,71),(12,325,493),(17,424,455),(22,516,32),(23,376,195),(24,0,196),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,155,8),(18,99,284),(8,96,250),(16,134,180),(19,265,473),(15,69,46),(5,9,146),(6,49,40),(9,482,52),(10,49,98),(20,236,444),(21,60,254),(11,323,498),(12,539,166),(17,112,146),(22,440,531),(23,122,511),(24,0,197),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,2,62),(18,34,237),(8,267,417),(16,364,419),(19,504,156),(13,127,105),(3,356,355),(4,304,299),(9,476,50),(10,465,33),(20,354,9),(21,152,346),(11,245,429),(12,319,506),(17,358,388),(22,106,212),(23,43,426),(24,0,198),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,65,113),(18,118,405),(8,91,314),(16,281,361),(19,262,477),(14,267,250),(3,36,189),(4,21,166),(9,251,322),(10,329,398),(20,356,20),(21,190,397),(11,447,145),(12,533,230),(17,336,377),(22,426,555),(23,162,559),(24,0,199),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,125,68),(18,231,117),(8,138,352),(16,121,194),(19,435,85),(15,136,123),(5,102,11),(6,20,79),(9,415,483),(10,276,351),(20,254,470),(21,67,266),(11,375,94),(12,514,218),(17,331,373),(22,155,286),(23,128,522),(24,0,200),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,138,120),(18,180,69),(8,301,53),(16,353,434),(19,116,339),(13,44,34),(3,195,384),(4,218,412),(9,407,481),(10,202,284),(20,370,34),(21,156,362),(11,310,23),(12,297,29),(17,46,85),(22,392,529),(23,50,437),(24,0,201),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,36,8),(18,257,221),(8,133,424),(16,266,374),(19,430,89),(14,132,136),(3,280,221),(4,344,287),(9,174,274),(10,67,162),(20,372,44),(21,193,412),(11,506,286),(12,511,300),(17,26,78),(22,140,317),(23,168,8),(24,0,202),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,98,127),(18,383,361),(8,178,474),(16,109,206),(19,35,274),(15,54,58),(5,40,20),(6,139,116),(9,338,435),(10,12,112),(20,269,493),(21,71,278),(11,452,235),(12,495,279),(17,18,74),(22,429,39),(23,133,532),(24,0,203),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,64,16),(18,400,372),(8,24,323),(16,287,395),(19,36,275),(14,218,224),(3,254,207),(4,171,128),(9,124,232),(10,293,392),(20,368,41),(21,211,431),(11,45,383),(12,163,499),(17,416,478),(22,481,80),(23,108,505),(24,0,204),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,77,97),(18,315,384),(8,12,384),(16,29,480),(19,64,429),(15,23,59),(5,87,131),(6,114,16),(9,97,64),(10,200,167),(20,128,492),(21,343,157),(11,418,291),(12,168,53),(17,492,206),(22,181,396),(23,545,445),(24,0,236),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,49,159),(18,47,208),(8,54,17),(16,15,7),(19,245,42),(15,92,138),(5,24,140),(6,89,55),(9,27,15),(10,430,421),(20,145,517),(21,351,172),(11,486,448),(12,148,109),(17,174,437),(22,452,151),(23,551,456),(24,0,237),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,61,46),(18,411,168),(8,223,197),(16,241,237),(19,489,299),(13,147,46),(3,398,340),(4,409,336),(9,22,10),(10,361,353),(20,266,76),(21,443,259),(11,406,365),(12,468,438),(17,421,151),(22,121,393),(23,465,362),(24,0,238),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,112,152),(18,228,107),(8,147,206),(16,90,110),(19,547,385),(14,265,119),(3,101,251),(4,97,251),(9,406,427),(10,1,23),(20,49,427),(21,284,120),(11,488,9),(12,321,385),(17,190,475),(22,376,123),(23,189,98),(24,0,239),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,161,152),(18,166,43),(8,455,39),(16,140,163),(19,250,62),(13,140,50),(3,285,46),(4,64,229),(9,126,151),(10,143,164),(20,63,440),(21,230,64),(11,261,330),(12,437,515),(17,43,319),(22,5,331),(23,123,41),(24,0,240),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,160,113),(18,340,279),(8,130,247),(16,478,31),(19,16,413),(15,75,2),(5,60,16),(6,30,135),(9,363,402),(10,393,434),(20,176,10),(21,359,196),(11,60,183),(12,100,220),(17,77,365),(22,437,226),(23,563,469),(24,0,241),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,110,16),(18,365,311),(8,362,6),(16,145,182),(19,448,281),(14,217,77),(3,313,223),(4,324,235),(9,53,88),(10,36,77),(20,385,218),(21,79,450),(11,504,97),(12,485,91),(17,272,31),(22,542,333),(23,229,145),(24,0,242),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,7,97),(18,280,263),(8,389,61),(16,415,460),(19,551,395),(14,125,252),(3,30,401),(4,391,346),(9,458,24),(10,389,436),(20,513,341),(21,171,11),(11,7,165),(12,281,445),(17,295,54),(22,544,351),(23,178,88),(24,0,243),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,81,76),(18,97,138),(8,403,124),(16,132,196),(19,55,460),(14,69,220),(3,155,250),(4,247,338),(9,462,45),(10,260,332),(20,405,248),(21,86,464),(11,14,237),(12,456,145),(17,500,265),(22,252,79),(23,237,155),(24,0,244),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,57,106),(18,114,173),(8,224,426),(16,60,135),(19,349,189),(14,243,139),(3,180,304),(4,340,58),(9,256,329),(10,454,37),(20,74,476),(21,295,147),(11,63,294),(12,270,509),(17,94,401),(22,361,205),(23,198,117),(24,0,245),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,4,159),(18,124,269),(8,354,161),(16,34,129),(19,343,192),(14,2,188),(3,53,348),(4,26,319),(9,238,326),(10,455,62),(20,91,500),(21,274,138),(11,26,343),(12,77,369),(17,464,246),(22,310,186),(23,261,184),(24,0,246),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,115,120),(18,157,305),(8,360,167),(16,198,289),(19,50,467),(13,123,63),(3,159,43),(4,76,369),(9,212,304),(10,291,382),(20,320,171),(21,461,312),(11,113,417),(12,368,150),(17,230,10),(22,96,545),(23,475,403),(24,0,247),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,65,113),(18,238,405),(8,399,208),(16,354,447),(19,511,373),(15,137,84),(5,108,74),(6,23,131),(9,396,1),(10,404,8),(20,545,389),(21,159,16),(11,520,288),(12,54,356),(17,460,241),(22,31,485),(23,223,151),(24,0,248),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,116,53),(18,161,334),(8,470,287),(16,389,5),(19,352,206),(14,96,266),(3,130,56),(4,221,158),(9,308,414),(10,352,452),(20,544,388),(21,176,38),(11,122,466),(12,231,40),(17,201,520),(22,530,418),(23,188,110),(24,0,249),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,26,31),(18,381,207),(8,482,346),(16,108,222),(19,404,266),(14,45,237),(3,238,302),(4,82,152),(9,313,431),(10,223,344),(20,437,295),(21,92,490),(11,138,530),(12,404,255),(17,396,199),(22,237,163),(23,247,172),(24,0,250),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,36,8),(18,392,221),(8,440,317),(16,341,456),(19,125,538),(15,55,14),(5,47,81),(6,141,26),(9,324,441),(10,140,262),(20,1,418),(21,165,28),(11,32,443),(12,30,413),(17,144,481),(22,312,233),(23,231,160),(24,0,251),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,48,62),(18,329,181),(8,125,4),(16,86,209),(19,379,238),(13,113,70),(3,45,162),(4,139,264),(9,316,438),(10,72,192),(20,121,539),(21,249,119),(11,509,364),(12,348,213),(17,382,187),(22,546,483),(23,141,74),(24,0,252),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,47,22),(18,96,8),(8,280,218),(16,430,79),(19,155,11),(15,47,17),(5,117,61),(6,57,145),(9,69,211),(10,325,462),(20,232,106),(21,380,250),(11,303,223),(12,1,469),(17,425,235),(22,412,381),(23,16,507),(24,0,253),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,59,76),(18,31,378),(8,442,383),(16,175,316),(19,398,272),(13,106,76),(3,246,103),(4,321,180),(9,66,208),(10,251,396),(20,352,219),(21,469,340),(11,221,166),(12,330,262),(17,136,484),(22,82,52),(23,484,423),(24,0,254),(0,0,0)]
] = true := by decide +kernel

private def list22_7 : List ℕ := [2055398, 2057190]
private lemma col22_ok_7 : checkRows22 orbitTable list22_7 [
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,9,68),(18,121,53),(8,479,428),(16,328,471),(19,305,174),(15,118,96),(5,133,91),(6,112,63),(9,252,392),(10,372,27),(20,18,442),(21,167,43),(11,103,38),(12,542,484),(17,359,173),(22,19,552),(23,238,169),(24,0,255),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,60,8),(18,35,410),(8,64,27),(16,362,28),(19,128,550),(14,62,24),(3,203,119),(4,62,380),(9,165,310),(10,317,466),(20,15,441),(21,183,65),(11,241,201),(12,196,157),(17,102,457),(22,519,503),(23,197,130),(24,0,256),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3 ++ (list22_4 ++ (list22_5 ++ (list22_6 ++ (list22_7)))))))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (forall_append (checkRows22_sound orbitTable_ok col22_ok_3) (forall_append (checkRows22_sound orbitTable_ok col22_ok_4) (forall_append (checkRows22_sound orbitTable_ok col22_ok_5) (forall_append (checkRows22_sound orbitTable_ok col22_ok_6) (checkRows22_sound orbitTable_ok col22_ok_7)))))))

set_option maxRecDepth 4096 in
private def list23 : List ℕ := [2858, 12308, 23648, 32130, 34314, 34890, 41580, 41874, 42548, 61448, 70898, 72114, 202524, 211680, 212940, 222098, 240270, 242790, 249774, 261114, 269348, 269640, 270564, 411390, 420840, 429998, 437558, 439740, 448898, 449190, 459564, 607658, 609840, 611340, 619290, 627480, 636008, 637224, 646620, 648564, 654908, 655830, 656798, 657090, 664358, 817448, 826224, 843908, 844830, 855248, 864698, 1004558, 1016190, 1025348, 1027140, 1032908, 1033830, 1034798, 1042358, 1053698, 1053990, 1055490, 1062420, 1064940, 1213380, 1214640, 1223124, 1224090, 1225590, 1233248, 1241970, 1242698, 1250258, 1251474, 1252440, 1402674, 1413090, 1421574, 1422248, 1422540, 1423464, 1430970, 1431024, 1433490, 1440180, 1441440, 1442940, 1449630, 1450598, 1450890, 1459320, 1459374, 1461840, 1600830, 1602090, 1612464, 1620990, 1629180, 1629474, 1630148, 1631940, 1637708, 1638870, 1639598, 1648374, 1649340, 1650264, 1656608, 1657770, 1657824, 1658498, 1659714, 1809698, 1809990, 1810914, 1817258, 1827630, 1827924, 1828598, 1836158, 1838340, 1839840, 1845608, 1847790, 1855058, 1858740, 1988574, 1997730, 2007180, 2008148, 2017890, 2026320, 2026374, 2027048, 2028264, 2054430, 2054670, 2056614]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [13230, 22680, 32424, 33098, 33390, 40658, 41820, 43764, 51030, 60480, 60720, 60774, 69008, 71190, 223314, 230580, 230820, 231548, 232764, 240998, 249720, 268620, 400974, 410424, 429030, 429270, 429324, 430290, 431790, 438720, 439448, 441240, 448224, 457620, 460140, 467798, 468090, 598208, 608580, 608874, 618998, 637170, 639690, 646380, 665280, 665520, 666540, 797874, 807030, 808290, 818664, 825930, 826170, 835380, 835620, 836348, 837564, 838140, 845124, 847014, 847590, 1005774, 1017114, 1023458, 1024380, 1024620, 1034070, 1043280, 1051808, 1052730, 1061258, 1062474, 1064364, 1203008, 1205190, 1206690, 1232520, 1232574, 1241730, 1252148, 1253364, 1253940, 1262814, 1403640, 1405140, 1412798, 1420358, 1421280, 1431990, 1432914, 1440474, 1441148, 1452390, 1458158, 1460340, 1591674, 1603590, 1611540, 1619730, 1620024, 1621914, 1628258, 1630440, 1631364, 1638630, 1638924, 1639890, 1650840, 1660290, 1788908, 1790124, 1799280, 1799574, 1818474, 1819440, 1820940, 1830390, 1846530, 1846824, 1849290, 1855980, 1856274, 1858164, 1998990, 2000490, 2016870, 2016924, 2017598, 2018814, 2025158, 2028840, 2034608, 2035530, 2036790, 2037714, 2044058, 2045220, 2045274, 2046240, 2047740, 2055690]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([2858, 4074, 12308, 13230, 13524, 14490, 15990, 22680, 23648, 23940, 24864, 31208, 32130, 32370, 32424, 33098, 33390, 34314, 34890, 40658, 41580, 41820, 41874, 42548, 42840, 43764, 44340, 50108, 51030, 51270, 51324, 51998, 52290, 53214, 53790, 59558, 60480, 60720, 60774, 61448, 61740, 62664, 63240, 69008, 69930, 70170, 70224, 70898, 71190, 72114, 72690] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([2858, 4074, 12308, 13230, 13524, 14490, 15990, 22680, 23648, 23940, 24864, 31208, 32130, 32370, 32424, 33098, 33390, 34314, 34890, 40658, 41580, 41820, 41874, 42548, 42840, 43764, 44340, 50108, 51030, 51270, 51324, 51998, 52290, 53214, 53790, 59558, 60480, 60720, 60774, 61448, 61740, 62664, 63240, 69008, 69930, 70170, 70224, 70898, 71190, 72114, 72690] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([2858, 12308, 23648, 32130, 34314, 34890, 41580, 41874, 42548, 61448, 70898, 72114, 202524, 211680, 212940, 222098, 240270, 242790, 249774, 261114, 269348, 269640, 270564, 411390, 420840, 429998, 437558, 439740, 448898, 449190, 459564, 607658, 609840, 611340, 619290, 627480, 636008, 637224, 646620, 648564, 654908, 655830, 656798, 657090, 664358, 817448, 826224, 843908, 844830, 855248, 864698, 1004558, 1016190, 1025348, 1027140, 1032908, 1033830, 1034798, 1042358, 1053698, 1053990, 1055490, 1062420, 1064940, 1213380, 1214640, 1223124, 1224090, 1225590, 1233248, 1241970, 1242698, 1250258, 1251474, 1252440, 1402674, 1413090, 1421574, 1422248, 1422540, 1423464, 1430970, 1431024, 1433490, 1440180, 1441440, 1442940, 1449630, 1450598, 1450890, 1459320, 1459374, 1461840, 1600830, 1602090, 1612464, 1620990, 1629180, 1629474, 1630148, 1631940, 1637708, 1638870, 1639598, 1648374, 1649340, 1650264, 1656608, 1657770, 1657824, 1658498, 1659714, 1809698, 1809990, 1810914, 1817258, 1827630, 1827924, 1828598, 1836158, 1838340, 1839840, 1845608, 1847790, 1855058, 1858740, 1988574, 1997730, 2007180, 2008148, 2017890, 2026320, 2026374, 2027048, 2028264, 2054430, 2054670, 2056614] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([13230, 22680, 32424, 33098, 33390, 40658, 41820, 43764, 51030, 60480, 60720, 60774, 69008, 71190, 223314, 230580, 230820, 231548, 232764, 240998, 249720, 268620, 400974, 410424, 429030, 429270, 429324, 430290, 431790, 438720, 439448, 441240, 448224, 457620, 460140, 467798, 468090, 598208, 608580, 608874, 618998, 637170, 639690, 646380, 665280, 665520, 666540, 797874, 807030, 808290, 818664, 825930, 826170, 835380, 835620, 836348, 837564, 838140, 845124, 847014, 847590, 1005774, 1017114, 1023458, 1024380, 1024620, 1034070, 1043280, 1051808, 1052730, 1061258, 1062474, 1064364, 1203008, 1205190, 1206690, 1232520, 1232574, 1241730, 1252148, 1253364, 1253940, 1262814, 1403640, 1405140, 1412798, 1420358, 1421280, 1431990, 1432914, 1440474, 1441148, 1452390, 1458158, 1460340, 1591674, 1603590, 1611540, 1619730, 1620024, 1621914, 1628258, 1630440, 1631364, 1638630, 1638924, 1639890, 1650840, 1660290, 1788908, 1790124, 1799280, 1799574, 1818474, 1819440, 1820940, 1830390, 1846530, 1846824, 1849290, 1855980, 1856274, 1858164, 1998990, 2000490, 2016870, 2016924, 2017598, 2018814, 2025158, 2028840, 2034608, 2035530, 2036790, 2037714, 2044058, 2045220, 2045274, 2046240, 2047740, 2055690] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h23 hrem q hq
  have hq' : q % 198450 ∈ ([2858, 4074, 12308, 13230, 13524, 14490, 15990, 22680, 23648, 23940, 24864, 31208, 32130, 32370, 32424, 33098, 33390, 34314, 34890, 40658, 41580, 41820, 41874, 42548, 42840, 43764, 44340, 50108, 51030, 51270, 51324, 51998, 52290, 53214, 53790, 59558, 60480, 60720, 60774, 61448, 61740, 62664, 63240, 69008, 69930, 70170, 70224, 70898, 71190, 72114, 72690] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
