import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 59 classes mod 198450.
   Unconditionally proves 130/649 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (198 col-22 checks), H2 (166 col-23 checks), and H3 (155 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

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
private def orb1 : Orbit := (3556553, 3100366, [
  (360,2453720,1), (720,1807074,0), (1080,1160428,1), (1440,513782,1), (1800,3423689,0), (1919,2945577,0), 
  (2160,2777043,0), (2520,2130397,0), (2880,1483751,0), (3240,837105,1), (3600,190459,0), (3960,3100366,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 1284301901, [
  (6480,8748213356,0), (6599,6610140478,0), (7560,4950784721,1), (14040,2331868421,1), (14159,8443381888,1), (15120,8617267541,1), 
  (21600,5998351241,1), (21719,193795543,1), (22680,2200922606,0), (29160,9664834061,1), (29279,2027036953,0), (30240,5867405426,0), 
  (36720,3248489126,0), (36839,3860278363,0), (37800,9533888246,0), (44280,6914971946,1), (44399,5693519773,1), (45360,3117543311,1), 
  (51840,498627011,0), (51959,7526761183,0), (52920,6784026131,1), (59400,4165109831,0), (59519,9360002593,0), (60480,367681196,1), 
  (66960,7831592651,0), (67079,1110416248,1), (68040,4034164016,0), (74520,1415247716,1), (74639,2943657658,0), (75600,7700646836,1), 
  (82080,5081730536,1), (82199,4776899068,0), (83160,1284301901,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 249388623331, [
  (445680,83530837006,0), (1012680,239066024506,0), (1065600,339811349956,1), (1083600,19680433081,1), (1215659,184039999028,1), (1424700,150887942206,0), 
  (1680480,39013210006,0), (2615519,241906001453,0), (2880119,134483031953,1), (3333600,243379533706,0), (3385919,97781665328,0), (3692700,54456125956,1), 
  (3948480,301867676881,1), (4033019,77038702703,0), (4063259,311129528903,1), (4297619,328902016328,1), (4803419,292200649703,1), (4809719,340969571828,0), 
  (5103000,212060178331,1), (5197259,107378433278,0), (5960700,317310592831,0), (6227219,176102273078,0), (7371000,115628362081,0), (7887600,89671267456,0), 
  (8228700,220878776581,0), (8436719,34318371203,1), (8569019,339893169578,1), (9339419,195768833453,1), (9703019,136142073953,0), (10287659,350462649653,0), 
  (11214900,105886427956,0), (11914200,153998645956,0), (13105019,243461353328,1), (13823100,246490237456,0), (13881719,148105939328,0), (14182200,57566829706,0), 
  (14239019,39710257703,1), (14408100,81894508081,1), (15299219,342524923703,1), (15524219,287840726828,1), (15592500,215170882081,1), (15656519,234129242078,1), 
  (15686759,108933785153,1), (15957659,50279737778,0), (16091100,150058421206,0), (16676100,344748974956,0), (16993919,167772499703,0), (17017200,116670200956,1), 
  (17168400,301860764206,1), (17375159,244698722153,1), (17860500,118739065831,0), (18417719,51674123078,1), (18427500,274274253331,1), (18718200,223989480331,0), 
  (18775019,302564724578,1), (18805259,177369267653,0), (19285200,20238384706,1), (19436400,205428947956,0), (19835219,246093107453,0), (20493659,313134204653,0), 
  (21529919,71340683453,1), (21610019,332116410203,0), (21808980,171218119381,0), (21911159,148266905903,1), (22611600,142281661831,0), (22947419,265759667828,0), 
  (22963500,81410620831,0), (23575619,98709938828,1), (23972400,12565315456,1), (24076980,74786303131,0), (24081419,62008572203,1), (24371219,149661291203,0), 
  (24671700,60677533456,0), (24897600,85005211831,0), (25029659,216702388403,1), (25238700,216212720956,0), (25505219,305196478703,1), (26146019,235684593953,0), 
  (27094680,207958987006,0), (27506700,119780904706,1), (27762480,7906172506,0), (27877259,343791918278,0), (29132219,357831561203,0), (29294759,178924619528,0), 
  (29362680,111527170756,0), (29415600,212272496206,0), (29925900,208539651706,1), (30030480,270760639381,0), (30034919,159995740328,0), (30041219,208764662453,0), 
  (30492900,4788556081,1), (30946619,31829808203,0), (31630680,15095354506,1), (32042700,286203555331,0), (32268600,310531233706,0), (32865480,329864010631,1), 
  (33800519,207688260203,1), (33830759,82492803278,1), (33898680,277949821381,1), (34020000,240056512081,0), (34065119,100265290703,0), (34310700,189771739081,1), 
  (34570919,63563924078,0), (35133480,233432194381,0), (35218019,42820961453,0), (35519159,218257740278,1), (35721000,347375791456,0), (35988419,257982908453,0), 
  (37689419,131999406578,0), (38204100,108063920581,0), (38222100,147219286831,1), (38366759,345347270153,0), (39406500,280495660831,0), (39500759,141596174528,0), 
  (39564900,337633857331,1), (39621719,100629953,1), (39754019,305675428328,0), (40018619,198252458828,1), (40264200,26459792206,0), (40490100,50787470581,0), 
  (40524419,161551092203,1), (40755719,155635817453,0), (40831200,181994979706,1), (41086980,70120247506,0), (41189159,277361111528,1), (42241500,339599032081,1), 
  (42532200,289314259081,0), (42758100,313641937456,0), (42872519,14824627703,0), (43250400,270753726706,1), (43642919,229986574703,1), (44036759,45164358278,1), 
  (44290019,209243612078,1), (44388180,281060525131,1), (44509500,243167215831,0), (44554619,101820642578,0), (44955180,77309429506,1), (45026100,217210121206,1), 
  (45066719,113888198078,0), (45291719,59204001203,1), (45367200,348417630331,0), (45424019,5492516453,1), (45622980,236542898131,1), (45725159,180929295278,0), 
  (46709219,253622985578,0), (47294100,120778304956,0), (47673119,170256125078,0), (48178919,133554758453,0), (48353400,233425281706,1), (48826019,112811795828,0), 
  (49090619,5388826328,0), (49602719,17456381828,1), (49827719,322058468078,1), (50908680,273283765756,1), (50961600,14742808081,1), (51020219,211875366203,1), 
  (51320700,185105683456,1), (51678659,278916463403,0), (52714919,37122942203,1), (53176680,176851949506,1), (53247600,316752641206,0), (53626619,268243293203,0), 
  (54363719,225626651828,0), (54411480,132334322506,1), (54496019,171915167078,1), (54760619,64492197578,0), (54999000,246277919581,1), (55497600,181165458706,0), 
  (55913519,7047868328,1), (55943759,241138694528,1), (56574900,332967801706,1), (56679480,35902506256,0), (57250919,299977409078,1), (57267000,149846103331,0), 
  (57632159,17617348403,0), (57834000,305381290831,1), (58350600,279424196206,1), (59032019,75483350828,1), (59062259,309574177028,1), (59980680,246842783881,1), 
  (60092219,19011733703,0), (60102000,208949474581,0), (60317219,323613819953,0), (60392700,158664701581,0), (60449519,269902335203,0), (61110900,140104169206,1), 
  (61215480,202325156881,0), (62168159,280471815278,0), (63483480,105893340631,0), (63568019,338337817703,0), (63666180,179962653256,1), (63719100,280707978706,1), 
  (64078200,91784570956,0), (64645200,247319758456,0), (65286659,348907297778,1), (65488500,249388623331,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 5192330068, [
  (18720,158568787918,1), (117119,240533019959,0), (343800,237912471568,1), (428400,171027403318,1), (517799,189164932034,0), (1477800,21718560943,0), 
  (2063819,231615669209,0), (2551500,327150168193,0), (2687519,19465673459,1), (2895300,200584026568,1), (2979900,133698958318,0), (3027600,241230555568,0), 
  (3420720,228559622293,1), (3685500,110956257568,0), (3745800,307903305943,1), (3981420,75754941418,1), (4029300,343676399068,0), (4083599,206550309659,1), 
  (4519919,225181943834,1), (5115420,218847313918,0), (5295600,168129017443,1), (5937419,134971535084,1), (6139019,251484672209,1), (6220919,332501223209,1), 
  (6637619,112994166209,1), (6939900,160041187693,1), (7790519,341423511584,1), (8903099,330978459659,1), (9186599,169221864659,1), (10756919,259399685084,0), 
  (10890119,201649223084,0), (11290799,150281135159,1), (11574299,347810823284,1), (12376019,285702413459,1), (12943019,321475506584,0), (13120319,30975277334,0), 
  (13620420,214181258293,0), (13752900,55931364568,0), (14518800,230135712193,0), (14802300,265908805318,1), (14886900,199023737068,0), (15652800,13941801568,1), 
  (15707099,41683010909,0), (15888420,141079720168,0), (16068600,90361423693,1), (17010000,355146501943,1), (17070300,192807267193,1), (17202600,233453796193,1), 
  (17410619,74110369334,0), (17527799,184498876409,0), (17694119,271640057459,0), (17811299,22742281409,1), (17860500,103179498193,1), (18896519,158163559709,0), 
  (19470600,160352258068,0), (19697400,332685245818,1), (20548019,248102399084,1), (21114900,152264428318,1), (21660599,237657347159,0), (21944099,75900752159,0), 
  (22227599,273430440284,1), (22248900,295356800818,0), (23647619,108328110584,0), (23716019,282591709709,1), (23999519,120835114709,1), (24214619,144101203709,1), 
  (25659900,121256143318,0), (25877819,296940447959,1), (26425800,295460490943,1), (26661420,63312126418,0), (26709300,331233584068,1), (26793900,264348515818,0), 
  (27499500,241605815068,0), (27795420,206404498918,1), (27843300,115039673443,1), (27927900,48154605193,1), (28181099,110118493409,0), (28333919,290506722584,1), 
  (28368720,143015269168,0), (28633500,25411904443,0), (28652220,178788362293,1), (28750619,70999665584,0), (28917000,61184997568,0), (28977300,258132045943,0), 
  (29061900,191246977693,0), (29109600,298778574943,0), (29751419,200296313834,1), (30051000,204277370068,0), (30111300,41938135318,1), (30168119,340075539959,0), 
  (30195900,334339350193,1), (30236519,155052855959,0), (30285299,91177763909,0), (30451619,178318944959,1), (30980819,259612002959,1), (31245300,185030507818,0), 
  (31661100,261450129943,0), (31887900,74496834568,1), (33000599,234546643409,0), (33284099,72790048409,1), (34570919,324724463834,0), (34987619,105217406834,1), 
  (35271119,302747094959,1), (35289900,144487668943,1), (35988419,234514055084,0), (36405119,15006998084,1), (37501319,132073149209,0), (38007720,281441586043,0), 
  (38125019,279209436584,0), (39141720,65247675418,1), (39237599,268764384659,0), (39425220,101020768543,0), (39466800,144591359068,1), (39702420,271729277668,0), 
  (39750300,180364452193,1), (39804599,304537477784,1), (39834900,113479383943,0), (40540500,90736683193,0), (40836420,55535367043,1), (40884300,323456824693,0), 
  (41091419,197185610084,0), (41224619,139435148084,0), (41576519,151942152209,0), (41625299,88067060159,1), (41674500,233829055693,1), (41791619,175208241209,1), 
  (41908799,285596748284,1), (41958000,269602148818,0), (42253920,234400832668,0), (42661019,206107898459,1), (43152300,250355286568,1), (43236900,183470218318,0), 
  (43387920,18206922043,1), (43454819,328047485459,0), (43738319,166290890459,1), (44021819,4534295459,0), (44226000,196500610693,0), (44286300,34161375943,0), 
  (45758099,141225530909,0), (45836100,253673370568,1), (46062900,66720075193,1), (47328419,231403351334,1), (47530019,347916488459,0), (47745119,11896294334,0), 
  (47813519,186159893459,1), (48330900,352904820193,0), (48429299,158057894534,1), (48898019,240325639709,0), (49181519,78569044709,0), (50258819,38752036709,0), 
  (51741900,178804162693,0), (52431419,194074906334,1), (52447500,156061461943,1), (52466220,309437919793,1), (52564619,136324444334,1), (52791300,29495320318,0), 
  (52848119,333854132459,0), (53026920,156633238918,0), (53565419,265621092584,1), (53600220,93244009168,0), (53848919,103864497584,1), (53865000,334926927568,0), 
  (53982119,46114035584,0), (54050519,220377634709,1), (54160920,299725611418,1), (54265619,243643723709,1), (54334019,58621039709,0), (54382799,354032230784,1), 
  (54666299,192275635784,1), (54734220,236336381668,1), (54999000,118733016943,0), (55191600,356326594318,1), (55418519,112786785959,0), (55427400,284568090193,1), 
  (55475100,32813404318,0), (55702019,310316474084,1), (55868220,20142471043,1), (56212319,234726372959,0), (56428920,226624073293,0), (57327300,242578527193,1), 
  (57562920,10430162668,0), (58668419,228292647584,0), (58801619,170542185584,0), (58951919,66536052584,1), (59085119,8785590584,0), (59202299,119174097659,0), 
  (60011100,245896611193,0), (60237900,58943315818,1), (60854519,290368469084,1), (61031819,359154522959,0), (61371900,202035688318,1), (61939019,344534215334,0), 
  (63618599,10575973409,0), (64373220,15476415418,0), (65188919,100753793834,0), (65488500,5192330068,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 49430282056, [
  (358139,12868669853,1), (383339,327706452728,0), (2268000,312284748931,0), (2349900,262893686056,1), (3501839,36855652103,0), (4536000,215852932681,0), 
  (4894139,275723136728,0), (6053339,27523540853,0), (6885900,70030053556,1), (9455339,134842820228,1), (10564139,334826507978,0), (10589339,290378007728,1), 
  (13324500,111644357056,0), (15100139,238394691728,0), (15107400,169572573556,0), (15125339,193946191478,0), (15674400,325107761056,1), (16542839,29078892728,0), 
  (17375400,73140757306,0), (17860500,278067007681,0), (19636139,141962875478,0), (20128500,181635191431,0), (21053639,336381859853,1), (24172139,45531059228,0), 
  (25589639,239950043603,0), (26163900,328218464806,1), (28917000,77426615806,0), (30150839,99069727103,0), (31185000,340281082681,1), (32967900,38923016056,0), 
  (33453000,243849266431,0), (34686839,2637910853,1), (35721000,147417450181,1), (36104339,197056895228,1), (38921400,234897352306,1), (39197639,309940877978,0), 
  (39222839,265492377728,0), (39406500,80537319556,0), (39488400,31146256681,0), (41674500,343391786431,1), (41756400,294000723556,0), (41774339,256160266478,1), 
  (43942500,246959970181,0), (44024400,197568907306,0), (45176339,4193262728,1), (46210500,150528153931,1), (46285139,204176950478,0), (49403639,272612432978,1), 
  (49977900,34256960431,0), (50821139,107745134228,1), (52245900,297111427306,1), (52263839,257715618353,1), (55357139,11313317978,0), (57267000,309174045181,1), 
  (57348900,259782982306,1), (59049900,7815978556,0), (59535000,212742228931,1), (59893139,274167784853,0), (59918339,229719284603,0), (61310639,109300486103,0), 
  (61335839,64851985853,1), (63302400,96471035431,1), (64429139,177735968603,0), (65488500,49430282056,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 116260583518, [
  (1134000,259352956018,0), (1997100,336325592143,1), (2268000,43159045393,1), (2280600,12812402143,1), (2582039,346877282984,1), (3414600,155904774643,0), 
  (4548600,298997147143,1), (7445639,118793571359,1), (9386039,57581834234,0), (13399139,314767907609,1), (13682639,153011312609,0), (13922039,343766579234,1), 
  (14187600,78137180893,0), (14458500,144256917268,1), (15339539,253556170484,0), (15592500,287349289768,1), (15623039,91799575484,1), (16455600,5035642768,1), 
  (16726500,71155379143,0), (17860500,214247751643,0), (18723600,291220387768,0), (19919639,187229053859,1), (20203139,25472458859,0), (20442539,216227725484,1), 
  (24739139,311657203859,1), (26396039,52915778609,1), (26963039,88688871734,1), (28362600,70360421518,1), (28633500,136480157893,0), (29767500,279572530393,1), 
  (30976139,345874945109,0), (31259639,184118350109,0), (31543139,22361755109,0), (31764600,140351255893,0), (37496639,218336091359,0), (37736039,49805074859,1), 
  (37780139,56579496359,1), (39406500,58712564143,1), (40269600,135685200268,1), (41403600,278777572768,0), (41674500,344897309143,0), (42808500,128703398518,0), 
  (43955100,241449127768,1), (44017139,90797237609,1), (44256539,281552504234,0), (44805600,348768407143,1), (48836639,215225387609,0), (50493539,315770245484,1), 
  (52447500,267129715393,1), (53581500,50935804768,0), (54715500,194028177268,0), (55357139,87686533859,0), (55578600,271000813393,0), (55596539,278441800484,0), 
  (55849500,337120549768,0), (55862100,306773906518,1), (56712600,54806902768,1), (57014039,188231391734,1), (57297539,26474796734,1), (61310639,283660870109,0), 
  (61550039,115129853609,0), (61594139,121904275109,1), (61833539,312659541734,0), (65488500,116260583518,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 65867532074, [
  (29279,720039385237,1), (45360,753333060824,0), (68040,38368910924,1), (74520,287820688499,0), (97200,631553452874,1), (113400,725834439674,0), 
  (119999,348807999712,0), (136080,10870289774,1), (142560,260322067349,1), (165240,604054831724,1), (187920,947787596099,0), (188039,335058689137,0), 
  (204120,1042068582899,0), (210600,232823446199,0), (233280,576556210574,1), (278759,1022524217887,1), (294840,299605811849,1), (301320,549057589424,1), 
  (324000,892790353799,1), (340200,987071340599,1), (346799,1008774907312,1), (369360,521558968274,1), (408240,959572719449,0), (414720,150327582749,0), 
  (430920,244608569549,0), (437400,494060347124,0), (437519,637543521787,0), (460080,837793111499,0), (482760,122828961599,0), (498960,217109948399,0), 
  (505559,623794211212,0), (528120,810294490349,0), (544320,904575477149,1), (567000,189611327249,1), (573480,439063104824,1), (596160,782795869199,0), 
  (596279,252562825687,0), (612360,877076855999,0), (618840,67831719299,1), (635040,162112706099,0), (641520,411564483674,0), (657720,505845470474,1), 
  (664200,755297248049,0), (664319,238813515112,1), (686880,40333098149,0), (703080,134614084949,0), (709560,384065862524,0), (732240,727798626899,0), 
  (754920,12834476999,1), (755039,926279043862,0), (771120,107115463799,0), (777600,356567241374,1), (793800,450848228174,0), (822960,1044032770124,0), 
  (823079,912529733287,1), (845640,329068620224,0), (861840,423349607024,0), (891000,1016534148974,0), (907200,52118221499,1), (913799,541298347762,0), 
  (929880,395850985874,1), (959040,989035527824,0), (981720,274071377924,1), (981839,527549037187,0), (997920,368352364724,1), (1027080,961536906674,0), 
  (1049760,246572756774,0), (1065960,340853743574,0), (1072440,590305521149,1), (1072559,156317651662,1), (1088640,684586507949,0), (1117800,219074135624,1), 
  (1140599,142568341087,1), (1156680,657087886799,0), (1208520,535308278849,0), (1224720,629589265649,0), (1231319,830033869837,0), (1253880,164076893324,0), 
  (1292760,602090644499,0), (1299240,851542422074,1), (1299359,816284559262,0), (1321920,136578272174,0), (1344600,480311036549,0), (1360800,574592023349,1), 
  (1367280,824043800924,1), (1389960,109079651024,0), (1390079,445053173737,0), (1412640,452812415399,1), (1428840,547093402199,0), (1435320,796545179774,0), 
  (1451520,890826166574,1), (1458119,431303863162,0), (1480680,425313794249,0), (1519560,863327545424,1), (1526040,54082408724,0), (1548720,397815173099,1), 
  (1548839,60072477637,0), (1564920,492096159899,0), (1587600,835828924274,0), (1616760,370316551949,1), (1616879,46323167062,0), (1655640,808330303124,1), 
  (1684800,342817930799,0), (1707480,686550695174,1), (1707599,733788695812,1), (1723680,780831681974,1), (1746360,65867532074,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 584472572524, [
  (267419,602542663412,0), (737100,976110174649,0), (972000,319173981274,1), (1662239,202008448562,1), (3523500,431159316274,1), (4033800,453556383274,1), 
  (5103000,808443242524,0), (6075000,543144651274,0), (6585300,565541718274,1), (7367879,80850981362,1), (8388479,103248048362,0), (8391600,234207330274,0), 
  (9827039,381184984562,1), (9963119,815314799912,1), (10327619,361374245537,0), (10943100,346192665274,0), (11348219,383771312537,1), (12470879,192836316362,0), 
  (12644100,420849555274,1), (12757500,66540398149,0), (13729500,879100656274,1), (15066119,927300134912,1), (15309000,178525733149,1), (15576419,938498668412,0), 
  (16042979,271226050862,1), (16046100,570163335274,0), (16281000,991085991274,0), (17573879,304821651362,1), (18711000,327839513149,0), (20169119,1039285469912,1), 
  (21262500,439824848149,1), (24105719,663734650037,1), (27953100,14902715899,0), (29038500,473153816899,0), (31590000,585139151899,0), (33291119,865308253037,1), 
  (33436919,252588491537,1), (34020000,999751523149,1), (34311719,887705320037,1), (34651800,719521553899,0), (35607600,350858720899,1), (35988419,308581159037,0), 
  (36693000,809109821899,0), (36863219,943697987537,1), (37383239,985905793562,0), (37883819,966095054537,0), (41561100,612157835899,1), (42486239,20032279187,0), 
  (42986819,221540162,0), (43262100,686814725899,1), (45708300,126932489524,0), (46194419,532551829037,1), (46899000,179192312524,0), (47589239,132017614187,0), 
  (49212479,999130728362,0), (49215600,948113840899,0), (50641319,168199542662,1), (50651039,199208815187,0), (51297419,644537164037,0), (51880500,705790018774,1), 
  (52002000,403162982524,0), (52512300,425560049524,0), (53294879,10860146987,1), (53362800,462888494524,1), (53581500,780446908774,0), (54553500,515148317524,0), 
  (55744319,280184877662,1), (55754039,311194150187,1), (55890119,745323965537,1), (56870100,206210996524,1), (58397879,122845481987,0), (58571100,280867886524,1), 
  (58684500,1004417578774,1), (59656500,739118987524,1), (60346739,411980951687,1), (60847319,392170212662,1), (60857039,423179485187,0), (61122600,392853221524,1), 
  (61503419,868507834037,0), (61969979,201235216487,1), (62208000,851104322524,0), (64054919,924500501537,1), (66052379,290823484487,1), (67311000,1075074992524,1), 
  (68647619,1025287303037,1), (68671800,56941655149,0), (68890500,374500069399,0), (69012119,571346748662,0), (70032719,593743815662,0), (71155379,402808819487,0), 
  (71223300,168926990149,0), (72175979,425205886487,0), (73604819,672133550162,0), (73614539,703142822687,1), (73750619,59413788662,1), (73993500,598470739399,1), 
  (74260919,70612322162,0), (74844000,635799184399,0), (74965500,333172148149,0), (76431600,1064765231524,0), (78707819,784118885162,0), (78717539,815128157687,1), 
  (78853619,171399123662,0), (79363919,182597657162,0), (81915419,238590324662,0), (82498500,971755189399,0), (82620000,669128153149,0), (83310239,915914959187,0), 
  (83810819,896104220162,0), (83980800,728853665149,1), (84086100,322862387149,0), (86532300,840839000149,0), (87488100,472176167149,0), (88413239,1027900294187,0), 
  (88913819,1008089555162,1), (90036479,817154558987,1), (90153000,229852345024,1), (90274500,1005084158149,1), (90784800,1027481225149,1), (91740600,658818392149,1), 
  (91975619,1075280756162,1), (92826000,39210643774,1), (92996219,19818973787,0), (95139479,929139893987,0), (96568319,98208708287,1), (96578039,129217980812,0), 
  (97078619,109407241787,1), (97807500,565808350024,0), (97929000,263181313774,0), (98439300,285578380774,1), (99221879,1018728161987,1), (99395100,994774397149,0), 
  (99508500,640465240024,1), (100480500,375166648774,0), (101681039,241203315812,0), (101841300,434892160774,0), (102327419,686531664662,0), (102793979,19259047112,1), 
  (105583500,599137318774,1), (106273739,341990117312,1), (107163000,976421245024,0), (108135000,711122653774,1), (109325819,378172045787,0), (109981919,854509667162,1), 
  (110451600,402185332774,0), (110856719,411767646287,1), (111376739,453975452312,0), (112999979,243229717112,1), (113238000,935093323774,0), (113748300,957490390774,0), 
  (114438539,521166653312,0), (114704100,588827557774,1), (114817500,234518400649,1), (115668000,271846845649,0), (116299800,1069475725774,1), (116479739,565960787312,0), 
  (121062719,635738316287,0), (122185379,444803320112,0), (123444000,305175814399,0), (124134239,733938789812,1), (124634819,714128050787,1), (124644539,745137323312,1), 
  (124804800,364901326399,0), (125995500,417161149399,0), (127696619,781319251787,1), (128312100,108223828399,1), (128717219,803716318787,0), (129737819,826113385787,1), 
  (129839879,612781322612,1), (130013100,182880718399,1), (130126500,906430410649,0), (130860479,635178389612,1), (132459300,700857331399,1), (134340239,957909459812,0), 
  (135966600,444179833399,1), (137392319,994091388287,0), (137402039,1025100660812,1), (137902619,1005289921787,0), (138048419,392570160287,0), (138753000,977087824399,0), 
  (140332500,276512901274,0), (141069600,668150503399,1), (142495319,28217873912,1), (142641119,493356961787,0), (145322100,854792728399,1), (145435500,500483571274,0), 
  (146286000,537812016274,0), (147598319,140203208912,1), (147608039,171212481437,0), (148720979,1027127062112,1), (148959000,347170315024,1), (152200739,271999282937,1), 
  (152701319,252188543912,0), (152711039,283197816437,1), (153090000,836439576274,1), (153823979,61253547737,1), (154062000,571140985024,0), (154572300,593538052024,0), 
  (155252819,308181211412,1), (155262539,339190483937,1), (155641500,948424911274,1), (155763119,319379744912,1), (158926979,173238882737,1), (158930100,374188999024,1), 
  (160501619,885305634287,0), (161011919,896504167787,1), (161595000,131865176899,1), (161716500,907096990024,1), (162226800,929494057024,1), (163077300,966822502024,0), 
  (165604619,997290969287,1), (166581479,341216885237,1), (166819500,53208810649,0), (168285600,784801894024,0), (169371000,165194145649,0), (170061239,663947955437,1), 
  (170561819,644137216412,1), (170571539,675146488937,1), (170707619,31417454912,0), (170731800,224919657649,1), (170837100,896787229024,1), (174239100,1046101009024,0), 
  (174644219,733725484412,1), (176904000,803777186899,1), (177535800,523547217649,0), (178362119,199395457412,1), (178386300,560875662649,1), (178726619,823313752412,0), 
  (179747219,845710819412,0), (180267239,887918625437,0), (180869879,654775823237,1), (180937800,672860997649,1), (181893600,304198164649,0), (183319319,924100553912,0), 
  (183829619,935299087412,0), (183975419,322579325912,0), (184558500,61874342524,1), (184680000,837106155649,0), (185972879,766761158237,1), (186146100,490840389649,1), 
  (187231500,949091490649,1), (187921739,1055896627937,1), (188422319,1036085888912,0), (188432039,1067095161437,1), (188568119,423366127412,1), (189548100,640154169649,0), 
  (192334500,95203311274,1), (192844800,117600378274,0), (193525319,70212374537,1), (194886000,207188646274,0), (196246800,266914158274,0), (196465500,584472572524,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 3137989998151, [
  (3345300,2670762294901,0), (6067019,1022706572738,0), (7076160,2829283758001,0), (11113200,1202199054526,0), (14912219,21371035613,1), (17860500,2452079821276,1), 
  (18127919,832909205363,1), (18824400,782876189026,0), (20015219,1309202388113,1), (24936660,2143373581126,1), (25118219,2597033740613,0), (30221219,651288544988,0), 
  (33089159,1159491623063,0), (35324219,1939119897488,0), (35721000,1766169644401,1), (38192159,2447322975563,0), (43295159,501577779938,0), (47163060,1505368242001,1), 
  (48398159,1789409132438,0), (48852839,1473012047588,1), (49135259,1975429216688,1), (53955839,2760843400088,0), (54545400,2644632383401,0), (55354320,3196637132851,0), 
  (56926800,613031764276,0), (61503419,2078746057238,0), (66606419,133000861613,0), (73596719,1897125396863,1), (78518160,85643050501,1), (78699719,3184956749363,0), 
  (83122319,1067500706738,1), (88905719,2527042906238,1), (89302500,2942015661901,0), (90266400,1272812029651,0), (91075320,1824816779101,0), (92228339,2718848899463,1), 
  (92647800,2474787958651,0), (94008719,581297710613,0), (96378660,2633309421751,1), (96876659,1089500788688,0), (100204020,1043096926726,0), (101979659,2377332141188,1), 
  (102434339,2060935056338,1), (102716759,2563352225438,1), (107163000,2256105485026,1), (107819759,617607029813,0), (108126900,586901852776,1), (112922759,1905438382313,0), 
  (118064520,357186749851,0), (118276200,320314541401,1), (120187919,720923870363,0), (123436019,1540638747113,0), (124796700,2533580259526,0), (125290919,2008755222863,1), 
  (125987400,3134568224026,0), (128368800,1102967604901,0), (132099660,1261489068001,1), (132281219,539303209988,0), (135925020,2904853121101,1), (143847900,2448658047151,1), 
  (145355159,389592444938,1), (146909819,997509872363,0), (149960160,575578891126,0), (150912839,1361026712588,1), (152012819,2285341224863,1), (152693219,2457052071863,0), 
  (153785520,2218942944226,1), (155561159,2965255149938,0), (156015839,2648858065088,0), (156298259,3151275234188,0), (160664159,1019509954313,1), (160744500,198374954401,1), 
  (161708400,1762747870276,1), (162517320,2314752619726,0), (164089800,2964723799276,1), (166504259,2493361391063,0), (167820660,3123245262376,0), (172186560,3171150100126,0), 
  (172969139,460166906588,0), (173769419,1308846879113,1), (176710259,1835447547938,1), (178378200,475849728901,1), (179568900,1076837693401,0), (180377820,1628842442851,0), 
  (181950300,2278813622401,0), (185681160,2437335085501,0), (189718200,810250382026,0), (190047060,2485239923251,1), (190965719,2415057571238,1), (193727819,3112121842988,1), 
  (195388319,297601528613,0), (196068719,469312375613,0), (197429400,390927516526,0), (198238320,942932265976,1), (204039659,2265346806188,0), (206274719,3044975080613,0), 
  (207367020,161212413601,1), (207578700,124340205151,0), (209142659,319601610563,0), (209597339,3204525713,0), (210697319,927519037988,0), (214245659,1607432963063,0), 
  (214700339,1291035878213,0), (219348659,2895264315563,1), (220085759,3081284399813,1), (221447639,2993835110963,1), (225227520,2708878784851,1), (231959700,1651695746401,1), 
  (232453919,3184601240363,1), (233150400,2252683710901,1), (233959320,2804688460351,0), (235394759,477625361063,1), (249820200,965785569526,1), (251010900,1566773534026,1), 
  (252412319,1754299656113,1), (254753219,2345066736863,1), (259175819,227610694238,1), (259856219,399321541238,1), (262724159,907524619313,0), (267827159,2195355971813,1), 
  (268871400,880863357151,1), (269381819,2803273399238,0), (269680320,1432868106601,0), (271252800,2082839286151,1), (272930159,249610776188,1), (273667259,435630860438,0), 
  (278770259,1723462212938,0), (280132139,1636012924088,0), (285235139,2923844276588,0), (285768000,1864156812526,1), (290338139,978099080963,0), (292844160,1555450572376,1), 
  (294079259,2353379722313,1), (295441139,2265930433463,0), (296669520,3198814625476,1), (296881200,3161942417026,1), (300890819,1054391312363,0), (303628500,1178246635651,0), 
  (305401320,61047752851,0), (305993819,2342222664863,1), (308334719,2932989745613,0), (308998919,3100612239113,0), (312247019,686750567738,0), (314530020,2512904448601,0), 
  (315070560,917445233251,0), (321262200,1455721410151,1), (321489000,492336458776,0), (322963319,157619859863,0), (323261820,2608714124101,1), (328066319,1445451212363,0), 
  (328565160,183630218626,1), (333713639,2223935932838,0), (338816639,278190737213,1), (340313400,1370799197776,1), (342557759,1653471378563,0), (347660759,2941302731063,0), 
  (350251020,1141084094851,0), (350791560,2779201427626,0), (354125639,908108246588,0), (354472319,1642314321113,0), (359575319,2930145673613,1), (362580419,454958699738,0), 
  (364678319,984400477988,0), (367019219,1575167558738,0), (367683419,1742790052238,0), (368652060,2093291250751,1), (369781319,2272231830488,0), (374843700,2631567427651,0), 
  (374884319,326486634863,0), (375070500,1668182476276,0), (376034400,3232555392151,1), (376034519,616759733363,1), (376843320,550983593476,1), (378415800,1200954773026,1), 
  (385972020,3002840289226,0), (386512560,1407381073876,0), (392931000,982272299401,0), (396139259,2241394387313,1), (400007160,673566059251,0), (403832520,2316930112351,1), 
  (404044200,2280057903901,0), (404373060,721470897001,0), (410564700,1259747073901,0), (410791500,296362122526,1), (411755400,1860735038401,0), (412564320,2412739787851,0), 
  (417867660,3221232430501,1), (418259819,1572323486738,0), (419410019,1862596585238,0), (421264919,2330713060988,1), (421693020,1631019935476,0), (421904700,1594147727026,1), 
  (428652000,2844028493776,0), (429615900,1174824861526,0), (431470919,1672799217863,0), (433568819,2202240996113,1), (435229319,2621297229863,0), (439553520,945109758601,1), 
  (439822019,546768898988,1), (440094060,2583227091376,0), (446285700,3121503268276,0), (449857800,1690890613651,0), (457625700,222327373276,0), (466145820,355009257226,1), 
  (466391639,138209068463,0), (471841319,2160246495488,0), (474846419,2918636069738,0), (475486200,2769993744526,0), (478094519,504774398363,1), (479949419,972890874113,1), 
  (482233500,786297963151,0), (483197400,2350670879026,1), (484006320,2902675628476,0), (488300519,3080437103363,0), (489309660,477591723001,1), (493135020,2120955776101,0), 
  (493346700,2084083567651,0), (493675560,525496560751,0), (497145719,2079101566238,1), (499867200,1063772737651,1), (500094000,100387786276,1), (501057900,1664760702151,1), 
  (502248719,133356370613,1), (507170160,3025258094251,1), (509767139,1384045920338,1), (510995520,1435045599226,0), (511207200,1398173390776,0), (511536060,3073162932001,0), 
  (514870139,2671877272838,1), (515777339,2900825068838,1), (517727700,377862560776,1), (517954500,2648054157526,1), (518918400,978850525276,0), (519727320,1530855274726,1), 
  (520880339,955079873213,0), (521299800,2180826454276,1), (528856020,749135422351,0), (529067700,712263213901,1), (535628819,2090255661113,0), (536778900,292940348401,0), 
  (536779019,2380528759613,0), (537587820,844945097851,0), (538633919,2848645235363,0), (541882019,434783563988,1), (543736919,902900039738,0), (546928200,26353037026,1), 
  (550727219,2667024574988,0), (552088019,3010446268988,1), (560933219,2009110731863,0), (564255839,2200916725088,1), (569358839,255171529463,0), (573308820,2706701292226,0), 
  (579564839,2830834234463,0), (584667839,885089038838,1), (584950259,1387506207938,0), (589396500,3137989998151,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1988665271224, [
  (2225459,2309738475437,1), (3261060,2954485459249,1), (5256900,188323256599,0), (9169319,1562194888262,0), (10359900,3183930967849,1), (11550719,536595861887,1), 
  (11868239,1908851714162,1), (13591800,2709859716349,0), (18127919,1245525246512,0), (20085959,2701687147937,0), (21655620,2265040930399,0), (25515000,798821086849,0), 
  (28447319,2190557045762,1), (29411219,928544534387,1), (32507039,565338764537,1), (41533560,2786507456749,0), (43529400,20345254099,0), (52034519,2502871702262,1), 
  (52136460,3046562290249,0), (53735400,2777984128474,0), (53848919,2029422591512,1), (56967300,2303912876974,1), (59134320,625077913399,1), (63787500,630843084349,0), 
  (64168319,2974454390762,0), (66152700,3168999589849,0), (69895019,2894820374762,1), (70134120,1621125254149,1), (71255700,2931030752974,0), (71709419,2421371264012,1), 
  (73667459,643956617312,0), (79224059,406609921187,0), (80611319,3129989578262,0), (82028819,132826515137,0), (82992719,2104390551887,0), (83310239,243069856037,1), 
  (90012060,2142591780499,0), (91527959,1035905289812,0), (92007900,2610006125974,1), (97084559,798558593687,1), (97110900,2372037289099,1), (99889319,524775187637,1), 
  (100853219,2496339224387,0), (102509820,219131074024,1), (103534200,3196551537349,1), (103949039,2133133454537,1), (107612820,3214738785274,1), (108406620,1453147251649,0), 
  (109528200,2763052750474,1), (112266000,3220503956224,1), (113509620,1215178414774,0), (117522900,1420161941599,0), (118713719,2888287896887,1), (119031239,1026967201037,1), 
  (121026960,1450771266499,1), (122625900,1182193104724,1), (123476519,837089844137,0), (125290919,363640733387,1), (132805559,1582455938687,1), (136574219,46660021262,0), 
  (137781000,2030659771849,1), (139024620,25334230399,0), (141806700,3028573534849,1), (143151419,755589405887,0), (152053319,1464207720137,1), (153470819,1700621205137,1), 
  (160898400,1014215102224,0), (162969959,2603699979812,0), (164130300,540143850724,0), (166001400,776246265349,1), (171331319,2092569877637,1), (175391039,467351596412,0), 
  (176053500,1862681769349,0), (180830459,2995648652312,1), (181156500,1624712932474,0), (182400120,2852963939149,0), (183521700,929292889849,1), (186387059,2758301956187,0), 
  (188624700,691324052974,0), (189191819,2484518550137,0), (194918519,2404884534137,0), (197175060,378822754249,0), (202278060,140853917374,0), (202674960,876846424624,1), 
  (204247559,3150250628687,0), (205634819,2640053737637,0), (207052319,2876467222637,1), (207381060,3136461628624,0), (207777960,638877587749,0), (208333739,2986710563537,1), 
  (209376900,370299425974,0), (214775820,1450969759024,1), (215800200,1194813674224,0), (216551459,545969449187,1), (219878820,1213000922149,0), (220672620,2684985936649,1), 
  (220903200,956844837349,1), (224981820,975032085274,1), (226194239,145082687912,0), (228972539,1643197613912,1), (230639519,3188781879137,1), (232453919,2715332768387,1), 
  (241355819,190374534512,1), (243226800,1701991701349,0), (243737219,2398352056262,0), (244054739,537031360412,1), (250314419,3107281440887,0), (252272459,1329866794187,0), 
  (259175700,788866834849,0), (259216319,582323207012,0), (261597719,2790300728762,1), (261915239,928980032912,1), (263254320,807054082774,1), (264278700,550897997974,1), 
  (267907500,812819253724,0), (268357320,569085245899,1), (270132959,1721815466687,0), (273010500,574850416849,1), (276396300,1771982535724,1), (276668460,2276663112124,1), 
  (278494319,1210685364512,0), (279458219,3182249401262,1), (281499300,1534013698849,0), (281771460,2038694275249,0), (282554039,2819043631412,0), (283370400,1770116113474,1), 
  (286602300,1296044861974,0), (293422500,2856551617474,1), (293550059,1876417443062,0), (299769120,613257239149,1), (300414539,3210992303912,1), (300890700,1923162737974,1), 
  (305853959,2505712811687,1), (307654200,144951158599,0), (311410559,2268366115562,1), (314544060,1372692602374,1), (314940960,2108685109624,1), (315179219,732570198137,0), 
  (316539900,1840106947849,0), (319942019,1914948693512,0), (321756419,1441499582762,0), (326745900,1364169274099,0), (332075819,2386531382012,1), (333357239,2496774722912,1), 
  (337247820,2206870770274,1), (337802519,2306897366012,1), (339163200,1755184735474,0), (339616919,1833448255262,0), (343144620,207310399774,0), (347131559,3052263460562,0), 
  (348518819,2542066569512,1), (350900219,1516467543137,1), (353996039,1153261773287,0), (355663019,2698846038512,1), (357477419,2225396927762,1), (359435459,447982281062,0), 
  (359915400,1434160108474,1), (363022560,728776926124,1), (368760719,1908416215637,0), (371856539,1545210445787,0), (375520320,2038892767774,0), (376544700,1782736682974,1), 
  (377295959,839930953562,0), (381647700,1544767846099,0), (382538700,1349237896099,1), (382852559,602584257437,1), (385276500,1806689101849,0), (385657319,328800851387,0), 
  (386621219,2300364888137,1), (386938739,439044192287,0), (388934460,274925248999,0), (393198419,3009294272762,0), (393765300,2765852383849,0), (394037460,36956412124,1), 
  (395156459,1231879626062,1), (404481719,2692313560637,1), (404799239,830992864787,1), (413496900,552275595349,0), (414817200,1614758680474,1), (418573559,1386481602437,0), 
  (418895820,1632945928399,1), (422342219,3084262233137,1), (423998820,1394977091524,1), (425023200,1138821006724,1), (428919419,559615069637,0), (431017200,705322219849,1), 
  (431913060,2366562450499,1), (432309960,3102554957749,1), (433908900,2833976795974,1), (436434059,1778430274937,0), (437016060,2128593613624,1), (437412960,2864586120874,1), 
  (439011900,2596007959099,1), (440520239,1614890209787,0), (442243800,2121936707599,1), (444965519,1425012852887,0), (454167000,210898078099,0), (454294559,2170378947437,0), 
  (455410620,1439149084774,1), (458063219,634583030012,1), (460513620,1201180247899,0), (464640419,1343512414637,0), (470185560,2198584447999,0), (472155059,2562327619937,0), 
  (473542319,2052130728887,1), (474959819,2288544213887,0), (477284400,2428029956599,0), (480391560,1722646774249,0), (484458959,3191622988562,0), (488810700,3014575367974,1), 
  (492889320,3032762615899,1), (493683120,1271171082274,1), (493784219,1418480375012,1), (494101739,2790736227287,0), (497542500,3038527786849,1), (503889120,795233408524,0), 
  (511134300,526145683849,0), (511644719,1810429047512,0), (511962239,3182684899787,0), (518221919,2519358432137,0), (520659900,2022083117224,0), (523767060,1316699934874,1), 
  (525736559,504597089312,0), (525762900,1784114280349,1), (527123819,3227976746387,0), (529822739,341057024162,1), (532601039,1839171950162,0), (535815000,2870549784349,1), 
  (536082419,2911307104637,1), (536264820,2626815776524,0), (537058620,865224242899,1), (537289200,2370659691724,1), (540918000,2632580947474,0), (541367820,2388846939649,0), 
  (542161620,627255406024,1), (543283200,1937160904849,1), (544984319,386348870762,1), (547365719,2594326392512,1), (550461539,2231120622662,0), (551277900,594270095974,1), 
  (553942919,69679229012,0), (555900959,1525841130437,0), (559612800,3115806555724,0), (561457559,1288494434312,0), (564262319,1014711028262,1), (566433000,1442736763099,0), 
  (567676620,2670987769774,0), (573761459,1917789802937,0), (579318059,1680443106812,0), (579640320,2220868937149,0), (583086719,144647189387,1), (586182539,3015017967662,1), 
  (587554560,3192454296124,1), (587849519,1327025684762,1), (587951460,694870255249,1), (589396500,1988665271224,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 1088839103749, [
  (1630919,13946718424337,1), (2481419,6364378033712,1), (3558600,2939026442749,0), (3891240,6224842075849,1), (4250340,10408945999849,0), (5736780,11686412289949,1), 
  (7890419,252931442462,1), (8143740,462263378974,1), (9591419,13112580744962,1), (10419419,985971249962,0), (10702919,7799967814337,1), (10839780,4771317853699,1), 
  (12268919,7406167532462,0), (12408480,11987009962324,1), (12757500,11825433096874,1), (12970800,4196683968874,1), (13024919,11564659995587,0), (13119419,13835992183712,1), 
  (13246740,7559333984599,1), (13362300,6335144668249,0), (14456340,10590922169224,0), (17277419,1677288126212,1), (17614800,572565971374,0), (20568600,7913041738999,0), 
  (21763980,13321501871074,0), (22042919,116529551837,1), (22113000,13159925005624,1), (22326300,5531175877624,1), (22614480,12168986131699,0), (26004240,4283762935849,0), 
  (26866980,6406407434824,0), (29625419,4209228161837,0), (30264419,1552119332462,0), (31107240,11380833541474,0), (31466340,1552772423599,0), (31735919,12899151904337,0), 
  (31830419,1158319050587,1), (32952780,2830238713699,1), (34870500,9884353956874,1), (35083800,2255604828874,1), (35359740,5618254844599,0), (35988419,3011780034962,0), 
  (38055780,9927309319324,0), (39624480,3130836386074,1), (39903419,9033361851212,1), (40578300,11491136133874,0), (40753919,1451021460587,1), (40821840,2887264332349,1), 
  (41415419,3338181735587,0), (41910419,5226946738712,0), (42681600,5971962598999,0), (43021919,13926498849962,1), (44727480,10227906991699,0), (44830800,5728557436999,0), 
  (46140419,4807470806837,0), (47485919,13126060461212,1), (48336419,5543720070587,1), (48691919,10084779718712,1), (51297419,6651303422462,1), (52369740,10592270140849,1), 
  (53220240,9439754401474,0), (54361919,6243060587462,1), (55065780,889159573699,1), (56983500,7943274816874,1), (57140100,391360071499,0), (57588300,2452986388249,1), 
  (59275919,12255014034962,1), (59748419,9599509933712,1), (60168780,7986230179324,1), (61449300,8564112033874,0), (61471919,12991263298712,1), (61840800,10702572733249,0), 
  (62086500,1028180380624,0), (62583419,7678650368087,1), (62691300,9550056993874,1), (63433919,96309977462,0), (63830700,5337067963624,1), (64000919,13724303106212,1), 
  (64421280,2223651482449,0), (64794600,4030883458999,1), (65850419,6132334346837,0), (65989980,9439343591074,0), (66840480,8286827851699,1), (67047419,6878211979337,1), 
  (67897919,13308036630587,1), (70008419,7985795331212,0), (71092980,2524249154824,0), (73186200,6671559872374,1), (73734419,9464712771212,1), (74584919,1882372380587,0), 
  (74773919,6425036756837,0), (75000600,4212859628374,0), (78459419,10934001842462,0), (79096500,6002195676874,0), (79253100,12462445973374,1), (79309919,3351661451837,0), 
  (79701300,511907248249,0), (80182919,313590165587,0), (80795340,4767684749224,0), (81294419,9013142276837,0), (81505919,4087910715587,1), (82281780,6045151039324,1), 
  (82995419,7860626537462,1), (83562419,7476454624337,1), (83710919,1037001604337,0), (83850480,13260843147949,1), (84561419,7466826255587,1), (85317419,11625318718712,0), 
  (86534280,282572342449,1), (88665300,13720103499499,0), (88719419,9320287239962,0), (89056800,1846399156999,1), (89302500,6184171846249,0), (89569919,1737946849337,0), 
  (90150840,6102176657974,0), (91046700,10493059429249,1), (92010600,9186874924624,1), (93205980,583170014824,1), (93555000,421593149374,1), (94146419,9646688940587,0), 
  (95491919,3953113553087,1), (96603419,12652665664337,1), (98020919,4686153360587,1), (98308980,7680240620449,1), (98871419,11115978011837,0), (99744419,8077906725587,1), 
  (100216919,5422402624337,1), (100594919,495566334962,1), (100855919,2765293794962,0), (101067419,11852227275587,1), (101422919,2381121881837,0), (101698740,13807182466474,1), 
  (101706419,9195118446212,0), (101917919,4269886884962,1), (102273419,8810946533087,0), (103123919,1228606142462,0), (103272419,8801318164337,0), (104028419,12959810627462,0), 
  (104122919,1218977773712,1), (104394780,4104071899324,1), (104878919,5377470236837,1), (106801740,6892088030224,1), (107092919,12551567792462,1), (107160840,11076191954224,0), 
  (107943419,4969227401837,1), (108011340,9923676214849,0), (108647280,12353658244324,0), (111169800,13917485058874,1), (112006919,4551356198087,1), (112857419,10981180849337,0), 
  (113352419,12869945852462,1), (113707919,3398840458712,0), (113750280,5438563808074,1), (114202919,5287605461837,0), (115314419,13987157573087,1), (115668000,12492679051249,0), 
  (115881300,4863929923249,0), (116164919,6404817182462,1), (117412200,2789401592374,1), (117582419,12450469920587,1), (119226600,330701348374,1), (119566919,4099785703712,0), 
  (119778419,13186719184337,1), (120628919,5604378793712,0), (121834919,2563098051212,0), (123479100,8580287693374,1), (123589919,6711962145587,0), (123684419,8983294333712,1), 
  (125021340,885526469224,0), (125803919,13886059701212,1), (126654419,6303719310587,1), (128425500,9217108002499,0), (130124340,7982597074849,0), (130169700,13525995585499,0), 
  (131568419,12315672758087,1), (132913919,6622097370587,1), (133282800,11976405918874,1), (134025419,1309484439962,0), (135726419,156968700587,0), (135863280,3497484668074,1), 
  (136236600,5304716644624,0), (136293419,13784961829337,0), (137431980,10713176776699,1), (138048419,3921660881837,1), (139339919,6938870702462,0), (139525200,848322452374,1), 
  (139695419,11479930350587,0), (141339600,12401787250249,0), (142300919,8046454054337,1), (142884000,3636505474999,0), (143151419,464113663712,0), (145592100,6639208553374,0), 
  (146026919,9525371494337,1), (146442600,5486692813999,1), (146877419,1943031103712,1), (147637980,10895152946074,0), (150538500,7276028862499,1), (150695100,13736279158999,1), 
  (151602419,3412320174962,0), (153325919,6804073539962,1), (153586919,9073800999962,1), (153723780,7318984224949,1), (153798419,4148569438712,1), (154153919,8689629086837,0), 
  (155004300,7896866079499,0), (155641500,360934426249,1), (156003419,1097660327462,1), (156489840,278939237974,0), (156759419,5256152790587,0), (157385700,4669822009249,1), 
  (160383240,4344421658974,0), (160498800,3120232342624,0), (161638200,12919408354249,1), (163079280,8653476133699,1), (163452600,10460708110249,0), (164076419,8972703128087,1), 
  (164647980,1857003200449,0), (164737919,10859863403087,1), (164997000,1695426334999,0), (165210300,8078842248874,1), (166438919,9707347663712,0), (166933919,11596112666837,0), 
  (167705100,4698129413374,1), (168045419,6283499736212,0), (168555600,3545613673999,1), (168895919,12713324387462,0), (171186419,1708740797462,0), (172036919,8138565448712,0), 
  (172297919,10408292908712,0), (172808100,11795200018999,1), (173140740,1068850610224,1), (173148419,2825952518087,0), (173359919,11912885998712,0), (173715419,2441780604962,1), 
  (174714419,2432152236212,1), (176415419,1279636496837,1), (178243740,8165921215849,0), (178602840,12350025139849,0), (182007000,6669441631249,0), (182220300,13052857545124,1), 
  (182496240,2403342518974,1), (182611800,1179153202624,0), (183751200,10978329214249,1), (184299419,4612014921212,0), (184601700,9825813474874,1), (185192280,6712396993699,1), 
  (185565600,8519628970249,1), (186495419,5348264184962,0), (186756419,7617991644962,0), (186760980,13928089102324,0), (187323300,6137763108874,0), (187606919,35651254337,0), 
  (188854200,4063234777999,1), (189818100,2757050273374,0), (189874919,12511128643712,0), (190668600,1604534533999,0), (191220419,6817553256212,1), (192070919,13247377907462,0), 
  (194275919,10196468796212,0), (196465500,1088839103749,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 9415391402903, [
  (83819,8627632209439,1), (620579,11636844065089,0), (707400,7498190617403,0), (850500,7110359924153,1), (1557900,5193159138653,1), (1701000,4805328445403,1), 
  (2551500,2500296966653,1), (4519919,11957699825314,1), (5697000,7987504317278,0), (6547500,5682472838528,0), (7188300,13287215233778,1), (8038800,10982183755028,1), 
  (8963939,5624210212864,0), (8985719,10576799179189,0), (9355500,12084375220403,0), (9666119,9654786587689,0), (10057619,13794985150189,1), (10206000,9779343741653,0), 
  (11056500,7474312262903,0), (11695979,1299249672964,1), (13275900,1459277737403,0), (14310119,8032406453314,0), (14542319,3047029681939,0), (15052500,10656488134778,0), 
  (15693300,4249065488153,1), (16543800,1944034009403,1), (16798979,8396320278589,0), (17630579,2598694319464,0), (17772300,12626709137528,1), (18319439,6958702121614,0), 
  (18341219,11911291087939,1), (18481079,1446178580089,0), (18622800,10321677658778,1), (19021619,10989278496439,1), (19418400,12836158252403,1), (21529919,2919550079689,1), 
  (21780900,6433293033653,1), (22196819,6686553069439,1), (22631400,4128261554903,1), (23557500,1618338389153,1), (25048800,6918049305653,1), (27072900,6103039985528,1), 
  (27127800,1283527913153,0), (27216000,5715209292278,0), (28773900,1492977028028,0), (30285900,11407308329903,0), (31779119,7713707447689,1), (31965239,11820835772989,0), 
  (32402819,6868529238814,1), (33553800,11892064601903,1), (34404300,9587033123153,1), (35632800,6257543209403,1), (35721000,10689224588528,0), (35988419,11351112594064,1), 
  (36201719,1720625602939,0), (36571500,8384193109778,0), (36655319,1105950541939,1), (36666000,8128078501028,1), (37273619,4938811573939,1), (39433500,627579244778,0), 
  (40432439,5017622981614,1), (40454219,9970211947939,0), (40491900,11771260668653,1), (41134500,10029681329153,1), (41526119,13188397918939,0), (42058800,2853914856278,0), 
  (42171239,12002811942364,1), (42909300,548883377528,1), (43164479,692662441714,0), (45783900,11441007620528,0), (45927000,11053176927278,0), (47938500,5601594541028,0), 
  (48146400,5038142401778,1), (48745919,8075541545314,1), (49412819,11842544535064,1), (50490000,12698665146653,0), (51414300,5522898673778,1), (53676000,4063944051653,1), 
  (54283619,9912826870189,1), (54526500,1758912572903,1), (56443500,10575609837278,1), (56651400,10012157698028,0), (57442439,9991638277864,1), (58101419,9410033454064,0), 
  (58144619,10049610814,1), (58536119,4150248173314,1), (59181239,2964662196739,1), (59386619,2997732433939,1), (59919300,10496913970028,1), (60769800,8191882491278,0), 
  (62545439,3076543841614,1), (62567219,8029132807939,1), (63031500,6732927869153,1), (63417719,6876617068564,0), (64948500,1537460091653,1), (65277479,12763748343589,0), 
  (66006900,12681141515528,0), (66857400,10376110036778,0), (66959579,5813606645089,0), (67670219,1114038371689,1), (70858919,6134462405314,0), (71298900,12350888467403,1), 
  (71442000,11963057774153,1), (71536500,11706943165403,1), (72062579,12910677250714,1), (72149400,10045856988653,1), (75154500,1901412430403,1), (75362400,1337960291153,1), 
  (76005000,13608545993528,1), (76396619,7971747730189,1), (76628819,2986370958814,0), (80654400,1007707243028,0), (80881319,11235957303814,1), (80892000,363761941028,1), 
  (81294239,1023583056739,1), (81958500,11485490684153,0), (82809000,9180459205403,0), (83867400,6311975587403,1), (84658439,1135464701614,1), (85360500,2265364769153,0), 
  (85360619,5166041076439,1), (85752119,9306239638939,0), (87390479,10822669203589,1), (88546500,7642808716028,0), (89397000,5337777237278,1), (89761439,8232535307239,1), 
  (90247500,3032745758528,1), (92971919,4193383265314,1), (93638819,7960386255064,1), (97551000,11263075366028,1), (97596479,11004645372964,0), (98074919,11290453870939,0), 
  (98741819,1045291818814,1), (98752500,8006761054778,1), (100669500,2811293277278,1), (101520000,506261798528,1), (101727900,13954974701153,1), (102994319,9294878163814,1), 
  (103407239,13094668958614,1), (103844819,8142362424439,1), (106056000,2224925620403,1), (106771439,13206550603489,1), (107865119,7365160498939,1), (108097319,2379783727564,0), 
  (109626300,1890115144403,0), (110025000,5480277094778,1), (110232900,4916824955528,1), (110875500,3175245616028,0), (111726000,870214137278,0), (111874439,6291456167239,0), 
  (112576619,10322032542064,0), (112762739,416995825489,1), (113613239,13276645127989,0), (114561000,7198940916653,1), (114606479,1966495627339,0), (115084919,2252304125314,1), 
  (115411500,4893909437903,0), (115762500,3942626605403,1), (116126939,528877470364,0), (117865739,7514066431114,1), (120231000,5844229433528,0), (120854819,13116377720689,0), 
  (123066000,12172956212903,0), (123916500,9867924734153,1), (123961979,3300987536089,1), (125107319,7353799023814,1), (125290919,2434280294689,1), (125644079,10363010879464,1), 
  (125957819,6201283284439,1), (126636300,11838145736903,0), (127486800,9533114258153,1), (128736000,10818244729778,1), (129543419,10683866639689,0), (129978119,5424081358939,1), 
  (130210319,438704587564,1), (130623239,4238495382364,0), (132421500,829774988528,0), (133272000,12536908551653,1), (133987439,4350377027239,1), (135540000,6390157941653,1), 
  (135726239,11335565987989,1), (137241000,1780094984153,1), (138239939,12599963372239,1), (138401579,7087439830714,0), (139112219,2387871557314,0), (140076000,8108821763528,0), 
  (142128000,2547475973528,0), (142967819,11175298580689,1), (143504579,172345394464,1), (144496800,5468979808778,0), (144895500,9059141759153,1), (145347300,3163948330028,1), 
  (147220319,5412719883814,1), (147757079,8421931739464,0), (148070819,4260204144439,0), (148467719,3722363466064,1), (148581000,13082837059778,0), (149431500,10777805581028,0), 
  (150282000,8472774102278,1), (150633000,7521491269778,1), (151656419,8742787499689,1), (151699619,13354968698314,1), (153001800,10442995105028,0), (153852300,8137963626278,0), 
  (156100439,2409297887239,1), (156988739,10547002587364,0), (157194119,10580072824564,0), (157426319,5594696053189,1), (157839239,9394486847989,1), (157936500,1739655835403,1), 
  (159637500,11141757919778,0), (160352939,10658884232239,1), (161905619,13536944867689,1), (162091739,3631908151114,0), (162357300,13111978922528,1), (163207800,10806947443778,0), 
  (163935479,5181407952964,0), (164413919,5467216450939,0), (165455939,3743789795989,1), (165617579,12243431296339,1), (166328219,7543863022939,0), (168142500,2103608174153,0), 
  (168783300,9708350569403,1), (169870079,6480852599464,0), (170011800,6378860655653,0), (171657900,6588309770528,0), (171801000,6200479077278,0), (173290979,6515899861714,0), 
  (174436319,10568711349439,0), (174849239,356337102364,1), (174973079,13577923205089,0), (176647500,7077623470403,0), (177288300,670200823778,1), (178138800,12377334386903,1), 
  (178872419,13898778965314,1), (178915619,4498795122064,1), (179307119,8638993684564,0), (180217800,6742812994403,0), (181013400,9257293588028,1), (181156500,8869462894778,0), 
  (184018619,11595865727689,0), (184204739,1690829011114,0), (184302000,344505203528,0), (185152500,12051638766653,1), (185793300,5644216120028,0), (186526919,3526137310939,0), 
  (187568939,1802710655989,1), (187730579,10302352156339,1), (187872300,9694727528,1), (187960500,4441376106653,1), (189307739,8787899616739,1), (189518400,219143842403,0), 
  (189661500,13843478191028,1), (190300979,11489915157964,1), (191151479,10337399418589,1), (191629919,10623207916564,1), (192693719,13852370227939,0), (192731400,5523412186778,1), 
  (192833579,3387257720089,1), (196465500,9415391402903,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 18295207410712, [
  (617220,2623073082862,1), (685379,4278110376656,0), (1288019,930095481431,0), (2148120,18564185520112,1), (5209920,2616243862,1), (6740820,15943728681112,0), 
  (6911039,21558567420506,0), (9972839,12277782782381,1), (20101079,8080545763406,1), (21704760,20670603008287,1), (22963500,5192923215712,0), (26710679,13668080716406,0), 
  (27050760,5476459418662,1), (32936339,5726640684881,0), (35827920,16162100084362,0), (37358820,6881315446237,0), (39059939,12386968484006,0), (40420620,13541643245362,0), 
  (44196840,17552398018387,1), (49188179,8189731465031,1), (49674179,7116938618906,1), (52322760,11608189773412,0), (53853660,2327405135287,1), (54573059,12445200858206,1), 
  (55384560,18268517572537,0), (56400419,10429251522806,1), (56643300,2790837779962,1), (56915460,8987732934412,0), (58446360,24928845371662,1), (58961639,15116611024631,0), 
  (59705100,9451165579087,1), (60730560,3074373982912,1), (62023439,5835826386506,0), (65323260,453917143912,0), (68647619,23749907121056,1), (71038620,4479230010487,0), 
  (71709419,14469122482931,0), (74814840,8489984783512,1), (77876640,15150312582637,0), (80598359,21835171197956,0), (87460679,5678460327656,1), (87533460,25147216774912,0), 
  (88048739,15225796726256,0), (91854000,16329864781462,1), (93384900,7049080143337,1), (93584279,12338788126781,1), (99003060,23273728783537,0), (100533960,13992944145412,1), 
  (103357739,19265667686381,1), (106419539,9984883048256,0), (106623659,6003244462331,1), (110025540,22029011785012,0), (113485979,15068430667406,1), (116547779,5787646029281,0), 
  (117033779,4714853183156,0), (120095579,20655965620406,0), (123760019,8027166087056,0), (125533800,13927779345712,1), (126821819,23968278524306,1), (127064700,4646994707587,1), 
  (127681920,14196757455112,0), (129212820,4915972816987,1), (132444839,19374853388006,0), (132682860,20871643347787,0), (135710759,6112430163956,0), (145236240,10346141711137,1), 
  (149785319,17417136426806,1), (155408339,12823711290506,0), (157882079,19217487329156,1), (158470139,3542926652381,0), (159213600,11525693909962,0), (159830820,21075456657487,1), 
  (161361720,11794672019362,0), (162892620,2513887381237,0), (164423520,18454999818487,1), (164491679,24805022282156,0), (165094319,21457007386931,1), (165954420,9174215180362,0), 
  (170717339,16863582250631,1), (177045059,19542271463831,0), (180918360,13901089507537,0), (183907379,3385560593531,1), (186969179,19326673030781,1), (187455179,18253880184656,1), 
  (190516979,8973095546531,0), (194181419,21566193088556,0), (195041520,9392586583612,0), (201165120,22713242181862,0), (201879540,20063669155762,0), (202866239,7691983314131,0), 
  (206132159,19651457165456,0), (209932679,12775530933281,1), (212994479,3494746295156,0), (213067260,20779788709912,1), (214598160,11499004071787,0), (215856900,21243221354587,0), 
  (217144919,15015050991056,0), (217387800,11962436716462,1), (222767939,10421625854756,0), (223005960,2965188281287,0), (224536860,18906300718537,0), (228891539,17081953653881,0), 
  (231783120,13650828946987,1), (232453919,19054921951181,0), (233314020,4370044308862,0), (234028440,1720471282762,0), (240152040,15041126881012,0), (246232019,15124236692681,1), 
  (248277960,9096918636037,0), (248793239,19811596194506,1), (249536700,18841135918837,0), (251067600,9560351280712,0), (252870660,6476461797037,0), (256685760,563102845537,1), 
  (257390579,7643802956906,0), (257876579,6571010110781,1), (259747560,7223430644662,0), (261541019,19164107652806,0), (264602819,9883323014681,0), (265462920,11248743511237,1), 
  (269239140,15259498284262,0), (270429959,1308259292456,0), (270770040,5978713646137,1), (273491759,17249371729706,0), (273831840,12639041445262,1), (276553559,7968587091581,0), 
  (280354079,1092660859406,1), (283488660,22635945637537,0), (287566319,3332180917181,1), (289340100,4537809005962,0), (293189339,23960652856256,0), (296455259,10698229632206,0), 
  (313591619,12722151256931,1), (319214639,8128726120631,1), (319958100,20697292846462,0), (320575320,5025158518612,1), (321489000,11416508208337,1), (322276439,24069838557881,1), 
  (323637120,11685486317737,1), (325236179,4168924675031,0), (343913159,5566501655831,0), (345239939,17518696460381,0), (348301739,8237911822256,0), (353637900,18295207410712,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 12375054682222, [
  (1530900,3094270044097,0), (20446020,5006232996997,1), (34632479,15921188328161,1), (46233299,20832118552361,0), (52594920,11884932199372,1), (54125820,2604147561247,1), 
  (55656720,18545259998497,1), (57187620,9264475360372,1), (63719579,16030374029786,0), (87567599,9040062776861,0), (91854000,10409712052972,1), (93384900,1128927414847,1), 
  (119716499,25090360915736,0), (121485420,23021873765122,0), (123016320,13741089126997,1), (128017379,22909073232161,1), (128595600,14667954416347,1), (130126500,5387169778222,0), 
  (131079179,13628288594036,0), (134140979,4347503955911,0), (159213600,5605541181472,0), (160744500,21546653618722,0), (198438779,11226203158286,1), (210039599,16137133382486,0), 
  (211808520,5115418698622,1), (213101399,6856348744361,1), (227525879,11335388859911,0), (236064899,305206646861,0), (239126699,16246319084111,1), (245488320,2713333262872,0), 
  (247019220,18654445700122,1), (250489379,4784246762411,1), (251611920,16033988861122,1), (253551179,20725359199661,1), (283216500,10518897754597,1), (283522799,20395375745861,0), 
  (284747400,1238113116472,0), (285291720,13631903425372,1), (287809200,7898440915597,1), (289340100,23839553352847,0), (291823679,18214088062286,0), (303424499,23125018286486,1), 
  (306486299,13844233648361,0), (317848979,2382161326661,0), (318427200,24057924756097,0), (321489000,5496355479847,0), (323972579,9042489125786,1), (343874279,11772131666411,1), 
  (346936079,2491347028286,0), (347820599,2052177872861,1), (350882399,17993290310111,1), (353637900,12375054682222,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 12229496854807, [
  (1530900,2948712216682,0), (1775639,22014744126491,0), (3061800,18889824653932,1), (11199179,10545392758016,1), (14866740,3933809880232,0), (16397640,19874922317482,0), 
  (17928540,10594137679357,1), (37224479,19935363097766,1), (50077440,17472836881732,0), (54670140,14852380042732,0), (66073439,3671546253491,0), (69135239,19612658690741,1), 
  (84682379,14803635121391,1), (86819040,21731079245107,0), (88349940,12450294606982,0), (95160539,3780731955116,1), (107645879,8252493023891,0), (127064700,23803181227057,0), 
  (128595600,14522396588932,0), (133671179,17642463363641,1), (136494839,17210573254991,0), (148980179,21682334323766,1), (152041979,12401549685641,0), (159213600,5459983354057,0), 
  (159458339,10659431157491,1), (160744500,21401095791307,1), (162275400,12120311153182,0), (162520139,1378646519366,0), (163806300,2839526515057,1), (175005479,5850407588141,0), 
  (175611240,13105408816732,0), (188545439,10768616859116,0), (204092579,5959593289766,1), (207760140,19984108019107,0), (210821940,1422538742857,0), (213883740,8082866541982,1), 
  (229879739,24198458158991,0), (230117879,15349563629516,0), (232941539,14917673520866,0), (242970840,8301237945232,0), (244501740,24242350382482,1), (245426879,19389434589641,0), 
  (248488679,10108649951516,1), (249094440,21621893543482,0), (258966839,24307643860616,0), (268390379,12838292492141,0), (274513979,19498620291266,0), (279712440,12559480308607,0), 
  (281930339,17756501763116,1), (284747400,1092555289057,0), (286278300,17033667726307,1), (287809200,7752883088182,1), (289340100,23693995525432,0), (294415679,22228262831891,0), 
  (297477479,12947478193766,0), (318427200,23912366928682,1), (321489000,5350797652432,1), (323019900,21291910089682,1), (323264639,5964445987616,1), (326326439,21905558424866,0), 
  (336355740,22277007753232,1), (349289939,15354416327366,0), (352351739,6073631689241,0), (353637900,12229496854807,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 12015827503058, [
  (2600219,6485314850704,1), (5540519,29667345722704,0), (6002100,18417922452308,1), (9574200,27844288025933,0), (10254719,19587599045704,0), (13656600,2585995716683,1), 
  (16522380,12779318631458,0), (17909219,32689883240704,0), (20679419,40634442863704,1), (23012219,27412574328829,1), (24883200,38216929680308,0), (28965600,12958637371058,0), 
  (31831380,23151960285833,1), (36158519,40039987377079,1), (36620100,39163205761058,0), (39485880,7320033550208,1), (40192200,6553076209058,1), (41091419,19525207216204,0), 
  (44274600,23331279025433,0), (47140380,33524601940208,0), (48745919,32627491411204,0), (51297419,8970589392454,0), (59122019,37310344836454,1), (59583600,33703920679808,0), 
  (61284719,8851005052579,1), (62449380,1860748468958,0), (66606419,35175157782454,1), (68939219,21953289247579,1), (70810200,27298359517808,0), (74892600,2040067208558,0), 
  (76933800,31447416179558,1), (78098580,31146779993708,0), (81915419,19343231046829,0), (84248219,6121362511954,0), (85412880,38437958513333,1), (89569919,32445515241829,0), 
  (89740019,5646491365204,1), (90201600,12412708862933,0), (94672919,27168206329954,0), (96495419,10270419173704,0), (97856100,38617277252933,1), (100721880,6774105042083,0), 
  (101156040,32912930930258,1), (105510600,22785350517308,0), (108716580,9855568176833,0), (108810540,17081004194633,0), (109981919,11336279594329,1), (115206300,36360772752683,0), 
  (116465040,1249077459008,1), (119458919,7540776633079,1), (120187919,781661770579,0), (122472000,10923970486808,1), (122860800,20528846017058,1), (131680080,4396283095583,1), 
  (135496919,26986230160579,0), (136128600,1494138700433,1), (137781000,21296612141183,1), (139598640,26264734875758,0), (140770019,36946392497704,0), (147083040,21994360767758,1), 
  (149347800,33804440849558,1), (151437600,11866780354808,0), (154737540,6162434032133,0), (154907640,36637376530133,0), (156079019,21114465762079,0), (157731419,31015702482454,0), 
  (162298080,25141566404333,0), (162562140,20805449794508,0), (163733519,34216749957079,1), (164656800,2140587378308,1), (165385919,2081491551829,0), (169952580,9309639668708,1), 
  (171388019,5282539026454,0), (173040419,15183775746829,0), (177607080,35514208058708,0), (177701040,703148950883,1), (179042519,18384823221454,0), (180694919,28286059941829,0), 
  (183708000,10378041978683,1), (191362500,36582610368683,1), (193010040,11075790605258,1), (194351519,2552896485829,0), (195274800,22885870687058,0), (196003919,12454133206204,1), 
  (200834640,25718806367633,0), (202929300,7053943951433,0), (203658419,25556417401204,0), (208225080,14222996241833,0), (208319040,21448432259633,0), (209660519,28757464875829,1), 
  (216926219,37057311305704,0), (218238300,17426585605808,1), (218967419,9724490665579,0), (224969519,12925538140204,1), (226621919,22826774860579,0), (232235219,21225384570079,1), 
  (232453919,10790351086204,1), (233547300,27799227260183,1), (234276419,35929059055579,1), (237289500,25664040206183,0), (239209200,15287932339058,1), (241930919,6994848124954,1), 
  (246761640,14800236205133,1), (247762919,36994919476204,0), (247933019,10195895599579,1), (249585419,20097132319954,0), (252598500,36036681860558,1), (257239919,33199416514954,1), 
  (264165300,6508015443308,0), (264894419,4265205584329,1), (272548919,17367489779329,1), (273448019,25845846165829,1), (278162219,15766099488829,0), (280203419,30469773974329,1), 
  (281102519,38948130360829,1), (283265219,10488790576954,0), (285136200,4369362176558,1), (285816719,28868383683829,1), (286035419,18433350199954,0), (289218600,21147564992933,1), 
  (299738880,15508961172083,0), (301125719,13036456948204,0), (301344419,2601423464329,0), (304066019,36218487820204,0), (304527600,31520206647308,1), (308099700,40946572220933,0), 
  (316434719,39241025338204,1), (319204919,5149089835579,0), (319375019,20386561084579,1), (319836600,41892848301683,0), (321537719,33963716426329,1), (322702380,10049676090833,1), 
  (327029519,33488845279579,0), (327491100,26060921566058,1), (329192219,5029505495704,0), (331962419,12974065118704,1), (333784919,38112773088079,1), (334684019,4554634348954,1), 
  (335145600,10228994830433,0), (338011380,20422317745208,0), (339616919,26076349313704,0), (342338519,17656918543954,1), (342800100,36433563220433,1), (344501219,31234073885704,1), 
  (347271419,39178633508704,1), (349822919,15521731489954,0), (349993019,30759202738954,1), (353320380,30794959399583,0), (357647519,1824991808329,1), (358109100,4769709749183,0), 
  (359810219,15402147150079,0), (360150300,34177058720183,0), (362580419,23346706773079,1), (364402919,6448919616829,1), (365763600,30974278139183,1), (367464719,28504431345079,1), 
  (367804800,18345131984558,1), (368629380,41167601053958,1), (372786419,12792088949329,1), (375459300,2513205248933,1), (376283880,25335674318333,1), (377889419,7514780037454,0), 
  (379711919,32653488006829,0), (380440919,25894373144329,1), (383938380,9503747582708,1), (385543919,20617064232454,1), (388095419,38996657339329,1), (388727100,25514993057933,0), 
  (390768300,12885846903308,0), (391592880,35708315972708,0), (392027040,19810646735258,0), (395020919,16821561271204,0), (395749919,10062446408704,1), (398082719,38877072999454,0), 
  (399587580,38789779107458,0), (404036100,35887634712308,1), (406077300,23258488557683,1), (406901880,4044462501458,0), (407242080,22957852371833,0), (407336040,30183288389633,0), 
  (410329919,989634535579,0), (413731800,7426561822058,1), (414896580,7125925636208,0), (415160640,2789809026383,1), (417984419,14091918730579,1), (422551080,33330494026208,0), 
  (422645040,40555930044008,1), (425638919,27194202925579,0), (430205580,17498567290583,1), (430299540,24724003308383,0), (436306500,34398896336183,1), (437860080,1666640554958,0), 
  (443961000,18566969600558,0), (445778640,23535092335133,1), (446950019,14563323664579,0), (453169080,12039282209333,0), (453433140,7703165599508,1), (456256919,37566844579954,1), 
  (459270000,28939611254933,1), (459658800,38544486785183,1), (462259019,40767892054579,0), (463911419,8632633649329,1), (468742140,18075807253883,1), (471565919,21734917844329,1), 
  (474579000,39312252909308,1), (476132580,6579997128083,1), (476226540,13805433145883,0), (478491300,25615513227683,0), (482233500,23480326173683,1), (483787080,32784565518083,0), 
  (484051140,28448448908258,0), (485222519,38038249513954,0), (486145800,9783586492058,0), (486874919,5902991108704,1), (489888000,7648399438058,0), (491535540,24178074800258,0), 
  (491705640,12616522172633,0), (493800300,35988154882058,1), (500142719,17403885013204,1), (500531519,22206322778329,1), (501454800,20156228146433,0), (502183919,32107559498704,1), 
  (508186019,35308606973329,0), (515451719,1571958277579,0), (515840519,6374396042704,0), (517492919,16275632763079,1), (520506000,28393682746808,0), (524418300,14696943065183,1), 
  (525147419,29377916958079,1), (529978140,17529878745758,1), (530080200,2185648144058,1), (530760719,27776526667579,0), (531149519,32578964432704,1), (532801919,443706027454,1), 
  (535815000,38766324401183,1), (537734700,28390216534058,1), (548110919,26648274417454,0), (549010019,35126630803954,1), (553724219,25046884126954,0), (555036300,35442226373933,1), 
  (555765419,39750558612454,0), (561378719,38149168321954,0), (563419919,10816347681829,1), (566481719,32871859410079,1), (569251919,40816419033079,0), (574087500,1643185848683,1), 
  (576007200,33303573107183,0), (579628019,3462777332704,0), (583661700,17471646371558,1), (584560919,24984492297454,0), (587282519,16565061527704,0), (589396500,12015827503058,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 290230003891, [
  (2668680,30734729081191,1), (5605200,29663894497141,1), (12636119,40103220582608,1), (15482880,15589334663191,1), (16918319,22708328154233,0), (42301440,14604168860416,0), 
  (47854800,18159045555016,0), (48595680,43585046272441,1), (55954919,558088090358,1), (56133000,52643374116391,1), (58060800,2691071158141,0), (58801680,28117071875566,1), 
  (61409880,28439651854441,1), (61738200,27046237291516,1), (71263919,2699807622233,0), (71615880,12971677457566,0), (78154319,31275206281733,1), (79768919,28321119059108,0), 
  (83257319,13665512352983,0), (87933600,11165783577391,0), (98434440,11986511654791,1), (98479800,48320651308141,1), (104728680,40967389066816,0), (112768200,4677166625266,0), 
  (120933119,51181991988233,1), (133860600,24016100768641,1), (137602919,48627793139108,1), (144066600,8548126371766,1), (144406800,6200167181266,1), (147328319,12449227186733,0), 
  (154612800,45702994102516,0), (171784919,1347540263483,1), (178778880,42955750903816,0), (179107200,41562336340891,1), (203941919,39584977337858,0), (205597440,41970585101041,1), 
  (207343919,27845181385358,1), (211891680,15980661194941,1), (213667319,3406411385483,0), (217144919,9729331517858,0), (225034200,54412653532141,0), (226962119,15116492710733,1), 
  (227755919,12377206988483,1), (231244319,52692401600483,0), (232453919,11871051049733,1), (234079319,42909238306733,1), (245174040,25355072090791,1), (246126600,18780786357391,1), 
  (265177919,48151855465358,1), (267283800,42907804590016,0), (270632880,13685583968191,1), (273682919,18802365584108,0), (278380919,18296209645358,0), (278785919,1192671655358,0), 
  (280838880,53188410889441,0), (281167200,51794996326516,0), (290692919,15074187139733,1), (297156600,51382517009266,0), (298792919,2828235248483,0), (300418319,33866422505483,1), 
  (313951680,26213321180566,1), (317863440,36735270689791,0), (317908800,18098609025016,0), (321489000,35271649024516,1), (323416800,40290147384391,1), (324157680,10745346783691,0), 
  (330156119,43804958045108,0), (340021919,9759549782858,0), (353289600,48764859803641,0), (354537119,14640555036983,1), (363495600,33296885406766,0), (363790440,49585587881041,0), 
  (365131919,48756220765358,0), (374041800,15480951819391,0), (375742919,51404096235983,0), (386110919,31331613709733,0), (387169319,9355632307358,1), (387828000,17186017422016,1), 
  (388001880,28201683017566,1), (388330200,26808268454641,1), (396495119,34762142243858,1), (398264040,13218661410166,0), (416907119,19294167846983,1), (418267919,14598249465983,1), 
  (419968800,28331269010641,1), (431470919,39713404964108,0), (433928880,41052000208816,0), (438679919,54101076387233,1), (441288119,45100566156983,0), (442081919,42361280434733,0), 
  (443961000,14568360216391,0), (447346919,39898491837233,1), (448405319,17922510434858,0), (455349600,4026718471141,1), (465555600,43529545392391,1), (465982319,12237699331733,1), 
  (470953440,24598860009166,1), (472861919,6820823511608,1), (477247680,53579737421191,1), (481159440,9130885612291,0), (484785000,7667263947016,0), (488008919,48786439030358,1), 
  (499915919,7697153196608,0), (500267880,22966368606316,0), (500324040,23451321395791,0), (500596200,21572954043391,0), (505018919,45058260585983,0), (507627119,36057750355733,0), 
  (510530040,7983346998916,1), (514744319,8879694633608,1), (527218319,20804577459233,1), (528039119,20589775958858,1), (532321319,3194883530483,0), (533380680,50962080215566,1), 
  (535156319,48382521554858,1), (540918000,5049606741391,0), (549585119,1208536244483,1), (556457040,20833664190166,1), (566254919,53625138713483,1), (566663040,5365689793291,1), 
  (569656919,41885342760983,1), (572718600,18542817520516,0), (583219440,19363545597916,1), (586666919,38157164316608,1), (588772800,22918422292516,1), (589513680,48344423009941,0), 
  (593557319,11761761657983,0), (594378119,11546960157608,0), (595171919,8807674435358,0), (597051000,2431949535766,1), (600436919,6344885837858,1), (613969319,51264588579233,0), 
  (619072319,33654894650483,1), (620848919,45847712759108,1), (628851600,15925160314891,1), (629191800,13577201124391,0), (634699800,35768739483766,1), (636336119,31668547364483,1), 
  (641098919,15232833030983,0), (642978000,15282266727016,1), (644905800,20300765086891,0), (653357880,10829957925691,1), (653686200,9436543362766,1), (655614119,20113838285108,1), 
  (656407919,17374552562858,0), (661105919,16868396624108,0), (662731319,47906583881108,0), (663620040,50817737636416,0), (666208919,54229504013483,0), (673826040,35349763239541,1), 
  (674778600,28775477506141,1), (684984600,13307503109266,0), (687187919,36804896957858,0), (690382440,49347619044166,0), (696676680,23357695138066,1), (697572119,40235425491983,0), 
  (699284880,23680275116941,1), (709490880,8212300720066,0), (714241919,37681226642858,0), (717984119,24767451095108,1), (722746919,8331736761608,0), (727444919,7825580822858,1), 
  (727849919,45692844150983,0), (729959040,32732106033916,0), (741544319,50788650905483,0), (742603680,36208012329316,1), (743158919,47834563682858,0), (746515440,46729961838541,0), 
  (747856919,47328407744108,1), (748423919,45371775085358,0), (749482319,23395793682983,0), (755417880,21062617911316,1), (767059319,17710982579858,0), (775886040,45582423225166,1), 
  (780580919,28638410841608,1), (784323119,15724635293858,1), (792442440,4609477711666,1), (798736680,33590355123691,1), (800992919,13170436444733,0), (806095919,50531543834108,1), 
  (806274000,42648682967641,1), (808201800,47667181327516,0), (808704119,41531033603858,0), (815821319,14352977881733,1), (816480000,27180708570766,1), (828295319,26277860707358,0), 
  (833398319,8668166778608,1), (835174919,20860984887233,1), (854128800,5546697200641,0), (854869680,30972697918066,1), (862407000,40031025762016,1), (862580880,51046691357566,0), 
  (869940119,50097911731358,0), (872613000,24563051365141,1), (873115200,34185302397766,1), (880534919,29242776141608,0), (884001600,14021409619891,1), (890352119,34629937334483,0), 
  (894207600,53524236541141,0), (895455119,17020243405733,0), (899605440,34593551157916,0), (918540000,37413368556391,1), (928567919,12694498770983,1), (928919880,32961059755066,1), 
  (933670919,50055606160358,1), (939182040,17978038147666,1), (940134600,11403752414266,1), (950340600,50906579335516,0), (954082919,34587631763483,1), (962032680,5985970046191,0), 
  (962182919,22341679872233,1), (963808319,53379867129233,1), (981385319,47695056026108,0), (983161919,4917072816608,1), (991164600,44005483066141,1), (998649119,45708708740108,0), 
  (1001710800,26189549478766,1), (1003411919,29272994406608,0), (1017424800,32913113441266,0), (1018165680,3368312840566,1), (1018720919,31414713938483,1), (1020421919,25544815962233,0), 
  (1023823919,13805020009733,0), (1028521919,13298864070983,0), (1041242040,28210698133291,0), (1043442119,1076331335108,1), (1047297600,41387825860516,1), (1047724319,38652240224858,1), 
  (1049500919,50845058333483,0), (1050559319,28869076931108,1), (1057503600,25919851463641,1), (1057798440,42208553937916,0), (1057843800,23571892273141,1), (1059885119,54275586867608,0), 
  (1073557800,30295456235641,0), (1081657919,34111694089733,1), (1081836000,9808983478891,1), (1082338200,19431234511516,0), (1085400119,21197918541983,0), (1089757919,21865742198483,0), 
  (1090162919,4762204208483,0), (1094860919,4256048269733,1), (1110736919,4441135142858,1), (1111795319,37435955058608,1), (1113636600,23302194258016,1), (1113976800,20954235067516,1), 
  (1115839919,41802242532233,1), (1116898319,19826261129858,0), (1119484800,43145773426891,1), (1129690800,27677799030016,0), (1137969000,7191326273266,1), (1138142880,18206991868816,1), 
  (1151398919,13329082335983,1), (1159563600,36152511449266,0), (1164961440,17221826066041,0), (1168408919,9600903891608,1), (1171017119,600393661358,0), (1176508919,52325753318483,1), 
  (1178134319,28393139257358,0), (1178793000,290230003891,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 48115852888729, [
  (874800,26843705241979,0), (874919,41632001550452,0), (1043280,35686476128929,1), (1117919,34266299456702,1), (1383480,62703871408804,1), (2575919,69474355464827,1), 
  (3084480,38986310666929,1), (4276800,58810852328854,1), (4276919,17914440808577,1), (4445280,67653623215804,1), (4785480,15268749925054,0), (4957200,33443374317979,0), 
  (5637600,8075896307104,1), (6146280,43936062473929,1), (6220919,38391092629202,1), (6463800,5630483211979,1), (7338600,63760604135854,0), (8359200,65410521404854,1), 
  (8505000,8930317749979,0), (9379919,22039233981077,0), (9622919,14673531887327,0), (10206000,64615025578729,1), (10740600,16325482652104,0), (11080919,49881587895452,1), 
  (11148840,1104995845579,1), (11323919,42515885801702,1), (11566800,13880069556979,0), (12781919,77723941809827,0), (12849840,56789703674329,1), (13024919,70358239716077,0), 
  (13267800,69564777385729,0), (14482919,26164027153577,1), (14725919,18798325059827,1), (14968800,45847216643854,1), (15163200,49942547007979,0), (15231240,7704664921579,1), 
  (15309000,72864611923729,0), (16669800,22129655901979,0), (16932240,63389372750329,1), (17010000,49147051181854,1), (17884919,2446466411702,0), (17952840,65039290019329,1), 
  (18370800,77814363730729,0), (19585919,30288820326077,1), (19653840,41321729277454,0), (19828919,22923118232327,1), (21286919,58131174240452,0), (22035240,71638959095329,1), 
  (22987919,6571259584202,1), (23230919,78607826061077,0), (23473800,6661681505104,0), (23736240,47921398353454,1), (24756840,49571315622454,0), (24931919,27047911404827,0), 
  (25515000,9961516043104,0), (27138240,486276869704,0), (28090919,10696052756702,1), (28333919,3330350662952,0), (28839240,56170984698454,1), (29859840,57820901967454,0), 
  (31492919,66380760585452,1), (31735919,59015058491702,1), (33436919,7455143835452,0), (33702480,9081560166304,0), (34894919,42663199843577,1), (36595919,70505553757952,0), 
  (36838919,63139851664202,1), (38296919,18945639101702,1), (39657600,10138292893354,1), (39997919,46787993016077,0), (40166280,45998459060179,1), (40506480,73015854340054,1), 
  (41358600,65823000722104,1), (41698800,13438127431354,1), (41698919,74630346930452,0), (41867280,22280898318304,0), (41941919,67264644836702,1), (43399919,23070432274202,0), 
  (43568280,77965606147054,0), (44080200,43755357249229,0), (44760600,18387879238354,0), (45100919,50912786188577,0), (45609480,1863172114429,0), (45927000,42959861423104,1), 
  (46461600,74072587067104,1), (46801800,21687713776354,0), (46801919,78755140102952,1), (47044919,71389438009202,0), (49011480,33830319201304,0), (49863600,26637465583354,1), 
  (50203919,55037579361077,1), (50372280,62497631750179,0), (50446919,47671877267327,0), (50689800,24192052488229,1), (50884200,28287382852354,1), (51564600,2919904841479,0), 
  (51904919,3477664704827,1), (52073280,38780071008304,1), (53605919,31320018619202,0), (54966600,34887051928354,1), (55306919,59162372533577,1), (55549919,51796670439827,1), 
  (56667600,11169491186479,1), (57688200,12819408455479,1), (58708919,35444811791702,0), (59194800,64408785920104,0), (59535000,12023912629354,0), (60409919,63287165706077,0), 
  (60652919,55921463612327,0), (60895800,40691225178229,1), (61158240,2548673455954,0), (62178840,4198590724954,0), (62937000,43991059716229,1), (63811919,39569604964202,1), 
  (64054919,32203902870452,1), (64560240,34515820542829,0), (65512919,67411958878577,1), (65580840,36165737811829,1), (66339000,75958206803104,0), (67213919,15852044222327,0), 
  (67281840,12448177069954,1), (67456919,8486342128577,1), (68914919,43694398136702,0), (68982840,68132884898704,0), (69157919,36328696042952,0), (70615919,71536752051077,1), 
  (70683840,44415324156829,0), (71364240,19047846145954,0), (72316919,19976837394827,0), (72559919,12611135301077,1), (73065240,74732553974704,1), (74017919,47819191309202,0), 
  (75718919,75661545223577,0), (77079600,44167836566479,1), (77662919,16735928473577,1), (80821919,384069825452,1), (81064919,72420636302327,1), (81330480,59610276529429,1), 
  (82765919,20860721646077,1), (83031480,35892715787554,0), (83203200,54067340180479,1), (83883600,28699862169604,1), (84223800,55717257449479,1), (84223919,56068777654202,0), 
  (84732480,12175155045679,1), (85584600,4982301427729,1), (85924800,31999696707604,0), (85924919,4508862997952,0), (86093280,40842467594554,1), (86167919,76545429474827,1), 
  (87794280,17124906852679,0), (88134480,44142302132554,1), (88986600,36949448514604,0), (89326919,60193570826702,1), (89495280,72809614681429,0), (90007200,38599365783604,0), 
  (90687600,13231887772729,1), (91027800,40249283052604,0), (91196280,49092053939554,0), (91536480,76109449219429,0), (91708200,14881805041729,1), (92388600,68916595601479,0), 
  (92728800,16531722310729,1), (93555000,14086309215604,0), (94089600,45199034859604,0), (94429919,64318363999202,0), (94598280,1656932455804,0), (95110200,46848952128604,1), 
  (95256000,69771017044354,1), (95790600,21481474117729,0), (96299280,57341640284554,0), (96373919,5392747249202,1), (96639480,4956766993804,0), (97491600,77166181946479,0), 
  (98000280,33624079542679,1), (98317800,74720768851354,1), (99532919,68443157171702,0), (99701280,9906518800804,1), (99775919,61077455077952,1), (100281240,12860656387204,0), 
  (101476919,9517540421702,0), (101914200,31380977731729,1), (101982240,68545364215954,0), (102060000,54303042647479,0), (103420800,3568086625729,1), (103761000,30585481905604,1), 
  (104635919,72567950344202,0), (104878919,65202248250452,1), (106336919,21008035687952,0), (108037919,48850389602327,1), (108280919,41484687508577,1), (108523800,11817672970729,0), 
  (108864000,38835068250604,1), (109981919,69327041422952,1), (110565000,15117507508729,1), (111507840,31009746346204,1), (112188240,5642268335329,1), (113383919,45609480681077,0), 
  (113889240,61326976164079,0), (118243919,57099975947327,0), (118486919,49734273853577,1), (121645800,10344532551979,1), (121645919,33382415205452,1), (123006600,39011845100854,1), 
  (123589919,53859067026077,0), (123855480,22487137976929,1), (125556480,78171845805679,1), (126748919,37507208377952,1), (126991919,30141506284202,1), (128449800,74278826725729,0), 
  (128449919,65349562292327,0), (129810600,23543870703979,1), (130150919,13789647636077,1), (130659480,7019163580054,0), (130977000,48115852888729,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 90310431845752, [
  (14628600,45156078351502,1), (20400660,118255501197952,1), (22326959,34292151560726,1), (37227719,125673304774076,0), (43364160,85499790710452,0), (44337780,94644584268352,0), 
  (59000400,46452441920002,1), (94224060,83946927398452,0), (101865600,2123047060252,0), (104212980,44734586881102,1), (107940719,49217317040951,1), (110540700,110253286902877,1), 
  (114137100,113397141867127,1), (117187560,51191216910952,1), (117636419,120770346839201,0), (122472000,125795784873877,0), (124829100,95476821949627,1), (163563419,88014636351701,0), 
  (167101499,14122606189751,1), (178070519,16815160253951,0), (181145160,15075013162327,0), (181472400,81937794948127,0), (182920799,64493609872751,0), (190064999,123854236322876,1), 
  (201034019,437305010201,1), (205884299,48115754629001,0), (209607059,122113850901101,0), (210049200,52384865041627,1), (216696060,119432280426577,1), (223997519,110168935143326,0), 
  (228998459,13000939743851,0), (232453919,38881070620451,1), (235991999,91098525835376,0), (239646600,57807754889002,1), (239659560,86676569939077,1), (241993980,100419294709852,0), 
  (244944000,35171652525127,1), (246961019,93791079899576,0), (251811299,15360044141501,1), (255534059,89358140413601,0), (262610100,25052044401502,0), (274774799,125091674274626,1), 
  (274881600,10216653831502,0), (274925459,106354714633226,0), (276048119,56231198540576,1), (280980900,24069373086877,0), (297888959,89976859389476,1), (301461059,56602429926101,0), 
  (303617160,50560366190452,1), (304590780,59705159748352,0), (321975119,23475488053076,0), (327554280,26949449260852,1), (367416000,70657005553252,0), (370234919,66723424534826,0), 
  (370793700,75313862382877,1), (382725000,90856360353877,0), (383502719,104902024869701,1), (400391100,80736752230252,0), (406466219,88524169625951,0), (412662600,65901361660252,0), 
  (416161919,33967714047326,1), (419699999,86185169262251,0), (429429719,72146314382201,0), (441398160,106245074019202,0), (453632519,72499868082701,1), (464361660,73489363531702,0), 
  (464688900,14242659940627,0), (465335280,82634157089602,1), (476596019,56122012838951,0), (485052419,110943633692951,0), (486937980,45280515389227,0), (493265700,110799215411002,1), 
  (499912560,51737145419077,0), (504409799,87422607214001,1), (508132559,35311218109226,0), (508574700,4889084834752,0), (511553999,20673748287251,1), (512171100,8032939799002,0), 
  (522523019,23366302351451,0), (527523959,52307792328851,1), (535134600,101386714688377,1), (543469500,113785357695127,1), (545486519,6988447107701,1), (545826600,83466394770877,1), 
  (550487459,35929937085101,0), (563870160,15620941670452,1), (564197400,82483723456252,1), (573300299,38289041482751,0), (587807280,118119510117727,1), (596414459,3174226597601,1), 
  (608083200,73130148350377,1), (611315219,94555379810951,0), (626079780,105563154430852,0), (647682480,68209512730477,1), (654010200,7618727375377,1), (657242219,61799669323451,1), 
  (657606600,10762582339627,1), (659064719,34477247321576,0), (660657060,74666142760327,0), (668760419,106030277119826,0), (691723919,89652421876076,1), (695879100,124315712029627,1), 
  (701651160,71305649499202,0), (701978400,12058945908127,1), (714687419,73274566632326,1), (727955219,111453166967201,1), (741188999,109114166603501,0), (752158019,111806720667701,1), 
  (753518700,75859790891002,0), (764152499,92736311359751,0), (768827700,96059145691627,1), (775121519,95428865423951,0), (781245119,74246839308701,0), (783116100,81282680738377,1), 
  (783129060,110151495788452,0), (783694559,90995925937976,0), (788413500,58646578374502,0), (791791200,63303435204127,0), (795387600,66447290168377,1), (798438060,4241365212202,1), 
  (806541419,7763145657326,1), (806658059,74618070694226,1), (818351100,33691579680877,0), (824123160,106791002527327,0), (825898799,110351604555251,1), (826049459,91614644913851,1), 
  (827172119,41491128821201,0), (847413900,14788588448752,1), (848862299,93973749311501,1), (850135619,25113273577451,1), (884971980,66025798697977,0), (886332780,70623729910852,0), 
  (891299700,5435013342877,0), (897946560,72482428727827,1), (907935480,33270088210477,0), (914263200,98788788232252,1), (917903459,26103223938851,1), (929572200,118988143032877,1), 
  (943873560,6971007752827,1), (944322419,35605499571701,1), (955767719,101106521908451,1), (980553719,57406244662826,0), (984867660,3610514491702,0), (985194900,70473296277502,0), 
  (1008158400,37717585790002,1), (1013212919,112581419217326,0), (1031768280,73353372451477,0), (1039714499,22311533811626,0), (1049444219,8272678931576,0), (1050683519,25004087875826,1), 
  (1052044200,28364010684127,1), (1055640600,31507865648377,0), (1059139919,79825708729826,0), (1059256559,20571148389851,1), (1062677999,5933678567876,1), (1073647019,8626232632076,0), 
  (1078497299,56304682250876,1), (1078604100,124861640537752,1), (1079770619,113553691893701,0), (1096610519,118357862765201,0), (1101460799,39926827007126,1), (1101611459,21189867365726,1), 
  (1108604999,99287453457251,0), (1124424299,23548971763376,1), (1125697619,80797981406201,1), (1128147059,97547068035476,1), (1142537519,85602152277701,1), (1145612160,26539511832952,1), 
  (1145939400,93402293618752,1), (1147387799,7171116519626,0), (1148661119,64420126162451,1), (1151552700,96605074199752,0), (1168188480,124440149067352,1), (1169549280,2928594903352,0), 
  (1174074059,64791357547976,0), (1174516200,63849363712252,0), (1188464519,52846441790201,0), (1191151980,91684438579852,1), (1208366219,47059599604076,0), (1231329719,30681744360326,0), 
  (1233152219,3359322358451,0), (1245120660,94780575348577,0), (1254293219,14303889116576,1), (1265811419,58534496912951,1), (1269057780,71169658418977,1), (1279079219,96713097247826,0), 
  (1292021280,38413947931477,0), (1300220219,107657664005951,1), (1302042719,80335242004076,0), (1305969480,54015371519227,1), (1308919500,114877214711377,1), (1311738419,25778786425451,1), 
  (1326245519,80688795704576,1), (1326585600,104757606587752,0), (1331883000,82121504223877,0), (1335260700,86778361053502,0), (1338239999,61618386396626,1), (1347192000,102320859024502,1), 
  (1347969719,47579531516576,0), (1357665419,119132561314826,0), (1361203499,45240531152876,1), (1372172519,47933085217076,1), (1378296119,26751059101826,1), (1384166999,28862675909126,0), 
  (1395136019,31555229973326,1), (1399986299,79233679592126,0), (1400136959,60496719950726,1), (1405865160,117709572689827,1), (1407130499,12484820665376,0), (1424223119,120104833991201,1), 
  (1428441480,89500724547352,0), (1429802280,94098655760227,0), (1434769200,28909939192252,0), (1441063019,124909004862701,1), (1441416060,95957354577202,0), (1445913299,46477969104626,0), 
  (1446063959,27741009463226,0), (1446700500,44452437163252,1), (1457732700,122263714081627,0), (1464379560,63201644089702,0), (1468876799,30100113860876,0), (1469664000,11696726675752,1), 
  (1470150119,87349123503701,1), (1473041700,16353583505377,1), (1491990959,121094784352601,1), (1499601600,112851213359002,0), (1506891719,86366452189076,0), (1528337160,27085440341077,1), 
  (1529310780,36230233898977,0), (1552818719,53610741701576,0), (1572550200,84594647021002,1), (1577604719,9910464455951,0), (1586851560,98686997117827,1), (1592136000,47182079703877,0), 
  (1602160560,118886351918452,1), (1607445000,67381434504502,0), (1609802100,37062471580252,1), (1612149480,79674011401102,1), (1625124060,86130641430952,1), (1666118160,82770148169827,0), 
  (1670698019,87239937802076,1), (1679271059,82806998316101,0), (1682692499,68169528494126,1), (1689081660,50014437682327,1), (1689408900,116877219468127,0), (1695022200,120080000049127,0), 
  (1698511799,118540532177126,1), (1702234559,66429143072351,0), (1713018780,26403520752727,1), (1716625019,54484227314576,1), (1721625959,83425717291976,1), (1725198059,50051287828601,0), 
  (1728619499,35413818006626,0), (1729917000,102866787532627,1), (1747583100,92747179409002,0), (1747596060,121615994459077,0), (1749930480,9249233852977,0), (1752880500,70111077045127,0), 
  (1762552019,21728516827076,0), (1768189500,90310431845752,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 3984374655739, [
  (12713760,68395619703889,0), (35677260,110978043337639,0), (42719400,23149064950489,1), (45305039,29896943319482,0), (45927000,89149221923239,1), (64161720,58506861349414,0), 
  (64322219,100775448116582,0), (65682900,65731488584239,0), (67978559,57057955347632,1), (75633059,64155025953257,0), (79631219,114969589327832,1), (88646400,108313912217989,0), 
  (103615319,95170582099832,0), (113140800,27625678717114,1), (121850039,100867649375732,1), (127531260,29088767118889,1), (132945419,88335210556832,1), (134573400,67369274108614,0), 
  (137039159,8991983143382,0), (140599919,95432281162457,1), (148254419,102529351768082,1), (148521719,52733739401582,0), (152178059,9016246632632,0), (156015720,102727070507539,0), 
  (156176219,59830810007207,1), (160744500,49842369338239,0), (163830719,66927880612832,1), (180500400,26424635999239,0), (187814819,47128873384832,0), (206671500,8897731228864,0), 
  (209490419,33196431236207,1), (213584159,79962689199632,1), (217144919,40293501841832,0), (224799419,47390572447457,1), (226427400,111589483266739,1), (228723059,79986952688882,1), 
  (229124700,92570373907489,0), (232453919,54487643053082,0), (232925339,21695883952982,0), (236377559,87084023294507,1), (240375719,11789101292207,0), (249390900,28062421523614,0), 
  (272354400,70644845157364,0), (282594539,123796646716982,1), (290129159,24823909879007,0), (293689919,111264207898082,1), (297783659,31920980484632,1), (298525500,53117940386989,1), 
  (301611719,68565666137207,0), (305268059,24848173368257,0), (308998919,125458349109332,0), (309266219,75662736742832,0), (309470339,92666590009232,1), (312922559,31945243973882,1), 
  (314879519,38830760061332,1), (317124839,99763660614857,1), (318281400,29700207047989,0), (320978700,10681097688739,0), (321489000,95700364020739,0), (341244900,72282630681739,1), 
  (344452500,12173302277614,0), (359139539,68657867396357,1), (366905700,95845944956239,0), (370234919,56125428577457,1), (385811219,20523957422207,1), (387691920,111971459911789,1), 
  (389467559,102915950030132,1), (390379500,97338149545114,1), (393465719,27621028027832,0), (399079019,116898536723207,0), (412832700,54901306846864,1), (433618920,71026821802414,0), 
  (435684539,13519088075732,1), (435796200,97483730480614,1), (436306500,56393511435739,0), (443339039,20616158681357,0), (454434419,8083719862457,0), (456582420,113609245436164,0), 
  (459270000,98975935069489,0), (462356219,91494663478457,1), (466012559,47777170709507,1), (470010719,98591734084082,1), (473004360,81206742027889,1), (473667059,54874241315132,1), 
  (479545920,30082183693039,0), (502509420,72664607326789,0), (512705700,11902937683114,0), (518931360,40262103918514,0), (527538539,98683935343232,0), (527650200,15594454261864,0), 
  (535073159,125820683882132,1), (542557559,118747876765757,1), (546555719,43452954763457,1), (546759839,60456808029857,0), (548436420,31719969217414,0), (550212059,125844947371382,1), 
  (564858360,125426951186014,1), (573577200,100759301529364,0), (594363420,116884816484914,1), (603963659,63584833955882,0), (604083539,43545156022607,1), (605653319,120265962409832,0), 
  (618337800,81672601021489,1), (623100719,114423660819707,1), (628714019,77591684138207,1), (632728260,83135689423264,1), (633748860,955251333514,0), (640290420,75940178375539,1), 
  (650486700,15178508731864,0), (656712360,43537674967264,1), (672974039,107418791473232,1), (673450200,57760932365614,0), (682198319,65127183089207,0), (695817659,22640195846507,1), 
  (699849839,76288734765482,1), (707139720,115829354702539,1), (709180920,77577963899914,0), (710191800,125892810179614,1), (710956559,22664459335757,1), (712913519,29549975423207,0), 
  (715158839,90482875976732,0), (719377200,16816294256239,1), (730103220,32302292959414,0), (748566360,87757884125389,1), (756118800,84948172070239,1), (757053659,79416760691507,1), 
  (764708159,86513831297132,0), (764828039,66474153363857,0), (765304200,101981141523739,1), (770509260,86411260472014,0), (771529860,4230822382264,0), (779847059,86538094786382,1), 
  (784049339,28247026050482,1), (787501559,93635165392007,1), (788267700,18454079780614,0), (794493360,46813246016014,0), (798993720,33940078483789,1), (802045800,44003533960864,0), 
  (811231200,61036503414364,1), (833718539,4238303437607,0), (841253159,31375051976507,1), (841373039,11335374043232,0), (844920720,119104925751289,1), (847972800,3058895851489,0), 
  (848907659,38472122582132,1), (864046559,38496386071382,0), (867884220,35577864008164,0), (870936300,45641319485239,1), (873658019,52478972764457,0), (881312519,59576043370082,1), 
  (885326760,47104407887014,1), (890847720,78160287641914,0), (908290260,89686831520764,1), (913811220,120742711275664,0), (915332400,1857853133614,0), (917798159,102345758032757,0), 
  (917918039,82306080099482,0), (919487819,32917401109832,0), (925452659,109442828638382,0), (936774720,37215649532539,0), (942548519,116352608215082,0), (944793839,51176023391732,1), 
  (952448339,58273093997357,0), (954217260,48742193411389,1), (959738220,79798073166289,1), (961259400,87022700401114,1), (985753800,6334466900239,0), (1008717300,48916890533989,0), 
  (1010394000,112078219264489,0), (1021338839,122146729447982,1), (1030149900,88660485925489,1), (1034402519,75407970105707,1), (1053113400,5133424182364,1), (1056321000,71133581155114,0), 
  (1071008039,98138006835107,0), (1072577819,48749327845457,0), (1078542659,125274755374007,0), (1086197159,6262340602757,0), (1091045819,1816807210457,0), (1097883839,67007950127357,0), 
  (1099040400,90298271449864,1), (1110947519,20269190785082,0), (1122003900,6771209706739,0), (1124701200,113861585724364,0), (1144967400,49353633340489,0), (1149122819,119720033901707,1), 
  (1156777319,707619130457,1), (1164431819,7804689736082,0), (1167590819,72787513266707,0), (1167930900,91936056974239,0), (1182083339,18966241412357,0), (1187492519,91239896841332,0), 
  (1194102000,74409152203864,1), (1213857900,50991418864864,0), (1216555200,31972309505614,1), (1217065500,116991575837614,0), (1233322319,71678325186707,0), (1239287159,22094267338382,1), 
  (1244135819,17648733946082,1), (1259784900,10046780755489,0), (1264037519,36101117520707,1), (1285445700,33610095029989,0), (1289042219,101321376624707,1), (1306231920,49735609985539,1), 
  (1308409200,76192518663739,1), (1317521819,23636616471707,1), (1320680819,88619440002332,1), (1328335319,95716510607957,0), (1331372700,118774942297489,1), (1352158920,8790971876164,0), 
  (1354336200,35247880554364,0), (1354846500,120267146886364,1), (1357665419,88881139064957,1), (1365587219,46182597304082,0), (1391544360,18970892101639,1), (1394066819,94607322527957,0), 
  (1400773500,79322508776989,1), (1412534819,47674801892957,0), (1421049420,10428757400539,1), (1437471360,104135739369139,1), (1442132219,117153303360332,1), (1449786719,124250373965957,1), 
  (1466976420,95593604668039,0), (1470611819,39468543207332,0), (1478266319,46565613812957,0), (1489939920,12066542924914,0), (1512903420,54648966558664,1), (1523099700,119996782291864,1), 
  (1533825720,9373295618164,1), (1546063200,36469720548739,0), (1551268260,20899839497014,0), (1557970319,56409658022957,0), (1558830420,13704328449289,0), (1575252360,107411310417889,1), 
  (1587300419,49574286479957,1), (1598215860,23884248674764,1), (1602876719,13972815324707,1), (1610531219,21069885930332,1), (1625679720,53593504776289,0), (1631356319,62397540548582,0), 
  (1642169819,8367949307957,0), (1644142860,109049095942264,1), (1648643220,96175928410039,1), (1660880700,123272353340614,1), (1666085760,107702472288889,1), (1671499919,1532577764957,0), 
  (1671606720,12648866666914,0), (1673127900,19873493901739,0), (1674658800,22712322143989,1), (1679154419,8629648370582,1), (1679421719,84943521380957,1), (1689049260,24175410545764,0), 
  (1690069860,68104457832889,0), (1719054900,105038341169239,1), (1734976260,109340257813264,1), (1743549300,24350107668364,1), (1755699419,79600354426832,0), (1755966719,29804742060332,0), 
  (1763460720,56869075825039,0), (1768189500,3984374655739,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 23993533204442, [
  (2775179,51173304677896,0), (3969000,62066991752567,1), (8796719,48887683990546,0), (15309000,80770098049442,1), (19278000,118843556597567,1), (53192819,55548011789671,1), 
  (69862500,46887868418192,1), (85171500,103664433263192,1), (99119819,14603373680296,1), (100480500,34331512731317,1), (110686500,114219051086942,1), (115668000,88655732055692,0), 
  (123614219,9580831405546,1), (124226579,15760742117521,1), (146286000,76099376368817,1), (146577719,52163255039296,1), (156613500,32329774868192,1), (161595000,6766455836942,1), 
  (166819500,112217313223817,1), (168010319,16241159204671,1), (168115500,96339170318192,0), (171922500,89106339713192,1), (176904000,63543020681942,1), (178362119,120711078383296,0), 
  (187231500,19773419181317,1), (190973819,58823582838421,0), (198733500,83782814631317,1), (212746500,30328037005067,1), (214042500,14449894099442,0), (232453919,36055764390046,1), 
  (236900819,17878944729046,1), (244660500,1893538412567,0), (259864319,60461368362796,0), (262007579,19036313166271,1), (262075500,17104435363817,1), (270216119,38821802164546,1), 
  (271610939,31880017890121,0), (273982500,5215325631317,0), (277384500,73881000208817,1), (278380919,121220611657546,0), (281306639,66673861474621,0), (282827819,103043791996546,0), 
  (292693500,4548079676942,1), (294574439,74462441523871,1), (305791319,19516730253421,0), (323311500,118101209366942,0), (325458000,119389485105692,1), (327233639,25729223365246,0), 
  (336798000,11983106025692,0), (339106619,40459587688921,0), (351718319,104681577520921,0), (352107000,68759670870692,0), (362070119,83042011322671,0), (363464939,76100227048246,0), 
  (376825079,105838945958146,0), (385033619,125624434956421,1), (393198419,81913759072546,1), (396124139,27367008889621,1), (397645319,63736939411546,1), (398034000,112979880028817,0), 
  (399788579,22311884215021,1), (407997119,42097373213296,1), (409391939,35155588938871,1), (432355439,77738012572621,0), (439125419,40969120963171,1), (442051139,112531856157121,1), 
  (445715579,107476731482521,1), (455318939,120320436206371,1), (457690500,55986676886942,0), (465014639,29004794413996,0), (467775000,7312384345067,0), (478102500,89652268221317,1), 
  (478282439,36793374463246,1), (483084000,64088949190067,1), (487978139,71587218047746,0), (489604500,27552178294442,1), (501245939,79375798096996,0), (503617500,100206886045067,0), 
  (518926500,30873965513192,1), (524209439,121958221730746,0), (530979419,85189330121296,0), (533905139,30642579938371,1), (535531500,71772387452567,0), (550840500,2439466920692,0), 
  (552096000,69816865759442,1), (553899179,64275588872896,0), (553942919,1662268378171,1), (564853500,75094174671317,1), (566149500,59216031765692,1), (567405000,483945227567,0), 
  (568255500,17650363871942,1), (576906419,44244692011921,1), (583564500,74426928716942,1), (598023000,114037074917567,1), (599826179,23330950763521,1), (610780500,119314383829442,0), 
  (613332000,44704154385692,0), (622833419,3300053902546,1), (628641000,101480719230692,0), (629491500,118647137875067,0), (642978000,12529034533817,1), (643950000,32147798698817,1), 
  (645753179,108495798031021,0), (658287000,69305599378817,1), (660960119,72799352646421,0), (668760419,88464901170046,0), (683923619,115381776280171,0), (688905000,56749243691942,0), 
  (691723919,4937839426921,0), (704214000,113525808536942,0), (714643679,110133583555396,0), (719523000,44192888005067,1), (734832000,100969452850067,1), (737607179,26606521812271,0), 
  (738355500,45977987571317,0), (773955000,7858312853192,1), (784282500,90198196729442,0), (794488500,43976249708192,0), (795784500,28098106802567,0), (798741119,76074923695171,1), 
  (804573000,121411442543192,1), (807691500,16208997070067,1), (810988319,73563652557796,1), (812519219,25958686649296,1), (814900500,77641841042567,1), (819882000,52078522011317,1), 
  (823000500,72985561915067,0), (829461179,70826730970396,0), (838309500,3652641383192,1), (852424679,113409154604146,1), (855724500,18863538334442,1), (856915319,32619014448421,0), 
  (857020500,2985395428817,0), (875388179,29882092861021,0), (881409719,27596472173671,0), (887638500,116538525118817,0), (888894000,57806438580692,0), (901651500,63083747492567,0), 
  (904203000,114583003425692,0), (905053500,5639936693192,1), (934821000,102026647738817,1), (948769319,76839223606546,1), (950130000,32693727206942,1), (950980500,49860145851317,0), 
  (965439000,89470292051942,0), (971732819,119421647240296,0), (994696319,35894585497171,1), (995085000,57295172200067,1), (1019190719,30872043222421,0), (1040623319,121059432764671,0), 
  (1041012000,101515381358192,0), (1042766579,79634377568146,0), (1050975119,99419866566421,0), (1056321000,32182460826317,0), (1064826000,77737161893192,1), (1075153500,33967560392567,0), 
  (1080135000,8404241361317,0), (1086550319,80114794655296,0), (1090462500,90744125237567,0), (1098296939,51533444182621,0), (1113871500,16754925578192,1), (1117273500,85420600155692,0), 
  (1129180500,73531490423192,1), (1130956139,2800226023996,0), (1132477319,39170156545921,1), (1132582500,16087679623817,1), (1142829119,17530590347671,1), (1147891500,72864244468817,0), 
  (1155440819,81752580179671,1), (1157584079,40327524983146,0), (1161904500,19409466842567,1), (1175107500,117751699581317,0), (1176883139,87965073291496,0), (1177213500,76186031687567,0), 
  (1178404319,124335003813421,0), (1180547579,82909948616896,1), (1188756119,102695437615171,0), (1190150939,95753653340746,1), (1192522500,6853111155692,0), (1195074000,58352367088817,0), 
  (1199846639,4438011548371,1), (1207831500,63629676000692,1), (1213114439,12226591597621,1), (1222810139,47020435182121,0), (1224331319,83390365704046,1), (1226474579,41965310507521,1), 
  (1226542500,62962430046317,1), (1234683119,61750799505796,1), (1236077939,54809015231371,1), (1241851500,119738994891317,1), (1242847919,18040123621921,0), (1245773639,89602858815871,0), 
  (1247294819,125972789337796,0), (1256310000,33239655715067,1), (1257160500,50406074359442,0), (1257646619,104333223139546,0), (1261413000,10128682204442,0), (1272401579,1020672398146,0), 
  (1285956000,1064535863192,1), (1286928000,20683300028192,1), (1288774919,103204970889421,0), (1291700639,48658220706496,1), (1292031000,123681811894442,1), (1295365079,43603096031896,1), 
  (1307340000,54348891362567,0), (1322649000,111125456207567,0), (1327931939,99029224389496,1), (1331883000,45284745021317,1), (1337627639,7713582597121,1), (1337958000,41792535675692,1), 
  (1349500619,22443946920796,0), (1383554639,92878429864621,0), (1387219079,87823305190021,0), (1395427619,107608794188296,1), (1396822439,100667009913871,1), (1418755619,90814993414546,1), 
  (1420051500,17300854086317,0), (1426555919,106480541938171,1), (1435360500,74077418931317,0), (1449519419,22953480195046,0), (1450669500,4744498399442,1), (1452445139,94516215388996,1), 
  (1465978500,61521063244442,0), (1472439179,2039738946646,1), (1481287500,118297628089442,0), (1488676439,18777733695121,1), (1516563000,115674860441942,0), (1518366179,87204586214146,1), 
  (1524387719,84918965526796,1), (1532722500,63508358554442,1), (1547181000,103118504755067,1), (1548031500,120284923399442,0), (1556536619,94090564463296,0), (1562490000,33785584223192,1), 
  (1572696000,113673122578817,0), (1577799000,90562149068192,1), (1579500119,10563502720171,0), (1587300419,26229051243796,0), (1592986500,18776883015692,0), (1593108000,21229228536317,1), 
  (1613520000,54894819870692,0), (1616241719,3029689308046,1), (1618623000,31783846360067,0), (1623604500,6220527328817,1), (1625427119,95728349987671,0), (1633227419,111393898511296,0), 
  (1656147179,90480157262896,1), (1660743000,83236886123192,1), (1662168719,88194536575546,1), (1671354119,54783711878296,1), (1679110679,6953095519771,0), (1691361000,70680530436317,0), 
  (1694317619,97366135512046,1), (1708095719,47249898466171,0), (1717281119,13839073768921,1), (1725037679,92117942787271,1), (1741540500,74623347439442,0), (1754022719,6305260356796,0), 
  (1756849500,5290426907567,0), (1768189500,23993533204442,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 131407927626683, [
  (70200,62762857758308,0), (1209600,139634598454058,0), (2096280,34856340394583,0), (3812519,106353589942954,1), (4266119,122784016080079,0), (5103000,143782307144183,1), 
  (9733799,958140608779,0), (11251559,232888495164679,0), (13608000,164406273006683,0), (21301560,120952340784983,0), (23997600,9621772385933,0), (24209280,88478651637083,1), 
  (26632919,65207141224579,1), (29327519,137289538736704,1), (29806560,141576306647483,0), (30264959,28321669326304,0), (33285719,67979918857204,1), (35174160,133418382372983,1), 
  (35721000,218028584249183,0), (39533519,149663918254204,0), (40236480,137930338671833,1), (41007719,24407698915954,0), (43642919,85831107087079,0), (45271559,35929621177804,1), 
  (46110600,63244083628433,1), (46322280,142100962879583,1), (46337519,157913504599204,1), (47274959,48945635188804,1), (48741480,158554304534333,1), (48782160,166416727752983,1), 
  (51213719,36782078433454,1), (55641600,33421174262183,1), (56543519,170287884116704,0), (57287160,187040693615483,0), (60424560,215822583752483,0), (60652919,106455072949579,1), 
  (62349480,191552649914333,0), (62353919,108517469535829,1), (63007200,215380205140808,0), (64146600,54045140124683,1), (64481400,203074572176183,0), (65985959,71631997637554,0), 
  (69006719,111290247168454,1), (69924719,59468440882204,0), (70854480,212176615776833,0), (71512200,236004171003308,0), (72651600,74669105987183,0), (75254519,192974246565454,0), 
  (76615200,10171744808933,0), (77754600,87043485504683,0), (78089400,236072917556183,0), (80017200,18421331153933,1), (81175799,87578797231279,1), (82058519,201223832910454,1), 
  (85120200,30795710671433,0), (86259600,107667451367183,0), (87374999,73921148726779,1), (89569919,141515814915829,1), (91381799,99953176748779,1), (92264519,213598212427954,0), 
  (92718119,230028638565079,1), (96373919,149765401260829,0), (98185799,108202763093779,1), (98658000,132439125919808,1), (100754280,35887538687708,0), (101706959,114942325948804,1), 
  (102130200,72043642396433,1), (103761000,144813505437308,1), (104727719,154600575479704,1), (108391799,120577142611279,0), (109909559,114300691455304,1), (111429119,14508195301954,0), 
  (114933719,166974954997204,1), (115738200,105041987776433,1), (116713559,122550277800304,1), (117764280,77135470412708,1), (120224160,101451235286108,1), (121635119,26882574819454,1), 
  (122867280,89509849930208,0), (123095999,117231477038029,0), (123361560,130233125423108,0), (126919559,134924657317804,0), (127102799,143263505060029,1), (128464560,142607504940608,1), 
  (128922959,147940671328804,1), (131372280,110133815792708,0), (131866560,150857091285608,1), (132094919,193075729572079,1), (133791480,126587157447458,1), (133832160,134449580666108,0), 
  (136969560,163231470803108,1), (139665600,51900902404058,1), (139665719,144026700918454,0), (140105999,137855442900529,1), (141026400,150483459226808,1), (142337160,155073546528608,1), 
  (144112799,163887470922529,1), (144995519,39325700889829,1), (146696519,41388097476079,0), (149531400,171107425089308,0), (150842160,175697512391108,0), (152434559,165860606111554,1), 
  (153979560,204479402528108,1), (154437959,178876620122554,0), (155904480,180209468689958,0), (158816999,160541805349279,1), (161011919,228136471538329,0), (161778600,105523213646558,0), 
  (163706519,62012063338579,1), (164160119,78442489475704,1), (169022999,172916184866779,0), (170170200,237035369296433,1), (170283600,126147179509058,0), (171309600,75700304280308,0), 
  (171644400,224729736331808,1), (175826999,181165771211779,1), (178021919,10553631688954,1), (179833799,207197799233779,1), (180716519,82636029201079,1), (185804280,3920391600833,1), 
  (186522480,16248940083083,1), (187180200,40076495309558,1), (188811000,112846358350433,1), (192213000,121095944695433,0), (192283200,52450874827058,0), (193757400,40145241862433,0), 
  (194309280,24544357463333,0), (194537999,203852133660529,0), (197316000,133470324212933,1), (199906560,77642012473733,1), (200788200,73074840689558,1), (201927600,149946581385308,0), 
  (202814280,45168323325833,0), (207168959,4604108584429,0), (207917280,57542702843333,1), (208411560,98265978336233,0), (209293200,93698806552058,0), (210087119,134127197304454,0), 
  (211547999,224476099523029,1), (214326000,174718255937933,0), (215554799,12301321833154,1), (216437519,125946357512329,1), (217374959,16978488101929,0), (218882160,102482433579233,1), 
  (219429000,187092635455433,1), (221313719,4814931346579,0), (222019560,131264323716233,1), (222096719,58699134219079,1), (226643519,138320737029829,0), (228117719,13064517691579,1), 
  (228798119,156813559753204,0), (232453919,76550322448954,1), (232564799,32925287695654,0), (233447519,146570323374829,0), (235892160,143730365304233,1), (236085959,39664850550679,0), 
  (238535280,131788979948333,0), (239029560,172512255441233,0), (239106719,79323100081579,1), (240464999,21330035777404,0), (240954480,148242321603083,0), (245808119,177437525615704,0), 
  (247268999,29579622122404,0), (249463919,97174288311454,1), (249500160,176728710684233,0), (251092559,47272802402179,1), (251275799,55611650144404,1), (252158519,169256685823579,0), 
  (252637560,205510600821233,1), (255220200,205068222209558,1), (255333600,94180032422183,1), (256116719,99947065944079,1), (256359600,43733157193433,0), (257034719,48125259657829,1), 
  (257964480,189490253328083,1), (258005160,197352676546733,0), (261142560,226134566683733,0), (263725200,225692188072058,0), (266473919,117798254173954,1), (269168519,189880651686079,0), 
  (269803559,69959164850929,0), (269967600,76731502573433,1), (274044719,68749225520329,1), (274827719,122633428392829,0), (276185999,64640364088654,0), (280077480,4905758858708,1), 
  (280735200,28733314085183,1), (281529119,220747853926954,1), (282366000,101503177126058,1), (283483919,138422220036454,0), (285033719,135007807910329,0), (286813559,90583130713429,0), 
  (287312400,28802060638058,0), (295974000,134501522506058,0), (297019559,102957510230929,1), (299376000,142751108851058,0), (304006799,119545944318154,1), (304889519,233190979997329,0), 
  (305826959,124223110586929,0), (307069560,99297176629358,0), (307951200,94730004845183,0), (308745119,15539393595079,0), (309977280,66823487481458,1), (310548719,165943756704079,0), 
  (312437160,91139252354858,1), (312984000,175749454231058,1), (314212799,131920323835654,1), (315095519,7358553802954,0), (315574560,119921142491858,0), (316456200,115353970707683,0), 
  (319204919,181732548347704,0), (320942160,111763218217358,1), (323373600,20964953610308,0), (323585280,99821832861458,1), (324537959,146909473035679,0), (327558719,186567722566579,1), 
  (328916999,128574658262404,0), (333806519,30044916251704,0), (334260119,46475342388829,0), (334550160,144761563597358,0), (339122999,140949037779904,1), (339544559,154517424887179,0), 
  (341409600,11766010106558,0), (341547959,167533438898179,1), (341744400,160795442158058,0), (343014480,157523106241208,0), (343055160,165385529459858,1), (345486719,155369882142829,0), 
  (345926999,149198624124904,0), (348888600,82836851197808,0), (349914600,32389975969058,1), (349933799,175230652146904,0), (350249400,181419408020558,0), (351753959,179907818415679,1), 
  (353991600,95211230715308,1), (355352400,193793787538058,1), (356663160,198383874839858,0), (358754400,202043373883058,0), (362383200,226723386365183,1), (362496600,115835196577808,1), 
  (363279719,229878050877829,1), (363522600,65388321349058,1), (365131919,237417256176454,1), (366943799,195854618009404,1), (367826519,71292847976704,1), (369527519,73355244562954,1), 
  (370888200,9140546515808,1), (373485719,4045624683454,1), (374843999,184259366091154,1), (378735480,5936957151833,0), (379393200,29764512378308,0), (383842919,21896812913329,0), 
  (384496200,42138891895808,0), (385471559,210202132715929,0), (385654799,218540980458154,0), (387474959,223218146726929,1), (389529000,123158341281683,1), (391413719,211054589971579,0), 
  (391853999,204883331953654,1), (392931000,131407927626683,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1490400358631531, [
  (20668079,44729699944603,0), (30618000,1397592512250281,0), (54811199,619580518336453,0), (61819319,1785700796133928,0), (81904079,2095783104970228,1), (116047199,526772671955203,1), 
  (131764320,742540001087231,0), (143140079,2002975258588978,1), (162382320,649732154705981,1), (177283199,433964825573953,0), (228177119,2033807105459803,0), (232272479,391006086775978,1), 
  (232453919,60417663310678,1), (293689919,2111471068336303,0), (299755199,248349132811453,0), (306860400,1656010804507406,1), (308817479,1346926904502853,0), (337478400,1563202958126156,1), 
  (350649119,1848191412697303,0), (353030400,529205698205531,0), (354744479,205390394013478,1), (375347520,2100421913474231,0), (376300199,1204269950538328,1), (404339040,1843303913160056,1), 
  (405965520,2007614067092981,1), (437536199,1111462104157078,1), (444884400,250782159061781,1), (457131600,642431270790656,1), (465575040,1657688220397556,0), (496193040,1564880374016306,0), 
  (497819520,1729190527949231,1), (498772199,1018654257775828,1), (518367600,456815578028156,0), (537953519,836085019399303,0), (548985600,364007731646906,1), (553761479,975695518977853,0), 
  (557429040,1379264681253806,0), (579263519,1215860619353053,1), (579603600,271199885265656,0), (604574399,119861825488078,0), (610221600,178392038884406,1), (660425519,650469326636803,0), 
  (661870440,967404082979681,0), (673596000,1592488989650906,0), (676233479,790079826215353,1), (676414919,459491402750053,1), (688807800,1083577900589531,1), (692488440,874596236598431,0), 
  (704214000,1499681143269656,0), (719425800,990770054208281,1), (720106319,1859947073238928,1), (721661519,557661480255553,1), (723106440,781788390217181,1), (762971519,937437080209303,0), 
  (780661800,805154361445781,1), (782897519,464853633874303,1), (796068000,1221257604125906,1), (798206519,1513582297982428,0), (811279800,712346515064531,1), (841897800,619538668683281,1), 
  (842578319,1674331380476428,1), (859442519,1420774451601178,0), (860122919,181067863606303,1), (872515800,526730822302031,0), (903814319,1581523534095178,1), (919220400,1943715128289281,1), 
  (921358919,88260017225053,0), (946679519,659013541065553,1), (947700119,2015245536183553,1), (965050319,1488715687713928,0), (965390400,816910021987406,0), (980456400,1758099435526781,0), 
  (985135079,1798797996550228,0), (996008400,724102175606156,1), (1008936119,1922437689802303,1), (1011074400,1665291589145531,0), (1026286319,1395907841332678,0), (1026626400,631294329224906,1), 
  (1041595319,300775254033928,1), (1046371079,1705990150168978,0), (1047317040,2038200390560681,1), (1048943520,58649293086731,0), (1057244400,538486482843656,1), (1107607079,1613182303787728,1), 
  (1126849320,2014007496510356,0), (1131408119,1736821997039803,0), (1139171040,1759776851416931,0), (1140797520,1924087005349856,1), (1161345600,651712055428781,1), (1169789040,1666969005035681,1), 
  (1184152079,425241870107728,0), (1192644119,1644014150658553,1), (1200407040,1574161158654431,1), (1218703320,1735583957366606,0), (1225303319,22351714890178,0), (1245388079,332434023726478,1), 
  (1253880119,1551206304277303,0), (1269189119,456073716978553,1), (1274230440,1255108406761556,1), (1279531199,907284842118328,1), (1285956000,1880193313432781,0), (1304848440,1162300560380306,0), 
  (1306624079,239626177345228,0), (1315116119,1458398457896053,0), (1316574000,1787385467051531,0), (1334520479,864326103320353,0), (1340767199,814476995737078,1), (1362403800,1185666531608906,0), 
  (1367860079,146818330963978,0), (1377810000,1601769774289031,0), (1391661119,270458024216053,1), (1393021800,1092858685227656,1), (1396702440,883877021236556,1), (1408428000,1508961927907781,0), 
  (1439046000,1416154081526531,1), (1446569399,2059545814856203,1), (1452897119,177650177834803,1), (1454257800,907242992465156,0), (1456992479,678710410557853,1), (1469664000,1323346235145281,0), 
  (1484875800,814435146083906,0), (1500962400,180366047045531,0), (1514133119,84842331453553,1), (1515493800,721627299702656,0), (1518228479,585902564176603,1), (1524475199,536053456593328,1), 
  (1531580400,87558200664281,0), (1575369119,2135895736479178,1), (1579645919,162506294330053,0), (1594773479,1541823381903478,0), (1601020199,1491974274320203,0), (1630277399,1781122275712453,1), 
  (1640700479,400286871414103,1), (1640881919,69698447948803,1), (1645586399,685989688413703,0), (1656009479,1449015535522228,1), (1659677040,182043462935681,1), (1662256199,1399166427938953,1), 
  (1691921520,253545770487356,1), (1717245479,1356207689140978,0), (1722539520,160737924106106,0), (1739209320,157850568885356,1), (1753157520,67930077724856,1), (1782149040,1954673328817556,0), 
  (1804323600,846608532829406,0), (1824589919,1935136160211928,0), (1829294399,407566149269953,0), (1831063320,2023288281148481,1), (1839898919,840003572913178,0), (1843385040,1769057636055056,0), 
  (1861681320,1930480434767231,0), (1886590440,1542812730543431,1), (1892299320,1837672588385981,1), (1896177600,568184993685656,0), (1917208440,1450004884162181,0), (1926455519,1317949250372428,1), 
  (1946381519,845365804037428,0), (1947826440,1357197037780931,1), (1951766399,221950456507453,1), (1974763800,1473370855390781,0), (1978444440,1264389191399681,1), (1990170000,1889474098070906,0), 
  (2007617519,752557957656178,0), (2009062440,1171581345018431,0), (2023606919,561580033769428,0), (2082024000,1611050558927156,0), (2097235800,1102139469865781,1), (2110163519,1039525711228678,0), 
  (2112642000,1518242712545906,0), (2128534319,1869227857877053,0), (2158471800,916523777103281,1), (2209855079,2086502320332103,0), (2271091079,1993694473950853,0), (2294892119,2117334167202928,0), 
  (2302655040,376939940336306,0), (2304281520,541250094269231,1), (2333273040,284132093955056,0), (2334899520,448442247887981,1), (2356128119,2024526320821678,0), (2363891040,191324247573806,0), 
  (2386065600,1227120702992531,0), (2388787319,402863885053303,0), (2454799079,1715270934807103,1), (2474041320,74323507142231,0), (2477919600,948697163848781,1), (2478600119,1838910628059178,1), 
  (2529568440,1737709207944056,0), (2539836119,1746102781677928,0), (2555145119,650970194379178,0), (2557283400,1266217849706156,1), (2560186440,1644901361562806,0), (2571912000,126125016827156,0), 
  (2590804440,1552093515181556,1), (2592580079,434522654745853,1), (2601072119,1653294935296678,0), (2616381119,558162347997928,1), (2617741800,1668267332791406,0), (2618519400,1080602156943656,1), 
  (2620476479,1059222580720978,0), (2621422440,1459285668800306,0), (2626723199,1009373473137703,1), (2663766000,1991562729090281,1), (2671289399,203388887231203,1), (2677617119,465354501616678,0), 
  (2678977800,1482651640028906,0), (2709595800,1389843793647656,0), (2725925400,1912042609286156,1), (2740213800,1297035947266406,0), (2770831800,1204228100885156,1), (2804184479,780799041577228,0), 
  (2804365919,450210618111928,0), (2810431199,730949933993953,1), (2854997399,2068826599494328,0), (2865420479,687991195195978,1), (2865601919,357402771730678,1), (2910848519,455572849236178,1), 
  (2916233399,1976018753113078,0), (2926656479,595183348814728,1), (2977469399,1883210906731828,1), (2988073919,171787078968178,0), (2992778399,788078319433078,1), (2994547320,640451370067856,0), 
  (3033320519,269957156473678,1), (3049309919,78979232586928,1), (3054014399,695270473051828,0), (3059661600,1329209334011906,0), (3086401320,362027830924106,1), (3110545919,2130032637612553,1), 
  (3135866519,556924910046178,1), (3139025400,1646730019869281,0), (3147637320,176412138161606,1), (3151175519,1605653574154303,0), (3171101519,1133070127819303,1), (3171781919,2037224791231303,0), 
  (3200261400,1461114327106781,0), (3212411519,1512845727773053,1), (3215813400,427117067186156,0), (3230879400,1368306480725531,0), (3233782440,1746989992582181,1), (3260719800,1863163810192031,0), 
  (3261497400,1275498634344281,0), (3273647519,1420037881391803,1), (3291337800,1770355963810781,0), (3293573519,947454435056803,1), (3299366520,1812717589692356,0), (3307667400,148693528042406,1), 
  (3321955800,1677548117429531,1), (3329984520,1719909743311106,1), (3334883519,1327230035010553,1), (3354809519,854646588675553,1), (3360602520,1627101896929856,1), (3389594040,1369983896615681,0), 
  (3399521400,2014131240305531,0), (3414490319,2064124335277678,1), (3421838520,1441486204167356,0), (3434575079,230345392707103,0), (3450830040,1184368203853181,1), (3495811079,137537546325853,0), 
  (3519612119,261177239577928,0), (3536379000,1490400358631531,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (232453919,713608652043788,1), (258892319,1470596587622663,1), (262974719,1886994458386538,1), (263071919,620800805662538,1), (289510319,1377788741241413,0), (291823679,2113981826669213,1), 
  (319720079,1028954982643088,1), (322441679,2021173980287963,0), (323264639,733723893415013,0), (324210719,1701378765624038,1), (350746319,1192173048478913,1), (353059679,1928366133906713,1), 
  (353565119,918198393399788,0), (353882639,640916047033763,0), (354828719,1608570919242788,1), (379057439,707531456769638,0), (381364319,1099365202097663,1), (384500639,548108200652513,1), 
  (385446719,1515763072861538,1), (409941119,1870289046037913,1), (411574079,750531443499338,0), (411982319,1006557355716413,0), (414295679,1742750441144213,0), (414801119,732582700637288,0), 
  (416064719,1422955226480288,0), (440293439,521915764007138,1), (442600319,913749509335163,1), (899829119,385363503937913,0), (904183679,257824899044213,1), (906049919,815697283063163,0), 
  (930181439,1180851473314013,1), (932080079,1316659306424963,1), (932488319,1572685218642038,0), (934801679,165017052662963,1), (935307119,1298710563562913,1), (935624639,1021428217196888,1), 
  (936667919,722889436681913,0), (963106319,1479877372260788,0), (966242639,928620370815638,0), (967188719,1896275243024663,0), (991417439,995235780551513,0), (991683119,106939964794163,1), 
  (996543119,1113094870800413,0), (1022035439,902427934170263,0), (1023934079,1038235767281213,0), (1024342319,1294261679498288,1), (1026655679,2030454764926088,1), (1027161119,1020287024419163,0), 
  (1028521919,444465897538163,1), (1054552079,945427920899963,1), (1054960319,1201453833117038,0), (1057779119,927479178037913,0), (1058096639,650196831671888,0), (1083271439,716812241407763,1), 
  (1083537119,1972377677057288,1), (1085170079,852620074518713,1), (1085578319,1108645986735788,1), (1518409919,1103401606845038,1), (1544848319,1860389542423913,1), (1547984639,1309132540978763,1), 
  (1549027919,1010593760463788,1), (1573159439,1375747950714638,0), (1573425119,487452134957288,0), (1577779679,359913530063588,1), (1578602639,1216324694597513,1), (1609220639,1123516848216263,0), 
  (1610166719,2091171720425288,0), (1610263919,824978067701288,0), (1639521119,1307991348201038,0), (1639838639,1030709001835013,1), (1640881919,732170221320038,1), (1665013439,1097324411570888,1), 
  (1665279119,209028595813538,0), (1666912079,1233132244681838,1), (1667320319,1489158156898913,1), (1669633679,81489990919838,0), (1670139119,1215183501819788,0), (1670456639,937901155453763,1), 
  (1671499919,639362374938788,1), (1695631439,1004516565189638,0), (1702020719,1812748181281538,0), (1702117919,546554528557538,1), (1726249439,911708718808388,1), (1728556319,1303542464136413,1), 
  (2185519439,1663452274496513,1), (2185785119,775156458739163,0), (2187418079,1799260107607463,1), (2187826319,2055286019824538,1), (2190962639,1504029018379388,1), (2191908719,327822639181538,1), 
  (2216403119,682348612357913,1), (2220757679,554810007464213,1), (2221580639,1411221171998138,1), (2222623919,1112682391483163,1), (2247021119,589540765976663,0), (2249062319,1869670327062038,0), 
  (2251375679,462002161082963,1), (2251881119,1595695671982913,0), (2252198639,1318413325616888,0), (2277639119,496732919595413,1), (2279272079,1520836568463713,0), (2279680319,1776862480680788,0), 
  (2281993679,369194314701713,0), (2282816639,1225605479235638,1), (2283762719,49399100037788,0), (2307991439,1292220888971513,1), (2310298319,1684054634299538,0), (2313117119,1410079979220413,1), 
  (2314477919,834258852339413,1), (2340508079,1335220875701213,0), (2340916319,1591246787918288,0), (2343735119,1317272132839163,0), (2345095919,741451005958163,1), (2369227439,1106605196209013,0), 
  (2804365919,1493194561646288,1), (2828497439,1858348751897138,0), (2830804319,106321245818288,1), (2833117679,842514331246088,0), (2833623119,1976207842146038,1), (2859115439,1765540905515888,0), 
  (2861014079,1901348738626838,0), (2861422319,13513399437038,1), (2863735679,749706484864838,0), (2864241119,1883399995764788,1), (2865504719,429911270200913,1), (2889733439,1672733059134638,1), 
  (2891632079,1808540892245588,1), (2892040319,2064566804462663,1), (2895176639,1513309803017513,0), (2896219919,1214771022502538,1), (3536379000,1,1)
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

private def list22_0 : List ℕ := [71745, 79905, 81165, 81195, 89355, 90069, 98679, 99519, 99773, 100065, 108255, 108969, 109125, 109223, 109515, 116993, 117705, 118673, 118965, 126525, 127029, 127155, 127869, 128025, 128415, 135893, 136605, 277725, 279069, 279645, 287093, 287679, 287805, 288519, 288675, 288773, 289095, 297255, 298223, 298515]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,0,12),(18,0,181),(8,0,42),(16,0,97),(19,0,32),(13,0,104),(3,0,108),(4,0,105),(9,0,109),(10,0,102),(20,0,38),(21,0,30),(11,0,42),(12,0,54),(17,0,45),(22,0,152),(23,0,13),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,29,60),(18,134,132),(8,53,143),(16,62,181),(19,138,177),(13,120,79),(3,73,62),(4,113,106),(9,47,164),(10,178,35),(20,248,27),(21,85,123),(11,65,162),(12,197,23),(17,215,15),(22,187,99),(23,47,69),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,14,77),(18,141,144),(8,213,44),(16,29,137),(19,7,51),(13,66,24),(3,87,92),(4,172,178),(9,202,52),(10,22,140),(20,103,150),(21,197,229),(11,88,187),(12,116,196),(17,24,75),(22,238,151),(23,28,51),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,91,55),(18,84,88),(8,23,105),(16,246,104),(19,82,121),(13,71,35),(3,113,121),(4,153,159),(9,221,80),(10,118,229),(20,5,51),(21,4,40),(11,27,111),(12,250,84),(17,101,169),(22,124,38),(23,2,14),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,11,97),(18,204,44),(8,81,199),(16,56,188),(19,224,259),(13,36,7),(3,193,78),(4,69,163),(9,8,141),(10,41,169),(20,254,41),(21,90,132),(11,95,229),(12,186,57),(17,58,124),(22,52,246),(23,50,75),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,48,60),(18,180,213),(8,91,212),(16,89,219),(19,93,137),(14,0,41),(3,81,175),(4,114,18),(9,224,100),(10,222,99),(20,83,128),(21,35,86),(11,211,67),(12,46,168),(17,201,3),(22,133,66),(23,245,3),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,39,50),(18,25,123),(8,9,169),(16,103,244),(19,257,48),(14,14,10),(3,191,170),(4,108,93),(9,88,225),(10,19,160),(20,106,163),(21,235,14),(11,48,216),(12,3,165),(17,82,160),(22,226,181),(23,85,116),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,26,97),(18,36,133),(8,112,25),(16,81,224),(19,174,225),(14,21,16),(3,7,188),(4,70,59),(9,187,64),(10,88,226),(20,88,142),(21,39,95),(11,241,149),(12,37,194),(17,36,112),(22,3,215),(23,248,6),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,0,12),(18,71,181),(8,78,242),(16,178,59),(19,168,221),(15,0,59),(5,0,60),(6,0,60),(9,237,119),(10,116,1),(20,66,119),(21,122,164),(11,79,257),(12,245,159),(17,38,115),(22,212,167),(23,43,73),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,85,50),(18,80,189),(8,3,167),(16,17,154),(19,169,223),(13,52,40),(3,130,118),(4,86,68),(9,124,2),(10,8,146),(20,118,172),(21,203,242),(11,159,58),(12,95,257),(17,238,43),(22,233,188),(23,33,61),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,83,70),(18,142,75),(8,122,57),(16,44,198),(19,118,167),(13,15,14),(3,32,105),(4,3,63),(9,194,89),(10,20,176),(20,3,69),(21,94,142),(11,166,100),(12,163,113),(17,20,88),(22,46,14),(23,55,86),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,9,27),(18,111,47),(8,136,80),(16,76,232),(19,249,47),(14,45,44),(3,124,5),(4,37,111),(9,151,36),(10,208,106),(20,97,157),(21,43,103),(11,8,218),(12,21,224),(17,154,226),(22,127,104),(23,251,10),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,42,92),(18,94,26),(8,31,226),(16,240,128),(19,102,149),(13,42,41),(3,74,156),(4,151,34),(9,50,206),(10,184,80),(20,184,225),(21,239,24),(11,23,235),(12,78,22),(17,50,134),(22,231,204),(23,190,216),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,91,55),(18,149,88),(8,100,45),(16,170,65),(19,244,42),(15,24,25),(5,38,1),(6,49,10),(9,198,95),(10,234,133),(20,72,134),(21,127,173),(11,109,56),(12,233,183),(17,155,230),(22,77,53),(23,48,80),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,69,87),(18,156,97),(8,27,223),(16,11,163),(19,245,45),(13,121,122),(3,49,136),(4,45,134),(9,85,241),(10,127,18),(20,125,182),(21,205,249),(11,186,131),(12,81,31),(17,80,167),(22,100,72),(23,35,65),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,94,101),(18,206,194),(8,166,151),(16,210,112),(19,239,33),(15,40,46),(5,49,34),(6,39,26),(9,213,126),(10,216,129),(20,116,178),(21,248,37),(11,25,7),(12,170,152),(17,79,173),(22,136,128),(23,252,12),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,67,105),(18,212,200),(8,142,125),(16,38,204),(19,196,250),(13,87,99),(3,157,117),(4,156,122),(9,154,58),(10,142,53),(20,12,82),(21,97,147),(11,192,178),(12,154,138),(17,122,209),(22,178,168),(23,59,92),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,74,92),(18,3,205),(8,120,108),(16,161,73),(19,66,129),(15,56,62),(5,13,7),(6,38,31),(9,157,61),(10,98,10),(20,85,146),(21,129,184),(11,147,127),(12,223,212),(17,1,77),(22,205,197),(23,53,84),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,52,16),(18,12,211),(8,35,32),(16,4,172),(19,67,130),(13,38,51),(3,171,151),(4,12,190),(9,37,209),(10,243,154),(20,138,192),(21,206,254),(11,213,204),(12,72,62),(17,195,18),(22,225,219),(23,39,70),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,58,27),(18,74,105),(8,208,228),(16,48,229),(19,84,141),(13,32,55),(3,65,116),(4,98,148),(9,168,91),(10,79,4),(20,230,29),(21,38,107),(11,70,93),(12,64,85),(17,63,163),(22,11,22),(23,207,229),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,93,60),(18,42,66),(8,62,90),(16,85,10),(19,238,40),(14,30,42),(3,154,15),(4,194,50),(9,228,152),(10,124,46),(20,130,191),(21,243,34),(11,144,170),(12,226,254),(17,150,239),(22,89,102),(23,94,132),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,49,37),(18,81,114),(8,159,183),(16,30,214),(19,12,79),(13,1,30),(3,76,133),(4,115,183),(9,114,28),(10,5,182),(20,18,93),(21,99,150),(11,223,249),(12,141,166),(17,231,57),(22,39,54),(23,60,97),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,80,105),(18,48,78),(8,173,196),(16,60,242),(19,147,217),(14,35,48),(3,164,30),(4,158,28),(9,63,250),(10,191,112),(20,110,175),(21,46,114),(11,60,89),(12,258,28),(17,100,200),(22,120,134),(23,255,15),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,3,64),(18,27,63),(8,60,95),(16,228,146),(19,1,63),(13,22,53),(3,111,181),(4,67,143),(9,238,160),(10,164,87),(20,195,240),(21,244,36),(11,72,105),(12,58,86),(17,11,98),(22,223,241),(23,198,223),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,29,60),(18,95,132),(8,53,89),(16,249,181),(19,145,210),(13,106,132),(3,91,162),(4,175,36),(9,1,189),(10,104,27),(20,144,201),(21,210,258),(11,243,10),(12,60,92),(17,34,129),(22,95,110),(23,41,77),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,61,73),(18,145,4),(8,204,13),(16,196,124),(19,139,204),(15,34,54),(5,62,45),(6,13,61),(9,139,70),(10,201,135),(20,137,198),(21,252,54),(11,82,151),(12,145,206),(17,33,133),(22,130,163),(23,257,21),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,28,77),(18,157,20),(8,180,243),(16,24,222),(19,95,160),(13,72,110),(3,194,150),(4,71,31),(9,73,5),(10,126,60),(20,28,104),(21,102,158),(11,254,52),(12,130,193),(17,71,180),(22,170,198),(23,64,104),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,88,7),(18,202,187),(8,21,165),(16,200,78),(19,58,188),(13,64,140),(3,192,145),(4,56,9),(9,53,197),(10,186,65),(20,87,218),(21,79,216),(11,28,182),(12,136,34),(17,217,161),(22,230,44),(23,237,38),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,4,87),(18,183,154),(8,232,138),(16,216,91),(19,132,3),(14,1,23),(3,88,50),(4,119,77),(9,215,103),(10,37,177),(20,215,89),(21,91,224),(11,19,175),(12,82,231),(17,255,198),(22,76,156),(23,22,100),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,30,12),(18,164,139),(8,181,82),(16,107,245),(19,198,70),(13,135,77),(3,41,17),(4,118,87),(9,177,51),(10,50,185),(20,169,21),(21,49,191),(11,119,22),(12,15,173),(17,10,211),(22,196,13),(23,44,129),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,91,55),(18,64,88),(8,16,200),(16,88,238),(19,120,253),(15,48,22),(5,35,52),(6,2,15),(9,24,178),(10,51,198),(20,229,114),(21,21,160),(11,31,227),(12,225,160),(17,192,132),(22,87,185),(23,24,106),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,104,77),(18,29,57),(8,155,83),(16,230,116),(19,36,175),(14,15,50),(3,1,43),(4,110,168),(9,78,229),(10,89,239),(20,231,121),(21,11,152),(11,115,45),(12,42,228),(17,148,83),(22,175,8),(23,142,203),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,63,60),(18,69,101),(8,241,176),(16,176,66),(19,76,214),(13,103,49),(3,119,169),(4,39,90),(9,222,116),(10,224,122),(20,155,11),(21,137,6),(11,198,129),(12,210,144),(17,227,179),(22,122,218),(23,108,174),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,95,16),(18,39,65),(8,251,190),(16,207,96),(19,212,90),(14,22,3),(3,13,64),(4,74,139),(9,179,69),(10,158,54),(20,220,101),(21,93,228),(11,41,244),(12,73,2),(17,97,42),(22,203,42),(23,25,107),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,17,81),(18,16,54),(8,154,85),(16,109,9),(19,60,199),(13,128,69),(3,161,22),(4,4,54),(9,87,239),(10,134,25),(20,37,188),(21,12,153),(11,54,259),(12,124,65),(17,7,214),(22,47,148),(23,230,34),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,71,44),(18,76,109),(8,221,160),(16,42,195),(19,208,88),(15,1,37),(5,3,23),(6,1,22),(9,226,120),(10,183,74),(20,204,84),(21,161,41),(11,153,84),(12,25,219),(17,99,46),(22,155,255),(23,99,172),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,13,55),(18,19,58),(8,201,144),(16,100,250),(19,16,153),(13,58,3),(3,167,28),(4,73,142),(9,138,26),(10,167,64),(20,174,34),(21,52,201),(11,156,86),(12,4,201),(17,116,59),(22,64,164),(23,49,134),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,45,97),(18,146,2),(8,8,234),(16,168,74),(19,151,38),(13,16,131),(3,36,185),(4,6,144),(9,185,92),(10,91,251),(20,166,25),(21,139,9),(11,230,201),(12,198,175),(17,69,27),(22,251,109),(23,112,179),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,53,81),(18,151,15),(8,240,216),(16,35,201),(19,21,170),(15,26,11),(5,40,25),(6,50,35),(9,191,99),(10,47,209),(20,210,96),(21,163,48),(11,180,163),(12,11,247),(17,210,171),(22,18,141),(23,102,173),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,24,7),(18,161,24),(8,164,146),(16,126,40),(19,22,171),(13,123,80),(3,58,16),(4,48,7),(9,75,244),(10,195,101),(20,249,149),(21,241,124),(11,253,234),(12,117,100),(17,143,90),(22,41,162),(23,89,170),(24,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [305993, 306075, 307575, 315443, 316029, 316155, 316869, 317025, 317445, 325479, 325605, 326475, 326573, 334343, 334425, 334929, 335055, 468645, 476805, 477773, 478095, 485543, 485625, 486969, 487223, 496673, 496965, 496995, 506025, 506123, 506445, 513893, 513975, 514479, 514605, 515319, 515475, 515573, 515895, 523343]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,57,21),(18,207,125),(8,47,58),(16,75,248),(19,14,163),(15,41,30),(5,51,61),(6,40,48),(9,204,127),(10,28,204),(20,239,145),(21,27,178),(11,87,98),(12,203,214),(17,142,96),(22,81,217),(23,29,119),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,32,16),(18,210,129),(8,74,88),(16,182,95),(19,41,183),(13,114,84),(3,155,183),(4,141,173),(9,201,117),(10,29,205),(20,109,241),(21,88,233),(11,110,123),(12,109,121),(17,22,241),(22,92,228),(23,246,54),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,91,55),(18,176,88),(8,187,205),(16,98,22),(19,226,106),(13,109,82),(3,4,39),(4,117,164),(9,4,188),(10,114,34),(20,58,206),(21,15,167),(11,112,137),(12,104,122),(17,219,188),(22,40,184),(23,235,42),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,34,64),(18,72,33),(8,70,126),(16,67,2),(19,99,243),(15,9,4),(5,26,2),(6,28,5),(9,173,105),(10,149,78),(20,247,159),(21,29,189),(11,118,176),(12,190,242),(17,252,213),(22,209,106),(23,30,125),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,54,87),(18,45,208),(8,209,10),(16,211,135),(19,10,166),(14,31,24),(3,160,84),(4,1,124),(9,218,153),(10,192,125),(20,252,162),(21,17,176),(11,208,1),(12,5,69),(17,206,176),(22,29,192),(23,148,213),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,5,70),(18,85,49),(8,43,101),(16,150,87),(19,55,205),(13,4,134),(3,80,14),(4,120,49),(9,110,30),(10,70,6),(20,173,52),(21,141,26),(11,24,74),(12,177,229),(17,28,256),(22,247,142),(23,118,186),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,41,27),(18,52,6),(8,51,116),(16,190,113),(19,187,85),(14,37,32),(3,172,106),(4,165,99),(9,57,251),(10,2,194),(20,234,140),(21,100,247),(11,132,193),(12,39,99),(17,168,128),(22,65,224),(23,31,126),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,74,92),(18,31,205),(8,207,14),(16,92,27),(19,43,189),(13,23,9),(3,120,59),(4,72,23),(9,227,161),(10,232,168),(20,63,216),(21,18,177),(11,148,207),(12,93,143),(17,65,32),(22,173,69),(23,238,52),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,68,64),(18,37,209),(8,7,59),(16,80,18),(19,258,146),(13,111,97),(3,126,66),(4,162,101),(9,15,207),(10,12,202),(20,193,77),(21,60,218),(11,239,36),(12,227,36),(17,185,149),(22,189,88),(23,57,146),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,32,16),(18,118,129),(8,225,63),(16,203,144),(19,94,248),(14,5,4),(3,79,98),(4,154,186),(9,182,128),(10,55,252),(20,255,170),(21,22,186),(11,238,62),(12,252,96),(17,47,25),(22,161,75),(23,151,217),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,96,105),(18,162,177),(8,61,161),(16,143,93),(19,136,25),(13,73,68),(3,6,27),(4,75,102),(9,60,9),(10,193,138),(20,181,65),(21,143,31),(11,51,155),(12,164,1),(17,135,107),(22,112,27),(23,121,188),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,57,21),(18,106,125),(8,224,69),(16,86,33),(19,123,11),(13,94,92),(3,38,72),(4,38,64),(9,192,137),(10,97,42),(20,71,224),(21,23,188),(11,177,13),(12,80,174),(17,182,153),(22,32,216),(23,241,56),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,102,92),(18,167,188),(8,41,147),(16,16,223),(19,5,161),(15,50,49),(5,27,36),(6,14,25),(9,67,13),(10,145,94),(20,226,132),(21,172,70),(11,6,101),(12,234,83),(17,12,248),(22,144,63),(23,113,183),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,106,31),(18,5,67),(8,113,244),(16,54,14),(19,256,155),(15,5,8),(5,39,10),(6,4,36),(9,94,44),(10,130,85),(20,259,177),(21,32,207),(11,183,50),(12,171,48),(17,204,187),(22,200,139),(23,37,133),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,86,27),(18,8,70),(8,139,15),(16,157,111),(19,17,179),(13,13,21),(3,110,26),(4,26,130),(9,82,31),(10,132,86),(20,135,13),(21,96,253),(11,205,68),(12,76,202),(17,74,54),(22,213,150),(23,253,68),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,15,60),(18,196,41),(8,248,131),(16,197,151),(19,178,75),(14,25,28),(3,2,112),(4,112,32),(9,145,106),(10,174,131),(20,1,180),(21,25,198),(11,5,143),(12,239,123),(17,164,138),(22,21,222),(23,153,219),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,78,37),(18,17,82),(8,84,217),(16,134,99),(19,219,112),(13,136,142),(3,123,33),(4,40,155),(9,23,247),(10,56,14),(20,185,80),(21,145,42),(11,80,224),(12,157,38),(17,245,222),(22,239,180),(23,124,195),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,99,44),(18,169,77),(8,65,1),(16,235,119),(19,236,200),(13,137,37),(3,51,89),(4,125,161),(9,170,54),(10,115,9),(20,26,250),(21,101,57),(11,190,114),(12,53,235),(17,64,146),(22,140,107),(23,101,211),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,19,87),(18,73,32),(8,134,93),(16,41,202),(19,111,83),(13,105,8),(3,127,42),(4,42,166),(9,212,118),(10,39,200),(20,8,238),(21,180,146),(11,3,232),(12,243,208),(17,26,103),(22,67,48),(23,160,259),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,25,73),(18,79,46),(8,111,75),(16,165,69),(19,240,216),(15,3,21),(5,6,47),(6,3,44),(9,216,125),(10,250,156),(20,78,40),(21,217,181),(11,214,185),(12,66,30),(17,166,244),(22,101,83),(23,152,256),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,79,81),(18,22,201),(8,87,52),(16,227,123),(19,56,18),(13,60,118),(3,174,103),(4,80,22),(9,130,27),(10,233,141),(20,30,257),(21,104,65),(11,219,189),(12,44,8),(17,181,258),(22,9,252),(23,105,215),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,30,12),(18,138,139),(8,175,177),(16,206,115),(19,235,209),(15,14,42),(5,15,18),(6,53,58),(9,242,155),(10,235,150),(20,123,91),(21,76,44),(11,124,126),(12,249,251),(17,87,186),(22,158,160),(23,81,199),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,10,7),(18,143,148),(8,197,202),(16,53,226),(19,255,230),(13,47,116),(3,34,40),(4,188,192),(9,231,148),(10,236,151),(20,228,208),(21,131,105),(11,157,160),(12,148,151),(17,233,52),(22,171,174),(23,20,156),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,35,87),(18,116,126),(8,163,172),(16,63,239),(19,68,44),(14,46,19),(3,143,158),(4,44,60),(9,132,43),(10,83,7),(20,107,76),(21,140,111),(11,142,150),(12,97,105),(17,6,89),(22,12,16),(23,82,201),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,8,1),(18,155,172),(8,132,140),(16,158,77),(19,64,39),(15,27,60),(5,43,50),(6,51,62),(9,180,102),(10,113,31),(20,86,54),(21,219,192),(11,246,258),(12,50,61),(17,8,93),(22,227,232),(23,155,258),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,99,44),(18,10,77),(8,152,192),(16,148,82),(19,143,125),(15,57,28),(5,20,53),(6,41,11),(9,144,68),(10,230,163),(20,95,67),(21,221,202),(11,12,57),(12,41,91),(17,114,212),(22,96,118),(23,158,1),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,75,77),(18,18,87),(8,66,123),(16,247,185),(19,144,127),(13,39,124),(3,186,101),(4,21,135),(9,25,214),(10,123,57),(20,148,120),(21,19,3),(11,77,135),(12,135,185),(17,41,145),(22,115,138),(23,145,254),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,46,55),(18,184,21),(8,133,179),(16,215,136),(19,222,192),(13,44,129),(3,19,131),(4,8,121),(9,45,243),(10,215,148),(20,48,20),(21,108,81),(11,15,59),(12,18,74),(17,130,224),(22,6,23),(23,110,220),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,30,12),(18,34,139),(8,98,184),(16,221,159),(19,81,59),(13,25,127),(3,128,139),(4,76,92),(9,217,163),(10,45,245),(20,202,187),(21,71,50),(11,212,37),(12,125,207),(17,125,229),(22,114,159),(23,16,157),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,79,81),(18,92,201),(8,170,4),(16,140,90),(19,228,206),(15,18,63),(5,54,58),(6,29,32),(9,107,40),(10,95,38),(20,99,81),(21,223,209),(11,38,130),(12,26,119),(17,220,60),(22,220,7),(23,161,5),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,23,92),(18,40,150),(8,153,236),(16,205,145),(19,37,15),(13,112,57),(3,135,148),(4,171,182),(9,6,210),(10,75,21),(20,61,33),(21,110,92),(11,39,138),(12,6,101),(17,237,73),(22,129,179),(23,114,224),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,84,21),(18,152,93),(8,233,102),(16,189,133),(19,220,201),(15,35,17),(5,4,28),(6,18,45),(9,123,76),(10,76,32),(20,147,127),(21,83,64),(11,217,71),(12,215,87),(17,158,5),(22,15,80),(23,87,210),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,66,16),(18,158,99),(8,5,127),(16,31,243),(19,237,227),(13,100,56),(3,3,83),(4,58,149),(9,113,62),(10,77,33),(20,244,232),(21,138,120),(11,240,96),(12,120,236),(17,31,139),(22,25,93),(23,27,168),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,100,50),(18,121,61),(8,119,239),(16,68,25),(19,135,122),(14,6,43),(3,85,179),(4,160,52),(9,176,129),(10,120,72),(20,151,133),(21,72,55),(11,35,171),(12,35,155),(17,109,216),(22,105,166),(23,184,40),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,58,27),(18,165,105),(8,208,76),(16,15,229),(19,176,156),(13,74,33),(3,12,97),(4,84,185),(9,55,11),(10,3,213),(20,42,22),(21,194,169),(11,117,252),(12,199,75),(17,199,35),(22,55,119),(23,167,11),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,90,97),(18,128,68),(8,220,92),(16,46,5),(19,52,31),(14,11,49),(3,96,195),(4,129,29),(9,10,230),(10,187,144),(20,131,111),(21,144,130),(11,231,90),(12,63,184),(17,62,183),(22,135,199),(23,88,212),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,13,55),(18,110,58),(8,117,245),(16,213,167),(19,158,142),(13,95,54),(3,46,152),(4,41,145),(9,181,140),(10,162,121),(20,209,197),(21,74,56),(11,242,107),(12,114,237),(17,235,76),(22,242,43),(23,18,163),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,65,12),(18,171,115),(8,185,54),(16,132,94),(19,49,26),(15,51,32),(5,29,63),(6,16,47),(9,59,16),(10,211,175),(20,108,92),(21,225,212),(11,63,203),(12,12,142),(17,66,184),(22,90,153),(23,164,8),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,6,21),(18,113,62),(8,171,37),(16,199,153),(19,117,101),(13,27,133),(3,53,159),(4,128,30),(9,232,190),(10,197,155),(20,68,46),(21,112,98),(11,64,209),(12,253,128),(17,78,196),(22,257,62),(23,115,228),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,68,64),(18,7,209),(8,2,162),(16,183,142),(19,35,19),(15,6,55),(5,41,32),(6,6,63),(9,84,46),(10,199,166),(20,154,141),(21,84,73),(11,250,154),(12,204,115),(17,4,113),(22,147,229),(23,90,214),(24,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [525315, 525345, 532793, 533505, 674543, 674625, 675129, 675255, 676223, 676515, 684075, 685419, 685673, 685995, 693525, 694155, 694869, 695025, 695123, 702975, 703479, 703605, 704319, 704573, 704865, 712343, 713055, 713925, 714345, 722379, 722505, 723375, 723795, 731243, 865545, 872993, 873705, 874419, 874575, 882443]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,19,87),(18,35,32),(8,134,39),(16,231,202),(19,128,113),(13,89,65),(3,149,147),(4,97,95),(9,174,143),(10,217,196),(20,168,161),(21,28,16),(11,174,78),(12,107,14),(17,106,223),(22,236,61),(23,154,4),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,98,64),(18,193,191),(8,186,104),(16,193,162),(19,195,184),(13,96,67),(3,176,173),(4,83,78),(9,193,162),(10,61,30),(20,75,64),(21,113,106),(11,94,17),(12,240,156),(17,194,40),(22,123,211),(23,120,234),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,51,101),(18,89,130),(8,26,218),(16,175,149),(19,115,107),(15,31,20),(5,17,37),(6,56,12),(9,35,21),(10,62,40),(20,165,156),(21,89,80),(11,14,222),(12,192,139),(17,104,228),(22,10,116),(23,93,218),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,18,105),(18,100,136),(8,247,193),(16,3,241),(19,72,65),(13,61,43),(3,48,129),(4,10,82),(9,240,219),(10,240,218),(20,60,49),(21,200,193),(11,181,122),(12,178,129),(17,152,9),(22,49,154),(23,171,19),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,99,44),(18,140,77),(8,56,94),(16,72,251),(19,8,77),(15,15,23),(5,19,42),(6,57,17),(9,234,156),(10,48,223),(20,243,47),(21,119,183),(11,196,228),(12,29,67),(17,157,111),(22,103,249),(23,137,17),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,78,37),(18,147,82),(8,84,121),(16,177,99),(19,34,96),(13,48,76),(3,45,122),(4,191,57),(9,220,150),(10,49,225),(20,112,179),(21,171,237),(11,220,255),(12,182,213),(17,29,253),(22,113,258),(23,71,232),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,5,70),(18,112,49),(8,198,231),(16,217,131),(19,190,252),(14,38,51),(3,134,20),(4,79,169),(9,18,205),(10,84,15),(20,245,56),(21,115,170),(11,21,47),(12,102,131),(17,105,67),(22,186,71),(23,222,135),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,72,50),(18,153,91),(8,34,67),(16,155,84),(19,231,30),(13,18,50),(3,54,142),(4,15,94),(9,171,96),(10,221,152),(20,171,222),(21,227,20),(11,92,133),(12,9,49),(17,197,159),(22,137,20),(23,197,98),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,76,31),(18,159,102),(8,19,48),(16,26,212),(19,103,164),(15,29,39),(5,46,11),(6,55,23),(9,175,104),(10,181,108),(20,219,10),(21,257,58),(11,43,85),(12,89,126),(17,61,30),(22,176,59),(23,187,91),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,56,70),(18,168,108),(8,191,229),(16,117,50),(19,104,165),(13,125,141),(3,69,166),(4,55,150),(9,56,248),(10,69,254),(20,256,70),(21,69,135),(11,116,165),(12,180,221),(17,2,221),(22,193,78),(23,181,79),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,62,77),(18,1,203),(8,107,178),(16,169,106),(19,114,180),(13,117,2),(3,168,140),(4,146,109),(9,183,122),(10,165,103),(20,122,189),(21,174,245),(11,251,55),(12,172,241),(17,136,102),(22,240,146),(23,74,236),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,85,50),(18,197,189),(8,64,148),(16,187,118),(19,185,251),(14,17,27),(3,63,44),(4,16,193),(9,86,20),(10,16,214),(20,236,44),(21,187,251),(11,237,49),(12,118,189),(17,177,144),(22,86,256),(23,139,23),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,61,73),(18,14,4),(8,33,114),(16,20,220),(19,182,247),(15,58,12),(5,22,14),(6,42,37),(9,135,71),(10,44,242),(20,223,23),(21,259,66),(11,69,164),(12,77,150),(17,178,147),(22,34,207),(23,191,96),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,2,81),(18,186,179),(8,20,97),(16,79,21),(19,254,61),(13,45,86),(3,23,11),(4,14,195),(9,33,245),(10,24,220),(20,196,246),(21,148,220),(11,73,167),(12,56,132),(17,191,162),(22,206,117),(23,162,46),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,43,7),(18,86,120),(8,129,235),(16,160,110),(19,194,4),(13,34,85),(3,86,153),(4,104,176),(9,146,101),(10,26,237),(20,129,199),(21,179,250),(11,16,125),(12,161,16),(17,246,218),(22,108,31),(23,78,242),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,32,16),(18,90,129),(8,74,188),(16,139,95),(19,133,202),(13,5,63),(3,94,165),(4,131,2),(9,93,32),(10,207,159),(20,183,237),(21,231,33),(11,161,11),(12,244,111),(17,151,119),(22,131,60),(23,205,111),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,69,87),(18,56,97),(8,86,203),(16,180,122),(19,6,80),(14,39,9),(3,187,60),(4,179,43),(9,39,253),(10,136,90),(20,242,62),(21,190,256),(11,4,120),(12,108,220),(17,21,257),(22,214,143),(23,141,26),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,99,44),(18,38,77),(8,237,103),(16,83,36),(19,119,186),(13,28,83),(3,138,18),(4,85,167),(9,208,167),(10,109,66),(20,74,158),(21,116,196),(11,20,139),(12,158,17),(17,189,170),(22,56,248),(23,66,233),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,40,1),(18,98,135),(8,50,174),(16,13,225),(19,2,74),(15,19,45),(5,57,21),(6,30,52),(9,97,42),(10,161,117),(20,227,36),(21,2,75),(11,102,233),(12,68,179),(17,23,259),(22,165,97),(23,193,103),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,22,50),(18,163,28),(8,149,36),(16,152,114),(19,9,92),(13,101,12),(3,10,163),(4,62,27),(9,108,65),(10,147,110),(20,139,207),(21,182,255),(11,40,199),(12,149,47),(17,85,68),(22,235,183),(23,83,249),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,62,77),(18,124,203),(8,6,158),(16,194,156),(19,173,242),(14,7,26),(3,93,56),(4,170,127),(9,166,131),(10,188,153),(20,2,94),(21,117,204),(11,99,2),(12,70,217),(17,174,156),(22,45,254),(23,227,147),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,15,60),(18,170,41),(8,99,249),(16,130,102),(19,213,20),(13,75,138),(3,21,178),(4,89,51),(9,47,12),(10,67,35),(20,190,251),(21,234,45),(11,188,76),(12,232,133),(17,254,236),(22,1,208),(23,206,117),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,52,16),(18,131,211),(8,110,11),(16,171,127),(19,89,162),(14,12,34),(3,104,75),(4,133,100),(9,3,235),(10,253,219),(20,253,73),(21,195,1),(11,30,195),(12,98,248),(17,123,108),(22,79,28),(23,143,32),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,20,44),(18,175,50),(8,72,230),(16,7,233),(19,86,157),(15,52,16),(5,31,24),(6,19,8),(9,49,17),(10,23,248),(20,233,50),(21,5,82),(11,140,32),(12,51,205),(17,126,110),(22,30,244),(23,200,109),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,104,77),(18,182,57),(8,250,157),(16,101,71),(19,87,159),(13,19,91),(3,31,9),(4,140,107),(9,202,172),(10,173,140),(20,14,105),(21,78,149),(11,210,104),(12,146,55),(17,56,37),(22,51,5),(23,185,95),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,23,92),(18,11,150),(8,145,77),(16,45,23),(19,73,148),(15,7,33),(5,44,59),(6,7,24),(9,74,48),(10,11,244),(20,6,100),(21,133,215),(11,44,248),(12,238,176),(17,55,44),(22,91,57),(23,144,36),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,103,97),(18,23,166),(8,118,49),(16,125,108),(19,28,108),(13,139,70),(3,141,190),(4,47,103),(9,8,249),(10,189,169),(20,194,258),(21,236,51),(11,215,158),(12,222,162),(17,95,84),(22,125,98),(23,208,123),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,65,12),(18,192,115),(8,29,219),(16,70,51),(19,13,98),(13,10,93),(3,177,35),(4,11,65),(9,136,115),(10,93,71),(20,90,176),(21,121,211),(11,66,18),(12,134,79),(17,141,131),(22,50,17),(23,72,244),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,59,92),(18,195,122),(8,73,24),(16,57,39),(19,234,54),(13,98,26),(3,182,47),(4,88,152),(9,184,165),(10,128,107),(20,212,17),(21,151,238),(11,172,108),(12,19,218),(17,251,242),(22,68,36),(23,166,63),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,22,50),(18,60,28),(8,40,28),(16,184,174),(19,71,154),(14,2,29),(3,137,82),(4,81,33),(9,88,79),(10,171,160),(20,16,115),(21,125,213),(11,169,145),(12,45,20),(17,120,117),(22,37,24),(23,231,159),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,86,27),(18,103,70),(8,139,115),(16,120,111),(19,109,193),(13,62,143),(3,57,8),(4,17,157),(9,233,223),(10,52,43),(20,200,7),(21,240,59),(11,247,226),(12,211,188),(17,208,205),(22,253,245),(23,209,128),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,46,55),(18,51,21),(8,38,30),(16,61,55),(19,97,181),(13,81,20),(3,95,52),(4,174,123),(9,98,90),(10,210,206),(20,98,186),(21,126,214),(11,97,81),(12,127,110),(17,250,247),(22,182,172),(23,76,250),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,38,21),(18,55,30),(8,96,79),(16,52,47),(19,53,140),(13,11,108),(3,100,61),(4,46,19),(9,147,142),(10,246,241),(20,217,31),(21,154,246),(11,197,184),(12,7,246),(17,91,86),(22,194,190),(23,169,67),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,98,64),(18,173,191),(8,182,194),(16,32,37),(19,233,62),(15,61,38),(5,55,5),(6,43,54),(9,252,255),(10,247,249),(20,24,126),(21,136,226),(11,106,121),(12,216,230),(17,16,19),(22,84,94),(23,150,45),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,89,73),(18,107,198),(8,141,206),(16,209,141),(19,218,105),(13,130,119),(3,107,71),(4,53,24),(9,72,7),(10,228,172),(20,59,213),(21,199,87),(11,113,191),(12,103,167),(17,140,240),(22,19,58),(23,192,149),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,40,1),(18,214,135),(8,222,68),(16,192,129),(19,134,24),(15,44,43),(5,56,8),(6,46,59),(9,186,133),(10,231,180),(20,143,19),(21,162,63),(11,29,128),(12,52,153),(17,51,165),(22,177,221),(23,175,130),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,10,7),(18,13,148),(8,197,46),(16,19,226),(19,91,241),(13,88,90),(3,184,29),(4,180,25),(9,121,66),(10,157,105),(20,35,203),(21,7,165),(11,194,33),(12,40,140),(17,94,203),(22,210,4),(23,240,189),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,47,77),(18,199,117),(8,210,55),(16,49,1),(19,229,126),(14,18,20),(3,70,125),(4,20,61),(9,77,22),(10,82,36),(20,124,4),(21,230,128),(11,34,152),(12,147,259),(17,232,70),(22,26,85),(23,176,131),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,76,31),(18,185,102),(8,106,211),(16,218,164),(19,78,232),(13,113,115),(3,24,77),(4,132,189),(9,246,196),(10,63,13),(20,205,102),(21,155,53),(11,46,168),(12,200,59),(17,137,243),(22,132,191),(23,122,58),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,20,44),(18,83,50),(8,246,135),(16,186,138),(19,215,110),(15,10,13),(5,30,12),(6,34,9),(9,149,112),(10,96,59),(20,152,32),(21,166,68),(11,53,200),(12,43,181),(17,172,17),(22,35,111),(23,177,136),(24,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [883029, 883155, 883869, 884025, 884415, 891893, 892479, 892605, 893573, 893895]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,36,70),(18,53,9),(8,130,18),(16,64,28),(19,131,27),(14,33,36),(3,180,114),(4,13,147),(9,200,159),(10,137,100),(20,153,39),(21,156,61),(11,146,26),(12,112,255),(17,118,234),(22,121,195),(23,7,221),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,100,50),(18,96,61),(8,215,109),(16,12,234),(19,172,69),(13,6,17),(3,102,37),(4,138,66),(9,83,38),(10,17,238),(20,43,214),(21,8,175),(11,225,103),(12,24,169),(17,207,49),(22,74,149),(23,243,196),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,24,7),(18,59,24),(8,227,124),(16,43,8),(19,50,207),(14,40,47),(3,189,144),(4,181,116),(9,29,254),(10,203,170),(20,136,15),(21,232,134),(11,61,221),(12,137,32),(17,72,193),(22,157,234),(23,178,138),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,61,73),(18,43,4),(8,128,22),(16,208,173),(19,152,57),(13,29,46),(3,146,90),(4,91,35),(9,203,169),(10,179,143),(20,211,113),(21,157,62),(11,75,236),(12,187,88),(17,249,92),(22,2,73),(23,127,62),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,83,70),(18,104,75),(8,122,17),(16,236,198),(19,46,203),(13,107,126),(3,115,68),(4,187,136),(9,236,199),(10,119,81),(20,167,55),(21,118,13),(11,245,136),(12,191,94),(17,14,121),(22,126,202),(23,226,182),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,2,81),(18,160,179),(8,12,189),(16,179,147),(19,29,197),(15,36,47),(5,9,16),(6,21,27),(9,111,81),(10,212,190),(20,160,45),(21,168,77),(11,83,9),(12,33,209),(17,13,127),(22,169,259),(23,180,140),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,18,105),(18,127,136),(8,150,71),(16,58,34),(19,211,116),(14,8,13),(3,99,132),(4,177,5),(9,158,134),(10,255,227),(20,164,53),(21,159,67),(11,173,91),(12,106,27),(17,225,81),(22,250,82),(23,9,225),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,82,87),(18,174,190),(8,238,168),(16,6,237),(19,246,150),(13,78,102),(3,25,55),(4,96,126),(9,34,14),(10,139,111),(20,57,221),(21,10,185),(11,256,179),(12,10,195),(17,48,175),(22,201,33),(23,247,204),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,89,73),(18,178,198),(8,214,156),(16,121,105),(19,124,23),(15,53,2),(5,33,48),(6,20,33),(9,41,19),(10,92,68),(20,117,9),(21,47,222),(11,202,134),(12,90,13),(17,190,39),(22,237,70),(23,239,194),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,33,81),(18,119,137),(8,195,137),(16,191,166),(19,191,100),(13,31,59),(3,67,109),(4,137,184),(9,211,195),(10,73,58),(20,79,235),(21,208,109),(11,206,141),(12,71,256),(17,202,53),(22,145,243),(23,202,165),(24,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [902055, 902925, 903315, 910875, 911379, 911505, 912219, 912473, 912765, 920955, 921923, 922245, 929775, 1063995, 1071525, 1072029, 1072155, 1080893, 1080975, 1082319, 1082475, 1082573, 1090929, 1091055, 1091769, 1091925, 1092023, 1092345, 1099875, 1100505, 1101375, 1101795, 1109243, 1109829, 1111215, 1111245, 1118693, 1118775, 1119405, 1120119, 1120275, 1120665, 1120695, 1128143, 1128225, 1128729, 1128855, 1269975, 1270479, 1271319, 1271865, 1271895, 1280055, 1280925, 1281023, 1281315, 1281345, 1288793, 1288875, 1290219, 1290375, 1290473, 1290765, 1298955, 1299669, 1299825, 1299923, 1300245, 1307775, 1308405, 1309119, 1309275, 1317143, 1317729, 1318569, 1318725, 1318823, 1319145, 1326593, 1327179, 1460895, 1468343, 1468929, 1469055, 1470023, 1477793, 1478379, 1478505, 1479219, 1479375, 1479473, 1479765, 1487243, 1487829, 1488669, 1488825, 1488923, 1489215, 1496693]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1497279, 1498275, 1498373, 1498665, 1506143, 1506855, 1507725, 1515675, 1516179, 1516305, 1517273, 1517565, 1517595, 1525043, 1525755, 1666793, 1666875, 1667379, 1668219, 1668375, 1668765, 1676243, 1676829, 1677825, 1685693, 1685775, 1687119, 1687275, 1695143, 1695225, 1695729, 1696569, 1697145, 1705179, 1705305, 1706019, 1706595, 1714043, 1715469, 1715723, 1716045, 1723493, 1723575, 1865243, 1866669, 1866825, 1867215, 1876119, 1876275, 1876695, 1884143, 1884729, 1885823, 1886115, 1893593, 1894305, 1895019, 1895273, 1903125, 1904469, 1912493, 1912575, 1913079, 1914075, 1914465, 1921943, 1922025, 1922655, 2064279, 2064405, 2073143, 2073729, 2074569, 2074823, 2075145, 2082675, 2083305, 2084019, 2084175, 2084273, 2084565, 2084595, 2092043, 2092125, 2092755, 2093723, 2094045, 2101493, 2102079, 2102205, 2103075, 2103465, 2111025, 2112369, 2112623, 2112915, 2112945, 2120475, 2120979]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [79193, 79275, 79779, 80775, 88643, 88725, 90225, 90615, 90645, 98175, 98805, 99675, 108129, 109545, 117579, 118575, 126443, 128123, 135975, 277643, 278229, 278355, 279225, 279323, 279615, 287175, 289065, 296543, 296625, 297129, 297969, 298125, 306579, 306705, 307673, 315525, 317123, 317415, 324893, 324975, 326319, 326865, 476175, 476679, 478065, 486129, 486255, 487545, 494993, 495075, 515865, 523425, 524055, 524769, 524925, 532875, 675969, 676125, 676545, 683993, 684579, 684705, 685575, 685965, 704895, 712929, 713769, 714315, 721793, 723473, 723765, 731325, 731829, 873579, 874995, 882525, 884123, 884445, 893865, 901425, 901929, 903345, 910793, 920243, 920325, 921825, 922215, 929693, 930279, 930405, 1071443, 1073025, 1073123, 1073415, 1081479, 1081605, 1090425, 1099793, 1101219, 1109955, 1110669, 1110825, 1119279, 1120373, 1262445, 1270605, 1271475, 1271573, 1279343, 1279929, 1290795, 1298243, 1298829, 1300215, 1317855, 1326675, 1468425, 1469925, 1477875, 1479795, 1489245, 1496775, 1498119, 1506225, 1507569, 1517175, 1667505, 1668473, 1677669, 1677923, 1687373, 1687665, 1696823, 1704593, 1706273, 1706565, 1714629, 1714755, 1715625, 1865325, 1865955, 1866923, 1874693, 1875405, 1876665, 1884225, 1884855, 1886145, 1893675, 1895175, 1895565, 1895595, 1903043, 1903629, 1922529, 2065119, 2065665, 2075115, 2083179, 2093469, 2093625, 2094015, 2110943, 2111529, 2111655, 2121105]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [80619, 80873, 89229, 90323, 98093, 100095, 107543, 107625, 117075, 118419, 118995, 128445, 136479, 270195, 298545, 307419, 307965, 307995, 326895, 476093, 477519, 477675, 487125, 487515, 495579, 495705, 496419, 496575, 504443, 504525, 505029, 505155, 505869, 506415, 523929, 525023, 533379, 667095, 693443, 694029, 695415, 695445, 702893, 704475, 712425, 714023, 721875, 723219, 731955, 873075, 874673, 874965, 891975, 893319, 893475, 901343, 902769, 903023, 912375, 912795, 920829, 921669, 1072869, 1073445, 1082865, 1082895, 1090343, 1092315, 1100379, 1101473, 1101765, 1109325, 1110923, 1269893, 1279425, 1280769, 1289379, 1289505, 1298325, 1307693, 1308279, 1309373, 1309665, 1309695, 1317225, 1319115, 1327305, 1469769, 1470315, 1470345, 1487325, 1487955, 1497405, 1498695, 1506729, 1507823, 1508115, 1508145, 1515593, 1517019, 1525125, 1525629, 1659345, 1668795, 1676325, 1676955, 1678215, 1678245, 1686279, 1686405, 1687695, 1695855, 1696725, 1697115, 1704675, 1706175, 1714125, 1716015, 1724079, 1724205, 1857795, 1865829, 1867245, 1874775, 1875279, 1876373, 1885569, 1885725, 1894179, 1903755, 1904625, 1904723, 1905015, 1905045, 1913205, 1913919, 1914173, 1914495, 2056245, 2063693, 2063775, 2065275, 2065373, 2065695, 2073225, 2073855, 2074725, 2082593, 2092629, 2101575, 2102919, 2103173, 2103495, 2112525, 2120393]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([71745, 79193, 79275, 79779, 79905, 80619, 80775, 80873, 81165, 81195, 88643, 88725, 89229, 89355, 90069, 90225, 90323, 90615, 90645, 98093, 98175, 98679, 98805, 99519, 99675, 99773, 100065, 100095, 107543, 107625, 108129, 108255, 108969, 109125, 109223, 109515, 109545, 116993, 117075, 117579, 117705, 118419, 118575, 118673, 118965, 118995, 126443, 126525, 127029, 127155, 127869, 128025, 128123, 128415, 128445, 135893, 135975, 136479, 136605] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([71745, 79193, 79275, 79779, 79905, 80619, 80775, 80873, 81165, 81195, 88643, 88725, 89229, 89355, 90069, 90225, 90323, 90615, 90645, 98093, 98175, 98679, 98805, 99519, 99675, 99773, 100065, 100095, 107543, 107625, 108129, 108255, 108969, 109125, 109223, 109515, 109545, 116993, 117075, 117579, 117705, 118419, 118575, 118673, 118965, 118995, 126443, 126525, 127029, 127155, 127869, 128025, 128123, 128415, 128445, 135893, 135975, 136479, 136605] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([902055, 902925, 903315, 910875, 911379, 911505, 912219, 912473, 912765, 920955, 921923, 922245, 929775, 1063995, 1071525, 1072029, 1072155, 1080893, 1080975, 1082319, 1082475, 1082573, 1090929, 1091055, 1091769, 1091925, 1092023, 1092345, 1099875, 1100505, 1101375, 1101795, 1109243, 1109829, 1111215, 1111245, 1118693, 1118775, 1119405, 1120119, 1120275, 1120665, 1120695, 1128143, 1128225, 1128729, 1128855, 1269975, 1270479, 1271319, 1271865, 1271895, 1280055, 1280925, 1281023, 1281315, 1281345, 1288793, 1288875, 1290219, 1290375, 1290473, 1290765, 1298955, 1299669, 1299825, 1299923, 1300245, 1307775, 1308405, 1309119, 1309275, 1317143, 1317729, 1318569, 1318725, 1318823, 1319145, 1326593, 1327179, 1460895, 1468343, 1468929, 1469055, 1470023, 1477793, 1478379, 1478505, 1479219, 1479375, 1479473, 1479765, 1487243, 1487829, 1488669, 1488825, 1488923, 1489215, 1496693] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1497279, 1498275, 1498373, 1498665, 1506143, 1506855, 1507725, 1515675, 1516179, 1516305, 1517273, 1517565, 1517595, 1525043, 1525755, 1666793, 1666875, 1667379, 1668219, 1668375, 1668765, 1676243, 1676829, 1677825, 1685693, 1685775, 1687119, 1687275, 1695143, 1695225, 1695729, 1696569, 1697145, 1705179, 1705305, 1706019, 1706595, 1714043, 1715469, 1715723, 1716045, 1723493, 1723575, 1865243, 1866669, 1866825, 1867215, 1876119, 1876275, 1876695, 1884143, 1884729, 1885823, 1886115, 1893593, 1894305, 1895019, 1895273, 1903125, 1904469, 1912493, 1912575, 1913079, 1914075, 1914465, 1921943, 1922025, 1922655, 2064279, 2064405, 2073143, 2073729, 2074569, 2074823, 2075145, 2082675, 2083305, 2084019, 2084175, 2084273, 2084565, 2084595, 2092043, 2092125, 2092755, 2093723, 2094045, 2101493, 2102079, 2102205, 2103075, 2103465, 2111025, 2112369, 2112623, 2112915, 2112945, 2120475, 2120979] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([79193, 79275, 79779, 80775, 88643, 88725, 90225, 90615, 90645, 98175, 98805, 99675, 108129, 109545, 117579, 118575, 126443, 128123, 135975, 277643, 278229, 278355, 279225, 279323, 279615, 287175, 289065, 296543, 296625, 297129, 297969, 298125, 306579, 306705, 307673, 315525, 317123, 317415, 324893, 324975, 326319, 326865, 476175, 476679, 478065, 486129, 486255, 487545, 494993, 495075, 515865, 523425, 524055, 524769, 524925, 532875, 675969, 676125, 676545, 683993, 684579, 684705, 685575, 685965, 704895, 712929, 713769, 714315, 721793, 723473, 723765, 731325, 731829, 873579, 874995, 882525, 884123, 884445, 893865, 901425, 901929, 903345, 910793, 920243, 920325, 921825, 922215, 929693, 930279, 930405, 1071443, 1073025, 1073123, 1073415, 1081479, 1081605, 1090425, 1099793, 1101219, 1109955, 1110669, 1110825, 1119279, 1120373, 1262445, 1270605, 1271475, 1271573, 1279343, 1279929, 1290795, 1298243, 1298829, 1300215, 1317855, 1326675, 1468425, 1469925, 1477875, 1479795, 1489245, 1496775, 1498119, 1506225, 1507569, 1517175, 1667505, 1668473, 1677669, 1677923, 1687373, 1687665, 1696823, 1704593, 1706273, 1706565, 1714629, 1714755, 1715625, 1865325, 1865955, 1866923, 1874693, 1875405, 1876665, 1884225, 1884855, 1886145, 1893675, 1895175, 1895565, 1895595, 1903043, 1903629, 1922529, 2065119, 2065665, 2075115, 2083179, 2093469, 2093625, 2094015, 2110943, 2111529, 2111655, 2121105] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([80619, 80873, 89229, 90323, 98093, 100095, 107543, 107625, 117075, 118419, 118995, 128445, 136479, 270195, 298545, 307419, 307965, 307995, 326895, 476093, 477519, 477675, 487125, 487515, 495579, 495705, 496419, 496575, 504443, 504525, 505029, 505155, 505869, 506415, 523929, 525023, 533379, 667095, 693443, 694029, 695415, 695445, 702893, 704475, 712425, 714023, 721875, 723219, 731955, 873075, 874673, 874965, 891975, 893319, 893475, 901343, 902769, 903023, 912375, 912795, 920829, 921669, 1072869, 1073445, 1082865, 1082895, 1090343, 1092315, 1100379, 1101473, 1101765, 1109325, 1110923, 1269893, 1279425, 1280769, 1289379, 1289505, 1298325, 1307693, 1308279, 1309373, 1309665, 1309695, 1317225, 1319115, 1327305, 1469769, 1470315, 1470345, 1487325, 1487955, 1497405, 1498695, 1506729, 1507823, 1508115, 1508145, 1515593, 1517019, 1525125, 1525629, 1659345, 1668795, 1676325, 1676955, 1678215, 1678245, 1686279, 1686405, 1687695, 1695855, 1696725, 1697115, 1704675, 1706175, 1714125, 1716015, 1724079, 1724205, 1857795, 1865829, 1867245, 1874775, 1875279, 1876373, 1885569, 1885725, 1894179, 1903755, 1904625, 1904723, 1905015, 1905045, 1913205, 1913919, 1914173, 1914495, 2056245, 2063693, 2063775, 2065275, 2065373, 2065695, 2073225, 2073855, 2074725, 2082593, 2092629, 2101575, 2102919, 2103173, 2103495, 2112525, 2120393] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([71745, 79193, 79275, 79779, 79905, 80619, 80775, 80873, 81165, 81195, 88643, 88725, 89229, 89355, 90069, 90225, 90323, 90615, 90645, 98093, 98175, 98679, 98805, 99519, 99675, 99773, 100065, 100095, 107543, 107625, 108129, 108255, 108969, 109125, 109223, 109515, 109545, 116993, 117075, 117579, 117705, 118419, 118575, 118673, 118965, 118995, 126443, 126525, 127029, 127155, 127869, 128025, 128123, 128415, 128445, 135893, 135975, 136479, 136605] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
