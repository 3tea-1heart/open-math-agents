import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 58 classes mod 198450.
   Unconditionally proves 130/638 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (196 col-22 checks), H2 (154 col-23 checks), and H3 (158 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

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
private def orb3 : Orbit := (359286283125, 228178561381, [
  (279720,247423448581,0), (499079,135374767028,1), (619920,125172791206,1), (979020,295535666581,0), (1754039,149414409953,0), (2547720,150991632331,1), 
  (2835000,287281932631,0), (2887920,28740974956,1), (3247020,199103850331,1), (3472920,223431528706,1), (4080539,194766495578,0), (4657320,356707902706,0), 
  (5035079,38942950778,1), (5103000,190850116381,1), (5155920,291595441831,0), (5173920,330750808081,1), (5305979,339575186528,0), (5515020,102672034081,1), 
  (5722920,87844346206,1), (5740920,126999712456,0), (5775239,20014071578,1), (6082020,258207221581,1), (6233220,84111501706,1), (6290039,52982593703,1), 
  (6422339,358557392078,1), (6723479,174707887778,0), (7492320,56524990831,0), (8008920,30567896206,0), (8350020,161775405331,0), (8893739,88449554078,1), 
  (9540839,67706591453,1), (9571079,301797417653,0), (9805439,319569905078,1), (9841979,243143370278,0), (10705079,98046322028,0), (10826039,315837060578,1), 
  (11440800,109004044381,0), (11676420,283818682456,1), (11728739,118001239703,1), (11735039,166770161828,0), (11960039,112085964953,1), (12028320,222947641456,1), 
  (13540079,127598007653,0), (13944420,187386866206,0), (14076839,330561058328,0), (14303520,357749741581,0), (14847239,186436722203,0), (15362039,219405244328,0), 
  (15494339,165693759578,1), (15713820,156067510831,0), (15758939,58270790078,0), (16159500,349496007631,0), (16230420,130110416206,0), (16271039,70338345578,0), 
  (16496039,15654148703,0), (16571520,261317925331,1), (16658579,196033490153,0), (17394300,304978380631,1), (17688539,264757329953,1), (17913539,210073133078,1), 
  (17981820,59635694581,1), (18346979,331798427153,0), (18427500,253064191381,0), (18877439,126706272578,1), (19065420,189213787456,1), (19383239,90004905953,1), 
  (19777079,264468972653,0), (20030339,69261943328,1), (20294939,321125256953,0), (20807039,333192812453,0), (21164339,224797130828,1), (21194579,99601673903,0), 
  (21825720,49893760456,0), (22449539,113641316828,1), (23034420,200101250581,0), (23084820,22307249581,1), (23375520,331308759706,0), (23919239,352859372828,0), 
  (24093720,312748227331,1), (24198300,15682931881,1), (25336739,187992074078,0), (26361720,216316411081,0), (26649000,352606711381,1), (26701920,94065753706,0), 
  (26985539,17209500578,1), (27117839,322784298953,1), (27268920,249600941206,0), (27286920,288756307456,1), (27894539,227428884953,1), (28455239,256427556578,0), 
  (28471320,62746398331,1), (28917000,256174895131,0), (29329020,167996812831,0), (29366939,128261624453,1), (29554920,192324491206,0), (29872739,91560257828,1), 
  (29879039,140329179953,1), (30104039,85644983078,0), (30151800,211657268131,1), (30266579,266024324528,0), (31185000,159743078881,0), (31296539,334748164328,0), 
  (31653839,226352482703,0), (31684079,101157025778,0), (31804920,56737308706,0), (31822920,95892674956,1), (32164020,227100184081,1), (32419800,115225451881,1), 
  (33372479,236921962778,1), (33574320,25417953331,1), (34020000,218846450131,1), (34432020,130668367831,1), (34640039,348499449953,0), (34772339,294787965203,0), 
  (35036939,187364995703,0), (35150220,112107835456,1), (35254800,174328823131,1), (35842320,288272420206,1), (36057539,183632151203,1), (37354079,160260397028,1), 
  (37418220,15676019206,1), (37522800,77897006881,0), (37758420,252711644956,1), (37908479,140490146528,1), (39308339,198356148953,1), (39572939,90933179453,1), 
  (39686220,278530486081,1), (39818520,171107516581,0), (40044420,195435194956,0), (40725839,33488850203,0), (41496239,248650797203,1), (42241500,318388970131,0), 
  (43844339,101924332703,1), (44108939,353787646328,1), (44562420,322702479331,1), (44614739,317086279703,1), (45129539,350054801828,0), (45177300,21904339381,1), 
  (45261839,296343317078,0), (45526439,188920347578,0), (45562979,112493812778,0), (45639720,115218539206,1), (45744300,177439526881,1), (46038539,200987903078,1), 
  (46331820,291383123956,0), (46777500,125525337631,1), (46848420,265426029331,1), (46898820,87632028331,0), (47189520,37347255331,1), (47415420,61674933706,1), 
  (47456039,36120604328,0), (47756520,192882442831,1), (47907720,18786722956,1), (49045500,29093521381,0), (49531979,297580685903,1), (50062439,92488531328,0), 
  (50280300,343862177506,0), (50515920,159390532456,1), (50568239,55787164703,0), (50574539,104556086828,0), (50799539,49871889953,0), (50931839,355446688328,0), 
  (50962079,230251231403,0), (51082920,314925719956,0), (51516479,210480980903,0), (51992039,298975071203,0), (52217039,244290874328,1), (52379579,65383932653,1), 
  (52783920,62958716206,1), (52801920,102114082456,1), (53143020,233321591581,1), (53710020,29570495956,0), (53766839,25712090828,0), (54598439,355342998203,1), 
  (54999000,225067857631,1), (55104239,318641631578,1), (55120320,187174548331,1), (55566000,21316762006,0), (55636920,161217453706,0), (55978020,292424962831,1), 
  (56233800,180550230631,1), (56528039,202543254953,0), (56885339,94147573328,0), (56915579,328238399528,1), (57186479,269584352153,0), (57388320,90742732081,0), 
  (57662039,358078442453,1), (57904920,64785637456,1), (58170539,342278042453,0), (58222739,27790830953,0), (58964220,177432614206,1), (59134439,258911181953,1), 
  (59535000,32204225131,0), (59646539,270978737453,1), (59656320,353597198956,1), (60154920,288484738081,1), (60739920,123889008706,0), (60769800,346972881256,1), 
  (61064039,106111438703,0), (61232220,81000797956,0), (61451579,231806583278,0), (61722479,173152535903,1), (62370000,91307596381,0), (62838839,192134741453,0), 
  (63139979,8285237153,0), (63615539,96779327453,0), (63840420,221604607456,0), (64570079,300242065778,1), (64804439,318014553203,1), (65488500,228178561381,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 209895399793, [
  (248699,341833334459,0), (665399,122326277459,0), (733799,296589876584,1), (1066079,70958189534,0), (1194599,203619335459,1), (1417500,29474582293,0), 
  (1478099,41862740459,1), (1682280,271157500693,1), (1818299,350755622834,1), (1978200,235956184543,0), (2110680,77706290818,0), (2385299,27242432834,0), 
  (2551500,172566954793,0), (2816280,54963590068,1), (2876580,251910638443,1), (2961180,185025570193,1), (3112200,19762273918,0), (3244680,220798663318,0), 
  (3497879,16797380909,1), (3781379,214327069034,0), (4294080,71489820943,0), (4378680,4604752693,0), (4426380,112136349943,1), (4529700,198627739543,0), 
  (5367780,17635145068,1), (5428080,214582193443,0), (5484899,246754427459,1), (5663700,341720112043,1), (5768399,84997832459,1), (6921180,211367799568,0), 
  (6970799,330807617834,0), (7204680,247140892693,1), (7586579,302705618909,0), (7715099,76080481709,0), (7998599,273610169834,1), (8055180,354460172068,1), 
  (8338799,223216769084,0), (8622299,61460174084,0), (9734879,51015122159,1), (11305199,141192942584,0), (11588699,338722630709,1), (11740680,100937816443,0), 
  (12122579,229604080784,1), (13158299,347644919084,0), (13324500,94799361043,0), (13441799,185888324084,1), (13540079,139393672034,0), (13774799,41512169084,0), 
  (13952099,110298222959,1), (14017680,143031069568,1), (14458500,237891733543,0), (14575799,257434510334,1), (14783580,317235417193,0), (14837879,13686677159,0), 
  (15019200,85087052668,0), (15067080,353008510318,0), (15151680,286123442068,1), (15592500,21697822918,1), (16201080,136814599693,1), (16285680,69929531443,0), 
  (16991280,47186830693,1), (17010000,200563288543,0), (17274780,82959923818,1), (17287200,11985514543,1), (18027299,130167225959,1), (18242399,153433314959,0), 
  (18310799,327696914084,0), (18359579,263821822034,1), (18525899,350963003084,0), (18643079,102065227034,0), (18884880,140132683693,0), (18926579,299594915159,0), 
  (19395299,22576377209,0), (20018880,283225056193,0), (20245680,96271760818,0), (21152880,67031145568,0), (21379680,239364133318,1), (23345399,116104869959,0), 
  (24062699,47871830084,0), (24479399,187651056209,0), (24547799,2628372209,0), (24880079,136282968284,0), (25292099,107187519209,0), (25575599,304717207334,0), 
  (26775180,315675127693,0), (27499500,87022601668,0), (27783000,122795694793,0), (28108080,202139378443,1), (28192680,135254310193,1), (28343700,329277297043,1), 
  (28882199,172299980084,1), (28898280,112511609443,1), (29165699,10543385084,0), (29242080,345231750943,0), (29298899,312079206209,1), (29326680,278346682693,0), 
  (29449199,208073073209,0), (29650799,324586210334,0), (29699579,260711118284,0), (29767500,13921063543,0), (30315780,291377075068,1), (30744180,97925865193,0), 
  (30784799,36846113459,0), (30791880,205457462443,0), (31185000,192786529168,0), (31529099,141405260459,0), (31745700,39981848293,0), (31812599,338934948584,1), 
  (31925880,348549834943,0), (32096099,177178353584,1), (32436299,126784952834,0), (32583780,218275536943,0), (32644080,55936302193,0), (33286680,304688912068,1), 
  (33832379,313869589034,1), (34193880,275448296818,0), (35327880,59254386193,0), (35402699,44761126334,0), (36688680,15393463318,0), (36972299,53683414709,0), 
  (37588799,106836947834,0), (38673299,161002694084,0), (38935379,276541144034,1), (40352879,186330735284,1), (40505699,7432681334,0), (40805280,177836388193,1), 
  (40824000,331212846043,1), (40865580,15497153443,1), (40922399,147211907459,1), (41233680,343671461443,0), (41923199,276508555709,0), (41958000,115018935418,0), 
  (42124799,33735409709,0), (42235200,285727444543,1), (42339899,57001498709,0), (42408299,231265097834,0), (42457079,167390005784,1), (42518700,321500537668,0), 
  (42651180,163250643943,0), (42869099,138294556709,1), (43356780,140507943193,0), (43492799,285430844084,1), (43542299,302811284084,1), (44490780,283600315693,1), 
  (44551080,121261080943,1), (44635680,54376012693,0), (44786700,248398999543,1), (44834580,157034174068,0), (44966880,197680703068,0), (46100880,340773075568,1), 
  (46327680,153819780193,0), (46589879,220548476534,1), (46742699,41650422584,1), (46875899,343186243709,1), (47159399,181429648709,0), (47234880,124579164943,1), 
  (47276579,291818155784,0), (47461680,296912152693,1), (47560079,130061560784,0), (48595680,80718242068,1), (48645299,265482839084,0), (49729680,223810614568,1), 
  (49729799,319648585334,0), (50013180,259583707693,1), (51692879,183220031534,1), (52979699,75868163834,1), (53140680,49709957068,0), (53263199,273397851959,0), 
  (53396399,215647389959,1), (53464799,30624705959,1), (53797079,164279302034,0), (53865000,180343714168,1), (54080579,2522707034,1), (54129780,62740349443,1), 
  (54190080,259687397818,0), (54813899,125436981209,0), (55263780,205832721943,1), (55324080,43493487193,0), (55626599,44973444209,0), (55910099,242503132334,1), 
  (56133000,107242176043,1), (56250299,192109731584,1), (56397780,348925094443,0), (56458080,186585859693,0), (56512379,307648181534,1), (56533799,30353136584,1), 
  (56542680,119700791443,0), (56741580,222358952818,0), (56826180,155473884568,0), (56873880,263005481818,0), (57267000,250334548543,0), (57646379,19908084659,1), 
  (57875580,6165042193,0), (58007880,46811571193,0), (58111200,133302960793,0), (59633399,249865131209,1), (59701799,64842447209,0), (59985299,262372135334,0), 
  (60034079,198497043284,1), (60200399,285638224334,0), (60317579,36740448284,0), (60502680,146043020818,1), (60786180,181816113943,0), (61353299,154781286584,1), 
  (61402799,172161726584,1), (62465879,144336234659,1), (63054180,108714575818,1), (64319699,72757460084,1), (64736399,212536686209,0), (65488500,209895399793,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 51365831056, [
  (3320100,315395452681,0), (5021100,63428448931,1), (5103000,14037386056,0), (5588100,218963636431,1), (7371000,276891852931,1), (9631739,64195281728,0), 
  (9656939,19746781478,1), (14167739,327049748603,1), (14192939,282601248353,0), (15610439,117733949603,0), (16159500,172683277306,0), (17860500,280002556681,1), 
  (18345600,125642523931,1), (18728939,186169432103,0), (20613600,29210707681,0), (20695500,339105927931,1), (22881600,292065174556,1), (23264939,89737615853,0), 
  (26649000,175793981056,1), (27775739,37754299853,0), (29193239,232173284228,1), (29218439,187724783978,0), (30352439,343259971478,0), (33754439,91292967728,1), 
  (34863239,291276655478,0), (35721000,149352999181,0), (36206100,354279249556,1), (36305939,81960856478,1), (38265239,39309651728,1), (40816739,29977540478,1), 
  (42241500,141576239806,1), (42259439,179948024603,1), (43935239,98413022978,0), (44427600,94535486431,1), (45352739,292832007353,1), (46777500,307998890431,0), 
  (47262600,153638857681,0), (49888739,196400191103,1), (49913939,151951690853,0), (54424739,99968374853,0), (54999000,48255127306,1), (55484100,253181377681,1), 
  (57752100,156749561431,1), (60020100,60317745181,1), (60102000,10926682306,1), (60403439,153507042728,1), (62079239,71972041103,1), (62855100,119421116431,0), 
  (63496739,266391025478,0), (65488500,51365831056,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 272556165268, [
  (2551500,235227720268,0), (2822400,301347456643,1), (3685500,19033809643,0), (5971439,295550671109,0), (10268039,31693866359,1), (10551539,229223554484,1), 
  (12461400,80487490393,1), (12491939,168011817359,0), (13324500,157460126518,0), (13595400,223579862893,1), (14729400,7385952268,1), (15371039,353651704484,0), 
  (16146900,186251417893,0), (16788539,263441295734,1), (17860500,11257050268,0), (21324539,190339757609,0), (21608039,28583162609,1), (23025539,297659036984,1), 
  (23548439,326657708609,0), (26636400,72710731018,0), (27499500,149683367143,1), (27770400,215803103518,0), (28904400,358895476018,0), (30051000,112354922143,0), 
  (34365539,294548333234,0), (39677400,281127882268,1), (40602539,328766074484,1), (40824000,34587328393,1), (40841939,160235057984,0), (40886039,167009479484,0), 
  (41094900,100707064768,1), (41125439,357764746109,1), (41674500,141906607768,0), (42259439,70024649234,1), (43092000,320772073393,0), (45422039,93907941359,0), 
  (47078939,194452799234,1), (47362439,32696204234,0), (51659039,128125682609,0), (51867900,22939471018,1), (52718400,130258750393,0), (53001900,166031843518,1), 
  (53599439,66913945484,1), (53865000,243004479643,1), (56133000,169902941518,1), (58179539,586828859,1), (58418939,191342095484,0), (58702439,29585500484,0), 
  (60119939,298661374859,1), (65488500,272556165268,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 287820688499, [
  (16200,382101675299,1), (22680,631553452874,1), (45360,975286217249,0), (45479,348807999712,0), (61560,10870289774,1), (68040,260322067349,1), 
  (84240,354603054149,1), (113400,947787596099,0), (113519,335058689137,0), (136080,232823446199,0), (152280,327104432999,1), (174960,670837197374,1), 
  (181440,920288974949,0), (204120,205324825049,1), (204239,1022524217887,1), (220320,299605811849,1), (243000,643338576224,1), (249480,892790353799,1), 
  (272160,177826203899,0), (272279,1008774907312,1), (311040,615839955074,0), (317520,865291732649,0), (333720,959572719449,0), (340200,150327582749,0), 
  (356400,244608569549,0), (362880,494060347124,0), (362999,637543521787,0), (379080,588341333924,0), (385560,837793111499,0), (408240,122828961599,0), 
  (430920,466561725974,0), (431039,623794211212,0), (447120,560842712774,1), (476280,95330340449,0), (498960,439063104824,1), (515160,533344091624,1), 
  (521759,252562825687,0), (544320,67831719299,1), (567000,411564483674,0), (589799,238813515112,1), (612360,40333098149,0), (635040,384065862524,0), 
  (651240,478346849324,0), (680400,12834476999,1), (680519,926279043862,0), (703080,356567241374,1), (741960,794580992549,0), (748559,912529733287,1), 
  (771120,329068620224,0), (787320,423349607024,0), (810000,767082371399,0), (839160,301569999074,1), (839279,541298347762,0), (855360,395850985874,1), 
  (878040,739583750249,1), (884520,989035527824,0), (907319,527549037187,0), (929880,617804142299,0), (946080,712085129099,1), (968760,1055817893474,0), 
  (997920,590305521149,1), (998039,156317651662,1), (1020600,934038285524,1), (1036800,1028319272324,1), (1065960,562806899999,1), (1066079,142568341087,1), 
  (1088640,906539664374,1), (1104840,1000820651174,1), (1111320,191575514474,1), (1134000,535308278849,0), (1156680,879041043224,1), (1156799,830033869837,0), 
  (1195560,258357880124,0), (1202040,507809657699,1), (1224720,851542422074,1), (1224839,816284559262,0), (1240920,945823408874,1), (1247400,136578272174,0), 
  (1292760,824043800924,1), (1315440,109079651024,0), (1315559,445053173737,0), (1331640,203360637824,1), (1338120,452812415399,1), (1360800,796545179774,0), 
  (1383599,431303863162,0), (1399680,175862016674,0), (1428840,769046558624,1), (1445040,863327545424,1), (1467720,148363395524,0), (1474200,397815173099,1), 
  (1474319,60072477637,0), (1496880,741547937474,0), (1519560,26583787574,0), (1535760,120864774374,0), (1542359,46323167062,0), (1587600,1057782080699,1), 
  (1603800,93366153224,0), (1626480,437098917599,1), (1632960,686550695174,1), (1633079,733788695812,1), (1655640,1030283459549,0), (1694520,409600296449,0), 
  (1701000,659052074024,0), (1701119,720039385237,0), (1723680,1002784838399,1), (1739880,38368910924,0), (1746360,287820688499,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 313574714524, [
  (179939,188010281687,0), (782579,1032726328862,0), (3507300,56897216524,1), (3742319,235390743662,0), (4471200,817775353774,0), (4592700,515148317524,1), 
  (5103000,537545384524,0), (8335019,336177545162,1), (8505000,686859164524,0), (8991119,812515166537,0), (9460800,318196331524,0), (10988579,178838149487,1), 
  (12247200,851104322524,1), (13438019,448162880162,1), (13447739,479172152687,0), (13540079,234830816987,1), (13583819,913301968037,1), (13713300,504838556524,1), 
  (13826700,150529399399,1), (14798700,963089657524,1), (16135319,969294635537,1), (16499819,515354081162,1), (17115300,654152336524,0), (19663679,369213218987,0), 
  (19780200,411828514399,0), (19901700,109201478149,0), (20412000,131598545149,1), (22453200,221186813149,1), (24766679,481198553987,1), (26205239,759135490187,1), 
  (26851619,126604989662,0), (27726419,761721818162,1), (28066500,467554550149,1), (28849079,570786821987,1), (29022300,98891717149,1), (29135700,822441409399,0), 
  (29869679,593183888987,0), (30107700,557142818149,1), (31444319,227391791162,0), (31808819,851310086162,0), (33952079,682772156987,0), (35210700,781113488149,1), 
  (35721000,803510555149,1), (36411239,983106160187,1), (37524179,761161891487,1), (37762200,893098823149,1), (39055079,794757491987,0), (41003939,6034112312,0), 
  (42743700,341837680024,0), (44226000,98936155774,1), (44331300,770803727149,0), (44566319,53414574287,0), (44712119,518553662162,0), (45295200,453823015024,1), 
  (45416700,151195978774,0), (45586919,75811641287,1), (49669319,165399909287,0), (51985800,28900882774,0), (52949700,789779020024,1), (53071200,487151983774,1), 
  (54271739,297195983312,1), (54432000,546877495774,1), (54650700,864435910024,0), (54918119,742524332162,0), (55622700,599137318774,0), (55792919,299782311287,0), 
  (58052700,1013749690024,1), (61236000,845505055774,1), (63967439,509968119812,0), (64468019,490157380787,0), (65593800,626156002774,1), (65828700,1047078658774,0), 
  (67408200,346503735649,0), (67675619,1022487669662,1), (68380200,81205144399,1), (69673079,388810652612,1), (70931700,193190479399,1), (72122519,658135383287,1), 
  (73653419,691730983787,1), (73993500,327572881399,0), (74776079,500795987612,0), (74949300,1036768897774,0), (76034700,417161149399,1), (77235239,801129990812,1), 
  (77371319,157400956787,0), (78348179,579185722112,1), (78756419,803716318787,1), (82338239,913115325812,0), (82603800,294866053399,0), (82984619,280584825287,1), 
  (83451179,691171057112,0), (83689200,753117154399,0), (84199500,775514221399,0), (84880019,938098720787,1), (85050000,812842666399,0), (85536119,336577492787,0), 
  (87533579,780759325112,1), (87577319,381371626787,0), (88670700,201856011274,0), (90639119,448562827787,0), (91222200,313841346274,0), (91343700,11214310024,1), 
  (95231819,549349629287,0), (96616919,117806141912,0), (97739579,1004729995112,0), (98876700,649797351274,1), (99508500,369567382024,1), (99688439,216006615437,0), 
  (100189019,196195876412,0), (100577700,724454241274,0), (100699319,207394409912,0), (100845119,672533497787,1), (101549700,459155650024,0), (103396619,728526165287,1), 
  (104791439,327991950437,1), (105292019,308181211412,0), (105437819,773320299287,0), (106414679,117246215237,0), (106417800,262203664024,1), (106531200,985753356274,1), 
  (106652700,683126320024,0), (108013500,742851832024,1), (108232200,1060410246274,1), (108353819,375372412412,1), (109204200,795111655024,0), (110395019,420166546412,1), 
  (111517679,229231550237,0), (111520800,486174334024,0), (112956239,507168486437,0), (113335200,206522066899,0), (113456819,487357747412,1), (114185700,243850511899,0), 
  (114307200,1019082325024,0), (114997439,551962620437,1), (115600079,318819818237,1), (115886700,318507401899,1), (118195319,1053283636787,1), (119175300,822130339024,1), 
  (119580419,621740149412,1), (120703079,430805153237,1), (121723679,453202220237,1), (121961700,277179480649,0), (123152519,700129883912,0), (123322500,336904992649,0), 
  (123808619,98608655912,1), (125806079,542790488237,1), (125874000,448890327649,0), (126829800,80227494649,0), (127754939,831925957937,1), (128255519,812115218912,1), 
  (128265239,843124491437,0), (129494700,915762521899,1), (129616200,613135485649,0), (130126500,635532552649,1), (131082300,266869719649,0), (132167700,725120820649,0), 
  (132857939,943911292937,1), (133460579,710768490737,0), (134484300,416183499649,1), (135919739,1011102493937,1), (136055819,367373459912,1), (136420319,991291754912,0), 
  (137440919,1013688821912,0), (137781000,971488557649,0), (138736800,602825724649,0), (138850200,248516567524,1), (139822200,1061076825649,1), (141013019,14219707037,0), 
  (141158819,479358794912,0), (141183000,42943488274,0), (141669119,490557328412,0), (142543919,47815307537,1), (143063939,90023113562,1), (143839800,826796394649,1), 
  (144925200,207188646274,1), (145615439,146015781062,0), (146116019,126205042037,1), (146261819,591344129912,0), (146626319,137403575537,0), (147476700,319173981274,0), 
  (148677239,213206982062,1), (148837500,378899493274,0), (149177819,193396243037,1), (149793300,10236660274,0), (153916319,759322132412,0), (153940500,602870163274,0), 
  (154045800,196878885274,0), (154159200,920428577524,0), (154280819,305381578037,0), (155131200,655129986274,1), (155641500,677527053274,1), (155821439,369986451062,0), 
  (156322019,350175712037,0), (156424079,136843648862,0), (158873519,406168379537,1), (159019319,871307467412,0), (159383819,417366913037,0), (159529619,882506000912,0), 
  (159999300,458178000274,1), (160112700,103868843149,1), (160234200,879100656274,0), (160404419,439763980037,1), (161700300,532834890274,0), (162785700,991085991274,1), 
  (163976519,518153714537,0), (163986239,549162987062,1), (164122319,983292802412,0), (165102300,682148670274,1), (167650679,383211385862,1), (167653800,794134005274,0), 
  (167888700,137197811899,0), (168399000,159594878899,0), (169249500,196923323899,1), (169468200,514481738149,0), (170318700,551810183149,0), (170440200,249183146899,0), 
  (170950500,271580213899,0), (173681939,761935123562,0), (174182519,742124384537,1), (176734019,798117052037,1), (176879819,185397290537,0), (177244319,809315585537,1), 
  (177390119,196595824037,1), (177973200,887766188149,0), (178094700,585139151899,1), (178264919,831712652537,0), (178605000,607536218899,1), (179387579,640777656362,0), 
  (179674200,962423078149,0), (180408179,663174723362,1), (180646200,697124486899,1), (181982819,297382625537,0), (183197700,809109821899,1), (184777200,108534898774,1), 
  (185511179,775160058362,0), (185627700,145863343774,1), (185749200,921095156899,1), (186259500,943492223899,0), (186949739,1053096994562,1), (187110000,980820668899,0), 
  (187450319,1033286255537,1), (188470919,1055683322537,0), (191542439,76024946687,0), (192188819,521353295537,0), (192431700,444490903774,1), (193403700,179192312524,1), 
  (194869800,910785395899,0), (195104819,123405408662,0), (195833700,593804683774,0), (195955200,291177647524,0), (196125419,145802475662,0), (196465500,313574714524,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 525496560751, [
  (238259,1263475042988,1), (6191640,1063772737651,1), (9344279,2914823235713,0), (10444259,605561199863,1), (11124659,777272046863,1), (13540079,740130244088,0), 
  (14447279,969078040088,1), (17531640,1398173390776,0), (19095599,2573306477438,0), (19832699,2759326561688,0), (24278940,2648054157526,1), (26051760,1530855274726,1), 
  (27624240,2180826454276,1), (30038699,2101412718563,0), (34298759,158508632363,0), (35392140,712263213901,1), (35721000,2387252755126,1), (37303859,916898206613,1), 
  (41912640,2925528932026,0), (42139440,1962143980651,0), (43103340,292940348401,0), (45484740,1494916277401,1), (52159259,1432341817988,1), (53040960,63225245476,0), 
  (53252640,26353037026,1), (53819759,1851398051738,1), (59773140,2239618755151,0), (59999940,1276233803776,1), (60963840,2840606719651,1), (62471099,585566781188,1), 
  (64706159,1365195055613,0), (67574099,1873398133688,1), (68028779,1557001048838,1), (71113140,2574019408276,0), (72677099,3161229486188,1), (74231759,535570365488,0), 
  (77633640,1553708578276,1), (78234779,899087205713,0), (78517199,1401504374813,1), (78824340,2154696542776,0), (81205740,123095923651,0), (88723199,743590531688,1), 
  (90085079,656141242838,1), (90885359,1504821215363,0), (95494140,867798401401,1), (97493760,2020791115351,1), (99066240,2670762294901,0), (105740759,2020264826738,0), 
  (107163000,2877188595751,1), (108081659,2611031907488,1), (112504259,493575864863,0), (113184659,665286711863,0), (116926740,1984852118026,1), (117607259,1781407217363,1), 
  (118287659,1953118064363,0), (120657600,2143373581126,1), (124694640,516288877651,0), (125023500,2191278418876,1), (126258599,515575946813,0), (131361599,1803407299313,0), 
  (131441940,1766169644401,1), (136464599,3091238651813,0), (138518100,1457463404251,0), (138563579,3189809447213,0), (142304699,1331513540438,1), (142343460,3100827457351,0), 
  (142555140,3063955248901,1), (147407699,2619344892938,0), (149302440,1080259467526,1), (150266340,2644632383401,0), (153872579,586150408463,0), (166936140,1357734242026,1), 
  (168126840,1958722206526,0), (168935760,2510726955976,1), (169528259,1950273992363,0), (171188759,2369330226113,0), (171869159,2541041073113,1), (178064460,1729007103601,1), 
  (178276140,1692134895151,0), (184796640,671824065151,0), (184943099,2391330308063,1), (186497759,2999247735488,0), (190500779,129188027588,1), (190783199,631605196688,0), 
  (192099600,2633309421751,1), (196465500,2681214259501,0), (197248079,1831987260338,0), (202351079,3119818612838,1), (204656760,1138906602226,1), (206229240,1788877781776,1), 
  (211195199,2549354058563,1), (214326000,1995304082626,0), (218006759,1250365648613,0), (223109759,2538197001113,1), (224089740,1102967604901,0), (224259959,2828470099613,0), 
  (225450659,3128964081863,0), (226114859,63010027238,1), (227820600,1261489068001,1), (228212759,592451805488,0), (229362959,882724903988,1), (229873259,1011508039238,0), 
  (231857640,2867980912651,0), (232186500,1309393905751,0), (234465959,2170556256488,0), (234976259,2299339391738,0), (238604940,884285131276,1), (240079259,353594196113,0), 
  (243627599,1033508121188,0), (245182259,1641425548613,1), (249718140,2182070735776,0), (254570699,561614362313,0), (255932579,474165073463,1), (256238640,1161759905776,1), 
  (256465440,198374954401,1), (261942779,1990944221963,0), (263541600,3123245262376,0), (266138579,3049827778463,0), (267907500,3171150100126,0), (271241579,1104082582838,1), 
  (271588259,1838288657363,0), (274099140,475849728901,1), (274325940,2746041325651,1), (275289840,1076837693401,0), (276691259,3126120009863,1), (277841459,182816560238,1), 
  (279696359,650933035988,1), (281794259,1180374814238,1), (282944459,1470647912738,1), (285227460,847122590476,0), (285439140,810250382026,0), (293150340,390927516526,0), 
  (293150459,812734069613,0), (293660759,941517204863,0), (293959260,942932265976,1), (298253459,2100565422113,1), (303087960,161212413601,1), (303628500,1799329746376,1), 
  (309820140,2337605923276,1), (311010840,2938593887776,1), (313392240,906993268651,0), (314617079,2349919434713,0), (315524279,2578867230713,1), (318358199,491623527938,0), 
  (319720079,404174239088,0), (320627279,633122035088,0), (321489000,1113419569501,0), (328871340,2252683710901,1), (329680260,2804688460351,0), (335375759,1768297822988,0), 
  (338380859,2526687397238,0), (338808960,2022968607976,0), (339020640,1986096399526,1), (340478759,3056129175488,1), (341628959,112825725863,0), (342819659,413319708113,1), 
  (345541140,965785569526,1), (345767940,2400618151,0), (346731959,1400657078363,0), (347242259,1529440213613,1), (348586859,1868773554113,1), (351834959,2688488430863,1), 
  (352345259,2817271566113,1), (356881140,1300186222651,1), (360680159,1687152893738,1), (363628440,2550066989401,1), (364592340,880863357151,1), (368198579,2937842443463,0), 
  (373301579,992097247838,1), (373754099,1537442128688,1), (378404579,2279928600338,1), (382452840,194953180276,0), (383261760,746957929726,1), (392602140,3161942417026,1), 
  (392931000,1603355410126,0), (394060259,410475636113,1), (395210459,700748734613,1), (397065359,1168865210363,0), (400313459,1988580087113,1), (402168359,2456696562863,1), 
  (409369259,1040393145488,0), (414261659,2275075902488,1), (416983140,1455721410151,1), (417209940,492336458776,0), (418173840,2056709374651,0), (418982760,2608714124101,1), 
  (419364659,329330706863,1), (422687279,521136700088,1), (425521199,1667469545438,0), (428323140,1790122063276,0), (431986079,2867851609088,0), (437996279,1151054209463,1), 
  (442146600,2731296589876,1), (442192079,2209937765963,1), (445543859,468956866613,0), (445971960,1141084094851,0), (446512500,2779201427626,0), (447641759,998398644863,1), 
  (450646859,1756788219113,1), (452930940,2354092653151,1), (453894959,2576503095863,1), (455749859,3044619571613,0), (460007100,2045386413001,0), (462950759,1628316154238,0), 
  (463832460,455173917976,1), (472564260,550983593476,1), (472946159,917253715613,1), (478049159,2205085068113,1), (481692960,3002840289226,0), (486020099,767542950563,0), 
  (486474779,451145865713,1), (488425140,1945657250776,0), (490424760,3098649964726,1), (491997240,515044596151,0), (496680779,3026808570713,0), (504228359,2344711227863,0), 
  (506285640,1259747073901,0), (509331359,398966032238,0), (509857740,3062710967401,0), (513588600,3221232430501,1), (516532259,2216239162988,0), (517413960,1631019935476,0), 
  (517625640,1594147727026,1), (517954500,35560720126,1), (521424659,217345371863,1), (524372940,2844028493776,0), (525336840,1174824861526,0), (526527659,1505176724363,0), 
  (527718240,2376800790526,1), (534498599,67634606813,1), (535274460,945109758601,1), (535486140,908237550151,0), (535815000,2583227091376,0), (539601599,1355465959313,0), 
  (541156259,1963383386738,0), (542006640,3121503268276,0), (543197340,488914684651,1), (544006260,1040919434101,0), (549309600,1849412076751,0), (553134960,259199581726,0), 
  (553346640,222327373276,0), (560093940,1472208140026,0), (560750699,225658357313,1), (561057840,3036581055901,0), (563439240,1004980436776,0), (567170100,1163501899876,1), 
  (570995460,2806865952976,0), (571536000,1211406737626,0), (573118859,328975197863,0), (580109159,2093099733113,1), (581299740,319070259901,0), (585212159,147354537488,1), 
  (589396500,525496560751,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1016828093374, [
  (1118999,1721815466687,0), (6675599,1484468770562,1), (6997860,1828920264649,1), (8022240,1572764179849,0), (12100860,1590951427774,0), (13540079,2819043631412,0), 
  (15207059,1131051348512,0), (17021459,657602237762,1), (19119240,901296556099,1), (22010940,3029951132224,0), (25515000,3060560457124,1), (27113940,2791982295349,1), 
  (28304759,340621525637,0), (34881959,1049550910262,1), (36839999,2505712811687,1), (42269040,406872414349,0), (45201359,1994582709512,0), (46294740,1404786177349,0), 
  (49261079,369364428287,0), (49737240,2707060082974,1), (63061859,2386531382012,1), (64025759,1124518870637,1), (64343279,2496774722912,1), (68493600,1918621110499,1), 
  (68890500,2654613617749,1), (72560999,56033608562,1), (82906740,2777050917349,0), (85644540,925574974,0), (86888160,1229176581649,1), (88463459,2225396927762,1), 
  (90747540,2996533286224,0), (91991160,991207744774,1), (93112740,2301113243599,1), (99236340,722120020099,1), (99746759,1908416215637,0), (99876240,522901664224,0), 
  (104339340,484151183224,0), (106766100,1750643107999,0), (107163000,2486635615249,0), (113864940,1980088616599,1), (115225859,92387366387,1), (116643359,328800851387,0), 
  (120288240,2804602864849,1), (120703079,1937159118287,1), (124184459,3009294272762,0), (124366860,2822790112774,0), (125160660,1061198579149,0), (125391240,2566634027974,0), 
  (129020040,2828555283724,1), (131385240,2133135241099,0), (131699099,994532929937,0), (132281100,560798923624,0), (133086359,484336038887,0), (134503859,720749523887,0), 
  (135467759,2692313560637,1), (137508840,554142017599,1), (138563579,2329107790787,1), (139379940,790244432224,0), (142611840,316173180724,1), (144002999,1623828298562,0), 
  (147714840,78204343849,0), (150946859,876284711387,0), (152364359,1112698196387,1), (154535040,1638711099349,0), (161863499,2015776971062,0), (167420099,1778430274937,0), 
  (168766740,2160687188599,0), (168807359,1268233383887,0), (170224859,1504646868887,0), (171188759,242634357512,0), (171506279,1614890209787,0), (175656600,154852084249,0), 
  (178742160,179314066024,1), (179723999,2407725643562,1), (180759600,3150459795499,1), (187858440,146328755974,0), (192145079,271377260162,1), (195626459,1343512414637,0), 
  (199154160,2461015266649,0), (200275740,537344217349,0), (204257160,2223046429774,1), (204528359,2052130728887,1), (207039240,1992709186099,0), (207227279,2398787554787,0), 
  (210005579,663325932662,1), (211672559,2208910197887,0), (215444999,3191622988562,0), (221001599,2954276292437,0), (221027940,216319590349,1), (223806359,2680492886387,1), 
  (224135100,2744512956124,0), (224532000,246928915249,1), (227866079,1055274605162,0), (229533059,2600858870387,1), (231233940,2973958464724,1), (231347459,2127409759637,0), 
  (233305499,349995112937,1), (238862099,112648416812,0), (240249359,2836028073887,1), (241666859,3072441558887,0), (242529660,2055068427274,0), (242630759,1810429047512,0), 
  (245726579,1447223277662,0), (246389040,588848583724,1), (254877840,1548011865724,1), (256722599,504597089312,0), (258109859,3227976746387,0), (259527359,230813683262,1), 
  (259980840,1310043028849,1), (260808779,341057024162,1), (263587079,1839171950162,0), (269026499,1133892457937,0), (274609440,2568011625349,0), (275970359,386348870762,1), 
  (277387859,622762355762,0), (278351759,2594326392512,1), (281032740,158949325474,0), (281447579,2231120622662,0), (283114559,543128339762,0), (284928959,69679229012,0), 
  (285111360,177136573399,0), (287026740,2959027086724,0), (289764540,182901744349,1), (292129740,2721058249849,0), (295021440,1616136277849,0), (298128600,910753095499,0), 
  (298253340,1142065026349,1), (298525500,1646745602749,0), (302789459,461627901512,0), (303356340,904096189474,0), (311691359,1170246215762,1), (314390279,1516903041662,0), 
  (315279540,2226634108099,0), (317984940,2162064785974,0), (318835559,1327025684762,1), (320649959,853576574012,0), (328164599,2072391779312,1), (328486860,3004766282149,1), 
  (329511240,2748610197349,1), (330969359,1798608373262,0), (331933259,536595861887,0), (335029079,173390092037,1), (336696059,1718974357262,0), (336798000,1478767600249,0), 
  (340468499,2701687147937,1), (341901000,1240798763374,1), (343499940,972220601599,1), (348829859,2190557045762,0), (349793759,928544534387,0), (349923240,1796734849849,0), 
  (353552040,2058656105599,0), (354001860,1814922097774,0), (358655040,1820687268724,1), (359104860,1576953260899,1), (363758040,1582718431849,0), (366123240,887298389224,0), 
  (367654259,1320493206887,0), (367783740,2580632194849,0), (381746099,14661248687,0), (381772440,804242599099,1), (384550859,2974454390762,1), (384879600,98859416749,1), 
  (385276500,834851923999,1), (385514759,1712441879387,1), (385832279,3084697731662,1), (386875440,566273762224,1), (390277559,2894820374762,0), (392091959,2421371264012,0), 
  (393298740,1390788010474,1), (398401740,1152819173599,0), (400993859,3129989578262,1), (402480360,1171006421524,0), (403692779,243069856037,0), (405291600,2380560617374,0), 
  (406471079,1741184782037,0), (408138059,53192499137,0), (409498740,481351549849,1), (409952459,2813319936512,0), (418854359,288361702637,0), (420271859,524775187637,0), 
  (429770999,1427853962312,0), (438132359,916723860137,1), (440752860,1003028419024,0), (441777240,746872334224,1), (446649660,2237044596649,1), (447631499,1819802634812,1), 
  (449064000,2710606285249,1), (450509040,770824753099,0), (452874240,75404710474,0), (453188099,1582455938687,0), (454167000,2472637448374,0), (455765940,2204059286599,0), 
  (460868940,1966090449724,0), (461719559,1229038516637,0), (464100840,1492019198224,0), (466267860,3046760782774,0), (472164660,1047200412274,0), (473286240,2357105911099,0), 
  (474817259,438608693762,1), (475134779,1810864546037,0), (477267660,809231575399,1), (478389240,2119137074224,1), (490296359,1856156392637,1), (491713859,2092569877637,0), 
  (492042600,1568666938624,0), (492439500,2304659445874,0), (492995279,2202813218537,0), (497440559,2012935861637,1), (497542500,2066690608999,1), (499254959,1539486750887,1), 
  (502645500,1828721772124,1), (506769599,2758301956187,1), (510538259,1222506038762,1), (510667740,2384657858599,1), (513634079,859300268912,0), (514296540,2646579114349,1), 
  (514746360,2402845106524,1), (515301059,2404884534137,1), (515540160,641253572899,1), (517115459,1931435423387,1), (519399540,2408610277474,0), (521764740,1713190234849,0), 
  (524630099,3150250628687,1), (526017359,2640053737637,1), (527434859,2876467222637,0), (528716279,2986710563537,0), (531494579,1251248941412,1), (532991340,3129804722599,0), 
  (534975959,2323384095887,0), (542516940,1392165607849,0), (543877859,3032002410137,0), (546259259,2006403383762,0), (549355079,1643197613912,0), (553018860,2234867104024,1), 
  (554043240,1978711019224,1), (558121860,1996898267149,0), (559146240,1740742182349,0), (560037240,1545212232349,1), (561738359,190374534512,0), (564018660,3230914444774,0), 
  (564119759,2398352056262,1), (565140240,1307243395474,1), (566036100,2968483626124,1), (566433000,470899585249,0), (568031940,202321423474,0), (568882559,347154003512,1), 
  (571263840,2961826720099,0), (571536000,232930748374,0), (572654999,1329866794187,1), (576366840,2723857883224,1), (583896600,518804422999,1), (586743059,739102676012,1), 
  (589396500,1016828093374,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 8285890690474, [
  (215579,3958248683087,0), (1066079,10388073334337,1), (1088579,920177396837,1), (1214579,3948620314337,1), (1859760,11370588957124,1), (3262079,11124322598087,1), 
  (7654500,11925414077974,0), (8550360,2304131807374,0), (9287579,11823663114962,0), (11547900,1978731457099,1), (11663460,754542140749,0), (12757500,5010319641724,0), 
  (13540079,1936291245587,0), (14243940,6287785931824,1), (14617260,8095017908374,1), (15524579,7597772070587,0), (15547079,12142041174962,1), (16374960,5713152046999,0), 
  (16397579,4559700784337,1), (16650900,9075802062724,0), (16870079,1904196683087,1), (17720579,8334021334337,1), (17860500,12107390247349,1), (18869760,2332439211499,1), 
  (19925579,5283112223087,0), (20681579,9441604686212,1), (20776079,11712936874337,0), (20915640,6588383604199,0), (21018960,2089034049499,1), (21973079,12458814506837,1), 
  (24934079,13566397858712,0), (25028579,1825565004962,0), (27998579,13158155023712,1), (28849079,5575814633087,1), (29408400,5800231013974,1), (29699579,12005639284337,1), 
  (29767500,9984334937974,0), (31253940,11261801228074,1), (32818079,2886611241212,1), (33385079,2502439328087,1), (33660900,37652317099,1), (34915860,8612639012374,1), 
  (35086079,1349923588712,0), (35108579,5894192693087,1), (35766360,7460123272999,1), (36356940,4346706791824,1), (36730260,6153938768374,0), (37070579,7011404413712,0), 
  (37637579,6627232500587,1), (38274660,11400822034999,0), (38488079,13057057151837,0), (39487079,13047428783087,1), (40018860,1697544576124,1), (42740460,12021659251999,0), 
  (43028640,4647304464199,1), (43982460,13007604211999,1), (46085760,7488430677124,1), (46418400,10774246310224,0), (47281140,12896890809199,1), (47560079,6910306541837,1), 
  (47630160,12735313943749,0), (47843460,5106564815749,0), (48131640,11744375069824,1), (48221579,8797466816837,1), (49567079,3103891429337,1), (50417579,9533716080587,1), 
  (50678579,11803443540587,1), (51188760,573336240874,1), (51521400,3859151873974,0), (51529079,4221103149962,1), (52946579,10266755888087,0), (53797079,2684415497462,1), 
  (54670079,13658509253087,0), (55889460,10884548902624,0), (55993079,3420664761212,0), (56983500,1128161361724,0), (58103579,12110588503712,1), (58198079,369755649962,1), 
  (58954079,4528248113087,1), (60387660,9459742894999,0), (60544260,1907828149624,0), (60992460,3969454466374,0), (62018579,4120005278087,0), (62131860,13768630477999,1), 
  (63530579,12436990204337,1), (63572940,9502698257449,1), (64853460,10080580111999,1), (65141640,2706225324199,1), (67405079,7476454624337,0), (67783079,2549618334962,0), 
  (68198760,5547351537124,1), (68255579,13906279275587,1), (69956460,3165485675749,0), (70240079,5555595058712,1), (70807079,5171423145587,1), (71657579,11601247796837,0), 
  (74492579,9680388231212,0), (74497140,4040717232949,0), (74704079,4755156669962,1), (75554579,11184981321212,1), (78610079,551731819337,1), (82500660,7518663754999,0), 
  (82713960,13902079668874,1), (82989900,3252564642724,1), (83105460,2028375326374,0), (84199500,6284152827349,0), (84244860,11827551337999,0), (86116079,8810946533087,1), 
  (86494079,3884110243712,1), (86966460,8139500971999,0), (87254640,765146184199,0), (87357960,10277961671374,0), (88452000,521574130474,0), (88690079,4620359507462,1), 
  (88951079,6890086967462,1), (89162579,1964855406212,0), (90368579,12935739705587,1), (90652079,5737571228087,0), (91219079,5353399314962,1), (91367579,12926111336837,0), 
  (92069460,1224406535749,1), (92218079,5343770946212,0), (92460960,3362867235124,1), (95747400,13989158635849,1), (96376079,7197231930587,0), (97563960,10459937840749,0), 
  (99999900,8226579938974,0), (100291079,13218813746837,0), (101713140,9196708698574,1), (101803079,7523633631212,0), (102695940,12535634413699,0), (104260079,10529610354962,0), 
  (104613660,5577584614999,0), (104770260,12037834911499,1), (104826960,11961000528874,1), (106357860,9886472197999,0), (107798940,5620539977449,1), (107873579,3299347314962,0), 
  (108251579,12384676067462,1), (108512579,642238485587,1), (109079460,6198421831999,0), (109079579,258066572462,0), (109716660,12674655220624,0), (109929960,5045906092624,0), 
  (110205900,8408556108349,1), (110834579,4406930666837,0), (110929079,6678262854962,0), (111460860,2971377761749,0), (111685079,10836755318087,1), (112535579,3254414927462,0), 
  (113969160,6912076523749,1), (114573960,1421788095124,1), (114749579,10428512483087,1), (115600079,2846172092462,0), (115668000,5677565596099,1), (116261579,4733332367462,1), 
  (117154440,6955031886199,0), (117860400,12048079495849,0), (119072160,14009147129374,1), (119663579,2428300888712,1), (122630760,1847169426499,1), (122971079,11864102263712,0), 
  (123821579,4281761873087,0), (125239079,10327414611212,1), (126238079,10317786242462,0), (127215900,13382571404599,0), (127331460,12158382088249,0), (127435079,11063663874962,1), 
  (129640079,8012754763712,0), (130396079,12171247226837,1), (133528500,9499065152974,1), (134122079,13650164666837,0), (134164440,11929047182449,1), (134311079,4180664001212,1), 
  (135161579,10610488652462,0), (136082160,4970997383749,0), (136295460,11354413297624,1), (136686960,13492873996999,1), (137781000,3736486456099,0), (138847079,1107288696212,0), 
  (139267440,5013952746199,0), (139640760,6821184722749,1), (140836140,12229644854824,0), (141398460,4439318861374,0), (141421079,10928866712462,0), (143099579,5232081868712,0), 
  (143950079,11661906519962,0), (145705079,1798605572462,1), (148996260,8155676631499,1), (149957579,5923398744962,0), (150052079,8194730933087,0), (150538500,460915407349,0), 
  (151145460,7912271469499,1), (153022079,5515155909962,1), (153683579,7402316184962,1), (153872579,11944980561212,0), (154534079,13832140836212,0), (155294640,6649042327324,1), 
  (155686860,13101384523624,1), (158408579,8871605256212,1), (158799960,11551794856999,1), (159894000,1795407316099,0), (160789860,6186290087374,0), (161243579,6950745690587,0), 
  (161380440,3072873606199,1), (161753760,4880105582749,0), (161810579,6566573777462,0), (162094079,13380570341837,0), (162661079,12996398428712,0), (162949140,10288565714824,0), 
  (163298160,10126988849374,0), (163511579,5414058038087,0), (163660079,12986770059962,1), (163902960,4636700420749,0), (164416079,3133097481212,1), (164510579,5404429669337,0), 
  (165042360,423711390499,0), (167912579,3099398190587,1), (168052140,3373471278574,0), (169005960,11733771026374,0), (172394579,8736808093712,0), (172583579,13279472469962,0), 
  (176055660,6851417800624,0), (176212260,13311668097124,0), (176552579,10590269078087,0), (177119579,10206097164962,0), (177754500,5616906872974,0), (178390440,8046888902449,0), 
  (179954579,8285237599337,1), (180166079,3360006038087,0), (180521460,7472255017624,1), (181016579,9789830689337,1), (181158660,13948488406249,1), (182007000,13866493217974,0), 
  (182902860,4245210947374,0), (183127079,4467589389962,1), (183221579,6738921578087,0), (183493440,1131794466199,0), (183977579,10897414041212,1), (185411160,8185909709374,0), 
  (186015960,2695621280749,0), (187110000,6951398781724,0), (187155360,12494797292374,1), (187703579,12376331481212,0), (188969760,10036097048374,1), (190514160,1270815273124,0), 
  (190727460,7654231186999,1), (192145079,7031623988087,0), (193222260,4273518351499,0), (193301579,10807549266212,1), (194072760,3121002612124,0), (194152079,3225208875587,0), 
  (194413079,5494936335587,1), (194979960,1891652490124,1), (195475079,6999529425587,0), (195830579,11540589073712,1), (196250940,11868388459324,0), (196465500,8285890690474,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 1189683412403, [
  (850500,12896816975528,0), (993600,12508986282278,0), (1844100,10203954803528,0), (2551500,8286754018028,0), (4184579,7365121985464,1), (4663019,7650930483439,0), 
  (4706100,2447340938528,0), (5866679,414980286964,1), (6407100,11849443022903,1), (7331400,4673676550028,1), (9410400,13051320199403,0), (9809219,5348017245814,0), 
  (10200719,9488215808314,0), (10206000,1553635751153,1), (10432919,4502839036939,0), (10443600,909690449153,1), (13359539,9567027215989,1), (13419000,6857904095528,1), 
  (13521179,4054503674464,0), (13540079,8699613894214,1), (14018519,8985422392189,1), (14061719,13597603590814,0), (14231819,13367100442939,0), (14453219,3725637111439,1), 
  (14912100,2811293277278,1), (15120000,2247841138028,1), (16686900,7342660367528,1), (18462539,2651932779739,0), (18711000,6527651047403,0), (19164719,6682509154564,0), 
  (19556219,10822707717064,0), (19704600,3834788875403,0), (21194579,12339137281714,0), (21716100,12395371531028,1), (22566600,10090340052278,1), (22876679,5388995583214,0), 
  (23417100,7785308573528,0), (23625000,7221856434278,1), (24267600,5480277094778,1), (24659219,3907613280814,1), (26297579,5424042845464,0), (26776019,5709851343439,0), 
  (27442919,9476854333189,0), (28066500,9196634864903,0), (28304100,8552689562903,1), (30221100,3357221785403,0), (31071600,1052190306653,0), (31400579,12521113451089,1), 
  (31922100,12759323869778,0), (31922219,3406938105814,0), (33696900,3278525918153,1), (35958600,1819571296028,1), (36174719,11656524450814,1), (36798419,10811346241939,1), 
  (36809100,13526704859153,0), (37025219,10504008711439,0), (37422000,11865618682403,0), (37659600,11221673380403,0), (38934000,7767784942403,0), (39576600,6026205602903,0), 
  (40597319,5663442606064,1), (40635000,3157721984903,1), (41277600,1416142645403,1), (41447819,4510926866689,0), (41669219,8881628577064,1), (42314339,7696042600489,0), 
  (43307579,10398058141714,0), (45314100,4488555113528,1), (45678539,7807924245364,1), (45700319,12760513211689,1), (48081600,11000220899153,1), (48289500,10436768759903,1), 
  (48889019,3768772203439,1), (48932100,8695189420403,0), (49140000,8131737281153,0), (49555919,7535775193189,1), (53581500,10106515711778,0), (53819100,9462570409778,0), 
  (54426719,5606057528314,0), (54432000,7801484233028,1), (54669600,7157538931028,0), (55520100,4852507452278,0), (58287600,11364173237903,0), (61473600,2729452142903,0), 
  (63174600,12131554227278,1), (63390719,2800350874564,0), (63782219,6940549437064,1), (64014419,1955172665689,0), (64427339,5754963460489,1), (65942100,4631054971028,0), 
  (66792600,2326023492278,0), (67813319,10819434071689,0), (68493600,11728125576653,0), (68493719,9897421480189,0), (68679839,14004549805489,0), (69530339,12852034066114,0), 
  (70523579,1541884565464,1), (71002019,1827693063439,0), (71328600,4044687314153,1), (71679600,3093404481653,0), (72530100,788373002903,0), (75297600,7300038788528,1), 
  (76105019,8924763669064,1), (76771919,12691766658814,1), (76998600,2689975831028,0), (78240719,1359946909564,0), (79833600,9018702610403,0), (80357519,3162184972189,0), 
  (81024419,6929187961939,1), (81035100,5762388299153,0), (81874919,5776672222564,0), (83802600,12274054084778,1), (84653100,9969022606028,1), (84801539,10840860401614,1), 
  (85460519,10259255577814,0), (85895219,4999470297064,1), (86127419,14093525689,1), (86540339,3813884320489,1), (89904539,3925765965364,0), (89926319,8878354931689,1), 
  (90998219,12096540902689,1), (92307600,3235904339153,1), (95895839,5148376229239,1), (96101219,5181446466439,0), (96843600,4954568161028,0), (97194600,4003285328528,0), 
  (97694100,2649536682278,1), (97739579,6697876031089,1), (98884919,10750687518814,0), (99260039,5260257874114,1), (100413900,4619757685028,0), (101264400,2314726206278,0), 
  (101992079,935297334214,1), (102470519,1221105832189,0), (102513600,3599856677903,1), (103137419,4988108821939,1), (103674179,7997320677589,1), (106199100,7623551978528,1), 
  (107049600,5318520499778,0), (107616719,12930357636439,1), (108653339,1872805180489,1), (108777179,1082226241339,0), (109769400,7288741502528,0), (110168100,10878903452903,0), 
  (111018600,8573871974153,0), (111869100,6268840495403,1), (112039319,6937275791689,1), (113111219,10155461762689,0), (113853600,890433711653,1), (115055100,11646284442278,1), 
  (115554600,10292535796028,1), (116270039,10234273170364,0), (117142319,22181355439,0), (117822719,13112333805814,0), (120997919,8809608378814,0), (121373039,3319178734114,0), 
  (121534679,11818820234464,1), (122075219,7349755108939,0), (123111839,10304367694864,1), (123209100,3559417529153,0), (124910100,12961519613528,1), (125550900,6554096966903,1), 
  (125787179,6056241537589,0), (127718100,5351256953528,0), (129208079,6091288799839,1), (129686519,6377097297814,0), (130353419,10144100287564,0), (130863600,10838464304153,0), 
  (131714100,8533432825403,0), (132915600,5277118514153,0), (133415100,3923369867903,1), (134433900,10503653828153,0), (135224219,8214382622689,0), (135284400,8198622349403,1), 
  (135456419,3229005851314,0), (136223100,10325272249778,0), (138544679,2780670488839,0), (139935719,11171254665814,0), (141920100,8897385164153,1), (142444019,3101526249064,0), 
  (142560900,2489962517528,0), (143486039,1378099594114,1), (143647679,9877741094464,0), (144579719,9548874531439,1), (144639900,10867606166903,0), (144811919,4563497760064,1), 
  (145490400,8562574688153,1), (147068579,9912788356714,0), (147547019,10198596854689,0), (149574600,2164266897278,0), (151321079,4150209659839,0), (151799519,4436018157814,0), 
  (151916400,5158946335028,0), (152466419,8203021147564,1), (153995400,13536589984403,1), (154083600,3956106321653,1), (154791000,2038905536153,1), (154934100,1651074842903,1), 
  (156902519,11533088763439,0), (158004000,7343173880528,0), (160496039,6352114890364,0), (161368319,10152188117314,0), (161738100,11235153096653,1), (162234839,13337303851114,0), 
  (162445500,9317952311153,0), (162500400,4498440238778,1), (162588600,8930121617903,0), (163296000,7012920832403,0), (163439100,6625090139153,0), (164078579,874638611089,1), 
  (165599039,13449185495989,1), (166301219,3467596828939,1), (166471319,3237093681064,0), (167435100,9807266011028,1), (167543219,6455279652064,0), (168926400,1094811885653,0), 
  (169776900,12801945448778,1), (170154900,11777487013778,1), (170723819,11486680026064,0), (171005400,9472455535028,0), (171404219,10564667434564,1), (171801000,11986936128653,0), 
  (171944100,11599105435403,0), (172794600,9294073956653,1), (173434079,2209130519839,1), (175116179,9271153863214,0), (176693339,7756701323614,1), (177431400,6068827181903,0), 
  (178356539,10173614447239,1), (179132400,1458764224403,1), (179450219,4332224342689,0), (179598600,4865987168528,0), (180306000,2948786383028,0), (180449100,2560955689778,1), 
  (183519000,8253054727403,1), (184347839,11396224711114,1), (184553219,11429294948314,0), (185295600,3438100082903,1), (185936400,11042842478153,1), (187873679,5995582814464,1), 
  (188414219,1526517688939,1), (188584319,1296014541064,1), (188811000,7922801679278,0), (189037919,681339480064,1), (189450839,4481130274864,1), (189661500,5617770200528,0), 
  (191294579,6030630076714,1), (192024000,13227070023653,0), (192126179,233004117589,0), (192815039,4593011919739,0), (192836819,9545600886064,1), (192874500,10922038544903,0), 
  (193517219,8623588294564,1), (193725000,8617007066153,1), (194441400,2004692732528,1), (195291900,13711826295653,1), (195547079,268051379839,0), (196465500,1189683412403,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 15051317546497, [
  (12655559,12973174384286,1), (13540079,12534005228861,1), (22963500,1949033351497,0), (24256379,17884104608486,0), (27318179,8603319970361,1), (38680859,22363144724036,1), 
  (41742659,13082360085911,0), (55112400,8827732553872,1), (56643300,24768844991122,0), (59160780,19035382481347,1), (60691680,9754597843222,0), (65590679,6092048832986,0), 
  (67767959,22472330425661,1), (68652479,22033161270236,0), (71714279,12752376632111,0), (83076959,1290304310411,1), (90323100,22366759555372,1), (91309680,692184608347,0), 
  (91854000,13085974917247,0), (94677779,6201234534611,1), (95902380,23293624844722,0), (97739579,22142346971861,1), (106040459,19961059288286,0), (125533800,10683889481497,0), 
  (128595600,17344217280622,1), (136012079,19631075834486,0), (150436559,24110115950036,1), (161152859,4238318254286,0), (161731080,2548341535972,1), (162037379,3799149098861,0), 
  (164792880,9208669335097,0), (165099179,19740261536111,1), (188062679,13189119438611,0), (198472680,6806583899347,1), (205548959,8387374916036,0), (214326000,2058219053122,0), 
  (218918700,24659659289497,0), (219905280,2985084342472,1), (232458779,17338176100361,1), (249536700,15597246054622,1), (252598500,22257573853747,0), (254129400,12976789215622,0), 
  (257599559,1945418520161,1), (269846759,15266074118411,1), (283216500,13195160618872,0), (284747400,3914375980747,0), (286278300,19855488417997,0), (287264880,23402810546347,1), 
  (290326680,4841241270097,0), (302880179,5655306026486,0), (320944680,21000725110597,1), (321897359,8824117722536,0), (322475580,11719940472472,0), (325843679,24326061004361,1), 
  (351868979,8494134268736,1), (353637900,15051317546497,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 14961057366487, [
  (4174859,22820615482781,0), (4660859,21747822636656,1), (13948319,4525597967006,0), (19556640,17067474854662,0), (20815380,1589795062087,0), (21432600,11139557809612,1), 
  (22963500,1858773171487,0), (24902640,1873331265037,1), (26433540,17814443702287,1), (27138359,16269473385281,1), (27726419,594912708506,0), (30686159,5915895901031,1), 
  (33747959,21857008338281,1), (39973619,13915568306756,0), (46301339,16594257519956,0), (49363139,7313472881831,0), (51705540,23946174057037,0), (52964280,8468494264462,0), 
  (53163659,437546649656,1), (53581500,18018257011987,1), (55112400,8737472373862,0), (56225459,16378659086906,0), (56711459,15305866240781,0), (60375899,2677066707431,1), 
  (63437699,18618179144681,0), (65998919,23305538646506,1), (68472659,4477417609781,0), (72122519,4743969370256,0), (72326639,762330784331,0), (73138140,20124674500162,0), 
  (75388439,16703443221581,0), (82736759,24695836580531,1), (83076840,2310074071537,0), (85798559,15415051942406,1), (92024219,7473611910881,0), (93384900,3714930099112,0), 
  (94099320,1065357073012,1), (95630220,17006469510262,0), (97161120,7725684872137,0), (98045759,3513810465281,1), (100621559,20527715748656,1), (101710199,16106908007306,0), 
  (106817940,17722589064412,0), (108348840,8441804426287,0), (109607580,18186021709087,1), (109879740,24382916863537,0), (113694840,18469557912037,0), (119818440,6568316434912,1), 
  (121111319,7582797612506,1), (123585059,13976573651156,0), (124071059,12903780805031,1), (125533800,10593629301487,1), (129310020,14604384074512,1), (130840920,5323599436387,0), 
  (132371820,21264711873637,0), (136420319,11622668572631,1), (139686239,23582142423956,0), (142028640,6039718990537,0), (142748039,14301357785831,1), (143559540,21980831427787,1), 
  (144818280,6503151635212,0), (145809839,5020573147706,0), (146349180,22444264072462,1), (146548559,7425431553656,0), (148905540,6786687838162,1), (149610359,23366543990906,1), 
  (150096359,22293751144781,0), (153498240,4166230999162,0), (153760799,9664951611431,0), (156822599,384166973306,0), (159884399,16325279410556,1), (162989820,12202298638762,0), 
  (165711539,7750215688331,1), (168773339,23691328125581,0), (175635659,7534617255281,0), (175708440,3637633554787,0), (176967180,13381850837587,1), (178498080,4101066199462,1), 
  (180301140,1017176715787,1), (182177100,20311156746112,1), (182847899,9774137313056,1), (185647140,11044930201537,0), (188470919,5180712176756,0), (191532719,21121824614006,0), 
  (194492459,1220910731156,1), (197554259,17162023168406,0), (198156899,13814008273181,0), (213708780,17640093200962,0), (215856900,17909071310362,0), (216969959,20964458555156,0), 
  (217387800,8628286672237,1), (217558019,5289897878381,1), (224182199,23203978612931,0), (232867019,9329768838506,0), (233882640,4074376361287,0), (236132939,21289242689831,1), 
  (239194739,12008458051706,1), (242995259,5132531819531,1), (246057059,21073644256781,0), (248005800,24787770512737,1), (249536700,15506985874612,1), (249604859,10720066772531,1), 
  (254129400,12886529035612,1), (261366059,25113515216906,1), (262158239,5457315954206,0), (269093340,17613403362787,1), (270352080,2135723570212,1), (272082359,5241717521156,1), 
  (274439340,2419259773162,1), (277501140,9079587572287,0), (279294599,7481237578931,0), (281855819,12168597080756,0), (283216500,13104900438862,1), (284329559,18562373119406,0), 
  (284747400,3824115800737,1), (284917619,2887812442631,1), (286278300,19765228237987,0), (286992720,17115655211887,0), (288523620,7834870573762,1), (290939159,24149908072406,1), 
  (291585420,14495198372887,1), (293116320,5214413734762,0), (294603599,11521108539056,1), (299711340,8550990127912,0), (301242240,24492102565162,0), (302773140,15211317927037,1), 
  (303492539,18887157254081,0), (304031880,24955535209837,0), (307093680,6393965933587,1), (308119140,17174337412,1), (309650040,15958286774662,1), (313416659,18671558821031,1), 
  (313902659,17598765974906,0), (317567099,4969966441556,0), (318427200,1422030364987,0), (320026259,24259093774031,0), (320628899,20911078878806,1), (322203420,5432785138012,1), 
  (323734320,21373897575262,1), (326251919,16317653742506,0), (329313719,7036869104381,0), (336180780,6612337336837,1), (336452940,12809232491287,0), (337711680,22553449774087,1), 
  (339242580,13272665135962,1), (339927959,1766839239281,1), (341045640,10188775652287,0), (343329840,13556201338912,1), (344860740,4275416700787,0), (346391640,20216529138037,0), 
  (346654199,5079152143181,0), (347922540,10935744499912,1), (352277219,485727006881,0), (353637900,14961057366487,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 7100195227357, [
  (3986939,14148520911641,0), (5034960,20855167283182,0), (6565860,11574382645057,0), (8096760,2293598006932,0), (26950439,7597378814141,1), (30012239,23538491251391,0), 
  (41776560,25113409646557,0), (42259439,11637249774266,0), (55112400,876610234732,0), (55799399,16555459045241,0), (58174200,7536938033857,1), (58861199,7274674407116,0), 
  (74408339,2465650837766,0), (81824699,723532309616,0), (84886499,16664644746866,0), (91854000,5134852598107,0), (93384900,21075965035357,1), (94310039,5195293378391,1), 
  (97371839,21136405815641,0), (98419860,9609040015807,0), (107849999,10113502649366,0), (125533800,2732767162357,0), (132099660,7206954580057,0), (136937099,10222688350991,0), 
  (152246099,14262559311116,0), (164731439,18734320379891,0), (168841260,11465196943432,0), (175209599,7711417213616,0), (193818539,18843506081516,1), (200990160,18343896145807,1), 
  (201234899,17101387553366,0), (202521060,9063111507682,1), (204051960,25004223944932,0), (204296699,7820602915241,0), (216782039,12292363984016,1), (217387800,767424533107,1), 
  (219605699,11860473875366,1), (219843839,3011579345891,1), (235152839,7051450306016,1), (236200860,6661026071932,0), (245630999,21250444215116,1), (249536700,7646123735482,0), 
  (252598500,14306451534607,1), (283216500,5244038299732,1), (289340100,18564693897982,1), (321489000,221496024982,0), (323462160,7316140281682,0), (324993060,23257252718932,0), 
  (342077699,18957544480991,1), (353637900,7100195227357,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 34453662497633, [
  (102060,19109431895933,0), (1171379,20022608745829,1), (2823779,29923845466204,0), (8437079,28322455175704,0), (8825879,33124892940829,0), (10478279,989634535579,0), 
  (11838960,20055707976683,0), (13540079,23045146263829,0), (14704740,30249030891458,0), (18132779,14091918730579,1), (23746079,12490528440079,0), (25787279,27194202925579,0), 
  (31400579,25592812635079,1), (33441779,40296487120579,0), (36843660,1967276740808,1), (48750779,24464560384954,0), (50111460,24969064549808,0), (52152660,12339918395183,1), 
  (52977240,35162387464583,0), (53411400,19264718227133,0), (57304379,4008705840829,1), (57765960,9137137814183,0), (60631740,19330460728958,0), (62237279,25530420805579,0), 
  (65420460,35341706204183,1), (68720400,29637359881508,0), (69673079,7031243358829,0), (70061879,11833681123954,1), (74776079,1753934446954,0), (75116160,6880633313933,1), 
  (75940740,29703102383333,1), (79368779,34837202039329,0), (83595240,13871175647708,1), (92855279,35903062459954,1), (96038460,14050494387308,0), (97739579,41060787031954,1), 
  (98079660,1421348232683,1), (99338400,8346148064633,1), (103231379,40585915885204,1), (105734160,27625916622683,1), (108164279,20071135724329,0), (110885879,11651704954579,0), 
  (111347460,24423136041683,0), (113048579,25228860296329,0), (113388660,11793989887058,0), (114647400,18718789719008,1), (118370279,9516517900579,1), (118540379,24753989149579,0), 
  (122472000,33361805481383,1), (123254579,14674242472579,1), (126024779,22618802095579,0), (126194879,37856273344579,1), (133679279,35721086290579,1), (136352160,6334704805808,1), 
  (137610900,13259504637758,0), (141503879,22024346608954,1), (143617860,22934397665558,0), (143666579,35601501950704,1), (145171440,32238637009958,0), (146436779,1509566448079,1), 
  (148988279,19889159554954,0), (151272360,7102470929933,0), (151321079,6667291020079,0), (151661160,16707346460183,1), (152825940,16406710274333,0), (156812879,6192419873329,0), 
  (160744500,38275162054508,0), (162839160,19610299638308,0), (164297279,4057232819329,0), (166581360,17475112584308,0), (166970160,27079988114558,0), (168228900,34004787946508,0), 
  (168399000,22443235318883,0), (176053500,6611308583258,1), (181890360,27847754238683,0), (181939079,17039932674454,1), (187260779,1327590278704,1), (191098440,21320066847458,1), 
  (191362500,16983950237633,1), (192363779,38086776492454,1), (193457160,40355582947058,0), (194186279,21188989336204,1), (197199360,38220395893058,0), (198752940,5488140111833,1), 
  (202569779,27532158668704,1), (206671500,27356591892008,1), (208766160,8691729475808,1), (209495279,5357062600579,1), (214155900,23086217784008,0), (214326000,11524665156383,1), 
  (216420660,34896297865808,1), (220162860,32761110811808,0), (221980500,37729233546383,0), (224075160,19064371130183,1), (224804279,31561630990579,0), (227817360,16929184076183,1), 
  (229737060,6553076209058,1), (231729660,3232444394558,1), (232458779,2627420059954,0), (233187779,37904800323079,0), (235471860,1097257340558,0), (237289500,6065380075133,1), 
  (237391560,32757644599058,0), (240113279,15729704254954,0), (247767779,28831988449954,0), (252334440,20774138339333,0), (253769879,32033035924579,1), (255422279,41934272644954,1), 
  (261424379,3098824993954,1), (263076779,13000061714329,1), (267303240,12233390123333,0), (268009560,11466432782183,0), (270002160,8145800967683,1), (275664060,37671001172183,0), 
  (276733379,29303393383954,0), (277656660,34350369357683,1), (278385779,39204630104329,1), (281398860,32215182303683,1), (283999079,37603239813829,0), (284387879,369182453329,0), 
  (286040279,10270419173704,0), (293694779,23372703368704,0), (294593879,31851059755204,0), (301349279,36474987563704,0), (302709960,6953423781683,0), (306282060,16379789355308,1), 
  (316658279,20643060828079,1), (318018960,17326065436058,1), (321591060,26752431009683,0), (322660379,23844108302704,1), (323583660,23431799195183,0), (324312779,33745345023079,1), 
  (325673460,1494138700433,1), (328539240,11687461615208,0), (329926079,32143954732579,1), (330144779,21708921248704,0), (331967279,4811134092454,0), (336193740,37892030005208,1), 
  (339621779,17913418287454,1), (340350779,11154303424954,1), (348175379,39494058868954,1), (350678160,25442202590183,1), (354930779,2081491551829,0), (355829879,10559847938329,1), 
  (356291460,22239422009183,0), (359157240,32432744923958,0), (360544079,480101261329,1), (365647079,37239287475079,0), (366811740,16600818188333,1), (370239779,28286059941829,0), 
  (371600460,32612063663558,0), (374900400,26907717340883,1), (376071779,16249636167454,1), (377894279,41388344136829,1), (379254960,16780136927933,1), (380956079,21407360739454,0), 
  (382120740,26973459842708,0), (383507579,39786953846329,1), (383726279,29351920362454,0), (386277779,5695018343704,1), (388610579,34509644934454,1), (390115440,30054922977458,1), 
  (391380779,417709431829,1), (393203279,25556417401204,0), (393932279,18797302538704,0), (394102379,34034773787704,0), (396265079,5575434003829,0), (396605160,14523632427683,0), 
  (397429740,37346101497083,0), (398816579,23955027110704,0), (401756879,5100562857079,0), (402218460,11320851846683,1), (405424440,40427564631833,0), (411574079,31780002393829,1), 
  (411914160,24896274082058,1), (412738740,5682248025833,1), (414344279,39724562016829,1), (419179860,41495966941808,0), (419568660,9064347346433,0), (420733440,8763711160583,0), 
  (420997500,4427594550758,0), (426883079,15948075658204,0), (427223160,35268915736433,0), (428387940,34968279550583,0), (428481900,157220442758,0), (429434579,34327668765079,1), 
  (429653279,23892635281204,1), (430746660,11967300524558,1), (432204779,235733262454,0), (432836460,32066135155433,1), (434537579,29050359853204,0), (436042440,19136352814958,0), 
  (439859279,13338017457454,0), (442192079,116148922579,1), (442532160,3605062265183,0), (443696940,3304426079333,1), (444743579,18495742029454,1), (444962279,8060708545579,0), 
  (447513779,26440301652454,0), (451615500,25172877859508,1), (455168279,39542585847454,1), (459270000,9340951123883,0), (460271279,34265276935579,1), (461364660,32712583833308,0), 
  (462093779,17367489779329,1), (463454460,10774923338558,0), (465106860,30577396779308,0), (466754400,5070577015883,0), (467925779,5331066004954,1), (470477279,23710659111829,1), 
  (473150160,24350345573933,0), (474408900,31275145405883,0), (476673660,1048730362058,0), (477402779,1535563043704,0), (480464579,23591074771954,1), (489623940,34422351042458,0), 
  (489717900,41647787060258,1), (489888000,30086234432633,0), (499637160,37625940406433,0), (501095279,34083300766204,0), (503379360,35490753352433,0), (505197000,40458876087008,1), 
  (508020779,11908204698079,1), (514022879,15109252172704,0), (514946160,5962086935183,1), (515675279,25010488893079,0), (518688360,3826899881183,1), (520608060,35487287139683,1), 
  (528160500,34999591005758,1), (529331879,41313820562704,1), (530255160,16334728589558,0), (535917060,3823433668433,1), (537909660,502801853933,1), (538638779,22280846352454,0), 
  (543571560,30028002058433,0), (544640879,25481893827079,1), (545564160,26707370243933,0), (546293279,35383130547454,0), (549306360,24572183189933,0), (551226060,14196075322808,0), 
  (553947779,6448919616829,1), (558880560,40400643712808,1), (559949879,9649967091454,0), (561602279,19551203811829,0), (567604379,22752251286454,1), (569256779,32653488006829,0), 
  (570617460,41346919793558,1), (574189560,8736790241558,1), (576911279,3719277076204,1), (584565779,16821561271204,0), (585926460,9683066322308,0), (589396500,34453662497633,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 49389924615166, [
  (13540079,18692060108,0), (21364560,11879690088016,1), (21704760,9531730897516,0), (22612079,23683370838233,1), (27212760,31723269256891,0), (28103879,20437929177233,0), 
  (37418760,16255294860016,1), (37921079,25825090370108,1), (42203279,8430197941733,1), (43979879,20623016050358,0), (45696960,50739623421391,0), (45870840,6784487698816,1), 
  (49082879,3013322121608,0), (50141279,36008142037358,0), (67291560,24730007279266,1), (77497560,9262032882391,0), (79879079,45946677576983,1), (81239879,41250759195983,0), 
  (82895400,45302148817291,1), (88043760,46416900613141,0), (89744879,11901269314733,1), (94442879,11395113375983,1), (101651879,25782784799108,1), (102003840,4166830493191,0), 
  (111377279,44575020164858,1), (112266000,44154610203916,1), (112538160,42276242851516,1), (114854879,50897940297233,0), (115421879,48941307638483,1), (122472000,28686635807041,1), 
  (133630560,6644375676766,0), (135833879,33473333241608,0), (145322640,16694567705566,1), (147930840,17017147684441,1), (150980879,20468147442233,1), (158136840,1549173287566,0), 
  (158465160,155758724641,0), (167990879,16739968997858,0), (168399000,41536952998291,0), (170599079,7739458767608,1), (174454560,54714080725516,1), (185000760,36898147138141,1), 
  (191011079,47242285688858,1), (191249640,29544884896816,0), (195206760,21430172741266,1), (197069879,42040211369108,1), (200714760,43621711100641,0), (208992960,23135238343891,1), 
  (212557079,27861045974483,1), (224532000,38919295792666,1), (230587560,52096423519891,1), (237731879,50928158562233,1), (240793560,36628449123016,0), (249638879,9838872728483,0), 
  (251294400,37449177200416,0), (251339760,18812515535641,1), (257350079,38199469887608,0), (258305879,50607089496608,1), (263408879,32997395567858,1), (265125960,20517581138266,1), 
  (265299840,31533246733816,0), (265628160,30139832170891,0), (294205079,20959949705108,1), (299308079,3350255776358,1), (312980760,38386396689391,0), (321258960,17899923932641,1), 
  (321432840,28915589528191,0), (321761160,27522174965266,0), (323689079,29156654086358,1), (331695000,13932567920791,0), (342853560,46861109108641,1), (343280279,13903481189858,0), 
  (350159879,8486605369733,1), (354545640,1940499819316,1), (362082960,10998827663266,1), (367359840,41765906719441,1), (377894160,24904517759641,1), (382316879,46724042444108,1), 
  (383677560,39960012839266,1), (385718879,34984246491608,1), (387828000,11314910715166,1), (390821879,17374552562858,0), (397625879,48865761975983,1), (404429760,6676104855016,1), 
  (404516279,22470359317358,0), (405337079,22255557816983,0), (406130879,19516272094733,0), (409619279,4860665388608,0), (409937760,28867643214391,1), (410678640,54293643931816,1), 
  (410828879,19010116155983,1), (412454279,50048303412983,1), (423821160,37754834950891,1), (430031279,44363492309858,1), (433755000,24165227906416,0), (443961000,8697253509541,0), 
  (447295079,42377145023858,1), (455864760,41717960405641,1), (460517400,22695109314166,0), (460562760,4058447649391,0), (463964879,39822946174733,0), (466070760,26249986008766,1), 
  (469067879,22213252245983,0), (472469879,10473456293483,0), (474348960,5763513252016,0), (477167879,9967300354733,1), (495943560,34724698428016,0), (496370279,35320676508608,1), 
  (498146879,47513494617233,0), (506149560,19256724031141,0), (506489760,16908764840641,0), (518396879,16898614889108,0), (522203760,23632328803141,1), (533705879,19040334420983,0), 
  (538015079,4169926214483,0), (538808879,1430640492233,1), (540918000,54149301352666,1), (541190160,52270934000266,0), (543506879,924484553483,1), (545132279,31962671810483,0), 
  (557474400,13176355839166,1), (557606279,43887554636108,0), (560441279,34104391342358,1), (562282560,16639066825516,1), (562622760,14291107635016,1), (563027760,16731232533766,1), 
  (567680400,52679182760416,1), (574870079,41901207350108,0), (579794879,40612398347858,1), (587117160,10150449873391,1), (595282079,26433232953233,0), (596642879,21737314572233,1), 
  (597051000,51531644147041,1), (607257000,36063669750166,1), (613607400,10558698633541,1), (613652760,46892838286891,0), (620456879,49500345540983,0), (623813400,50061525554791,0), 
  (625154879,48994189602233,1), (626780279,25061575541108,0), (637644960,33129929492641,1), (642921840,8926207230691,0), (643250160,7532792667766,0), (656518079,35000111080733,1), 
  (661621079,17390417151983,0), (669785760,44275181081266,0), (678290879,14836218302858,1), (679991760,28807206684391,1), (683571960,45980246683891,0), (683745840,2025110961316,0), 
  (685499760,50998745043766,0), (686240640,21453944443066,1), (686795879,40457529739733,1), (691493879,39951373800983,1), (706414079,27728841065108,0), (712472879,22526766745358,1), 
  (722857079,25957295279483,1), (726005279,12475668168608,0), (736079400,44826211143541,0), (741632760,48381087838141,1), (742373640,18836287237441,0), (748031879,49024407867233,0), 
  (749910960,27894615081391,0), (750413160,37516866114016,1), (760347000,23927259069541,0), (767650079,36295719192608,0), (773546879,15946739541608,0), (778244879,15440583602858,1), 
  (779870279,46478770859858,0), (782051760,39039866670016,0), (792344279,3432852367358,0), (795837960,40744932272641,0), (806217840,36292623471316,0), (806546160,34899208908391,0), 
  (809608079,1446505081358,1), (814370879,39981592065983,0), (816480000,21309601863916,1), (817432560,14735316130516,0), (827638560,54238143051766,1), (831380879,36253413621608,1), 
  (833036400,35307457668541,1), (833989079,27252903391358,1), (834782879,24513617669108,0), (838589760,38862334363141,1), (839330640,9317533762441,1), (839480879,24007461730358,1), 
  (841106279,74847669233,0), (843242400,19839483271666,1), (849536640,48820360683691,1), (852144840,49142940662566,0), (852473160,47749526099641,1), (879008760,29521113195016,0), 
  (880709879,30938776264733,0), (884516760,51712651554391,1), (889214760,14053138798141,1), (892616879,44820291749108,1), (894722760,36244677157516,0), (896359079,31906516201358,1), 
  (897719879,27210597820358,1), (901121879,15470801867858,0), (903000960,15758204400766,1), (905819879,14964645929108,0), (906224879,52831909257233,1), (921533879,2827470983,0), 
  (924595560,44719389576766,0), (926798879,52510840191608,0), (927857279,30534858789233,0), (934801560,29251415179891,0), (935141760,26903455989391,1), (947210879,37042865794733,1), 
  (950855760,33627019951891,1), (959133960,13140547195141,1), (962698079,22863700400108,1), (979367879,20309501550983,0), (987872879,45930812987858,0), (989093279,39101736916733,0), 
  (992570879,45424657049108,0), (994196279,21492042987983,0), (1005234840,37006529981941,0), (1008446879,45609743922233,1), (1013549879,28000049993483,1), (1015769160,20145141022141,0), 
  (1023934079,31430578527608,1), (1025703000,6555533977666,0), (1033799879,52355971583483,1), (1048553640,49534267194316,1), (1049108879,54497691115358,1), (1054211879,36887997186608,1), 
  (1058759640,34066292797441,1), (1058909879,36381841247858,0), (1071630000,19405851168916,0), (1073009279,24374110012358,1), (1073830079,24159308511983,1), (1075844279,14590946718608,1), 
  (1079888879,18957234192233,1), (1080947279,51952054107983,1), (1104686640,46916609988691,1), (1106942879,19833563877233,1), (1110685079,6919788329483,0), (1112045879,2223869948483,1), 
  (1112223960,1004136514516,1), (1114151760,6022634874391,1), (1114892640,31448635591816,1), (1115447879,45454875314108,1), (1120145879,44948719375358,1), (1120550879,27845181385358,0), 
  (1122429960,40506963435766,0), (1132457879,41726696869733,1), (1135859879,29986900917233,0), (1144024560,14497347293641,0), (1154525400,15318075371041,1), (1154657279,17473013742983,0), 
  (1159760279,54834121132358,0), (1160078760,18872952065641,0), (1160819640,44298952783066,0), (1161536879,12056137922858,0), (1164731400,54820902292291,1), (1178793000,49389924615166,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 52664910501829, [
  (100440,24343294904554,0), (417960,65439984213229,0), (440640,51360690184429,1), (612360,69535314577354,1), (1633079,24101630567327,0), (2313360,45817753835479,1), 
  (3333960,47467671104479,1), (3334079,51943984481702,1), (3577079,44578282387952,1), (4694760,76134983653354,1), (5520960,73689570558229,0), (5861160,21304697267479,0), 
  (6395760,52417422911479,1), (6736079,28226423739827,1), (6904440,8875320507679,1), (7221960,49972009816354,0), (8437079,56068777654202,0), (8505000,13479375363079,0), 
  (8680079,48703075560452,0), (8922960,26254449074479,0), (9117360,30349779438604,0), (10381079,76545429474827,1), (10623960,2536888332604,0), (10818360,6632218696729,1), 
  (10886400,43796605180954,1), (11839079,32351216912327,1), (11907000,45446522449954,1), (12519360,62316926525479,1), (12665160,5836722870604,1), (13540079,60193570826702,1), 
  (13783079,52827868732952,0), (14288400,75763752267829,0), (14366160,61521430699354,0), (15241079,8633656170452,0), (15309000,77413669536829,1), (16942079,36476010084827,0), 
  (17185079,29110307991077,0), (17427960,66471182506354,0), (18711000,29978548053079,1), (19391400,4611070042204,0), (20412000,6260987311204,1), (20587079,5392747249202,1), 
  (21170160,46053456302479,0), (22045079,40600803257327,0), (22288079,33235101163577,1), (22793400,36578217129079,0), (23746079,68443157171702,0), (25447079,16883242515452,0), 
  (25515000,14510573656204,1), (26807760,6013499720854,1), (27391079,37359894336077,1), (27896400,44827803474079,0), (28849079,72567950344202,0), (29597400,21110242732204,0), 
  (30550079,21008035687952,0), (30793079,13642333594202,1), (31058640,21455939683804,0), (32250960,41280481345729,0), (32251079,48850389602327,1), (33952079,76692743516702,0), 
  (34195079,69327041422952,1), (35312760,46230233152729,0), (35653079,25132828860452,0), (35896079,17767126766702,1), (37353960,49530067690729,1), (37354079,52975182774827,0), 
  (37522440,58372838577679,1), (37862640,5987965286929,0), (39054960,25812506948854,0), (39055079,1415268118577,0), (39563640,61672673115679,1), (40415760,54479819497729,1), 
  (40756079,29257622032952,0), (41582160,79051801682479,1), (42116760,30762258755854,1), (44158079,5540061291077,0), (45859079,33382415205452,1), (46367640,46204698718804,1), 
  (47219760,39011845100854,1), (47560079,61224769119827,0), (47728440,74872011267679,0), (48045960,36566432005729,0), (48240360,40661762369854,1), (48386160,63583827285604,0), 
  (49260960,42311679638854,1), (49504079,2299152369827,0), (49941360,16944201627979,1), (50087160,39866266543729,0), (50621760,70978992187729,0), (51642360,72628909456729,0), 
  (51710400,30391027370329,0), (52322760,47261431445854,0), (52663079,65349562292327,0), (52731000,32040944639329,0), (52906079,57983860198577,0), (53148960,44816018350729,0), 
  (54432000,8323383897454,1), (54849960,21098457608854,1), (56065079,41632001550452,1), (56133000,64008091726204,1), (56308079,34266299456702,0), (56550960,76783165437604,1), 
  (56813400,38640613715329,1), (57766079,69474355464827,0), (58009079,62108653371077,1), (58251960,53065604695729,0), (58514400,14923052973454,0), (58592160,680731404979,0), 
  (61168079,45756794722952,1), (61236000,72257678071204,1), (61994160,32647878491854,0), (62869079,73599148637327,0), (62937000,48540117329329,0), (63617400,23172639318454,1), 
  (64570079,22039233981077,1), (65055960,37597630298854,0), (66271079,49881587895452,0), (66779640,79203044098804,1), (68720400,31422225663454,1), (69673079,26164027153577,0), 
  (71374079,54006381067952,0), (71617079,46640678974202,0), (74776079,30288820326077,0), (75019079,22923118232327,0), (75284640,40017508960054,0), (75524400,15954251266579,0), 
  (76476960,59842050621979,0), (76477079,58131174240452,1), (76720079,50765472146702,1), (78177960,36124489880104,0), (78178079,6571259584202,0), (79538760,64791802428979,1), 
  (79878960,12406929138229,1), (79879079,34413613498577,1), (80122079,27047911404827,1), (81239760,41074241687104,0), (81579960,68091636966979,1), (81823079,54890265319202,0), 
  (82088640,24549534563179,1), (82940760,17356680945229,0), (83280960,44374076225104,0), (83281079,10696052756702,0), (83449440,53216847112054,1), (84982079,38538406671077,1), 
  (85150440,29499286370179,0), (85225079,31172704577327,0), (85490640,56516681650054,0), (85662360,74691306042979,0), (86342760,49323828032104,0), (86851440,5781725628304,0), 
  (88043760,25606267290229,0), (88384079,14820845929202,0), (88552440,61466433457054,1), (88627079,7455143835452,1), (88869960,23160854195104,0), (89210160,50178249474979,0), 
  (90084960,28906101828229,1), (90253440,37748872715179,1), (90328079,35297497749827,0), (92466360,59223331646104,0), (93487079,18945639101702,0), (93730079,11579937007952,0), 
  (93972960,31410440540104,0), (94167360,35505770904229,0), (94313160,58427835819979,1), (95188079,46787993016077,1), (95673960,7692879798229,0), (96014160,34710275078104,1), 
  (97569360,67472917991104,1), (97715160,10992714336229,0), (98249760,42105439980229,0), (98590079,23070432274202,1), (98833079,15704730180452,0), (99270360,43755357249229,1), 
  (100359000,3167392431829,1), (100459440,54248045405179,1), (101992079,78755140102952,0), (102060000,58852100260579,1), (103693079,27195225446702,0), (103936079,19829523352952,0), 
  (104178960,47909613230104,1), (104519160,74927008509979,0), (107095079,3477664704827,0), (107163000,67101686605579,1), (107338079,75514231181702,0), (109039079,23954316525452,0), 
  (112266000,75351272950579,1), (112441079,236755783577,1), (115599960,70154033553229,1), (115600079,63287165706077,1), (117300960,46436472811354,1), (117544079,4361548956077,0), 
  (118661760,75103785360229,0), (119002079,39569604964202,0), (119510640,58579078236304,1), (120703079,67411958878577,0), (120946079,60046256784827,1), (122403960,54686059156354,0), 
  (122572440,63528830043304,1), (124105079,43694398136702,1), (124348079,36328696042952,1), (124590960,1505690039479,0), (125806079,71536752051077,0), (126049079,64171049957327,0), 
  (126314640,43111103839429,0), (127506960,62935645501354,1), (127675440,71778416388304,1), (128015640,19393543097554,0), (129208079,47819191309202,1), (129376440,48060855646429,1), 
  (129451079,40453489215452,0), (130568760,67885397308354,0), (130908960,15500524017604,1), (130909079,75661545223577,1), (130977000,52664910501829,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 26718946112977, [
  (5307120,57261826380877,1), (9924120,95381501099002,1), (13540079,115562708803601,0), (20616120,77461181181502,1), (26691239,86886384101576,0), (32887620,62625790611502,1), 
  (47832239,97830950859701,0), (61623180,102969502970452,1), (72618239,54130673614076,1), (84199500,74760654827977,1), (85560300,79358586040852,1), (90527220,14169869472877,1), 
  (93759239,65075240372201,0), (95581739,37752818370326,1), (105277439,109305848168576,1), (119784539,38106372070826,1), (120124620,19592759320252,1), (122472000,62204299141102,1), 
  (125422020,123066142333252,0), (131779019,19035962762876,1), (141508739,4997107882826,1), (142748039,21728516827076,0), (147748979,50670006804476,0), (151204439,76550137681076,1), 
  (154742519,2658107519126,0), (155359620,98111143639627,0), (170561819,53029111202126,0), (170668620,118310498440252,0), (171835139,110278120844951,1), (174284579,917722097351,0), 
  (187435739,98350882772201,0), (188675039,115082291716451,1), (193675979,17914296316976,0), (194798639,93900265601201,1), (200669519,96011882408501,0), (216639479,1536441073226,0), 
  (220211579,94271496986726,1), (223341300,8933808492727,0), (228308220,69854577301627,1), (239452319,3895545470876,1), (242596620,55078112348377,0), (247894020,32442009984502,0), 
  (251271720,37098866814127,0), (263203020,52641364785127,0), (266580720,57298221614752,0), (277831620,7487011290877,0), (280529039,49570870741451,0), (280869120,42521756661502,1), 
  (286166520,19885654297627,0), (306567180,47830723649827,1), (321876180,68030078450452,1), (323394239,27406173311576,1), (325216739,83751309701,0), (330504300,24219806720227,1), 
  (334912439,71636781107951,0), (344839680,35274367962952,0), (345166920,102137149748752,1), (346357739,11028318067826,0), (357875939,55258925864201,0), (367416000,7065519820477,1), 
  (373743720,72584219842252,1), (380390580,13522149850327,1), (385675020,88126717813252,1), (389052720,92783574642877,1), (394107239,77059670955326,0), (405688500,120618649510477,0), 
  (415612620,63171719119627,0), (418310039,77413224655826,0), (423947520,75570362126377,1), (426304620,45251399202127,0), (426766439,6125360132951,0), (444675420,44268727887502,0), 
  (446123819,108713819030876,1), (447397139,39853343296826,0), (453268019,41964960104126,0), (464237039,44657514168326,0), (467638920,11513017400002,1), (468285300,79904514548977,0), 
  (472693439,99479135022326,1), (472810079,40224574682351,0), (492050819,75958108543376,0), (499195019,9209249616626,1), (505197000,62750227649227,0), (515014319,59580253299626,0), 
  (516287639,116829262942451,0), (518737079,7468864194851,1), (525813120,113492462717752,1), (528160500,29994517161727,0), (534488220,95513217183502,1), (541700579,117200494327976,1), 
  (546419520,111055715154502,0), (582129180,33090653930452,1), (605092680,334943442952,0), (605419920,67197725228752,1), (610474439,1212003559826,1), (621919739,66713025896576,0), 
  (633996720,37644795322252,0), (642978000,118434935477977,0), (646705739,23012748650951,1), (656401439,94565778449201,1), (663594120,43067685169627,1), (665941500,85679224990477,0), 
  (668891520,20431582805752,1), (669669239,6634893407201,0), (672269220,25088439635377,1), (686557620,10311974682127,0), (698722319,54666896726501,0), (698829120,121586069489002,1), 
  (704928420,9329303367502,0), (705866519,114027523176626,1), (721836479,19552081841351,1), (725408579,112287137754851,1), (727564680,35820296471077,1), (727891920,102683078256877,0), 
  (728830019,97649667932876,0), (742873680,56019651271702,1), (745922639,79160195881826,0), (762762539,83964366753326,1), (765450000,27810803129227,0), (767612819,5533330995251,0), 
  (767763479,112905856730726,1), (768886139,62782340638076,1), (771335579,79531427267351,0), (778424580,34267433159077,0), (785726039,67586511509576,0), (788413500,121164578018602,0), 
  (790576319,115264961128376,0), (794299079,63153572023601,1), (794741220,60573792663502,1), (801388080,1511722671577,0), (808689539,51208656265826,0), (813539819,98887105884626,0), 
  (813646620,83917002428377,1), (817262579,46775716779851,0), (824338620,65996682510877,1), (829636020,43360580147002,0), (836610120,51161291940877,0), (836653979,63772290999476,0), 
  (840226079,30397861536101,1), (851554739,29043958835951,1), (865345680,91505004299827,0), (874518239,12666103592201,0), (882580979,31016580511976,1), (897481739,122397733725326,1), 
  (923860080,36997075699702,0), (926194500,50739800470477,1), (931963439,24141000901076,1), (932522220,116258500492252,0), (939169080,57196430500327,1), (959082120,86646644969002,0), 
  (966372239,73264167994076,0), (968194739,45941745992201,0), (969774120,68726325051502,1), (977890439,117494775790451,0), (988144920,67743653736877,0), (991158239,29563890748451,1), 
  (992397539,46295299692701,0), (1000853939,101116920546701,1), (1023934079,25484504962976,1), (1032030720,58390078631002,0), (1043325479,42481079182601,0), (1050027300,90823084711477,0), 
  (1061288039,123271219338326,0), (1061641080,92681783528452,0), (1067411639,102089193223076,1), (1069282620,10857903190252,0), (1071630000,53469443011102,0), (1081554120,122131997997127,1), 
  (1084604580,59926073040952,1), (1089889020,8421155627002,1), (1092824579,102460424608601,1), (1099913580,80125427841577,1), (1107215039,90515508850826,0), (1107555120,124411032880252,1), 
  (1135179479,103079143584476,1), (1142173019,55067244299126,1), (1148889420,90672651078127,1), (1150080239,68350811420951,0), (1158142979,86701288340726,0), (1172499300,198952362727,1), 
  (1177466220,61119721171627,1), (1189397520,76662219142627,0), (1192775220,81319075972252,1), (1196007239,35595100933451,1), (1209411000,109154150839852,0), (1212361020,43906508655127,0), 
  (1218970739,19217245689701,0), (1219335120,51707220449002,1), (1222385580,115610780869702,1), (1227670020,64105863455752,1), (1241934239,2839390445951,0), (1266720239,85248598577201,0), 
  (1279954019,82909598213501,1), (1286343180,79494577121077,1), (1294971300,35684305390852,0), (1299379439,14314287754826,0), (1312647239,52492888089701,0), (1313886539,69224297033951,1), 
  (1320010139,48042270918701,1), (1325881019,50153887726001,1), (1342973639,31664415674951,0), (1350142020,99591216483877,1), (1353519720,104248073313502,1), (1367808120,89471608360252,0), 
  (1368386579,32035647060476,1), (1380079620,74636217790252,0), (1387627319,67769180921501,0), (1388900639,125018190564326,0), (1409142420,55733226558127,0), (1414313579,125389421949851,1), 
  (1425642239,124035519249701,0), (1428704039,113444506192076,0), (1431778680,82224219661702,1), (1432105920,22977516070627,1), (1433554319,35013470434001,0), (1455715800,58613302732102,0), 
  (1469664000,74214726319852,1), (1473391739,63957386760326,0), (1494532739,74901953518451,1), (1505602080,47915645862202,0), (1519318739,31201676272826,1), (1540459739,42146243030951,1), 
  (1542282239,14823821029076,1), (1551977939,86376850827326,0), (1555224300,744880870852,1), (1566485039,15177374729576,0), (1569886920,78662223899377,0), (1570533300,20944235671477,1), 
  (1588209239,108177595918451,1), (1593496800,114298010560852,0), (1597904939,53621140339826,0), (1598463720,49109293992877,0), (1605110580,116156709377827,0), (1617369120,72452503757752,0), 
  (1618535639,87349123503701,0), (1624406519,89460740311001,0), (1628061120,54532183840252,0), (1628074080,83400998890327,1), (1635375539,92153294375201,1), (1640332620,39696793270252,0), 
  (1643948579,87720354889226,0), (1651024620,21776473352752,1), (1663189319,123453888750251,1), (1663296120,6941082782752,1), (1664462639,54593413016201,0), (1669068180,80040505629202,0), 
  (1669395420,20793802038127,1), (1670333519,56705029823501,1), (1681302539,59397583887701,0), (1686152819,107076033506501,0), (1686303479,88339073865101,0), (1692031680,47284795141702,1), 
  (1692358920,114147576927502,0), (1693005300,56429588699602,0), (1710389639,21837702528701,0), (1732230479,55583363377601,1), (1752880500,6519591312352,1), (1759208220,72038291334127,0), 
  (1762804620,75182146298377,1), (1768189500,26718946112977,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 114253614386389, [
  (5885579,98125875090482,1), (7562160,107058103338664,1), (13540079,105222945696107,0), (17758440,46296433694989,1), (23984100,74655599930389,0), (28484460,61782432398164,0), 
  (32702940,49987950273739,1), (53489160,66113465229289,1), (63089399,101253901016507,0), (63685440,5351795585614,1), (69911100,33710961821014,0), (70573799,94181093900132,0), 
  (70743899,108350971622132,1), (74776079,35890025164232,1), (76452660,108695888863039,1), (80185259,108163680593207,0), (82430579,42987095769857,0), (92874600,76293385454764,1), 
  (109612440,90516642853114,0), (116790779,4784231945732,0), (124445279,11881302551357,1), (124556940,94208159431864,1), (132099779,18978373156982,1), (141324059,102796250149832,0), 
  (154773299,46139385185132,1), (158975579,113957801826107,0), (178502940,92154428377489,0), (183708000,76584547325764,1), (189228960,107640427080664,0), (191270160,69389036278039,1), 
  (201466440,8627366634364,0), (207692100,36986532869764,0), (208644779,89949079213232,1), (212192460,24113365337539,0), (224429940,51209790268114,1), (233275259,123995607328832,1), 
  (235520579,58819022505482,1), (240929759,4983192557582,0), (252598500,78222332850139,0), (261171540,119341668082114,1), (286759559,111531106279832,0), (292724399,61947048431507,0), 
  (293320440,52847575792489,1), (298525500,37277694740764,1), (307098540,78397029972739,0), (307863299,61971311920757,1), (312065579,3680243184857,0), (317474759,75953898613832,1), 
  (319720079,10777313790482,0), (327009960,110915998129414,0), (349973460,27388936386289,1), (362210940,54485361316864,1), (363304559,56392326959207,1), (368436600,82844527552264,0), 
  (369269399,6808269110882,0), (370959059,63489397564832,1), (374118059,2362735718582,1), (376923899,13905339716507,1), (381772559,9459806324207,0), (388610579,74650949241107,0), 
  (390379500,81497903898889,1), (394019759,20815119293207,1), (398952540,122617239130864,1), (401674259,27912189898832,1), (408137940,13540723207489,0), (413343000,124080327532639,0), 
  (420385140,36251349145489,1), (421916040,39090177387739,1), (438279779,50642226628232,1), (446045940,59814663419989,1), (447504059,8350618244207,1), (458317559,80430512380457,1), 
  (462813059,22544759455457,1), (466312140,121416196412989,1), (470564759,91785825349457,0), (478219259,98882895955082,0), (505197000,42191051313889,1), (513770040,83310386545864,0), 
  (515446740,20362229899489,0), (516394559,72224253694832,1), (524049059,79321324300457,0), (531703559,86418394906082,1), (536733540,125892810179614,1), (558166140,39526920194239,1), 
  (581129640,82109343827989,0), (583826940,63090234468739,1), (604093140,124691767461739,0), (606790440,105672658102489,1), (607300740,64582439057614,0), (608248559,31279615585457,1), 
  (619062059,103359509721707,1), (631309259,114714822690707,0), (653227740,23637800948239,0), (656313959,53825596417832,0), (677139059,95153251036082,0), (684793559,102250321641707,1), 
  (687952559,41123659795457,1), (692448059,109347392247332,1), (703261559,55317801006707,0), (718910640,85384914876739,1), (721607940,66365805517489,1), (744571440,108948229151239,1), 
  (761338559,47111542321082,1), (764497559,112094365851707,1), (764837640,44440276767364,0), (765357660,125073744106789,0), (767534940,25421167408114,0), (768045240,110440433740114,0), 
  (779806559,179021686082,1), (790498440,68003591041864,0), (810764640,3495638657989,1), (811284660,84129105997414,0), (817058459,76754593759082,0), (836425440,27058952932489,1), 
  (850670100,94309026222889,1), (856351559,71149727742332,1), (857211660,43184467888039,1), (867407940,108532283621239,1), (878027159,57217285593707,0), (903138660,2239829778664,0), 
  (905826240,113716004788864,0), (922083059,70040539662332,0), (926102160,44822253412414,0), (928279440,71279162090614,1), (940551059,23108019027332,0), (959261940,26643007402489,0), 
  (977802959,99683591100332,1), (988451100,97584597271639,1), (994992660,46460038936789,0), (1005188940,111807854669989,0), (1009441559,86981654477957,1), (1017956160,89042462570539,0), 
  (1028152440,28280792926864,0), (1038771659,80146282934957,0), (1046426159,87243353540582,1), (1046693459,37447741174082,0), (1051115940,70863216560614,1), (1056321000,55293335508889,1), 
  (1080305100,15695321052889,1), (1084805460,2822153520664,0), (1093641059,38939945762957,1), (1097042940,29918578451239,0), (1102248000,14348697399514,0), (1123238459,108418447230332,1), 
  (1125211500,56931121033264,0), (1132253640,95211628022989,0), (1134549299,71798025067007,1), (1138547459,122612588441582,1), (1146201959,3600173670332,0), (1148175000,99513544667014,0), 
  (1149195600,17333106577264,0), (1162531559,102813581213582,0), (1170186059,109910651819207,0), (1194102000,58568906557639,1), (1195122600,102497953844764,0), (1195955399,16634982257132,0), 
  (1199516159,103075280276207,1), (1199783459,53279667909707,0), (1201664160,51373395509914,0), (1207170659,110172350881832,0), (1215092459,67473809120957,1), (1222586460,6097724569414,1), 
  (1224107640,13322351804239,1), (1225638540,16161180046489,1), (1234823940,33194149499989,0), (1240029000,17624268448264,1), (1245549960,48680148203164,1), (1246731059,54771872498582,0), 
  (1262992500,60206692082014,1), (1268406659,40839430349957,0), (1268513460,91262571836914,0), (1271565540,101326027313989,0), (1276061159,47936500955582,1), (1283982959,5237959194707,1), 
  (1285956000,102789115715764,1), (1286976600,20608677626014,1), (1287639299,87629951802632,0), (1291476960,7735510093789,0), (1291841579,29338883066732,0), (1299291959,19432100405957,1), 
  (1299496079,36435953672357,0), (1315961640,57542560962364,0), (1317492540,60381389204614,0), (1319169240,123542717935114,0), (1323276059,125742578554832,1), (1332903600,105773524893514,0), 
  (1337403960,92900357361289,1), (1340456040,102963812838364,0), (1352606159,118907207011832,0), (1360260659,126004277617457,1), (1360527959,76208665250957,1), (1363419540,19436751095239,0), 
  (1367915159,6991862846207,0), (1368182459,83305735856582,1), (1371838799,39588243087632,0), (1383330960,51955719251914,0), (1384852140,59180346486739,1), (1386383040,62019174728989,0), 
  (1400773500,63482263130764,1), (1407815640,101762770120489,1), (1418055779,76300866510107,1), (1425710279,83397937115732,1), (1429151159,63768427691207,0), (1432310040,21074536619614,0), 
  (1436805659,70865498296832,0), (1444727459,28166956535957,0), (1444931579,45170809802357,1), (1448383799,110558949143882,1), (1450340759,117444465231332,1), (1452381959,35264027141582,1), 
  (1453742640,60818132011114,0), (1456038299,117656019749507,1), (1456950240,708803606989,1), (1479913740,43291227240739,0), (1494600779,21162087189482,0), (1502877240,85873650874489,1), 
  (1509789899,55395906334007,1), (1509909779,35356228400732,0), (1517444399,62492976939632,1), (1529131079,123238586464232,0), (1532583299,62517240428882,1), (1545596640,105038341169239,1), 
  (1548293940,86019231809989,1), (1568560140,21511279426114,1), (1571257440,2492170066864,1), (1571767740,87511436398864,0), (1586334899,257127013382,1), (1588024559,56938255467332,1), 
  (1593819299,119293805273882,1), (1594220940,45074593700614,0), (1597550159,93794495638082,0), (1605471959,51095953877207,0), (1609128299,7378461108257,0), (1611085259,14263977195707,0), 
  (1613330579,75196877749232,0), (1614487140,106676126693614,0), (1617694740,46566798289489,0), (1640147940,4129955591239,1), (1647690779,36994013925107,0), (1662879899,71227833069632,1), 
  (1663621740,5622160180114,1), (1674095159,38655716317457,1), (1678018799,71252096558882,0), (1682016959,122066659933457,1), (1685673299,78349167164507,0), (1686074940,89294802858739,0), 
  (1687630259,85234683251957,1), (1689875579,20058098428607,0), (1709548740,90787007447614,1), (1724235779,107964719981357,1), (1732512240,7259945704489,1), (1739424899,16089053749007,0), 
  (1739544779,122158861192607,1), (1747079399,23186124354632,0), (1748769059,79867252808582,1), (1752788160,64475679704914,1), (1754965440,90932588383114,0), (1758766079,83931733879232,0), 
  (1764175259,30095903931332,1), (1768189500,114253614386389,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 50345415636317, [
  (4981500,24782096605067,1), (5103000,27234442125692,1), (13540079,46878667080646,1), (21748619,66664156078921,0), (22113119,7287931671421,1), (29869679,85566800689771,1), 
  (50908500,69002305763192,1), (51030000,71454651283817,0), (58854719,125863603636171,0), (61236000,25232704262567,0), (66339000,2121730751942,1), (68040119,92452778938921,1), 
  (72738000,89242099712567,1), (80287319,89941507801546,1), (81648000,58898295596942,1), (81818219,42336541893046,0), (96835500,113222514921317,1), (102060000,92563886931317,1), 
  (114997439,103942580962621,1), (117369000,23230966399442,1), (121723679,3677524471021,0), (126214319,48996869692171,0), (132678000,80007531244442,1), (133974000,64129388338817,1), 
  (147987000,10674610712567,0), (159529619,69939727127671,1), (167650679,88842371738521,0), (173672219,86556751051171,0), (182493119,112522150761421,1), (196635719,3029689308046,1), 
  (197248079,9209600020021,0), (214771500,55515849655067,0), (218068319,93217078850296,0), (241031819,9690017107171,1), (245389500,42959493968192,1), (256729500,61662600265067,0), 
  (262474139,15902510218996,0), (263995319,52272440740921,1), (266138579,10847385544396,1), (275741939,23691090268246,0), (297310619,73215298176421,1), (298705439,66273513901996,1), 
  (302656500,105882809423192,1), (305475419,29504622292546,1), (306625500,17846782594442,0), (308401139,101067357486496,0), (312065579,96012232811896,1), (317965500,36549888891317,1), 
  (320274119,115797721810171,0), (326592000,84556935478817,0), (343237619,32270660067046,0), (352107000,95111553302567,0), (354328139,60122719377121,0), (366201119,74853083700796,1), 
  (367416000,25778632770692,1), (372397500,215313739442,1), (378812819,12965588155921,1), (382725000,82555197615692,1), (387706500,56991878584442,1), (398034000,13222277083817,0), 
  (400255139,19178081267746,0), (403015500,113768443429442,0), (403919579,14122956593146,1), (412128119,33908445591421,1), (413343000,69998841928817,0), (413522939,26966661316996,1), 
  (418324500,44435522897567,0), (423218639,61760504901496,1), (423549000,23776894907567,0), (424739819,98130435423421,1), (424845000,7898752001942,0), (426883079,56705380226896,1), 
  (428652000,665921396942,1), (436486439,69549084950746,0), (443256419,32780193341296,1), (454167000,11220539220692,1), (466219919,75362616975046,1), (470666819,57185797314046,0), 
  (470772000,52118961160067,1), (484785000,124773668910692,1), (486081000,108895526005067,0), (489183419,117945040608796,0), (492109139,63398290425871,1), (500094000,55440748378817,0), 
  (503982119,78128654749546,0), (515072639,105980714059621,1), (515403000,112217313223817,1), (518737079,100925589385021,1), (518805000,54773502424442,0), (527310119,61334853975796,1), 
  (530712000,42884392691942,0), (534114000,111550067269442,1), (558073919,119582826133171,1), (578218500,118985093618192,0), (580041000,29660791050692,1), (604000919,78638188023796,0), 
  (608836500,106428737931317,0), (619164119,105555063133921,0), (624145500,37095817399442,0), (626920679,57724446775396,1), (647959500,13317597934442,0), (649927919,37693549914421,0), 
  (665091119,64610425024546,0), (672847679,16779808666021,1), (673596000,26324561278817,1), (688054619,107192848658296,0), (688905000,83101126123817,1), (693886500,57537807092567,0), 
  (695811179,59362232299771,0), (695854919,122858397181921,1), (698780639,68311646998996,0), (709195500,114314371937567,1), (711018119,23665786915171,1), (715716000,77777601041942,0), 
  (718818419,39331335438796,1), (719523000,70544770436942,0), (724504500,44981451405692,0), (729729000,24322823415692,1), (745038000,81099388260692,0), (755122500,32425095718817,0), 
  (756945119,108830634182671,0), (760347000,11766467728817,0), (761643000,121997810200067,1), (775656000,68543032573817,1), (778207500,120042288506942,0), (790965000,125319597418817,1), 
  (792155819,22792301302171,0), (794367000,67875786619442,1), (808825500,107485932820067,1), (810628679,20055379714771,1), (821583000,112763241731942,1), (839443500,94929577133192,1), 
  (840294000,112095995777567,1), (852201000,100206886045067,0), (870061500,82373221446317,1), (870912000,99539640090692,0), (884009819,67012510460296,1), (885370500,13040300914442,0), 
  (885540719,19407544551796,0), (894726119,112106205231421,1), (899707500,50198101594442,1), (930325500,37641745907567,0), (931467719,104572391819296,0), (945634500,94418310752567,1), 
  (960943500,25085390220692,1), (964467000,96203410318817,0), (969448500,70640091287567,1), (971373179,65913374397271,1), (975863819,111232719618421,0), (976252500,81861955065692,0), 
  (977394719,63627753709921,1), (1000358219,106210177343671,1), (1010394000,14314134100067,1), (1023321719,22683115600546,0), (1030684500,45527379913817,1), (1044754319,112870505142796,1), 
  (1045993500,102303944758817,0), (1046285219,65265539234296,1), (1051218000,81645316768817,1), (1056321000,58534343258192,1), (1067717819,29343443399671,0), (1067823000,122543738708192,1), 
  (1069861079,114027873580021,1), (1076611500,89747589071942,0), (1079730000,110654628975692,1), (1083132000,53210818176317,0), (1092212219,24320901124921,1), (1097145000,125865525926942,0), 
  (1098441000,109987383021317,1), (1110348000,98098273288817,0), (1113644819,114508290667171,1), (1113750000,40654462489442,0), (1115788079,73083235470646,1), (1123996619,92868724468921,0), 
  (1130314500,38698940796317,0), (1131165000,55865359440692,1), (1138751579,115665659104396,1), (1145623500,95475505641317,0), (1146960119,9341662725796,1), (1161715079,32138597361271,0), 
  (1169923619,51924086359546,1), (1171318439,44982302085121,1), (1176241500,82919149954442,0), (1191550500,13586229422567,0), (1205498819,32619014448421,0), (1207642079,117303444628771,0), 
  (1215850619,10979448250171,1), (1223019000,18196292380067,0), (1228462319,75201438082171,0), (1249904639,81413931193996,0), (1251814500,94964239260692,0), (1253569079,76358806519396,0), 
  (1261777619,96144295517671,1), (1269942419,52433619633796,0), (1272868139,123996354827746,0), (1274389319,34256799972796,0), (1276532579,118941230153146,0), (1290937500,1853099263817,1), 
  (1297741500,13074963041942,1), (1299496079,35414168410021,0), (1309099439,48257873133871,0), (1316574000,14860062608192,0), (1318795139,83051716718371,0), (1330668119,97782081042046,1), 
  (1332062939,90840296767621,0), (1339983000,66980348325692,0), (1341758639,125634140352121,0), (1347192000,2303706921317,1), (1355026439,7313235024496,0), (1355292000,123756913170692,0), 
  (1358694000,66313102371317,1), (1361796419,96653828791921,0), (1370601000,54423992638817,1), (1376595119,56837442932671,1), (1377989939,49895658658246,0), (1385910000,111200557483817,0), 
  (1403325000,301969058192,0), (1407723419,55709190682546,1), (1414313579,122216801201896,1), (1416528000,98644201796942,1), (1418634000,57078533903192,1), (1423916939,8951020548871,1), 
  (1445850119,125208489426421,1), (1451803500,96021434149442,0), (1453606679,77377873067896,0), (1456576139,86327287767121,1), (1464561000,101298743061317,1), (1468449119,101057652090796,0), 
  (1469843939,94115867816371,0), (1479870000,31965822529442,1), (1483272000,100631497106942,1), (1491777119,84263851317046,1), (1498581000,31298576575067,0), (1513039500,70908722775692,1), 
  (1522540919,16402338097546,0), (1528348500,1575802243817,1), (1529199000,18742220888192,1), (1537704119,43319213207671,1), (1544508000,75518785733192,1), (1548760500,35241393578192,0), 
  (1564069500,92017958423192,1), (1573303500,26177247236942,0), (1591387679,80653444116646,1), (1594687500,79461602736317,1), (1606594619,44956998732046,1), (1629558119,87539422365796,0), 
  (1652521619,4012360622671,0), (1660321919,19677909146296,1), (1676781000,54969921146942,1), (1683241679,124873653274771,1), (1689263219,122588032587421,0), (1692090000,111746485991942,1), 
  (1721412119,5650146147046,1), (1735190219,81643394478046,0), (1738017000,29857209773192,0), (1752132179,401953422271,0), (1755432000,45068106724442,1), (1768189500,50345415636317,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 22436129841833, [
  (5103000,34810509359333,1), (7575239,213116986557829,0), (8015519,206945728539904,0), (10210439,36333589017079,1), (10863720,71012444103308,0), (10977120,198331060027808,0), 
  (12003120,147884184799058,1), (12022319,232977756561904,1), (13358639,124846412666329,1), (13540079,226701305405929,0), (15896520,152031893489183,0), (17781239,225491366075329,1), 
  (18711000,67808854739333,1), (23564639,137220792183829,1), (24471720,104010789483308,1), (27216000,88432820601833,0), (27220439,56957554879579,1), (27873720,112260375828308,1), 
  (29013120,189132116524058,1), (29504520,185030238869183,1), (29915039,129039952391704,0), (30550079,9118465556554,1), (32553479,22134479567554,1), (32906520,193279825214183,0), 
  (32976720,124634755345808,0), (34791239,7908526225954,0), (35002800,96728237982083,0), (35574239,61792729098454,0), (36932519,3799664794279,0), (38009520,205654204731683,0), 
  (40105800,109102617499583,0), (45931439,79643917328329,0), (48626039,151726314840454,0), (49105080,170449858854983,0), (52584239,82416694960954,1), (53942519,24423630656779,1), 
  (56367479,51008031775054,1), (56904120,71493669973433,0), (59285639,180531120495079,1), (59575680,174666314097983,1), (60122520,21069710262308,1), (60306239,38844475019704,0), 
  (62941439,100267883190829,0), (64570079,50366397281554,0), (64753319,58705245023779,0), (65409120,92117635835933,1), (65620800,170974515087083,0), (65636039,172350280702954,0), 
  (66115080,211697790579983,0), (66573479,63382411292554,0), (68080680,195290279960483,1), (71218080,224072170097483,1), (71295239,105103057409704,1), (73183680,207664659477983,0), 
  (76585680,215914245822983,0), (81501239,117477436927204,0), (81648000,220426202121833,0), (81652439,122954245639579,0), (81763319,79329210886279,0), (83281079,73052759730304,0), 
  (88305239,125727023272204,0), (88882920,6115698189308,0), (89223239,73905216985954,0), (90153000,2843362272458,1), (90193680,10705785491108,1), (95006639,223841448806329,0), 
  (95913720,39045297016433,1), (96027120,166363912940933,0), (97053120,115917037712183,0), (97387920,26739664051808,1), (98658000,23467328134958,0), (98662439,143578211502079,0), 
  (98698680,31329751353608,1), (101357039,215660609014204,1), (101836080,60111641490608,0), (105315239,146350989134704,0), (105558120,136541003574683,0), (106673519,88357924830529,0), 
  (107016239,148413385720954,0), (108374519,90420321416779,0), (109635120,199362258320933,0), (110680319,114389952852529,0), (110995920,59738009431808,1), (112016639,6258608956954,1), 
  (112266000,56465673514958,0), (115672439,164202177364579,1), (117222239,160787765238454,1), (117484319,122639539197529,0), (118026720,92667608258933,0), (119002079,116363088041554,1), 
  (119166120,169539348954683,1), (119304479,127316705466304,0), (119500920,80361975294308,0), (123243239,115153148710954,0), (124026239,169037351583454,0), (125384519,111044287279279,0), 
  (130727639,28944971405704,1), (131564520,194311023507308,1), (135036720,133915539983933,0), (136012079,136987053904054,0), (136176120,210787280679683,0), (136667520,206685403024808,1), 
  (140069520,214934989369808,1), (141036239,189661317445954,0), (141954239,137839511159704,0), (144625680,142699167011108,0), (147268800,130757781655208,0), (147737639,49568937268204,1), 
  (147763080,171481057148108,1), (152943239,204098093549704,0), (153130680,163323132873608,0), (157943639,61943316785704,0), (159175800,159631333862708,0), (163411319,178324247026279,1), 
  (164067120,93148834129058,0), (164278800,172005713380208,1), (164294039,53762476993579,1), (164773080,212728988873108,1), (166738680,196321478253608,1), (169876080,225103368390608,1), 
  (172572120,113772799991558,1), (173736479,193313396226304,0), (173932920,212355356814308,1), (178381080,7520528541233,0), (181077120,134396765854058,1), (181939079,192671761732804,1), 
  (182103120,83949890625308,1), (182122319,201010609475029,0), (182437920,232979322676808,1), (183005039,76448839442329,1), (183748680,237569409978608,0), (186180120,146771145371558,1), 
  (187114439,12616028275204,0), (189582120,155020731716558,1), (193664639,105253645096954,0), (194685239,201773805333454,1), (195711120,116948236005308,0), (196045920,27770862344933,1), 
  (199132319,221634575337529,1), (203190120,188019077096558,0), (204216120,137572201867808,1), (204550920,48394828207433,1), (205821000,45122492290583,0), (207618120,145821788212808,1), 
  (211581720,81324427034558,0), (212721120,158196167730308,1), (213836519,218288909764279,0), (216614520,162343876420433,0), (217025039,117696771167329,0), (217660079,235982090044054,0), 
  (218710800,65792289188333,1), (219663479,10791298343179,1), (220086720,101948392897058,0), (222684239,50449547874079,1), (224385239,52511944460329,0), (225189720,114322772414558,0), 
  (226663920,102017139449933,0), (230222520,195342221800433,1), (230406239,6877327932829,0), (230846519,706069914904,0), (234853319,26738097936904,1), (235720800,107040220913333,1), 
  (235736039,140383133616079,0), (236673479,31415264205679,0), (238727520,215966187662933,0), (240612239,19251707450329,0), (242199720,155570704139558,0), (243339120,232442444835308,0), 
  (245942039,152757513133579,1), (246395639,169187939270704,1), (247232520,236590153525433,1), (247416239,27501293795329,1), (252746039,161007099478579,0), (253381079,41085612643429,0), 
  (257622120,81805652904683,0), (258405239,93759876185329,0), (266127120,102429618767183,1), (268798680,205602262891733,1), (268873319,67986029661904,1), (270391079,61709578505929,1), 
  (273861000,210114219190583,1), (274632120,123053584629683,0), (276333239,62562035761579,1), (276773519,56390777743654,1), (277303680,226226228754233,0), (280441080,16801313179358,0), 
  (281095920,234010520969933,0), (281663039,196067841444829,1), (282366000,230738185053083,1), (283137239,70811622106579,1), (285772439,132235030277704,0), (289266120,105605054780933,1), 
  (289600920,16427681120558,1), (290871000,13155345203708,1), (294126239,137070204496579,1), (295974000,25529724721208,1), (296631720,49357279947683,0), (297771120,126229020643433,0), 
  (299308079,96770320472179,0), (302782439,152858996140204,0), (302874120,138603400160933,1), (305136720,69981245810183,0), (306112079,105019906817179,0), (308115479,118035920828179,1), 
  (310239720,82355625327683,1), (311379120,159227366023433,0), (311713920,70049992363058,0), (312054239,105872364072829,1), (312494519,99701106054904,0), (313641720,90605211672683,0), 
  (316318079,117394286334679,0), (317384039,1171364044204,0), (317837639,17601790181329,0), (321489000,87401622308708,0), (321493439,175545358588954,0), (322146720,111229177535183,0), 
  (323305319,133982720421904,0), (323777520,183999040576058,1), (324188039,9420950389204,1), (329504519,120325071917404,0), (334378800,108071419206458,1), (336095039,23857726492954,0), 
  (338503439,196169324451454,1), (342135479,159283852553179,1), (342883800,128695385068958,1), (343836479,161346249139429,1), (345890520,237621351818558,0), (346074239,147120295797829,0), 
  (346857239,201004498670329,0), (347775239,149182692384079,1), (347986800,141069764586458,0), (348481080,181793040079358,0), (349362720,177225868295183,0), (353105039,44481692355454,0), 
  (353558639,60912118492579,0), (356491800,161693730448958,0), (357214439,218855686900204,0), (358421519,155385813883654,1), (358843079,168954200990929,1), (360846479,181970215001929,1), 
  (369049079,181328580508429,1), (369232319,189667428250654,1), (370568639,81536084355079,1), (370594080,235415351321858,0), (375921000,219395003828708,1), (375961680,227257427047358,1), 
  (376036319,197917014595654,0), (377856479,202594180864429,0), (379099080,17832511472483,0), (381795120,144708748785308,1), (382578239,6108021269704,1), (383155920,5084499896183,0), 
  (384430439,13647226568329,1), (386898120,157083128302808,1), (387125039,85729624080454,0), (387760079,204014942957179,0), (388826039,87792020666704,0), (389529000,14186543496833,1), 
  (391326120,114885839419058,0), (392931000,22436129841833,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 798224708915981, [
  (4558799,56999977539178,0), (6697080,78277416026156,0), (13540079,843763027261828,0), (37217999,579198793177678,1), (52867080,1095333561131156,1), (57302759,889281102013978,1), 
  (65794799,2108053382564803,1), (73557720,358378371060056,1), (81103799,1012920795266053,0), (83485080,1002525714749906,0), (122472000,426993323390981,0), (146435159,1421173181607853,1), 
  (152681879,1371324074024578,1), (156968280,1208559133716281,1), (167038200,244264985849231,1), (187586280,1115751287335031,0), (208617120,1997571177811556,1), (218204280,1022943440953781,1), 
  (239235120,1904763331430306,1), (248822280,930135594572531,0), (258484079,472531641736828,0), (264811799,734497256122303,0), (269853120,1811955485049056,1), (275153879,1185708381262078,0), 
  (281578680,293179140313406,1), (300471120,1719147638667806,1), (302246759,518049716488978,1), (326047799,641689409741053,1), (327408480,1835321456277656,1), (330143159,1142749642464103,0), 
  (330324599,812161218998803,1), (335029079,1428452459463703,0), (342814680,107563447550906,1), (345452159,47617055165353,0), (358026480,1742513609896406,0), (361707120,1533531945905306,1), 
  (373432680,14755601169656,1), (387283799,548881563359803,0), (391379159,1049941796082853,0), (404050680,2065809006195281,0), (419262480,1556897917133906,1), (434668680,1973001159814031,1), 
  (435349080,922828818095531,1), (449880480,1464090070752656,0), (452116199,1866252114231178,1), (452796599,626545526236303,1), (514032599,533737679855053,1), (518737079,1150028920319953,1), 
  (634609080,1475845731294281,1), (635824199,1587828575087428,0), (677134199,1967604175041178,1), (685917720,646082694841931,0), (687544200,810392848774856,0), (697060199,1495020728706178,0), 
  (702445079,871605381176203,1), (704214000,807505493554106,1), (716535720,553274848460681,0), (718162200,717585002393606,0), (734832000,714697647172856,0), (747153720,460467002079431,1), 
  (758296199,1402212882324928,0), (765450000,621889800791606,0), (774285599,1211234958438178,0), (777771720,367659155698181,1), (779398200,531969309631106,1), (796068000,529081954410356,0), 
  (799946280,1403455611116906,1), (810016200,439161463249856,0), (826686000,436274108029106,1), (857304000,343466261647856,0), (861182280,1217839918354406,0), (880768199,1216597189562428,0), 
  (882213120,2099659808830931,1), (899297759,685103839975228,1), (912831120,2006851962449681,0), (940448999,282213684757678,1), (960533759,592295993593978,1), (970386480,2030217933678281,1), 
  (985792680,302459924951531,0), (1001684999,189405838376428,1), (1004685120,1728428423305931,1), (1021769759,499488147212728,1), (1045570799,623127840464803,1), (1062920999,96597991995178,1), 
  (1077646680,24036385807781,1), (1083005759,406680300831478,1), (1092858480,1658986548153281,0), (1106806799,530319994083553,0), (1123476480,1566178701772031,0), (1124156999,3790145613928,1), 
  (1200701999,959710963340803,1), (1205477759,221064608068978,1), (1229278799,344704301321053,0), (1267659720,1026594865005056,0), (1290514799,251896454939803,0), (1309919159,1801685351770978,1), 
  (1316165879,1751836244187703,0), (1347192000,1002401970954731,1), (1367059799,1207817272666678,1), (1377810000,909594124573481,1), (1399816080,143242908493031,0), (1412306280,1691159934898781,1), 
  (1416583199,1476459159429928,1), (1421968079,853043811899953,1), (1439046000,723978431810981,1), (1442924280,1598352088517531,1), (1473542280,1505544242136281,0), (1483204079,760235965518703,1), 
  (1491670080,2008680620756156,0), (1493627159,1523261812627228,1), (1494573120,243502881205931,0), (1544440079,667428119137453,1), (1555809120,57887188443431,1), (1568458080,789067668073031,1), 
  (1583524080,1730257081612406,1), (1600291199,1198035620286178,0), (1605676079,574620272756203,0), (1613364480,81253159672031,1), (1616280599,1007057696399428,1), (1628770680,497356402352156,0), 
  (1629694080,603451975310531,0), (1641601199,1577811220239928,1), (1660312080,510644128929281,1), (1666912079,481812426374953,1), (1678281120,1830517054325306,1), (1683581879,1194989165900203,0), 
  (1690930080,417836282548031,1), (1705218480,1946690871935156,1), (1721548080,325028436166781,1), (1728148079,389004579993703,0), (1735836480,1853883025553906,0), (1738072199,2061148591631803,0), 
  (1738752599,821442003636928,1), (1743457079,1437733244101828,0), (1764073199,1392195527477428,1), (1766454480,1761075179172656,0), (1783999199,919612081142428,0), (1799988599,728634157255678,0), 
  (1825309199,1299387681096178,1), (1861224599,635826310874428,0), (1865929079,1252117551339328,0), (1886545199,1206579834714928,1), (1901854199,111447247416178,0), (1922460599,543018464493178,1), 
  (1928934000,1382914141117856,0), (1947781199,1113771988333678,0), (1963090199,18639401034928,0), (1983016199,1689917206106803,0), (2020788000,1104490601974106,1), (2044252199,1597109359725553,0), 
  (2055284280,1886056412299406,1), (2112642000,826067062830356,1), (2134648080,59715846749906,1), (2146798199,1884077113298053,0), (2165266080,2110769251775531,1), (2166724199,1411493666963053,0), 
  (2180818080,1076771991854906,1), (2195884080,2017961405394281,1), (2208034199,1791269266916803,1), (2211436080,983964145473656,0), (2226404999,477110162158303,1), (2226502080,1925153559013031,0), 
  (2232126720,247008955402556,1), (2242054080,891156299092406,0), (2246489759,787192470994603,1), (2256342480,276149637072656,0), (2274386159,1411892396969728,1), (2294989200,225703416572981,1), 
  (2303290080,705540606329906,1), (2307725759,694384624613353,1), (2325607200,132895570191731,1), (2331526799,818024317865428,0), (2348876999,291494469395803,0), (2354598720,2019638821284431,0), 
  (2364526080,519924913567406,0), (2403104879,1176427596623953,1), (2417461200,1998333282454856,0), (2464340879,1083619750242703,1), (2491433759,415961085469603,1), (2519330159,1040661011444728,0), 
  (2532001680,2047247436919031,0), (2576470799,446792932340428,0), (2580747599,617264741598178,1), (2623855680,1768823897775281,1), (2633148000,1392194925755981,0), (2637706799,353985085959178,1), 
  (2648048879,805196211098953,1), (2654473680,1676016051394031,0), (2685772080,533035863294281,0), (2694384000,1206579232993481,0), (2707924079,1047940289300578,1), (2718347159,1810966136409103,1), 
  (2724593879,1761117028825828,1), (2764455599,338841202454428,1), (2769160079,955132442919328,1), (2777626080,254612324150531,1), (2779583159,1718158290027853,0), (2785829879,1668309182444578,0), 
  (2808244080,161804477769281,1), (2825691599,246033356073178,1), (2838862080,68996631388031,1), (2840819159,1625350443646603,1), (2846113200,699023433117356,1), (2854414080,1178860622874281,0), 
  (2866321199,1865515544021803,1), (2886247199,1392932097686803,1), (2891632079,769516750156828,1), (2900098080,2027242190032406,1), (2902055159,1532542597265353,0), (2908301879,1482693489682078,0), 
  (2927557199,1772707697640553,0), (2936340720,256289740040681,0), (2937967200,420599893973606,0), (2947483199,1300124251305553,0), (2969537879,1389885643300828,1), (2988793199,1679899851259303,1), 
  (2999203200,234984201211106,1), (3008719199,1207316404924303,1), (3024028199,112183817625553,1), (3024708599,1016338481037553,1), (3028194720,2121727452303806,0), (3050369280,1013662656315656,1), 
  (3058812720,2028919605922556,1), (3069955199,1114508558543053,1), (3080987280,920854809934406,0), (3111265199,1494284158496803,1), (3142223280,735239117171906,0), (3159573480,1826040671639531,1), 
  (3173521799,613847055826678,1), (3174979680,98282662912781,0), (3190871999,87317207357053,1), (3208416599,737914941893803,1), (3220809480,1640424978877031,0), (3224490120,1431443314885931,1), 
  (3233737199,1308668465734303,1), (3236215680,2056528221557156,0), (3252107999,2138370612382678,1), (3266833680,1963720375175906,0), (3282045480,1454809286114531,1), (3285726120,1245827622123431,0), 
  (3295993799,428231363064178,1), (3310282199,120728032054303,0), (3328750080,727932340694906,1), (3343281480,1269193593352031,0), (3373899480,1176385746970781,0), (3374579999,1952754919620178,1), 
  (3394664759,118975977049603,0), (3418465799,242615670301678,0), (3451124999,764814485940178,1), (3451222080,356700955169906,0), (3466774080,1466564946656156,0), (3471209759,1074896794776478,0), 
  (3481840080,263893108788656,0), (3497392080,1373757100274906,0), (3505352879,1649747613168328,0), (3512360999,672006639558928,0), (3517136759,2077221535693978,1), (3518082720,636801910203806,0), 
  (3519709200,801112064136731,1), (3536379000,798224708915981,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (13540079,1957033446455588,0), (13948319,69198107265788,0), (16767119,1939084703593538,1), (42259439,1728417766963388,0), (48745919,1270455730331288,0), (73143119,747314104824788,0), 
  (75184319,2027443665910163,0), (108115679,526967653549838,1), (108621119,1660661164449788,0), (134379119,561698412062288,0), (136012079,1585802060930588,1), (136420319,1841827973147663,0), 
  (138733679,434159807168588,1), (140502719,114364592504663,0), (140599919,992032191187538,1), (164731439,1357186381438388,0), (164997119,468890565681038,1), (170174639,1197763125321263,0), 
  (171120719,21556746123413,1), (171217919,899224344806288,1), (195615119,376082719299788,0), (197656319,1656212280385163,0), (200475119,1382237625306038,1), (226233119,283274872918538,1), 
  (228274319,1563404434003913,0), (230587679,155736268024838,0), (231410639,1012147432558763,1), (232356719,1979802304767788,1), (659239679,1000287670094213,0), (685503119,1035018428606663,0), 
  (690680639,1763890988246888,1), (691723919,1465352207731913,1), (716121119,942210582225413,0), (717754079,1966314231093713,1), (718162319,78478891903913,1), (721298639,1671083141865638,1), 
  (746473439,1737698551601513,1), (746739119,849402735844163,1), (748372079,1873506384712463,0), (748780319,2129532296929538,1), (751093679,721864130950463,1), (751599119,1855557641850413,0), 
  (751916639,1578275295484388,0), (752959919,1279736514969413,1), (778990079,1780698538331213,0), (782217119,1762749795469163,0), (782534639,1485467449103138,0), (783480719,309261069905288,0), 
  (783577919,1186928668588163,0), (807975119,663787043081663,0), (809608079,1687890691949963,1), (810016319,1943916604167038,1), (812329679,536248438187963,1), (812835119,1669941949087913,0), 
  (814098719,216453223524038,1), (838327439,1459275012457763,1), (840226079,1595082845568713,1), (840634319,1851108757785788,0), (843453119,1577134102706663,0), (843770639,1299851756340638,1), 
  (844716719,123645377142788,1), (868945439,1366467166076513,1), (869211119,478171350319163,1), (870844079,1502274999187463,1), (875334719,30837530761538,0), (1302723119,185016406987913,0), 
  (1328215439,2118210721764638,1), (1332835679,1102376301113588,0), (1334701919,1660248685132538,1), (1359099119,1137107059626038,1), (1360732079,17349457087463,1), (1361140319,273375369304538,0), 
  (1364276639,1865979619266263,0), (1391350079,2068402862113088,1), (1394577119,2050454119251038,1), (1394894639,1773171772885013,0), (1395937919,1474632992370038,1), (1420069439,1839787182620888,1), 
  (1425195119,1957646272869788,0), (1426458719,504157547305913,1), (1426555919,1381825145988788,0), (1452586079,1882787169350588,1), (1455813119,1864838426488538,1), (1457173919,1289017299607538,1), 
  (1483612319,2046005235186413,1), (1486748639,1494748233741263,1), (1487694719,318541854543413,0), (1487791919,1196209453226288,0), (1514230319,1953197388805163,0), (1516543679,545529222826088,0), 
  (1517049119,1679222733726038,0), (1942474079,397861627250588,1), (1945701119,379912884388538,1), (1971459119,1424811383407913,0), (1976636639,9822691641263,0), (2002077119,1332003537026663,0), 
  (2004118319,468271846705163,1), (2032429439,2127491506402763,0), (2034328079,119438088106838,0), (2037049679,1111657085751713,1), (2037872639,1968068250285638,0), (2038818719,791861871087788,0), 
  (2038915919,1669529469770663,1), (2063047439,2034683660021513,0), (2067667679,1018849239370463,0), (2068173119,8681498863538,0), (2069436719,699054024706538,1), (2093665439,1941875813640263,0), 
  (2093931119,1053579997882913,1), (2095972319,189848307561413,0), (2098791119,2059734903889163,0), (2100054719,606246178325288,1), (2124283439,1849067967259013,1), (2124549119,960772151501663,1), 
  (2126182079,1984875800369963,1), (2126590319,97040461180163,0), (2128903679,833233546607963,0), (2130769919,1391105930626913,1), (2157208319,4232614798913,1), (2159521679,740425700226713,1), 
  (2160027119,1874119211126663,1), (2160344639,1596836864760638,1), (2588679119,574809361789163,1), (2614171439,364142425159013,0), (2646688079,407142411888713,1), (2647096319,663168324105788,1), 
  (2675673119,1434092168046038,0), (2681796719,986758348488413,1), (2681893919,1864425947171288,1), (2707924079,221526719126213,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [4179, 4305, 5175, 13043, 15045, 22575, 23205, 33369, 33525, 41475, 41979, 42105, 42819, 43365, 43395, 50843, 50925, 52523, 52815, 52845, 60375, 61005, 61875, 69825, 70455, 71169, 71423, 71715, 203469, 211575, 213173, 213495, 221025, 221529, 221655, 222623, 230393, 230475, 230979, 231105]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,0,81),(18,0,30),(8,0,16),(16,0,8),(19,0,3),(13,0,2),(3,0,43),(4,0,47),(9,0,6),(10,0,6),(20,0,3),(21,0,3),(11,0,13),(12,0,20),(17,0,1),(22,0,10),(23,0,3),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,63,62),(18,50,73),(8,77,94),(16,206,214),(19,45,47),(14,0,3),(3,128,173),(4,128,176),(9,148,156),(10,134,141),(20,146,149),(21,125,127),(11,81,97),(12,168,186),(17,79,83),(22,216,222),(23,228,229),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(7,23,85),(18,202,22),(8,249,21),(16,131,140),(19,28,31),(14,17,27),(3,170,11),(4,85,143),(9,8,15),(10,36,42),(20,70,73),(21,1,4),(11,193,218),(12,84,106),(17,126,129),(22,144,155),(23,101,103),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,73,95),(18,118,186),(8,119,181),(16,106,123),(19,172,176),(15,0,8),(5,0,32),(6,0,34),(9,173,189),(10,73,88),(20,6,13),(21,13,19),(11,198,3),(12,172,227),(17,150,158),(22,49,80),(23,163,167),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,102,95),(18,74,159),(8,63,114),(16,118,136),(19,69,79),(14,18,42),(3,91,39),(4,126,79),(9,20,44),(10,188,210),(20,184,193),(21,36,44),(11,61,125),(12,203,21),(17,75,91),(22,24,58),(23,181,183),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,39,27),(18,189,104),(8,167,22),(16,211,238),(19,4,13),(14,8,40),(3,158,189),(4,30,52),(9,122,160),(10,189,224),(20,118,125),(21,76,90),(11,254,96),(12,74,158),(17,136,153),(22,182,230),(23,114,122),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,31,37),(18,193,112),(8,113,220),(16,190,223),(19,203,212),(14,135,14),(3,171,204),(4,53,80),(9,70,97),(10,113,149),(20,163,180),(21,129,137),(11,134,229),(12,149,244),(17,41,54),(22,210,257),(23,233,241),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,44,37),(18,25,194),(8,147,45),(16,217,4),(19,162,179),(13,29,44),(3,181,109),(4,55,192),(9,239,33),(10,162,207),(20,5,23),(21,89,100),(11,10,160),(12,248,137),(17,19,43),(22,162,226),(23,168,176),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,73,95),(18,2,186),(8,54,185),(16,116,160),(19,6,21),(14,76,114),(3,129,59),(4,167,103),(9,153,198),(10,139,182),(20,86,98),(21,7,26),(11,29,169),(12,52,184),(17,184,210),(22,259,79),(23,109,116),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(7,105,100),(18,127,134),(8,216,124),(16,195,249),(19,174,191),(14,148,51),(3,207,5),(4,151,163),(9,45,102),(10,177,231),(20,126,141),(21,80,98),(11,54,226),(12,49,212),(17,84,116),(22,177,2),(23,121,135),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,39,27),(18,94,104),(8,68,2),(16,229,29),(19,66,90),(13,45,12),(3,83,104),(4,45,68),(9,104,168),(10,211,19),(20,28,49),(21,10,31),(11,113,33),(12,205,133),(17,165,198),(22,245,90),(23,11,21),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,96,4),(18,132,144),(8,156,78),(16,172,234),(19,105,131),(14,113,26),(3,4,25),(4,175,196),(9,244,50),(10,95,157),(20,182,210),(21,132,149),(11,189,115),(12,125,54),(17,250,23),(22,202,33),(23,239,248),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,29,72),(18,103,115),(8,170,91),(16,212,11),(19,230,256),(13,51,23),(3,99,124),(4,10,39),(9,203,3),(10,24,84),(20,11,33),(21,92,104),(11,41,221),(12,235,163),(17,127,155),(22,27,122),(23,171,178),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,80,27),(18,148,166),(8,65,251),(16,129,205),(19,227,255),(14,72,127),(3,23,51),(4,23,49),(9,141,201),(10,195,7),(20,40,64),(21,240,251),(11,217,142),(12,46,219),(17,62,87),(22,252,97),(23,222,231),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(7,51,104),(18,84,105),(8,110,53),(16,101,153),(19,49,71),(14,77,134),(3,50,81),(4,8,40),(9,166,216),(10,31,96),(20,213,231),(21,43,75),(11,151,77),(12,176,108),(17,141,168),(22,148,237),(23,184,194),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(7,1,40),(18,195,45),(8,210,160),(16,78,144),(19,220,248),(15,44,18),(5,19,46),(6,9,37),(9,12,84),(10,32,106),(20,34,58),(21,24,42),(11,59,17),(12,131,95),(17,61,94),(22,34,147),(23,174,180),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,87,37),(18,198,48),(8,237,189),(16,183,3),(19,242,7),(14,65,133),(3,123,24),(4,114,9),(9,2,76),(10,33,107),(20,130,153),(21,84,103),(11,87,40),(12,37,241),(17,195,228),(22,46,159),(23,123,139),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,86,32),(18,207,64),(8,155,115),(16,33,107),(19,56,84),(15,2,28),(5,42,21),(6,7,39),(9,209,30),(10,172,249),(20,256,25),(21,165,190),(11,173,138),(12,181,152),(17,229,14),(22,111,217),(23,234,247),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,63,62),(18,4,73),(8,77,56),(16,126,214),(19,57,85),(14,138,57),(3,142,69),(4,190,106),(9,95,177),(10,61,135),(20,45,76),(21,241,254),(11,243,207),(12,34,251),(17,164,204),(22,129,235),(23,225,237),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(7,36,40),(18,165,9),(8,136,100),(16,92,163),(19,136,158),(14,142,69),(3,177,96),(4,174,91),(9,123,195),(10,155,229),(20,216,242),(21,48,82),(11,176,146),(12,164,134),(17,247,28),(22,11,133),(23,188,200),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,70,72),(18,65,177),(8,6,4),(16,175,10),(19,70,96),(14,130,67),(3,38,36),(4,75,73),(9,217,51),(10,156,239),(20,137,168),(21,87,113),(11,110,108),(12,25,22),(17,45,82),(22,175,42),(23,127,142),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,61,81),(18,72,183),(8,204,205),(16,151,246),(19,258,32),(14,100,35),(3,46,49),(4,88,95),(9,172,250),(10,76,164),(20,200,232),(21,135,161),(11,249,253),(12,107,109),(17,208,248),(22,197,74),(23,244,1),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(7,21,104),(18,16,129),(8,101,103),(16,98,189),(19,244,14),(14,124,64),(3,88,102),(4,50,65),(9,34,121),(10,237,69),(20,101,122),(21,17,41),(11,112,120),(12,16,24),(17,242,32),(22,127,251),(23,115,137),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,52,4),(18,141,80),(8,26,57),(16,168,14),(19,153,184),(14,47,146),(3,164,48),(4,32,120),(9,183,26),(10,20,114),(20,142,185),(21,91,121),(11,141,180),(12,9,53),(17,148,203),(22,38,190),(23,129,146),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,46,15),(18,149,93),(8,225,14),(16,145,250),(19,89,118),(14,20,112),(3,172,68),(4,56,154),(9,132,225),(10,193,35),(20,211,244),(21,138,171),(11,24,67),(12,99,136),(17,53,103),(22,67,219),(23,245,7),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,78,81),(18,114,59),(8,240,29),(16,185,27),(19,216,251),(13,18,52),(3,58,165),(4,90,206),(9,85,188),(10,126,226),(20,32,69),(21,95,130),(11,127,172),(12,200,249),(17,188,233),(22,151,37),(23,177,187),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(7,51,104),(18,153,105),(8,203,1),(16,19,120),(19,213,243),(15,47,31),(5,1,29),(6,40,16),(9,137,230),(10,154,1),(20,15,46),(21,170,207),(11,228,21),(12,162,201),(17,189,236),(22,106,247),(23,240,257),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,31,37),(18,160,112),(8,113,163),(16,114,223),(19,214,245),(14,118,73),(3,191,94),(4,104,5),(9,22,126),(10,37,143),(20,63,92),(21,244,9),(11,42,95),(12,7,61),(17,118,167),(22,123,9),(23,227,246),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,41,91),(18,91,99),(8,9,86),(16,89,119),(19,38,143),(13,34,27),(3,138,155),(4,134,152),(9,56,83),(10,251,23),(20,115,218),(21,128,225),(11,20,109),(12,59,142),(17,121,8),(22,113,23),(23,203,255),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,101,53),(18,191,36),(8,60,183),(16,71,110),(19,48,151),(14,9,2),(3,169,60),(4,36,122),(9,114,163),(10,9,41),(20,4,99),(21,122,223),(11,62,187),(12,102,221),(17,192,80),(22,134,63),(23,157,205),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,98,48),(18,199,51),(8,247,108),(16,176,224),(19,116,215),(15,40,37),(5,2,30),(6,41,18),(9,66,109),(10,138,181),(20,106,212),(21,206,37),(11,157,30),(12,255,130),(17,226,123),(22,185,128),(23,17,74),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(7,47,57),(18,156,204),(8,229,96),(16,239,24),(19,190,24),(14,88,87),(3,12,131),(4,92,1),(9,226,18),(10,123,168),(20,79,160),(21,94,194),(11,159,31),(12,232,115),(17,241,139),(22,103,32),(23,230,31),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,84,91),(18,58,161),(8,75,248),(16,64,117),(19,135,222),(14,82,85),(3,84,74),(4,202,182),(9,72,134),(10,124,179),(20,10,109),(21,124,232),(11,93,1),(12,91,253),(17,42,200),(22,250,208),(23,160,211),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,14,15),(18,18,121),(8,191,97),(16,102,148),(19,18,139),(13,24,26),(3,175,168),(4,86,82),(9,138,191),(10,163,215),(20,138,1),(21,52,163),(11,155,60),(12,1,165),(17,117,17),(22,71,22),(23,56,104),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(7,75,100),(18,62,172),(8,38,195),(16,43,104),(19,64,173),(14,52,56),(3,93,86),(4,15,2),(9,21,77),(10,40,102),(20,67,148),(21,175,14),(11,224,140),(12,169,88),(17,205,101),(22,18,234),(23,29,83),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(7,82,85),(18,67,180),(8,18,176),(16,169,230),(19,194,40),(15,7,10),(5,34,35),(6,26,27),(9,24,81),(10,5,60),(20,112,221),(21,210,46),(11,181,99),(12,239,156),(17,74,234),(22,55,8),(23,19,77),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,86,32),(18,125,64),(8,71,30),(16,216,21),(19,189,35),(15,22,26),(5,41,10),(6,21,43),(9,46,112),(10,240,51),(20,140,9),(21,71,182),(11,98,44),(12,174,123),(17,12,171),(22,118,96),(23,212,12),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,65,27),(18,130,70),(8,92,52),(16,54,122),(19,204,58),(14,149,12),(3,3,85),(4,158,37),(9,37,106),(10,242,53),(20,19,116),(21,126,238),(11,121,71),(12,83,30),(17,146,52),(22,125,105),(23,164,216),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,101,53),(18,97,36),(8,217,158),(16,93,156),(19,102,210),(13,46,54),(3,92,184),(4,51,137),(9,92,169),(10,25,93),(20,143,17),(21,55,173),(11,179,128),(12,243,191),(17,224,131),(22,194,174),(23,59,108),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,58,37),(18,136,76),(8,55,8),(16,35,108),(19,148,249),(14,115,140),(3,9,103),(4,178,66),(9,237,52),(10,166,232),(20,74,161),(21,178,22),(11,5,204),(12,160,117),(17,51,214),(22,153,130),(23,35,88),(24,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [231819, 231975, 232073, 232395, 240429, 241425, 241523, 241815, 241845, 249375, 249879, 250005, 250719, 250875, 251265, 258743, 259329, 259455, 260325, 260423, 260715, 268193, 268275, 268779, 270165, 402075, 409943, 411369, 411945, 419475, 419979, 420105, 421073, 429429, 430425, 430523, 430845, 438293, 439875, 440265]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(7,90,100),(18,107,47),(8,62,24),(16,72,135),(19,11,138),(13,53,1),(3,108,205),(4,17,115),(9,193,7),(10,91,165),(20,128,253),(21,133,243),(11,104,64),(12,18,226),(17,181,86),(22,225,204),(23,213,13),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(7,17,57),(18,82,31),(8,215,161),(16,237,47),(19,137,229),(14,143,10),(3,53,151),(4,130,31),(9,103,176),(10,67,140),(20,223,82),(21,56,174),(11,123,78),(12,78,31),(17,89,256),(22,77,53),(23,153,206),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(7,64,20),(18,143,86),(8,35,243),(16,157,236),(19,8,132),(15,30,41),(5,13,38),(6,20,46),(9,240,59),(10,121,186),(20,117,233),(21,213,53),(11,205,168),(12,228,182),(17,185,92),(22,178,161),(23,23,82),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,11,32),(18,88,37),(8,19,223),(16,227,34),(19,91,196),(14,78,93),(3,61,159),(4,14,118),(9,158,218),(10,104,178),(20,89,190),(21,97,212),(11,211,170),(12,207,166),(17,201,106),(22,98,72),(23,236,46),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,84,91),(18,175,161),(8,238,228),(16,86,167),(19,185,37),(13,17,30),(3,7,201),(4,6,199),(9,58,142),(10,146,227),(20,150,26),(21,58,180),(11,202,194),(12,233,225),(17,70,239),(22,64,60),(23,62,112),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,102,95),(18,163,159),(8,236,232),(16,231,53),(19,206,65),(14,58,90),(3,179,166),(4,89,81),(9,67,150),(10,184,17),(20,230,90),(21,59,181),(11,152,147),(12,68,65),(17,197,109),(22,198,195),(23,155,214),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(7,47,57),(18,210,204),(8,51,48),(16,149,243),(19,93,207),(15,3,14),(5,43,40),(6,10,5),(9,205,32),(10,236,65),(20,120,245),(21,216,61),(11,238,230),(12,216,211),(17,33,207),(22,51,45),(23,26,86),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,26,91),(18,6,214),(8,231,226),(16,1,82),(19,94,208),(14,139,15),(3,153,140),(4,194,179),(9,90,179),(10,130,208),(20,164,38),(21,18,139),(11,53,49),(12,71,70),(17,222,137),(22,70,66),(23,14,76),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(7,97,66),(18,168,162),(8,36,31),(16,221,41),(19,170,15),(14,144,24),(3,186,176),(4,177,166),(9,115,199),(10,221,45),(20,93,205),(21,99,218),(11,240,236),(12,196,192),(17,48,217),(22,218,215),(23,238,47),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(7,34,100),(18,69,109),(8,133,162),(16,40,132),(19,106,219),(14,131,23),(3,44,119),(4,77,142),(9,212,54),(10,222,62),(20,31,131),(21,131,246),(11,177,200),(12,63,86),(17,100,21),(22,121,136),(23,169,226),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,65,27),(18,35,70),(8,7,34),(16,79,174),(19,257,128),(13,40,55),(3,132,2),(4,172,43),(9,17,113),(10,11,103),(20,154,37),(21,60,186),(11,234,9),(12,222,257),(17,177,97),(22,189,203),(23,66,117),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,24,4),(18,75,117),(8,83,109),(16,25,121),(19,43,163),(14,101,153),(3,56,130),(4,94,169),(9,167,252),(10,147,241),(20,84,194),(21,183,33),(11,57,94),(12,138,167),(17,2,180),(22,145,163),(23,41,93),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,56,72),(18,40,77),(8,95,127),(16,55,147),(19,180,36),(13,48,6),(3,143,26),(4,138,19),(9,117,211),(10,75,173),(20,139,21),(21,136,250),(11,166,195),(12,252,36),(17,138,57),(22,221,240),(23,217,24),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,86,32),(18,20,64),(8,5,39),(16,225,61),(19,26,152),(14,125,19),(3,95,182),(4,57,133),(9,25,125),(10,48,148),(20,238,96),(21,62,187),(11,178,213),(12,55,87),(17,47,221),(22,69,95),(23,158,218),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,6,27),(18,83,128),(8,250,32),(16,248,88),(19,177,34),(14,53,96),(3,73,156),(4,149,34),(9,53,155),(10,250,86),(20,172,48),(21,20,143),(11,84,117),(12,60,92),(17,68,249),(22,193,213),(23,16,80),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(7,36,40),(18,139,9),(8,128,206),(16,196,39),(19,169,25),(15,42,5),(5,31,22),(6,44,29),(9,186,39),(10,81,190),(20,162,42),(21,79,201),(11,183,250),(12,143,204),(17,67,253),(22,232,3),(23,221,30),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,49,62),(18,110,190),(8,27,81),(16,74,182),(19,88,205),(13,8,33),(3,52,13),(4,127,99),(9,233,87),(10,128,233),(20,166,47),(21,65,192),(11,7,83),(12,208,33),(17,30,213),(22,57,100),(23,69,124),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,3,45),(18,151,26),(8,102,177),(16,17,124),(19,129,239),(14,21,83),(3,180,139),(4,59,27),(9,124,228),(10,12,116),(20,87,206),(21,184,38),(11,91,162),(12,127,194),(17,110,38),(22,5,48),(23,44,95),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(7,68,66),(18,98,188),(8,25,85),(16,219,69),(19,108,223),(14,43,98),(3,10,199),(4,11,197),(9,241,93),(10,170,21),(20,246,103),(21,67,193),(11,201,25),(12,45,116),(17,151,73),(22,192,229),(23,162,224),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,11,32),(18,158,37),(8,82,157),(16,138,2),(19,252,120),(15,48,21),(5,4,49),(6,42,36),(9,130,234),(10,217,74),(20,129,12),(21,220,83),(11,38,116),(12,193,17),(17,243,169),(22,40,88),(23,36,92),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,93,62),(18,164,44),(8,20,79),(16,242,95),(19,253,122),(14,119,29),(3,200,174),(4,109,83),(9,13,129),(10,109,218),(20,183,62),(21,23,151),(11,107,186),(12,47,120),(17,174,104),(22,62,108),(23,18,84),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(7,16,76),(18,208,135),(8,148,15),(16,184,48),(19,238,115),(15,9,35),(5,11,24),(6,28,47),(9,149,10),(10,201,66),(20,171,55),(21,81,209),(11,210,65),(12,132,236),(17,173,108),(22,109,160),(23,223,39),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,99,72),(18,213,142),(8,175,40),(16,30,143),(19,1,142),(14,109,32),(3,87,137),(4,203,44),(9,139,1),(10,202,68),(20,43,152),(21,134,253),(11,231,89),(12,39,140),(17,56,246),(22,115,172),(23,175,235),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(7,34,100),(18,184,109),(8,43,140),(16,67,194),(19,167,30),(13,36,4),(3,178,32),(4,87,157),(9,197,64),(10,248,111),(20,175,60),(21,73,200),(11,37,153),(12,197,67),(17,134,64),(22,181,239),(23,70,130),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,25),(7,75,100),(18,21,172),(8,38,139),(16,235,104),(19,77,201),(14,37,105),(3,116,192),(4,71,140),(9,229,96),(10,228,94),(20,192,75),(21,25,154),(11,136,256),(12,35,147),(17,27,215),(22,187,243),(23,20,90),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,29,4),(7,12,9),(18,155,138),(8,59,221),(16,113,165),(19,2,197),(14,4,104),(3,16,206),(4,16,205),(9,174,221),(10,158,204),(20,88,24),(21,101,29),(11,126,32),(12,126,40),(17,194,220),(22,19,110),(23,189,45),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(7,64,20),(18,57,86),(8,199,129),(16,84,141),(19,149,82),(15,46,39),(5,12,28),(6,33,49),(9,74,144),(10,185,2),(20,29,219),(21,114,40),(11,129,73),(12,218,159),(17,219,252),(22,186,29),(23,258,96),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,69,91),(18,32,66),(8,182,118),(16,208,13),(19,228,175),(13,31,16),(3,198,62),(4,64,124),(9,220,38),(10,38,110),(20,18,202),(21,176,109),(11,145,90),(12,72,8),(17,135,166),(22,47,152),(23,259,97),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(7,94,20),(18,12,56),(8,123,74),(16,96,159),(19,44,231),(14,5,123),(3,145,21),(4,61,131),(9,184,249),(10,49,120),(20,214,135),(21,141,77),(11,246,190),(12,2,199),(17,149,186),(22,171,4),(23,25,119),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,30,53),(18,133,209),(8,246,222),(16,179,6),(19,237,187),(14,150,120),(3,8,167),(4,160,111),(9,27,108),(10,50,131),(20,133,91),(21,168,106),(11,184,164),(12,113,94),(17,209,244),(22,68,183),(23,204,51),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,61,81),(18,100,183),(8,93,76),(16,222,36),(19,146,86),(13,47,39),(3,101,57),(4,58,4),(9,86,171),(10,92,175),(20,39,235),(21,105,39),(11,242,222),(12,29,5),(17,26,63),(22,143,256),(23,98,191),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,19,62),(18,140,8),(8,190,168),(16,155,244),(19,183,125),(14,117,94),(3,18,183),(4,184,135),(9,227,55),(10,230,55),(20,197,127),(21,224,156),(11,68,48),(12,190,175),(17,107,147),(22,99,212),(23,78,172),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,28,48),(18,145,19),(8,165,149),(16,31,109),(19,51,250),(15,32,25),(5,15,6),(6,22,14),(9,231,60),(10,183,15),(20,2,195),(21,249,195),(11,14,6),(12,10,250),(17,237,25),(22,131,242),(23,73,165),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,46,15),(18,178,93),(8,107,135),(16,218,44),(19,217,171),(13,19,14),(3,14,72),(4,13,70),(9,49,145),(10,209,44),(20,44,248),(21,107,47),(11,12,34),(12,14,41),(17,133,175),(22,1,150),(23,100,195),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(7,64,20),(18,167,86),(8,106,137),(16,94,193),(19,240,192),(14,60,50),(3,188,40),(4,96,161),(9,57,154),(10,4,90),(20,102,56),(21,108,49),(11,214,237),(12,100,121),(17,254,46),(22,146,28),(23,196,50),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,5,25),(7,7,85),(18,1,146),(8,187,218),(16,23,115),(19,141,81),(15,4,49),(5,44,8),(6,11,25),(9,196,35),(10,46,145),(20,8,208),(21,252,203),(11,46,75),(12,256,28),(17,90,140),(22,246,139),(23,75,170),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,59,95),(18,170,95),(8,166,198),(16,83,177),(19,202,154),(14,145,137),(3,195,47),(4,183,41),(9,107,202),(10,28,129),(20,226,157),(21,142,93),(11,50,79),(12,234,6),(17,105,154),(22,165,43),(23,33,133),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,11,32),(18,68,37),(8,11,61),(16,65,166),(19,130,75),(15,16,19),(5,3,39),(6,1,38),(9,213,65),(10,29,137),(20,50,254),(21,123,66),(11,219,19),(12,185,245),(17,24,72),(22,52,209),(23,8,110),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(7,47,57),(18,23,204),(8,132,207),(16,87,201),(19,67,9),(14,126,132),(3,106,54),(4,60,3),(9,16,128),(10,117,225),(20,110,71),(21,112,54),(11,241,52),(12,85,148),(17,102,156),(22,7,176),(23,199,54),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,71,53),(18,87,63),(8,125,202),(16,112,226),(19,209,165),(14,54,59),(3,79,33),(4,150,108),(9,47,159),(10,59,167),(20,68,16),(21,69,16),(11,148,209),(12,90,153),(17,130,183),(22,142,39),(23,67,161),(24,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [440295, 448329, 449325, 449745, 457905, 458873, 459165, 459195, 467355, 468069, 468225, 599529, 600525, 608475, 610073, 617925, 618555, 627293, 627879, 628719, 628973, 629265, 629295, 636743, 638169, 638325, 638715, 646193, 646275, 646905, 647775, 648165, 655643, 655725, 656229, 656355, 657069, 657645, 665805, 666519]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,43,32),(18,29,211),(8,188,10),(16,75,187),(19,19,224),(14,61,70),(3,110,66),(4,141,93),(9,69,178),(10,153,8),(20,237,173),(21,144,96),(11,80,149),(12,223,42),(17,212,6),(22,30,191),(23,37,138),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,8,91),(18,113,123),(8,154,12),(16,202,58),(19,126,80),(13,9,20),(3,63,100),(4,132,171),(9,224,88),(10,191,57),(20,61,14),(21,116,63),(11,76,174),(12,246,97),(17,81,145),(22,258,180),(23,105,207),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,33,95),(18,102,122),(8,152,17),(16,81,210),(19,150,99),(14,44,66),(3,20,70),(4,18,67),(9,232,94),(10,235,100),(20,114,81),(21,117,64),(11,11,122),(12,81,173),(17,211,13),(22,141,61),(23,201,61),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(7,25,66),(18,108,124),(8,214,64),(16,70,198),(19,103,59),(14,128,151),(3,27,78),(4,101,153),(9,28,151),(10,16,136),(20,241,189),(21,145,102),(11,102,215),(12,209,73),(17,60,119),(22,158,86),(23,40,140),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,52,4),(18,10,80),(8,26,150),(16,128,14),(19,232,198),(14,89,116),(3,107,31),(4,21,155),(9,73,207),(10,192,70),(20,224,174),(21,234,189),(11,182,70),(12,151,43),(17,16,78),(22,89,21),(23,87,182),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,59,95),(18,15,95),(8,3,134),(16,9,130),(19,113,73),(15,23,34),(5,37,20),(6,31,17),(9,78,210),(10,152,26),(20,30,243),(21,255,226),(11,131,22),(12,217,114),(17,152,218),(22,119,59),(23,81,179),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,39,27),(18,24,104),(8,167,66),(16,103,238),(19,114,74),(14,38,74),(3,121,64),(4,74,7),(9,219,101),(10,34,176),(20,78,36),(21,76,28),(11,199,96),(12,74,202),(17,77,153),(22,138,84),(23,71,173),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,32,22),(7,5,104),(18,182,42),(8,234,112),(16,62,203),(19,186,147),(14,45,81),(3,148,90),(4,63,208),(9,242,127),(10,133,14),(20,249,203),(21,150,110),(11,133,26),(12,198,98),(17,163,230),(22,20,223),(23,42,144),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,38,45),(18,89,200),(8,42,219),(16,125,16),(19,61,16),(14,6,49),(3,22,45),(4,188,209),(9,40,182),(10,58,199),(20,236,191),(21,236,196),(11,206,132),(12,139,76),(17,124,199),(22,205,173),(23,89,186),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,67,4),(18,52,179),(8,50,235),(16,152,50),(19,195,161),(13,10,28),(3,117,141),(4,24,54),(9,246,143),(10,243,132),(20,54,20),(21,188,148),(11,58,244),(12,254,177),(17,257,69),(22,31,248),(23,15,126),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(7,97,66),(18,38,162),(8,200,117),(16,68,220),(19,46,5),(14,30,75),(3,65,97),(4,139,170),(9,164,48),(10,214,108),(20,124,95),(21,120,85),(11,74,4),(12,58,231),(17,160,235),(22,137,104),(23,208,72),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,42,72),(18,27,196),(8,227,194),(16,90,161),(19,98,134),(13,25,50),(3,193,120),(4,100,33),(9,119,194),(10,39,118),(20,145,181),(21,146,177),(11,23,248),(12,77,48),(17,231,144),(22,214,199),(23,145,32),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(7,60,76),(18,11,192),(8,224,196),(16,233,51),(19,133,156),(14,79,1),(3,147,89),(4,187,121),(9,131,204),(10,83,161),(20,225,255),(21,147,179),(11,220,191),(12,150,124),(17,98,10),(22,101,87),(23,243,132),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,92,81),(18,137,152),(8,121,131),(16,45,127),(19,17,52),(14,152,86),(3,15,41),(4,162,186),(9,19,110),(10,122,203),(20,27,59),(21,217,245),(11,247,2),(12,145,154),(17,3,176),(22,6,12),(23,251,143),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,8,10),(7,89,76),(18,150,173),(8,58,69),(16,146,245),(19,92,127),(15,33,12),(5,17,25),(6,23,30),(9,222,62),(10,3,87),(20,123,147),(21,32,68),(11,86,100),(12,51,69),(17,44,216),(22,73,82),(23,111,252),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,74,15),(18,206,60),(8,142,197),(16,37,137),(19,101,144),(14,68,13),(3,135,55),(4,119,38),(9,236,82),(10,238,82),(20,35,72),(21,221,247),(11,18,72),(12,135,178),(17,111,35),(22,140,166),(23,254,147),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,65,27),(18,212,70),(8,92,143),(16,22,122),(19,39,76),(14,36,141),(3,149,71),(4,145,69),(9,185,31),(10,160,13),(20,85,113),(21,2,34),(11,161,208),(12,214,15),(17,15,196),(22,167,188),(23,118,9),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(7,77,57),(18,71,185),(8,138,239),(16,192,42),(19,164,200),(15,17,1),(5,5,7),(6,3,4),(9,206,68),(10,101,212),(20,167,217),(21,162,205),(11,28,114),(12,220,66),(17,76,9),(22,249,36),(23,52,192),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,92,81),(18,39,152),(8,33,105),(16,73,191),(19,83,123),(13,41,32),(3,146,163),(4,181,201),(9,0,118),(10,144,6),(20,169,220),(21,153,197),(11,106,196),(12,44,128),(17,39,223),(22,85,126),(23,149,48),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,80,27),(18,46,166),(8,122,230),(16,46,158),(19,254,33),(13,49,35),(3,157,185),(4,147,165),(9,99,215),(10,205,71),(20,151,201),(21,231,256),(11,35,130),(12,75,157),(17,251,182),(22,116,164),(23,53,193),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,55,48),(18,81,197),(8,89,192),(16,134,5),(19,246,27),(15,27,15),(5,27,33),(6,2,6),(9,152,9),(10,234,97),(20,132,177),(21,35,86),(11,137,232),(12,27,119),(17,255,187),(22,65,114),(23,113,6),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,35,81),(18,90,203),(8,28,104),(16,240,99),(19,247,29),(14,55,16),(3,82,115),(4,156,180),(9,41,162),(10,127,246),(20,188,234),(21,118,152),(11,203,51),(12,122,213),(17,191,114),(22,93,135),(23,102,249),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(7,106,57),(18,33,154),(8,73,171),(16,207,60),(19,63,100),(14,63,25),(3,118,136),(4,144,168),(9,61,180),(10,216,78),(20,108,134),(21,191,235),(11,143,239),(12,3,103),(17,11,202),(22,227,17),(23,79,220),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,59,95),(18,147,95),(8,159,44),(16,180,52),(19,233,20),(15,43,29),(5,36,9),(6,45,19),(9,173,42),(10,219,88),(20,178,227),(21,166,215),(11,55,185),(12,206,89),(17,190,122),(22,124,184),(23,57,197),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,63,62),(18,119,73),(8,144,37),(16,38,170),(19,78,121),(13,21,7),(3,80,202),(4,107,20),(9,63,192),(10,72,200),(20,155,215),(21,233,6),(11,69,197),(12,62,183),(17,99,40),(22,236,50),(23,58,198),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(7,94,20),(18,106,56),(8,49,178),(16,213,77),(19,188,221),(14,46,22),(3,28,144),(4,22,136),(9,223,100),(10,43,180),(20,257,41),(21,155,204),(11,82,216),(12,110,237),(17,7,206),(22,91,154),(23,250,148),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,14,15),(18,169,121),(8,46,172),(16,232,105),(19,72,117),(14,121,97),(3,1,126),(4,116,35),(9,251,133),(10,247,119),(20,198,247),(21,119,158),(11,235,119),(12,112,242),(17,37,227),(22,207,14),(23,106,256),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,43,32),(18,3,211),(8,184,88),(16,173,56),(19,62,110),(15,11,6),(5,16,14),(6,35,32),(9,135,14),(10,79,223),(20,187,240),(21,169,222),(11,88,252),(12,195,118),(17,36,232),(22,244,78),(23,60,202),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,4),(7,22,27),(18,7,5),(8,211,111),(16,18,154),(19,87,140),(14,110,102),(3,105,98),(4,207,204),(9,122,4),(10,80,224),(20,52,97),(21,227,5),(11,103,16),(12,105,12),(17,170,112),(22,254,94),(23,5,154),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,13,37),(18,13,14),(8,153,70),(16,7,139),(19,12,68),(14,91,84),(3,112,114),(4,26,29),(9,70,208),(10,10,149),(20,100,136),(21,8,57),(11,245,163),(12,179,104),(17,71,18),(22,25,117),(23,128,22),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,14,13),(7,77,57),(18,181,185),(8,67,244),(16,204,85),(19,259,53),(14,106,99),(3,150,160),(4,189,198),(9,190,75),(10,169,54),(20,7,53),(21,157,214),(11,105,27),(12,101,13),(17,113,59),(22,206,35),(23,253,150),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,16),(7,101,53),(18,28,36),(8,60,242),(16,228,110),(19,155,199),(14,39,31),(3,127,134),(4,76,84),(9,214,105),(10,105,252),(20,204,259),(21,122,167),(11,8,187),(12,102,23),(17,143,80),(22,83,170),(23,107,4),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(7,25,66),(18,78,124),(8,208,151),(16,162,66),(19,145,193),(15,36,38),(5,45,18),(6,24,48),(9,89,243),(10,197,98),(20,196,252),(21,172,229),(11,111,66),(12,187,141),(17,142,88),(22,120,220),(23,64,209),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,31),(7,2,62),(18,85,131),(8,233,179),(16,15,164),(19,166,211),(14,33,34),(3,19,113),(4,164,46),(9,80,235),(10,198,99),(20,65,104),(21,230,12),(11,135,92),(12,93,50),(17,20,225),(22,132,228),(23,10,159),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,41,91),(18,49,99),(8,80,47),(16,49,215),(19,60,112),(13,3,5),(3,111,208),(4,62,159),(9,147,43),(10,244,142),(20,199,258),(21,160,219),(11,192,154),(12,4,210),(17,96,49),(22,196,44),(23,152,55),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,99,72),(18,92,142),(8,175,126),(16,251,143),(19,97,157),(14,7,11),(3,29,125),(4,193,78),(9,29,187),(10,125,22),(20,105,144),(21,11,70),(11,15,225),(12,171,129),(17,179,132),(22,156,255),(23,131,28),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,19),(7,31,37),(18,54,112),(8,186,141),(16,26,186),(19,225,23),(13,11,13),(3,122,17),(4,28,123),(9,239,146),(10,52,207),(20,176,239),(21,237,21),(11,124,85),(12,38,240),(17,55,4),(22,231,92),(23,65,210),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,11,28),(7,54,66),(18,43,101),(8,130,90),(16,178,80),(19,42,95),(14,107,111),(3,76,190),(4,25,125),(9,200,98),(10,64,220),(20,121,170),(21,199,248),(11,223,188),(12,224,180),(17,66,22),(22,102,200),(23,85,232),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,83,4),(18,171,53),(8,201,193),(16,247,150),(19,181,226),(14,80,92),(3,152,133),(4,148,129),(9,244,165),(10,245,157),(20,111,158),(21,15,78),(11,47,39),(12,161,155),(17,31,240),(22,15,149),(23,136,38),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,13),(7,10,72),(18,126,17),(8,213,209),(16,20,197),(19,54,111),(13,38,43),(3,37,34),(4,195,185),(9,203,116),(10,174,84),(20,186,250),(21,239,27),(11,158,156),(12,26,19),(17,159,115),(22,107,224),(23,68,215),(24,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [666675, 666773, 798975, 806843, 816879, 817005, 825825, 827715, 827745, 835779]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,10,3),(2,23,1),(7,43,32),(18,116,211),(8,99,98),(16,188,100),(19,168,218),(14,95,108),(3,197,194),(4,102,98),(9,111,23),(10,150,63),(20,22,80),(21,164,228),(11,167,165),(12,82,79),(17,65,29),(22,201,76),(23,2,156),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,2,7),(7,88,95),(18,176,61),(8,174,173),(16,111,28),(19,50,107),(15,20,24),(5,48,47),(6,13,12),(9,247,170),(10,196,112),(20,159,229),(21,45,111),(11,257,255),(12,230,229),(17,161,120),(22,54,179),(23,125,27),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,20,16),(7,1,40),(18,96,45),(8,120,169),(16,91,199),(19,234,104),(14,147,41),(3,75,187),(4,146,48),(9,79,181),(10,18,115),(20,107,228),(21,198,51),(11,56,101),(12,170,215),(17,5,58),(22,168,56),(23,43,219),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,17,31),(7,55,48),(18,205,197),(8,23,84),(16,59,171),(19,124,236),(15,45,13),(5,26,23),(6,15,8),(9,238,91),(10,47,159),(20,51,156),(21,211,74),(11,63,139),(12,11,96),(17,34,85),(22,75,238),(23,94,34),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,7),(7,52,4),(18,41,80),(8,164,41),(16,200,63),(19,119,241),(13,42,15),(3,154,35),(4,191,72),(9,248,120),(10,206,77),(20,66,179),(21,202,72),(11,171,36),(12,80,188),(17,95,157),(22,16,211),(23,185,134),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,10),(7,8,91),(18,79,123),(8,13,116),(16,133,12),(19,160,22),(14,103,28),(3,77,162),(4,113,200),(9,140,5),(10,89,213),(20,222,94),(21,50,185),(11,251,118),(12,238,111),(17,178,238),(22,233,169),(23,166,99),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,22),(7,103,15),(18,157,34),(8,72,241),(16,142,32),(19,41,178),(14,48,136),(3,196,161),(4,42,12),(9,157,36),(10,27,171),(20,165,57),(21,257,140),(11,144,43),(12,146,56),(17,125,193),(22,81,26),(23,49,242),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,1),(7,79,45),(18,174,55),(8,180,87),(16,97,241),(19,109,235),(14,122,62),(3,6,209),(4,117,110),(9,245,136),(10,56,194),(20,83,209),(21,159,30),(11,45,212),(12,144,64),(17,93,162),(22,157,112),(23,151,91),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,26,19),(7,50,20),(18,111,201),(8,245,145),(16,57,209),(19,182,55),(14,129,71),(3,42,30),(4,112,97),(9,11,161),(10,151,30),(20,251,119),(21,242,115),(11,233,150),(12,32,189),(17,172,245),(22,41,253),(23,120,63),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,28),(7,18,81),(18,187,120),(8,212,146),(16,181,76),(19,10,159),(13,37,22),(3,203,67),(4,105,173),(9,175,71),(10,187,85),(20,77,207),(21,208,88),(11,227,175),(12,57,247),(17,50,128),(22,13,241),(23,190,141),(24,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [836619, 836873, 837165, 845229, 845355, 846069, 846225, 846323, 846615, 846645, 854175, 854805, 855519, 863543, 863625, 865125, 996429, 997425, 1006719, 1015329, 1015455, 1016423, 1016745, 1024193, 1024779, 1024905, 1025619, 1025775, 1033643, 1035069, 1035323, 1035615, 1043093, 1043175, 1043679, 1043805, 1044675, 1045065, 1045095, 1053129, 1053255, 1054125, 1054515, 1062075, 1062579, 1063419, 1063575, 1063673, 1063965, 1194879, 1195005, 1203743, 1203825, 1205745, 1213275, 1213905, 1215195, 1222643, 1223229, 1224069, 1224323, 1224615, 1224645, 1232679, 1232805, 1233519, 1234065, 1241543, 1241625, 1242129, 1243223, 1243515, 1243545, 1250993, 1251579, 1252419, 1252673, 1252965, 1260443, 1261155, 1262123, 1402193, 1403873, 1404195, 1411725, 1412229, 1413323, 1421805, 1422519, 1422675, 1423065, 1430625, 1431969, 1432515, 1432545, 1439993, 1440579, 1441965]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1449443, 1450155, 1450869, 1451123, 1458893, 1459605, 1460319, 1460573, 1591779, 1591905, 1592619, 1592775, 1600643, 1610175, 1610805, 1611773, 1619625, 1620255, 1621223, 1621515, 1629075, 1629579, 1629705, 1630419, 1630673, 1630965, 1630995, 1639029, 1639869, 1640025, 1640415, 1640445, 1647893, 1648479, 1649573, 1657425, 1658055, 1658769, 1658925, 1659315, 1790229, 1790355, 1799093, 1799175, 1800519, 1801095, 1809129, 1809255, 1810545, 1817993, 1818579, 1819419, 1819673, 1819965, 1819995, 1828029, 1829123, 1836893, 1836975, 1837605, 1838865, 1846929, 1847055, 1847769, 1848315, 1848345, 1856505, 1857219, 1988679, 1989675, 1999223, 1999545, 2007705, 2008673, 2016525, 2017155, 2018415, 2018445, 2025975, 2026605, 2027475, 2027865, 2027895, 2035425, 2036769, 2036925, 2037023, 2037315, 2044875, 2045379, 2045505, 2046219, 2046795, 2054325, 2054829, 2054955, 2055825, 2055923]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [5019, 14723, 32655, 33915, 41393, 43073, 52269, 62295, 69743, 70329, 202629, 202755, 211493, 232365, 239925, 240555, 241269, 249293, 251295, 260169, 260745, 401079, 401205, 401919, 410025, 428843, 438879, 439005, 439719, 448455, 449169, 457193, 457275, 458775, 466725, 467229, 468323, 468615, 599655, 600369, 608393, 609819, 619845, 628005, 628875, 636825, 637455, 646779, 647619, 647873, 657225, 808269, 816375, 817973, 826329, 827169, 827325, 835275, 835905, 836775, 854093, 854679, 855675, 856095, 864129, 864255, 864969, 865223, 865515, 996555, 1005375, 1006973, 1024275, 1025873, 1026165, 1026195, 1034229, 1034355, 1035645, 1062705, 1205423, 1213779, 1223355, 1224225, 1232093, 1232175, 1242255, 1243125, 1251075, 1252575, 1252995, 1260525, 1261869, 1393329, 1393455, 1394325, 1412355, 1421093, 1421679, 1422773, 1431129, 1431255, 1440075, 1440705, 1441575, 1451025, 1451415, 1458975, 1460475, 1460865, 1602323, 1610679, 1612095, 1619543, 1620129, 1621545, 1630575, 1638525, 1640123, 1647975, 1648605, 1649319, 1649865, 1657343, 1657929, 1659023, 1818705, 1819575, 1828155, 1829025, 1829415, 1838319, 1838895, 1846425, 1855793, 1857473, 1988805, 1989519, 1997543, 1997625, 2007075, 2007579, 2008995, 2018123, 2025893, 2027319, 2035343, 2035929, 2036055, 2037345, 2044793, 2046473, 2046765, 2054243]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [13125, 14469, 23079, 24173, 24495, 31943, 32025, 32529, 33623, 33945, 42975, 51429, 51555, 52425, 60293, 60879, 61719, 61973, 62265, 71325, 203625, 212919, 222945, 239843, 250973, 258825, 268905, 269619, 269775, 269873, 411623, 421395, 428925, 429555, 430269, 430815, 438375, 439973, 447743, 447825, 449423, 449715, 457779, 458619, 466643, 610395, 618429, 619523, 627375, 637329, 638423, 638745, 648195, 657323, 657615, 665093, 665175, 665679, 667065, 797979, 798105, 798819, 806925, 808523, 808845, 818295, 825743, 826455, 827423, 835193, 837195, 844643, 844725, 855773, 856065, 997269, 1005293, 1007295, 1014825, 1033725, 1035225, 1044519, 1044773, 1052543, 1052625, 1053969, 1054223, 1054545, 1061993, 1195719, 1195875, 1205169, 1214873, 1222725, 1233675, 1233773, 1234095, 1242969, 1251705, 1261029, 1262025, 1262415, 1394169, 1402275, 1403619, 1413645, 1421175, 1423095, 1430543, 1432125, 1432223, 1441419, 1441673, 1441995, 1449525, 1450029, 1451445, 1459479, 1600725, 1602069, 1602645, 1620969, 1621125, 1628993, 1638443, 1639155, 1649475, 1649895, 1791069, 1791225, 1800773, 1808625, 1810223, 1818075, 1827443, 1827525, 1828869, 1829445, 1837479, 1838475, 1838573, 1846343, 1847925, 1848023, 1855875, 1856379, 1857375, 1857765, 1998969, 2016443, 2017029, 2017869, 2018025, 2026479, 2027573, 2046375, 2055669, 2056215]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([4179, 4305, 5019, 5175, 13043, 13125, 14469, 14723, 15045, 22575, 23079, 23205, 24173, 24495, 31943, 32025, 32529, 32655, 33369, 33525, 33623, 33915, 33945, 41393, 41475, 41979, 42105, 42819, 42975, 43073, 43365, 43395, 50843, 50925, 51429, 51555, 52269, 52425, 52523, 52815, 52845, 60293, 60375, 60879, 61005, 61719, 61875, 61973, 62265, 62295, 69743, 69825, 70329, 70455, 71169, 71325, 71423, 71715] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([4179, 4305, 5019, 5175, 13043, 13125, 14469, 14723, 15045, 22575, 23079, 23205, 24173, 24495, 31943, 32025, 32529, 32655, 33369, 33525, 33623, 33915, 33945, 41393, 41475, 41979, 42105, 42819, 42975, 43073, 43365, 43395, 50843, 50925, 51429, 51555, 52269, 52425, 52523, 52815, 52845, 60293, 60375, 60879, 61005, 61719, 61875, 61973, 62265, 62295, 69743, 69825, 70329, 70455, 71169, 71325, 71423, 71715] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([836619, 836873, 837165, 845229, 845355, 846069, 846225, 846323, 846615, 846645, 854175, 854805, 855519, 863543, 863625, 865125, 996429, 997425, 1006719, 1015329, 1015455, 1016423, 1016745, 1024193, 1024779, 1024905, 1025619, 1025775, 1033643, 1035069, 1035323, 1035615, 1043093, 1043175, 1043679, 1043805, 1044675, 1045065, 1045095, 1053129, 1053255, 1054125, 1054515, 1062075, 1062579, 1063419, 1063575, 1063673, 1063965, 1194879, 1195005, 1203743, 1203825, 1205745, 1213275, 1213905, 1215195, 1222643, 1223229, 1224069, 1224323, 1224615, 1224645, 1232679, 1232805, 1233519, 1234065, 1241543, 1241625, 1242129, 1243223, 1243515, 1243545, 1250993, 1251579, 1252419, 1252673, 1252965, 1260443, 1261155, 1262123, 1402193, 1403873, 1404195, 1411725, 1412229, 1413323, 1421805, 1422519, 1422675, 1423065, 1430625, 1431969, 1432515, 1432545, 1439993, 1440579, 1441965] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1449443, 1450155, 1450869, 1451123, 1458893, 1459605, 1460319, 1460573, 1591779, 1591905, 1592619, 1592775, 1600643, 1610175, 1610805, 1611773, 1619625, 1620255, 1621223, 1621515, 1629075, 1629579, 1629705, 1630419, 1630673, 1630965, 1630995, 1639029, 1639869, 1640025, 1640415, 1640445, 1647893, 1648479, 1649573, 1657425, 1658055, 1658769, 1658925, 1659315, 1790229, 1790355, 1799093, 1799175, 1800519, 1801095, 1809129, 1809255, 1810545, 1817993, 1818579, 1819419, 1819673, 1819965, 1819995, 1828029, 1829123, 1836893, 1836975, 1837605, 1838865, 1846929, 1847055, 1847769, 1848315, 1848345, 1856505, 1857219, 1988679, 1989675, 1999223, 1999545, 2007705, 2008673, 2016525, 2017155, 2018415, 2018445, 2025975, 2026605, 2027475, 2027865, 2027895, 2035425, 2036769, 2036925, 2037023, 2037315, 2044875, 2045379, 2045505, 2046219, 2046795, 2054325, 2054829, 2054955, 2055825, 2055923] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([5019, 14723, 32655, 33915, 41393, 43073, 52269, 62295, 69743, 70329, 202629, 202755, 211493, 232365, 239925, 240555, 241269, 249293, 251295, 260169, 260745, 401079, 401205, 401919, 410025, 428843, 438879, 439005, 439719, 448455, 449169, 457193, 457275, 458775, 466725, 467229, 468323, 468615, 599655, 600369, 608393, 609819, 619845, 628005, 628875, 636825, 637455, 646779, 647619, 647873, 657225, 808269, 816375, 817973, 826329, 827169, 827325, 835275, 835905, 836775, 854093, 854679, 855675, 856095, 864129, 864255, 864969, 865223, 865515, 996555, 1005375, 1006973, 1024275, 1025873, 1026165, 1026195, 1034229, 1034355, 1035645, 1062705, 1205423, 1213779, 1223355, 1224225, 1232093, 1232175, 1242255, 1243125, 1251075, 1252575, 1252995, 1260525, 1261869, 1393329, 1393455, 1394325, 1412355, 1421093, 1421679, 1422773, 1431129, 1431255, 1440075, 1440705, 1441575, 1451025, 1451415, 1458975, 1460475, 1460865, 1602323, 1610679, 1612095, 1619543, 1620129, 1621545, 1630575, 1638525, 1640123, 1647975, 1648605, 1649319, 1649865, 1657343, 1657929, 1659023, 1818705, 1819575, 1828155, 1829025, 1829415, 1838319, 1838895, 1846425, 1855793, 1857473, 1988805, 1989519, 1997543, 1997625, 2007075, 2007579, 2008995, 2018123, 2025893, 2027319, 2035343, 2035929, 2036055, 2037345, 2044793, 2046473, 2046765, 2054243] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([13125, 14469, 23079, 24173, 24495, 31943, 32025, 32529, 33623, 33945, 42975, 51429, 51555, 52425, 60293, 60879, 61719, 61973, 62265, 71325, 203625, 212919, 222945, 239843, 250973, 258825, 268905, 269619, 269775, 269873, 411623, 421395, 428925, 429555, 430269, 430815, 438375, 439973, 447743, 447825, 449423, 449715, 457779, 458619, 466643, 610395, 618429, 619523, 627375, 637329, 638423, 638745, 648195, 657323, 657615, 665093, 665175, 665679, 667065, 797979, 798105, 798819, 806925, 808523, 808845, 818295, 825743, 826455, 827423, 835193, 837195, 844643, 844725, 855773, 856065, 997269, 1005293, 1007295, 1014825, 1033725, 1035225, 1044519, 1044773, 1052543, 1052625, 1053969, 1054223, 1054545, 1061993, 1195719, 1195875, 1205169, 1214873, 1222725, 1233675, 1233773, 1234095, 1242969, 1251705, 1261029, 1262025, 1262415, 1394169, 1402275, 1403619, 1413645, 1421175, 1423095, 1430543, 1432125, 1432223, 1441419, 1441673, 1441995, 1449525, 1450029, 1451445, 1459479, 1600725, 1602069, 1602645, 1620969, 1621125, 1628993, 1638443, 1639155, 1649475, 1649895, 1791069, 1791225, 1800773, 1808625, 1810223, 1818075, 1827443, 1827525, 1828869, 1829445, 1837479, 1838475, 1838573, 1846343, 1847925, 1848023, 1855875, 1856379, 1857375, 1857765, 1998969, 2016443, 2017029, 2017869, 2018025, 2026479, 2027573, 2046375, 2055669, 2056215] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([4179, 4305, 5019, 5175, 13043, 13125, 14469, 14723, 15045, 22575, 23079, 23205, 24173, 24495, 31943, 32025, 32529, 32655, 33369, 33525, 33623, 33915, 33945, 41393, 41475, 41979, 42105, 42819, 42975, 43073, 43365, 43395, 50843, 50925, 51429, 51555, 52269, 52425, 52523, 52815, 52845, 60293, 60375, 60879, 61005, 61719, 61875, 61973, 62265, 62295, 69743, 69825, 70329, 70455, 71169, 71325, 71423, 71715] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
