import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 58 classes mod 198450.
   Unconditionally proves 130/638 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (176 col-22 checks), H2 (167 col-23 checks), and H3 (165 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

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
private def orb1 : Orbit := (3556553, 1483751, [
  (360,837105,1), (720,190459,0), (1080,3100366,0), (1440,2453720,1), (1800,1807074,0), (2160,1160428,1), 
  (2520,513782,1), (2880,3423689,0), (2999,2945577,0), (3240,2777043,0), (3600,2130397,0), (3960,1483751,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 5998351241, [
  (119,193795543,0), (1080,2200922606,1), (7560,9664834061,0), (7679,2027036953,1), (8640,5867405426,1), (15120,3248489126,1), 
  (15239,3860278363,1), (16200,9533888246,1), (22680,6914971946,0), (22799,5693519773,0), (23760,3117543311,0), (30240,498627011,1), 
  (30359,7526761183,1), (31320,6784026131,0), (37919,9360002593,1), (38880,367681196,0), (45360,7831592651,1), (45479,1110416248,0), 
  (46440,4034164016,1), (52920,1415247716,0), (53039,2943657658,1), (54000,7700646836,0), (60480,5081730536,0), (60599,4776899068,1), 
  (61560,1284301901,0), (68040,8748213356,0), (68159,6610140478,0), (69120,4950784721,1), (75600,2331868421,1), (75719,8443381888,1), 
  (76680,8617267541,1), (83160,5998351241,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 2929046506, [
  (567000,158464234006,0), (779339,96433693703,1), (878339,144229903703,1), (1022220,20544517456,1), (1897920,164950298206,0), (3422520,175976014831,1), 
  (3633239,272292145703,0), (3897839,164869176203,0), (4014479,349218368153,1), (4140720,157415482456,1), (4280220,281226429331,1), (4280339,251549183078,0), 
  (5016420,301821263206,0), (5050739,107424846953,0), (5583420,98070167581,1), (6548220,184794613081,1), (7016339,233304658703,0), (8525520,138647569831,1), 
  (8550479,252786551903,0), (9243720,120087037456,0), (9586739,10993030703,0), (9851339,262856344328,0), (9950339,310652554328,1), (10206000,287558439631,1), 
  (10251479,126803050028,1), (11287739,244295811953,1), (11407439,93046482953,0), (11552339,136872842453,0), (12211020,71767439206,1), (13068720,177017853706,0), 
  (14122739,273847497578,1), (14387339,166424528078,0), (14525939,161481965453,0), (15903839,49353439328,1), (16088339,40441026203,0), (16159500,124246492756,1), 
  (16204979,224790218153,0), (17465220,219629557456,0), (17505839,234860010578,1), (17604720,343440504331,1), (17622479,59922919403,1), (17644439,229917447953,0), 
  (17860500,231565772131,1), (18340920,4749055081,0), (18923339,69992711828,1), (19022339,117788921828,1), (19323479,293225700653,0), (19733220,123197741206,0), 
  (20439720,43257592456,1), (20439839,312207906203,0), (20479439,259469133578,0), (20695500,290669143381,0), (21283020,45326457331,1), (22001220,26765924956,1), 
  (23443920,326706893206,1), (24269220,289620391831,1), (24593339,129096083078,1), (24975839,215776089953,0), (25711920,230275076956,0), (26109839,12024994328,0), 
  (26694479,226345570028,1), (27104220,348723763081,0), (28094339,284211572453,0), (28133939,231472799828,0), (28661220,142800112456,0), (28864739,140087236328,1), 
  (28917000,30925380256,1), (29129339,32664266828,1), (29511839,119344273703,0), (29551439,66605501078,1), (29812979,294781052528,0), (30071520,300404164831,1), 
  (30546839,227083251203,0), (30929220,46368296206,0), (31665420,66963130081,0), (31752000,90028751506,0), (32063339,110012162453,1), (32339520,203972348581,1), 
  (32490720,29876628706,1), (33057720,185411816206,1), (33665339,295518733703,1), (33781979,120581642528,0), (33933420,329817596956,1), (34087439,329459967953,1), 
  (35174520,263075719831,1), (35221439,125708872328,0), (36201420,233385780706,0), (36882720,242342632456,1), (37593720,351834466831,1), (38201339,199086917453,0), 
  (38293020,40660401706,1), (39150720,145910816206,1), (39406500,34036084006,0), (39618839,34219618703,1), (39861720,255402650581,1), (40737420,40522148206,1), 
  (41174939,223696040453,0), (41418720,49478999956,1), (41436479,92585308778,1), (41674500,296890550881,1), (42241500,93139455256,1), (42829020,207083052331,1), 
  (43547220,188522519956,0), (44154839,297074085578,0), (44253720,108582371206,0), (44509500,355993922131,0), (45024239,200745959453,0), (45671339,180002996828,0), 
  (45815220,92090703706,1), (45972479,355439775653,0), (46382220,247625891206,0), (46690920,236496484456,1), (46777500,259562105881,0), (47008739,113646254453,1), 
  (47257920,32745388831,1), (47273339,6223284953,1), (47389979,190572476903,1), (47932020,169754607331,1), (48083220,354945170581,1), (48829439,195699706703,1), 
  (50207220,304556707456,0), (50351220,258513354331,0), (50508479,259007959403,1), (50918220,54762258706,0), (50977739,298733127578,0), (51617520,102874476706,0), 
  (51793920,199168039456,1), (52475220,208124891206,1), (52731000,96250159006,0), (53186220,317616725581,1), (53226839,104210453078,1), (53365439,99267890453,0), 
  (54176220,315444170581,1), (54782939,293686874828,0), (55513739,202301311328,0), (56153520,269297127331,0), (56304720,95201407456,1), (56345339,172645935578,0), 
  (56461979,356995127528,1), (57861839,55574846828,1), (57901439,2836074203,1), (58632239,270736793828,1), (58988520,328400498581,1), (59279339,249993831203,0), 
  (60102000,321776180881,1), (60696839,85126532453,0), (60997979,260563311278,1), (62298839,270633103703,0), (62370000,225344364631,0), (63168239,174304977578,0), 
  (63432839,66882008078,0), (63549479,251231200028,1), (63675720,320727429331,1), (63854939,100823242328,1), (64242720,116976333706,1), (64551420,105846926956,0), 
  (64585739,9437678828,1), (64850339,261300992453,1), (64988939,256358429828,1), (65118420,261382114456,0), (65232720,114803778706,0), (65488500,2929046506,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 75132800668, [
  (47999,19984124084,0), (160499,320784239084,1), (189180,139609295443,0), (283500,110905893793,1), (443999,159027644084,0), (1181880,126860347693,0), 
  (1323180,282701667943,1), (1577999,230573830334,0), (2255580,73005671818,0), (2596979,76211822534,1), (2880479,273741510659,1), (3449880,53758809568,0), 
  (3521880,256744573318,0), (3673080,251871137443,0), (3805380,292517666443,1), (4014479,345287696909,1), (4583880,196851182068,1), (4583999,306168869084,0), 
  (4867499,144412274084,1), (5103000,475910668,0), (5446199,243085772084,0), (6073380,219416128318,1), (6284999,54201865334,1), (6680999,193245385334,1), 
  (7207380,3222217693,0), (9544680,242262519193,0), (10404299,200607384209,0), (10687799,38850789209,0), (10820999,340386610334,1), (11500499,317673535334,0), 
  (11683199,277303513334,0), (12096180,204934074193,1), (12250199,313076606459,1), (12634499,29933438459,0), (12917999,227463126584,1), (13028580,354524361193,0), 
  (13230180,348026446693,0), (13936979,73101118784,0), (14220479,270630806909,1), (14458500,103129134418,0), (15428880,322069352068,0), (15640380,154856681443,0), 
  (15876000,281994600043,1), (16207499,141301570334,0), (16774380,297949053943,1), (16786199,239975068334,0), (17069699,78218473334,0), (17341499,212847756584,1), 
  (17564580,208321284943,1), (18020999,190134681584,0), (18203699,149764659584,1), (19114380,68546996443,0), (19397880,104320089568,0), (19438499,99924272834,1), 
  (20173979,107318860034,0), (20457479,304848548159,1), (20531880,247412462068,1), (21591479,17108451284,0), (21874979,214638139409,1), (23306699,112436214584,0), 
  (23445299,304815959834,0), (23719680,234485759818,1), (23974499,26822734709,1), (24003180,270258852943,0), (24145499,282838590959,1), (25391999,295898609084,1), 
  (26069580,203655229318,1), (26271180,197157314818,0), (26365500,168453913168,0), (26410979,141536601284,0), (26413380,77089087693,0), (26694479,339066289409,1), 
  (27547380,220181460193,0), (27981299,231714421709,0), (28264799,69957826709,1), (28337580,130553691193,0), (28397880,327500739568,1), (28548299,267487514834,1), 
  (28753380,206973313318,1), (29543699,146653955834,1), (29887380,350065685818,0), (30051000,274217840668,1), (30211499,61040475959,0), (30778499,96813569084,1), 
  (30889080,93225246193,1), (31021380,133871775193,0), (31185000,58023930043,0), (32155380,276964147693,1), (32931479,13997747534,0), (33367799,32629381709,0), 
  (33572880,96543330193,1), (34918499,243954794084,1), (35201999,82198199084,0), (35597999,221241719084,0), (35626680,299810538568,0), (35910180,335583631693,1), 
  (36064199,19115102084,0), (36731999,292787905334,0), (37015499,131031310334,0), (40021499,206626349084,1), (40588380,69312328318,0), (40600199,305299847084,1), 
  (40824000,196450246918,0), (40883699,143543252084,0), (41022299,335922997334,0), (41305799,174166402334,0), (41378580,338970842443,1), (41674500,303769526293,0), 
  (41794380,56104181443,1), (41834999,255459460334,0), (42017699,215089438334,1), (42856380,355497073318,0), (42928380,199196553943,1), (43092000,123348708793,0), 
  (43211880,234969647068,1), (43930080,301642397443,1), (44062380,342288926443,1), (44273880,175076255818,0), (44554979,208416731909,1), (45196380,126095015818,1), 
  (45479880,161868108943,0), (45688979,279962918159,0), (45974999,43314402209,1), (46125299,298594552334,1), (46258499,240844090334,1), (46613880,304960481443,1), 
  (46837199,339517588334,1), (48951180,184714499818,1), (50085180,327806872318,1), (50791979,242634473159,0), (51219180,111612961693,0), (52362299,332812293584,1), 
  (52447500,226001932543,0), (52495380,134637107068,0), (52495499,275061831584,0), (53487180,38511423568,0), (53581500,9808021918,1), (53629380,277729479568,0), 
  (53865000,45581115043,0), (54308999,323894942834,0), (54592499,162138347834,0), (54703080,223874803693,1), (54763380,61535568943,1), (54835380,264521332693,0), 
  (54999000,188673487543,0), (55837080,7680893068,1), (56133000,331765860043,0), (56180880,240401034568,0), (56745479,79322526284,0), (57181799,97954160459,0), 
  (57254580,186546358693,1), (57386880,227192887693,1), (58315799,169500346709,1), (58460699,174650289584,1), (59015999,147522977834,0), (59128499,89036809709,0), 
  (60545999,358112684084,1), (60829499,196356089084,1), (64414199,11338342709,1), (65394180,103836202318,1), (65476080,146107209943,1), (65488500,75132800668,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 231682958431, [
  (207900,216855270556,1), (1448039,217552976603,0), (1473239,173104476353,0), (2394000,169814517181,0), (2835000,290786329681,0), (5103000,194354513431,1), 
  (5229000,228917888431,1), (5310900,179526825556,0), (7011900,286846104931,0), (7426739,271091644478,1), (7497000,132486072181,1), (7559039,217380159728,1), 
  (9102539,189556642853,1), (9127739,145108142603,0), (9260039,91396657853,1), (10105200,273089881681,0), (11264400,16214878681,0), (13532400,279069345556,1), 
  (13638539,93124826603,1), (15081239,243095310728,0), (15208200,235761436681,1), (15213539,189383825978,0), (16498739,78228011978,0), (18553500,291131963431,1), 
  (18893700,168881306056,1), (19749539,92952009728,0), (20254500,39164959681,0), (20695500,160136772181,0), (21034739,341082478853,0), (21746639,342914337728,0), 
  (22963500,63704955931,1), (23089500,98268330931,0), (24021900,282180049306,0), (25703039,190939177853,1), (26649000,356111108431,0), (26775000,31388200306,1), 
  (27404039,64955675978,1), (28532700,297975511681,1), (29401139,314918003978,1), (30825900,352170883681,0), (31215539,348202534103,0), (31240739,303754033853,1), 
  (31373039,250042549103,1), (31392900,148419788056,1), (32218200,231095381056,1), (34642739,51787030103,1), (34775039,357361828478,1), (35354639,53618888978,1), 
  (36414000,160482405931,0), (36779400,188858936806,1), (37326539,348029717228,1), (38473139,122054371478,1), (38870039,320206200353,0), (39022200,301086215431,1), 
  (39614400,247962308056,0), (39973500,59038900306,0), (41674500,166358179681,1), (41882400,151530491806,0), (43406039,223774384103,1), (44068500,104489738431,0), 
  (44509500,225461550931,0), (44635500,260024925931,0), (45844139,55174240853,0), (46903500,163593109681,1), (47942039,127342567853,1), (48962639,123609723353,1), 
  (49171500,67161293431,1), (49359539,321761552228,0), (49517039,223601567228,0), (49612500,188133105931,0), (50078700,100445823556,0), (50103900,251073011806,1), 
  (50802239,112445753228,1), (52478039,30910751603,0), (52938900,310176383056,1), (53895539,225329735978,1), (53920739,180881235728,0), (54053039,127169750978,1), 
  (54639900,58209379306,1), (54916139,221596891478,1), (55338239,16013936978,1), (55470539,321588735353,1), (57960000,322239000931,0), (58431539,128897919728,1), 
  (58456739,84449419478,0), (59535000,35708622181,0), (59742900,20880934306,0), (59849039,323316904103,1), (59874239,278868403853,1), (60102000,191243809681,1), 
  (60983039,119565808478,0), (61008239,75117308228,1), (62496000,129375368431,0), (62836200,7124711056,1), (62967539,32466103478,1), (64410239,182436587603,0), 
  (65122139,184268446478,1), (65488500,231682958431,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 269238081268, [
  (1101539,110394671234,1), (1417500,88817263768,0), (1605539,341796466859,1), (2474939,13409840984,0), (2551500,231909636268,0), (5462100,48274424893,0), 
  (6425039,106938333734,1), (7150500,293259626893,1), (7377300,106306331518,1), (7559039,178484519984,1), (7962239,291748699859,1), (8864100,118265259268,0), 
  (9147600,154038352393,1), (9278939,83400675359,1), (9418500,220158088768,0), (10779300,176297165893,1), (12158039,269040562484,1), (12378539,302912669984,1), 
  (12441539,107283967484,0), (12662039,141156074984,1), (13065239,254420254859,0), (13324500,154142042518,0), (13814939,10299137234,0), (15232439,279375011609,0), 
  (18503100,256691576143,0), (19920600,76270758643,1), (20096039,51291299984,1), (20191500,142390495018,0), (20335439,242046566609,1), (20771100,183590038018,1), 
  (21042000,249709774393,0), (22459500,69288956893,0), (22686300,241621944643,1), (23322600,146261593018,1), (24002039,138045371234,0), (24632039,337476044984,0), 
  (24915539,175719449984,0), (25199039,13962854984,1), (29767500,73263745018,0), (30051000,109036838143,0), (30075239,249754199234,1), (30239039,172263112484,1), 
  (30522539,10506517484,1), (31391939,41406174734,1), (31675439,238935862859,1), (31827600,141595537393,1), (32949000,315034553143,1), (32961600,284687909893,0), 
  (33092939,148725454109,1), (33232500,350807646268,1), (33459300,163854350893,0), (34366500,134613735643,0), (35342039,134934667484,1), (35500500,277706108143,0), 
  (36879239,319745033609,1), (38195939,111397009109,1), (38278800,53424367768,0), (42492539,206826487484,1), (42776039,45069892484,1), (43092000,317453989393,1), 
  (43910039,116616078734,1), (44149439,307371345359,1), (44226000,101260078768,1), (44585100,314239595518,1), (44856000,21073048768,0), (46002600,133818778018,0), 
  (46273500,199938514393,1), (47136600,276911150518,0), (47407500,343030886893,1), (47532539,5840461859,0), (47935739,119104641734,0), (48219239,316634329859,0), 
  (49013039,79287633734,0), (49051800,334943057143,0), (49233539,113159741234,1), (49252439,270042900359,0), (50386439,341589086609,1), (50953439,18075896609,1), 
  (52731000,96594023143,0), (53581500,203913302518,1), (54053039,237587891234,1), (54999000,23492485018,1), (55205939,106730953484,0), (57046500,122170920643,1), 
  (57550500,345450323143,1), (59043600,342235929268,0), (60069539,237933524984,0), (60353039,76176929984,0), (60409739,187540124234,1), (60693239,25783529234,1), 
  (61595100,304907484268,0), (61726439,338478382859,0), (61770539,345252804359,1), (61809300,148300832143,0), (61866000,11740937518,0), (62445600,52940480518,1), 
  (64360800,110972387143,0), (65488500,269238081268,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 384065862524, [
  (16200,478346849324,0), (45479,926279043862,0), (61560,107115463799,0), (84240,450848228174,0), (106920,794580992549,0), (113519,912529733287,1), 
  (129600,79616842649,0), (152280,423349607024,0), (158760,672801384599,0), (174960,767082371399,0), (197640,52118221499,1), (204239,541298347762,0), 
  (226800,645302763449,1), (249480,989035527824,0), (265680,24619600349,0), (272160,274071377924,1), (272279,527549037187,0), (288360,368352364724,1), 
  (311040,712085129099,1), (356400,340853743574,0), (362880,590305521149,1), (362999,156317651662,1), (379080,684586507949,0), (401760,1028319272324,1), 
  (408240,219074135624,1), (424440,313355122424,0), (431039,142568341087,1), (469800,1000820651174,1), (492480,285856501274,1), (515160,629589265649,0), 
  (521640,879041043224,1), (521759,830033869837,0), (560520,258357880124,0), (567000,507809657699,1), (583200,602090644499,0), (589799,816284559262,0), 
  (628560,230859258974,0), (651240,574592023349,1), (673920,918324787724,0), (680519,445053173737,0), (696600,203360637824,1), (719280,547093402199,0), 
  (741960,890826166574,1), (748559,431303863162,0), (764640,175862016674,0), (771120,425313794249,0), (787320,519594781049,0), (793800,769046558624,1), 
  (810000,863327545424,1), (816480,54082408724,0), (832680,148363395524,0), (839279,60072477637,0), (855360,492096159899,0), (861840,741547937474,0), 
  (878040,835828924274,0), (884520,26583787574,0), (907200,370316551949,1), (907319,46323167062,0), (946080,808330303124,1), (952560,1057782080699,1), 
  (968760,93366153224,0), (991440,437098917599,1), (998039,733788695812,1), (1014120,780831681974,1), (1020600,1030283459549,0), (1043280,315319309649,0), 
  (1059480,409600296449,0), (1065960,659052074024,0), (1066079,720039385237,0), (1104840,38368910924,0), (1111320,287820688499,1), (1127520,382101675299,0), 
  (1150200,725834439674,1), (1156799,348807999712,1), (1172880,10870289774,0), (1202040,604054831724,0), (1218240,698335818524,1), (1224839,335058689137,1), 
  (1263600,327104432999,0), (1270080,576556210574,0), (1286280,670837197374,0), (1308960,1014569961749,1), (1315559,1022524217887,0), (1377000,987071340599,0), 
  (1383599,1008774907312,0), (1406160,521558968274,0), (1445040,959572719449,1), (1451520,150327582749,1), (1474200,494060347124,1), (1496880,837793111499,1), 
  (1513080,932074098299,1), (1519560,122828961599,1), (1535760,217109948399,1), (1542240,466561725974,1), (1542359,623794211212,1), (1558440,560842712774,0), 
  (1581120,904575477149,0), (1587600,95330340449,1), (1603800,189611327249,0), (1633079,252562825687,1), (1649160,877076855999,1), (1655640,67831719299,0), 
  (1671840,162112706099,1), (1694520,505845470474,0), (1701119,238813515112,0), (1717200,849578234849,1), (1739880,134614084949,1), (1746360,384065862524,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 966822502024, [
  (860339,529565553437,0), (2551500,948987649,1), (3507300,710145004024,1), (3620700,355835846899,0), (4014479,352415418737,1), (5078819,1053283636787,0), 
  (5103000,112934322649,1), (5208300,784801894024,0), (5321700,430492736899,0), (6172200,467821181899,1), (7873200,542478071899,1), (7994819,655335749912,0), 
  (8514839,697543555937,0), (8845200,277179480649,1), (9025139,708742089437,1), (11161800,1046101009024,0), (11396700,389164815649,0), (11668979,520393421237,0), 
  (12597239,787131823937,1), (12733319,143402789912,0), (12862800,42899049649,0), (12976200,766448741899,0), (13617839,809528890937,0), (13826700,803777186899,1), 
  (14128139,820727424437,0), (15309000,560875662649,1), (17965800,266869719649,1), (18720839,921514225937,0), (18816300,304198164649,0), (18856919,277785191912,1), 
  (19051200,725120820649,1), (19323479,688371423737,1), (19367219,288983725412,1), (20412000,784846332649,1), (20517300,378855054649,0), (20630700,24545897524,0), 
  (25855319,1047284422412,1), (26885639,22831912562,1), (27021719,456961727912,1), (28066500,42943488274,1), (28171800,714811059649,1), (28285200,360501902524,0), 
  (28926839,67626046562,1), (30593819,535351462412,1), (31478339,123618714062,0), (31614419,557748529412,1), (31687200,509815682524,0), (32124719,568947062912,0), 
  (35696819,647336797412,1), (35939700,696457907524,0), (36061319,193396243037,0), (36676800,10236660274,1), (36717419,669733864412,0), (36790200,733786352524,0), 
  (37183979,2461246862,1), (37227719,680932397912,0), (38377800,84893550274,1), (38491200,808443242524,0), (39643139,302795250062,0), (41684339,347589384062,0), 
  (43375500,714855498274,1), (43480800,308864220274,0), (44235839,403582051562,1), (44331300,346192665274,0), (44566200,767115321274,1), (45927000,826840833274,0), 
  (46267319,417366913037,1), (48697200,178525733149,1), (49338839,515567386562,0), (49474919,949697201912,0), (49669200,991085991274,0), (49849139,526765920062,1), 
  (49941479,282424584362,0), (49985219,960895735412,1), (51005819,983292802412,1), (51135300,644820225274,1), (51248700,290511068149,0), (53581500,84937988899,1), 
  (53800200,402496403149,0), (53921819,585344915537,0), (54537300,794134005274,1), (58684500,308908658899,1), (58789800,980776230274,0), (58903200,626467073149,0), 
  (59753700,663795518149,0), (61454700,738452408149,0), (62096339,795530724062,1), (62305200,775780853149,1), (64127819,809315585537,0), (64647839,851523391562,1), 
  (64743300,164216495899,1), (65250479,618380589362,0), (66557700,962423078149,1), (67335419,263787025037,1), (67529700,697124486899,0), (67709639,918714592562,0), 
  (68730239,941111659562,0), (68866319,297382625537,1), (71417819,353375293037,0), (72397800,500172500899,0), (72812639,1030699927562,0), (74212200,220520233774,1), 
  (74853839,1075494061562,1), (75062700,257848678774,0), (76520819,465360628037,1), (76545000,14947154524,0), (76763700,332505568774,0), (76885319,11420073662,0), 
  (77541419,487757695037,0), (79315200,444490903774,0), (80287200,179192312524,0), (81623819,577345963037,0), (81753300,910785395899,1), (81866700,556476238774,0), 
  (82603800,948113840899,0), (83154719,610941563537,1), (84304800,1022770730899,0), (84418200,668461573774,1), (85570139,232804415687,0), (85706219,666934231037,0), 
  (86726819,689331298037,0), (88213979,44455747487,1), (89278319,745323965537,1), (89407800,168882551524,1), (90258300,206210996524,1), (90298919,767721032537,0), 
  (90371700,929760688774,0), (90493200,627133652524,0), (90673139,344789750687,0), (90809219,778919566037,1), (91693739,367186817687,0), (92072700,1004417578774,1), 
  (92923200,1041746023774,0), (93316979,156441082487,1), (94745819,403368746162,0), (96932819,913301968037,0), (97912800,542167001524,1), (98147700,963089657524,0), 
  (99484319,969294635537,0), (99613800,616823891524,1), (100368839,557561887187,0), (101015219,1002890236037,1), (103056419,1047684370037,0), (103566719,1058882903537,0), 
  (104451239,647150155187,1), (104587319,3421121162,0), (107381700,598470739399,1), (108118800,990108341524,0), (108232200,635799184399,0), (108533639,736738423187,1), 
  (109554239,759135490187,0), (109690319,115406456162,1), (109819800,1064765231524,0), (109933200,710456074399,1), (110574839,781532557187,1), (112484700,822441409399,1), 
  (112606319,795317418662,1), (113221800,136220162149,0), (113262419,193796190662,0), (113636639,848723758187,1), (114817500,616868330149,1), (115036200,934426744399,0), 
  (115677839,893517892187,0), (115773300,248205497149,0), (115886700,971755189399,0), (116280479,660375089987,1), (117709319,907302753662,0), (118875719,316980059162,1), 
  (123842639,1072694428187,1), (123934979,828353092487,1), (125023500,1064809670149,1), (125242200,304509235024,1), (126019919,473759528162,0), (127414739,73225313312,1), 
  (127550819,507355128662,1), (127793700,416494570024,0), (128435339,95622380312,0), (128530800,808132172149,0), (132783300,994774397149,0), (133538339,207607715312,1), 
  (134140979,1052323762487,0), (135334800,28900882774,1), (136420200,487151983774,0), (136736219,708928731662,1), (137999700,864435910024,1), (138736800,178214662774,0), 
  (138850200,901764355024,0), (140551200,976421245024,0), (141192839,375585717812,0), (141795479,142442915612,1), (142989300,364856887774,0), (144254639,442776918812,1), 
  (145411319,899303801162,0), (146391300,514170667774,0), (148205700,234518400649,1), (148983419,977693535662,0), (151398839,599556387812,1), (152001479,366413585612,0), 
  (153430319,613341249287,0), (154045800,850126672774,0), (156501839,711541722812,1), (156710700,607802850649,0), (158533319,725326584287,1), (159563639,778732923812,0), 
  (159699719,135003889787,0), (160720319,157400956787,1), (160744500,476886661399,0), (161700300,108223828399,1), (161813700,831773520649,0), (161935200,529146484399,0), 
  (163271819,213393624287,1), (163514700,906430410649,0), (164156339,879519725312,1), (164758979,646376923112,1), (166803300,332194498399,0), (168399000,812842666399,1), 
  (168617700,52542231274,1), (168739319,949297254287,1), (169354800,444179833399,1), (169769639,1002703593812,1), (170950500,924828001399,1), (171055800,518836723399,0), 
  (171946919,403768693787,1), (173477819,437364294287,0), (173607300,630822058399,1), (173720700,276512901274,0), (177244200,123199645024,1), (179465339,137616880937,0), 
  (179560800,892121173399,0), (180067979,982332928112,1), (181132319,605342296787,0), (181261800,966778063399,1), (181496819,151401742412,1), (182112300,1004106508399,1), 
  (182619479,1038325595612,0), (183547739,227205148937,0), (183926700,724454241274,1), (184898700,459155650024,1), (186099239,283197816437,1), (186364800,112889884024,0), 
  (187766219,750923232287,0), (192222839,417580218437,0), (192553200,795111655024,1), (194910419,907702701287,0), (195420719,918901234787,1), (196441319,941298301787,1), 
  (196465500,966822502024,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1183099333501, [
  (3049499,1008311420813,1), (3786599,1194331505063,0), (4014479,820697471213,1), (4466999,1366042352063,0), (7397460,1395850731976,0), (10784340,805895396776,1), 
  (17319960,2092648371976,0), (17860500,497189156626,0), (19095599,1824249014438,1), (20577359,2413768851113,0), (21685860,2140553209726,0), (25469640,673068346651,0), 
  (25680359,468023655488,0), (26977979,148785461213,0), (28644840,119985219901,1), (30783359,1755855007988,1), (35721000,3044855527876,1), (35886359,3043686360488,1), 
  (36113159,3100923309488,1), (41216159,1155178113863,1), (43118460,24030378226,1), (43330140,3220734717901,0), (46424999,2254148272688,0), (46505340,2667651591151,0), 
  (47469240,998447958901,0), (48886740,636050972026,0), (49834559,96605627738,0), (51850260,119840053726,1), (57368099,1782254513813,1), (58048499,1953965360813,1), 
  (61190640,2534824541026,0), (62471099,3070085866313,1), (63151499,8220165188,1), (64365840,1981741414276,1), (65329740,312537782026,0), (66747240,3183717343276,1), 
  (67030859,1202816319863,0), (75267360,82822679101,0), (75456479,2682453665588,1), (78839460,1885786572601,1), (79261859,1055946664238,0), (84364859,2343778016738,1), 
  (89467859,398032821113,0), (89694659,455269770113,0), (94570859,1685864173613,1), (94797659,1743101122613,0), (96911640,1163004187276,1), (101050740,2174293976401,1), 
  (102468240,1811896989526,0), (105431760,1295686071226,0), (108519059,1972359988988,0), (111629999,2541888369563,1), (114560460,513966218851,0), (120612359,1790739328613,0), 
  (121155599,1712263679438,1), (126258599,3000095031938,1), (128848860,1258668696601,1), (132420960,3061632590101,0), (135807840,2471677254901,1), (136771740,802473622651,1), 
  (137946359,2931701025488,0), (138189240,440076635776,0), (138789299,2928859916063,0), (139243979,2612462831213,1), (142884000,2162971014751,0), (143276159,1043192778863,1), 
  (144346979,666717635588,0), (153482159,385278935738,0), (156997559,1272451645238,0), (159013260,2471532088726,0), (160203960,3072520053226,1), (162100559,2560282997738,1), 
  (168141960,1689812236351,0), (173910240,2301832830151,0), (179102999,168421408313,0), (179840099,354441492563,1), (185623499,1813983692063,1), (187267799,2228951572313,1), 
  (187722479,1912554487463,0), (189389340,413946724276,0), (194734260,1099711734976,0), (195149099,984359001938,1), (196857659,1631115787613,0), (197928479,1254640644338,1), 
  (201733859,2861710191113,0), (205476059,572543301488,1), (208213740,1292409463276,1), (214326000,2652906855376,0), (215682059,3148206006488,1), (221723460,2865658253851,1), 
  (221935140,2828786045401,0), (225110340,2275702918651,0), (226074240,606499286401,1), (227491740,244102299526,0), (231645960,328879345726,0), (232684499,756344417063,1), 
  (232878359,1020840150488,1), (233421599,942364501313,1), (237981359,2308671502988,1), (239583960,2179748076976,0), (239795640,2142875868526,0), (243934740,3154165657651,1), 
  (245352240,2791768670776,0), (246406979,554732300588,1), (248730599,1572282010688,1), (249506460,2876545716976,1), (251509979,1842563653088,0), (253872360,2924450554726,1), 
  (255315359,216056651738,1), (255542159,273293600738,0), (256158299,213215542313,0), (256612979,3130395005588,0), (257444460,1493837900101,0), (260645159,1561124953238,0), 
  (261795240,2468255480776,1), (264160559,2448297662738,1), (265748159,2848956305738,1), (266176260,1589647575601,1), (273175859,1489889837363,0), (275954159,2191042462613,0), 
  (278278859,2777721189863,1), (278691840,217972388026,0), (279655740,1782345303901,1), (281073240,1419948317026,0), (281356859,320931806738,0), (284572559,1132469976488,0), 
  (286265999,1344267425813,1), (286459859,1608763159238,1), (292106099,2818118862563,0), (292786499,2989829709563,1), (294430799,171221041688,1), (296552340,2765638759276,0), 
  (299988479,1142655309338,0), (302312099,2160205019438,0), (309739799,801138551063,1), (310646999,1030086347063,0), (311237640,2632811709151,0), (315376740,410524950151,1), 
  (319757760,2765493593101,0), (321489000,1771022342251,0), (322845059,1090475475863,0), (325314360,180809847226,0), (328886460,1983773740726,1), (329098140,1946901532276,0), 
  (329535659,2778965471363,1), (333051059,432561632738,1), (333237240,2958191321401,0), (334654740,2595794334526,0), (336963359,1419899002988,1), (338808960,2680571380726,0), 
  (339349500,1085112165376,1), (345144359,250940972363,1), (346367999,344176170188,0), (346746960,1297863563851,1), (346958640,1260991355401,0), (355350359,2826603677363,1), 
  (356669460,1994661203851,0), (362810999,1260278424563,1), (363321299,1389061559813,0), (363775979,1072664474963,0), (372911159,791225775113,1), (373339260,707763062476,1), 
  (375070500,2946868359751,0), (380338859,2665735854863,0), (385854840,2569664423026,1), (390544859,2007822011738,1), (391735559,2308315993988,1), (392390460,622840850101,0), 
  (392931000,2260958182876,1), (395647859,62076816113,0), (396756360,670745687851,0), (398725859,838863981113,1), (403828859,2126695333613,1), (408931859,180950137988,0), 
  (409060260,2569519256851,1), (409475099,102474488813,1), (410791500,1575048006001,0), (411289499,560370080813,0), (411799799,689153216063,0), (417357479,1660587483713,0), 
  (418400640,1750927196026,0), (421495499,3136032785813,0), (423957240,2399819998276,1), (426920760,1883609079976,0), (436698659,721234940738,1), (441817740,1713909821401,0), 
  (444126359,2595745020488,1), (445971960,1798686867601,0), (450337860,1846591705351,1), (454121640,379106842276,0), (459678240,1027999644526,1), (462513359,768873146738,0), 
  (463177559,936495640238,0), (463832460,1112776690726,0), (469973999,2436124442063,1), (471770460,2963645421976,0), (472719359,110959303613,0), (476121240,704486454526,1), 
  (477538740,342089467651,0), (477822359,1398790656113,1), (480179999,1778210598938,0), (480502260,3059455097476,1), (481597499,2135941530188,0), (482233500,2064983846626,0), 
  (486020099,18485487563,1), (486247979,2878428001838,1), (490280159,1309157949488,1), (493017840,1687779909901,0), (497707859,3183668029238,1), (498362760,2373544920601,1), 
  (500094000,1379073669751,0), (503919360,3022437722851,0), (507913859,2525754186113,1), (510878340,1001869733026,0), (511842240,2566242648901,0), (513016859,580008990488,0), 
  (513259740,2203845662026,1), (516759059,1524418648988,0), (528658499,1078302255188,0), (529702740,1880332472026,1), (531120240,1517935485151,0), (533761499,2366133607688,1), 
  (534083760,1001724566851,0), (534726479,2178519658088,0), (535815000,7253316001,1), (538864499,420388412063,1), (539374799,549171547313,0), (539829479,232774462463,0), 
  (540281999,778119343313,1), (543212460,220004714476,0), (544704599,1894239848813,1), (545384999,2065950695813,1), (548980740,832025308276,1), (561284640,2730798877276,0), 
  (566598359,1167931999238,1), (566841240,146115131401,0), (570995460,230892177601,1), (579145140,2044888700401,1), (583657499,2023956195188,1), (584985359,2574636673613,1), 
  (587342999,2954056616438,1), (587665260,2177570584351,0), (589396500,1183099333501,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 2318968683124, [
  (2522340,2376881099224,1), (3696959,810959932637,0), (4014479,2183215784912,0), (7072499,2503535319062,1), (12497760,395507976649,0), (19376399,3132830687687,0), 
  (20412000,1367093335624,0), (21874979,2575164457412,1), (24518160,50530930774,0), (24748740,1555966379599,0), (25515000,1129124498749,0), (27737759,2621700585512,0), 
  (28134659,1911837989762,1), (34724160,2808169805149,0), (37236899,291202812062,1), (42793499,53856115937,0), (45174899,2261833637687,1), (45598259,3013649258012,0), 
  (45897840,1970934259849,1), (51000840,1732965422974,1), (55136160,1856294457649,1), (55476360,2487145178149,1), (60653999,445804788437,1), (63021240,1387988377099,1), 
  (63458759,172021382387,0), (63855659,2695735334762,1), (68618459,644537282012,0), (68890500,723177659374,0), (70886340,1190592004849,1), (71412840,781090075474,0), 
  (78099660,2402222965774,0), (81388260,2033293501024,1), (86094360,1059332156899,0), (92999459,2770703295137,1), (94376340,1327018583599,1), (103614660,1212378781399,0), 
  (109158840,1022614002349,0), (110859959,3162651967637,0), (111556440,849214487599,0), (114235499,1621650805937,0), (114788340,375143236099,0), (116616899,596051779562,0), 
  (117437159,638004804137,0), (119891340,137174399224,1), (124366860,891354154399,1), (126539399,2250946174562,1), (129469860,653385317524,1), (132095999,2013599478437,0), 
  (135297659,1029953476637,1), (135990360,3043961149399,0), (142117740,2549836227724,0), (146580959,712972764512,0), (146898479,2085228616787,0), (146990160,806431942024,0), 
  (152337899,1379949124562,1), (152761259,2131764744887,1), (155116199,2878064050562,0), (157920959,2604280644512,0), (158163840,3202772944849,0), (164441459,1104921437012,1), 
  (167816999,2797496823437,0), (168369840,2726835271099,0), (175781459,2996229317012,1), (180390240,2381858225224,0), (181156500,1955016344374,1), (182301959,1496870109512,0), 
  (185262660,638453939524,0), (186259500,1717047507499,0), (188255340,2184461852974,1), (188482259,2915662089887,0), (188879159,2205799494137,1), (198307440,37320808849,0), 
  (200162459,1888818782012,0), (200479979,27498086162,0), (203410440,3032928520099,1), (203860260,2789194512274,0), (206642340,2558857268599,0), (208513440,2794959683224,0), 
  (208697699,820333519937,1), (211745340,2320888431724,0), (216220860,3075068186899,0), (218340479,419446758662,0), (221398499,739766292812,0), (222741360,2232067470649,1), 
  (223779899,2947743814562,1), (224203259,465982886762,0), (224600159,2989696839137,1), (229635000,1311100668124,1), (231630840,1778515013599,0), (236200979,811395431162,1), 
  (236632860,2123192839399,1), (237260340,1131044247349,0), (241640399,106115938937,1), (242063759,857931559262,1), (242132760,2621216509774,1), (247223459,1330447458887,0), 
  (247235760,2383247672899,0), (248256360,1042223286274,1), (249280740,786067201474,0), (251562899,1761010333937,1), (251888940,2389012843849,0), (252042840,826639666099,0), 
  (253359360,804254449399,1), (254153160,2276239463899,1), (255120840,1914941592349,0), (259500899,498064611437,0), (259924259,1249880231762,1), (262279199,1996179537437,1), 
  (265083959,1722396131387,0), (267907500,1143122665624,1), (269423399,2152959006437,0), (271604459,223036923887,1), (272300940,1437137496349,0), (273010500,905153828749,1), 
  (274979999,1915612310312,1), (277361399,890013283937,0), (280139699,2388128209937,0), (280635840,725097407974,1), (282944459,2114344803887,0), (290161440,2221034841349,1), 
  (291631860,636276446899,1), (292656240,380120362099,0), (293422500,3186855029374,0), (295645259,2033777576762,0), (296734860,398307610024,1), (298525500,2948886192499,0), 
  (300521340,182723989849,0), (300804959,2506293476387,1), (301837860,160338773149,1), (305523360,527401815649,0), (305624340,3178331701099,0), (307642979,2379190121162,0), 
  (307734660,1394354950774,0), (318908340,557119405474,1), (323004899,95228475812,1), (323383860,1311299160649,0), (324011340,319150568599,0), (325185959,1398882941387,1), 
  (325503479,2771138793662,1), (328561499,3091458327812,0), (330942899,2065859301437,0), (331366259,2817674921762,0), (336798000,2780908189999,0), (340865399,487177148312,0), 
  (343363979,3163087466162,0), (346007160,1226376948274,0), (346421999,249830452187,1), (348999840,2772384861724,1), (349623659,2499760998512,1), (354386459,448562945762,1), 
  (359051940,625243817599,0), (362283840,151172566099,1), (367087259,367995718637,1), (367484159,2891709671012,1), (369442199,1114295024312,0), (371522160,36532763899,0), 
  (376625160,3032140475149,1), (378767459,2574728958887,0), (379084979,713408263037,1), (382142999,1033727797187,0), (383485860,2819990479399,1), (384510240,2563834394599,1), 
  (387798840,2194904929849,1), (390107459,1232460290762,1), (392274360,2949084685024,0), (394446899,1663023165812,1), (396627959,2966677631387,0), (397377360,2711115848149,1), 
  (403205159,442030467887,0), (404922240,1611959047099,0), (405163199,1898192369312,0), (405688500,1185117166249,0), (410025240,1373990210224,0), (410791500,947148329374,1), 
  (412787340,1414562674849,0), (414805979,1497305608037,1), (420000660,2626193635774,1), (420668759,1543841736137,1), (423023699,2290141041812,1), (428652000,1731045674374,1), 
  (430167899,2446920510812,0), (430647840,2198460019849,0), (435724499,2209573814687,0), (438926159,1225927812887,0), (443688959,2408306308262,0), (449064000,779170326874,1), 
  (452376360,1224199455649,0), (456162840,1008615835474,1), (458503740,730074533974,1), (461265840,770646998599,1), (461549459,2800254980762,0), (465888899,3230817855812,0), 
  (466664760,1851317331649,0), (471317940,1857082502599,1), (471767760,1613348494774,1), (476605199,232410511187,0), (479409959,3192203653262,1), (479652840,1145042414224,0), 
  (484755840,907073577349,1), (486247979,3065100298037,1), (489305999,151843284062,0), (491673240,800065368349,1), (491687399,2359820805812,1), (497270459,350575777637,1), 
  (499538340,602668996099,1), (501609899,781138652687,0), (501879240,324127694599,0), (503790959,2084793118262,1), (504641340,364700159224,0), (505167840,3188774777974,1), 
  (509643360,709377985024,0), (509971259,270008550512,1), (510040260,1445370492274,0), (510368159,2793722502887,1), (515130959,742524450137,0), (519796440,1213166826349,0), 
  (521266860,2861984980024,0), (521651459,2476741790762,1), (524899440,975197989474,1), (526369860,2624016143149,1), (527408399,3143718150812,0), (532991459,1134473122637,0), 
  (537330899,1565035997687,0), (537369660,386486935774,0), (539511959,2868690463262,0), (539829479,1007369767412,1), (542913840,196722156724,1), (544230360,174336940024,1), 
  (545254740,3151757403349,1), (546089159,344043299762,1), (548543340,2782827938599,1), (550851959,1526421795137,1), (555191399,1956984670187,0), (558068940,1045188823849,1), 
  (558121860,65462308774,0), (563171940,807219986974,1), (564642360,2456038140649,1), (565666740,2199882055849,0), (569745360,2218069303774,0), (570769740,1961913218974,1), 
  (575642160,218508933274,0), (586572959,2310319140137,1), (589396500,2318968683124,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 2973534516349, [
  (612479,5703871937462,0), (3069360,9089820967624,0), (3919979,1127508270587,0), (4014479,3398840458712,0), (5795640,12423752768824,0), (7321979,12834641833712,0), 
  (7628940,597997702699,0), (7654500,6613057903849,0), (8172360,2174726531374,1), (8383979,327069881837,0), (11061479,8632821711212,1), (11344979,1434653233712,0), 
  (11785979,12034203444962,0), (13297979,6339023329337,1), (13990979,8983294333712,1), (15313979,12757614883712,1), (15556860,13519833429499,1), (16164479,5175274493087,1), 
  (22087440,9029560217074,1), (22113000,1032455376349,1), (23599440,2309921666449,0), (23759460,11745902770999,0), (24070979,13051922021837,1), (24921479,5469581631212,1), 
  (25515000,10434557460724,1), (26726760,12395625094249,1), (27733979,13016618003087,1), (27756479,3548722065587,0), (28314360,10244262380749,0), (28759140,9330157889449,1), 
  (29173979,9594374803712,1), (29434860,1386163130749,0), (29741940,12669083604574,1), (30055979,2769145142462,0), (30622979,2384973229337,0), (31158479,1243690586837,1), 
  (31473479,8814797880587,0), (33417360,3329167944499,1), (33552479,2735445851837,1), (33781979,4248062582462,1), (34632479,10677887233712,0), (34870500,11769049369474,1), 
  (34875479,6509766401837,1), (36356940,13046515659574,0), (36516960,8470331722249,1), (36716040,3218454541699,0), (37669860,11578754289499,1), (39097440,14003575513324,0), 
  (39484260,9120054045499,0), (41459940,6131421223324,1), (44482979,13233898191212,0), (44514479,13991008920587,1), (44955479,10578394089962,1), (45616979,12465554364962,1), 
  (45805979,2996053699337,0), (46467479,4883213974337,1), (46922040,3400430711074,1), (47160479,7527484978712,1), (47295360,5207662687624,1), (47916479,11685977441837,0), 
  (48010979,13957309629962,1), (48839760,10454545954249,1), (50184479,10149289789337,0), (50975460,2889729194749,1), (51412979,11652278151212,1), (52492979,5582554491212,0), 
  (53343479,12012379142462,0), (56494260,81904299874,1), (56650860,6542154596374,1), (56745479,9707347663712,0), (57595979,2125007273087,1), (58469940,11105436519574,0), 
  (59413979,7788092826212,0), (59679540,124859662324,1), (60052979,5130983996837,0), (60903479,11560808648087,1), (61210440,12062496373324,0), (61597260,7178974905499,0), 
  (61753860,13639225201999,1), (62343479,8138565448712,0), (63732960,13626323187874,0), (64642979,7358988525587,0), (64885860,2722580713249,1), (65871479,8861976887462,1), 
  (66339000,11162462138224,1), (67882140,12363094045699,0), (67985460,7863744490999,0), (68044979,5053957046837,1), (68769479,8455338780587,0), (68835960,6711228751624,1), 
  (68895479,11483781698087,1), (71203979,6917046399962,1), (71227440,7829865470824,0), (71442000,4247367701974,1), (72054479,13346871051212,0), (72134640,6600515348824,0), 
  (72540360,6362104100749,0), (73660860,11516169892624,1), (75361979,8770507384337,1), (75668940,6481893845824,0), (77237640,13697585954449,1), (77643360,13459174706374,0), 
  (77652479,11778088836212,1), (78763860,4601075456374,0), (79825979,7970068995587,1), (80487479,9857229270587,0), (81054479,9473057357462,1), (81895860,7696596009499,0), 
  (82340640,6782491518199,0), (82377479,13247377907462,0), (82755479,8320541618087,0), (83227979,5665037516837,0), (83323440,10121417233324,0), (84078479,12094862168087,1), 
  (84199500,971796653224,0), (84204479,1111140043712,1), (85845960,11685244047874,0), (86998860,781501573249,0), (88426440,3206322797074,1), (88456979,5235933216212,0), 
  (89995140,10422014905699,1), (90098460,5922665350999,1), (90765479,669197918087,0), (91521360,1325504407624,0), (93065760,6572387674249,1), (93222479,3675174641837,0), 
  (94072979,10104999293087,1), (95041440,3583754852074,1), (95098140,3506920469449,1), (95512979,6682756093712,1), (96354360,2115993481999,1), (99198479,11191721179337,1), 
  (99350640,11756506814449,0), (99756360,11518095566374,0), (100048979,3609380788712,1), (100647479,3982319604962,0), (100741979,6253651793087,0), (100876860,2659996316374,1), 
  (101209500,5945811949474,0), (101497979,10412144256212,1), (102064979,10027972343087,0), (103905540,10254866424199,0), (105436440,8180338093324,1), (106312500,13042882555099,0), 
  (106317479,140600473712,1), (107958960,9744164907874,1), (110539440,1265243657074,0), (110565000,7280303858224,1), (112051440,8557770148324,1), (112783979,11439491201837,0), 
  (112995479,6514259640587,1), (113261040,11589358332949,0), (113845979,12944084291837,1), (114214860,5937493038874,1), (114507479,819079524962,0), (114791940,9514830002074,0), 
  (115074479,434907611837,1), (115178760,4631308534249,1), (117314460,11078656816624,1), (118602479,1158319050587,1), (120775979,11362464251837,1), (121463640,9815427674449,0), 
  (121869360,9577016426374,0), (122476979,10209948512462,0), (122989860,718917176374,1), (125635979,12073037865587,0), (126121860,3814437729499,1), (127936260,1355737485499,0), 
  (128092860,7815987781999,0), (128425500,11101803415099,0), (129037979,9768006386837,0), (129911940,12379269705199,0), (132345479,5191642719962,0), (133785479,1769399520587,0), 
  (135922140,4234825146949,1), (135958979,11973544721837,0), (136327860,3996413898874,1), (136809479,4391204331212,0), (136935479,7419647248712,0), (137781000,12436295323849,0), 
  (138163979,8922635610587,1), (139770479,5498787683087,0), (140211479,2086172852462,0), (140337479,5114615769962,1), (140580360,12246000243874,1), (141187979,11544440421212,1), 
  (142884000,5521200887599,0), (143576640,7874348534449,0), (144346979,13407529774337,0), (146647260,4024721302999,0), (147110940,7755727031449,0), (148679640,959254098199,1), 
  (150417479,9183243458087,1), (151078979,11070403733087,1), (151267979,1600903067462,0), (151906979,12955959279962,0), (152024940,10438190565199,1), (153337860,8970429195124,1), 
  (153378479,10290826809962,1), (153782640,8056324703824,1), (154197479,1951375689962,1), (154228979,2708486419337,0), (155079479,9138311070587,1), (155308860,12971979247624,0), 
  (155520479,5725696239962,1), (155646479,8754139157462,1), (156181979,7612856514962,0), (156277440,4675611868324,1), (156874979,10257127519337,1), (157287960,12959077233499,0), 
  (158440860,2055334758874,0), (158575979,9104611779962,1), (159868440,4480155982699,0), (161540460,7196498536624,0), (162207479,8312197031837,0), (162693360,10304921103874,0), 
  (162963360,2599337593249,1), (164507760,7846220859874,1), (165514979,3735833364962,1), (166365479,10165658016212,1), (166643460,281404100374,0), (167796360,3389826667624,1), 
  (167805479,6743414816837,1), (168760260,2083642162999,1), (169537979,6348009806837,0), (169610760,931126423624,1), (170617979,278286146837,1), (170640479,4822555251212,1), 
  (172057979,10868207989337,0), (172183979,13896650906837,0), (173034479,6314310516212,1), (175998960,1615896009124,0), (176436479,4009279037462,0), (177754500,304550698849,0), 
  (179240940,1582016988949,1), (179600040,5766120912949,0), (180148140,352666866949,0), (180553860,114255618874,0), (181981440,2539076842699,1), (182007000,8554137043849,0), 
  (183493440,9831603333949,1), (184225979,5070325273712,1), (184703040,12863191518574,0), (184806360,8363841963874,0), (187366979,495566334962,1), (188689979,4269886884962,1), 
  (188955540,7100612821699,0), (189540479,10699711536212,0), (190873260,142563022999,1), (191745479,7648802424962,1), (192501479,11807294888087,1), (193068479,11423122974962,1), 
  (193351979,4224954497462,1), (193792979,812339666837,1), (193859460,5437395565999,1), (193918979,3840782584337,1), (194431860,1992750361999,0), (196227479,13286212328087,0), 
  (196465500,2973534516349,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 4916824955528, [
  (527400,12828904881278,0), (1566900,10011644185028,0), (1701000,306761998028,1), (2321939,5369443575739,0), (3267900,5401581227528,1), (3415619,13540218513064,0), 
  (4014479,11794556745214,1), (4328219,7632829150189,1), (4679100,6247658084153,0), (4968900,791518270028,0), (6212819,408278942314,1), (6480900,10705849571903,0), 
  (7254839,12697017329239,1), (7668119,7777639816189,1), (8181900,6095786614403,1), (8936939,5746875630739,1), (11056500,2975745815528,0), (11668979,1421915090839,0), 
  (11677439,6703935484489,0), (11712719,6967508869564,0), (11772900,10375596523778,1), (14034600,8916641901653,0), (14039939,12843946236364,1), (14885100,6611610422903,0), 
  (17668739,7926545748364,0), (17860500,12559824069278,1), (19427400,3642478256903,1), (19561500,7949761111778,1), (20412000,5644729633028,0), (21689100,2183523634778,0), 
  (24146100,9536708849153,0), (24470219,3691937820814,0), (24923819,3077262759814,0), (25528619,11599139373064,0), (25590719,6844265749564,1), (26127479,9853477605214,1), 
  (28066500,12923776408028,0), (29529479,5243414647714,1), (29573219,10789008426439,0), (31049939,3805796490739,0), (32745600,242444494778,0), (33790439,4762856344489,0), 
  (33825719,5026429729564,0), (34547400,4700635982528,1), (34884119,12933631281814,0), (35721000,6190658141153,0), (37422000,1580595183653,1), (38884979,6577906556464,0), 
  (39549600,9826522748528,1), (40400100,7521491269778,0), (40632239,4832950868989,0), (40872600,6240918226028,1), (41250600,5216459791028,0), (42201900,11979682757528,0), 
  (42784319,6898762316689,0), (43451219,10665765306439,0), (43807439,530225441989,0), (47036819,1136183619814,0), (47887319,13995832922314,1), (48248939,13194418858864,0), 
  (48527100,13519965001028,0), (49755600,10190475087278,0), (50255100,8836726441028,0), (52806719,12000257215189,0), (55903439,2821777204489,1), (57032100,4481815255403,1), 
  (57882600,2176783776653,0), (57909719,5085162778939,1), (59111100,12859458904778,1), (60629400,4073829176903,1), (61006439,9918847810114,0), (61041719,10182421195189,1), 
  (65537100,9455830551653,1), (67265100,4772591991653,0), (67621439,10296279865114,0), (68696219,13821944582689,0), (69149819,13207269521689,1), (69816719,2962107469564,1), 
  (70353479,5971319325214,1), (73593839,6873779909239,1), (73799219,6906850146439,0), (74857619,801886656814,0), (74892600,12124814369153,1), (74919719,10059178075189,1), 
  (75270600,11100355934153,1), (75456479,13068389930839,1), (75743100,9819782890403,1), (76593600,7514751411653,1), (76620600,7441575809153,0), (78016439,880698064489,0), 
  (78051719,1144271449564,0), (78489900,11716828290653,1), (78696839,13970850514864,0), (79110119,9051473001814,1), (79755239,7865887025239,0), (82547100,5391696102278,1), 
  (82949339,8208271817989,1), (83119439,7977768670114,0), (83154719,8241342055189,1), (83397600,3086664623528,1), (84007739,2103308328364,0), (84213119,2136378565564,0), 
  (84631439,1258130119489,0), (85125600,12415591105403,0), (86144400,4983710023778,1), (86994900,2678678545028,0), (87371939,2215189973239,1), (87677219,6783607026439,0), 
  (88213979,9792818882089,1), (89110739,9200378933989,0), (92510219,9575833963939,1), (93131100,4731190006028,1), (93568619,3470870474314,0), (93603600,3450616962278,0), 
  (93630600,3377441359778,1), (94213739,2285284497739,0), (94481100,1072409881028,0), (94649400,9957725320028,0), (95499900,7652693841278,0), (95912219,4965771006439,1), 
  (97032719,8118098935189,0), (100407600,13034695216028,0), (101258100,10729663737278,1), (101468819,11448166551064,0), (101868239,5924807885239,1), (102135600,8351456656028,1), 
  (102491939,5079629676364,0), (102959100,6119600779778,0), (103836600,3741393698528,1), (104004900,12626709137528,1), (104477400,11346136093778,0), (105223979,754669136464,1), 
  (106644600,10143296080403,1), (106971239,13021878490864,0), (109763100,1691513991653,0), (110326979,7851739742089,0), (110370719,13397333520814,1), (110613600,13398647554778,0), 
  (111223739,7259299793989,1), (111429119,7292370031189,1), (111464100,11093616076028,1), (111659400,5893590870653,1), (114210900,12990661476278,0), (114226319,8172595502314,0), 
  (114579479,2089161045214,0), (115149600,1105146334778,0), (118025219,3024691866439,0), (119118600,4360497809153,1), (119145719,6177019795189,0), (119690939,456087002614,1), 
  (119786400,11892064601903,1), (119969100,2055466330403,1), (119996100,1982290727903,0), (120846600,13689424291028,1), (121487400,7282001644403,0), (121697100,11384392812278,0), 
  (121865400,6257543209403,1), (122277719,11274278211439,1), (122715900,3952511730653,0), (123581819,9507087411064,1), (123654600,6079161631028,1), (124248719,13274090400814,1), 
  (124604939,3138550536364,0), (127175339,4326113537989,1), (127623600,9334513105403,1), (128857439,11388136881364,0), (131236319,13146610798564,1), (132439979,5910660602089,0), 
  (132448439,11192680995739,0), (132483719,11456254380814,0), (133336739,5318220653989,0), (134055900,1243088764403,0), (136128600,296363359778,1), (136339319,6231516362314,0), 
  (136736219,5693675683939,0), (136979100,12003496922903,1), (137381339,4508089707364,0), (137794619,13600877236189,0), (137856600,9625289841653,0), (138497400,3217867195028,0), 
  (140198400,12619969279403,1), (141795479,7245152510839,0), (143216100,9112097787278,1), (145511100,2892171574778,0), (146898479,330058074589,0), (147002400,8191882491278,0), 
  (147380400,7167424056278,1), (147795239,13749783168364,0), (149493719,2418104635189,0), (150138839,1232518658614,1), (150552119,10325306187439,0), (150870600,2378979520403,1), 
  (151065900,11191119356903,1), (151464719,4417916824564,0), (151820939,8294542001989,1), (153940500,8071078558028,1), (154561439,9251601855739,1), (154596719,9515175240814,1), 
  (154866600,5561155392278,0), (155449739,3377141513989,1), (155507400,13165897787528,0), (156073439,2531963305114,0), (157586400,7531376395028,1), (158849219,3752596543939,0), 
  (159119219,8057440212064,1), (159375600,7352994816653,0), (160552739,10474212119614,0), (161076600,2742931859153,0), (163296000,10740062375528,1), (163952219,10849667149564,1), 
  (164012400,4127748041903,1), (165010619,4744703659939,1), (165240900,798258128153,0), (165655739,3559117683364,0), (165713400,13529850126278,0), (167807819,5624929131064,1), 
  (168926400,4821953428778,1), (170950500,4006944108653,0), (171801000,1701912629903,1), (172651500,13409046193028,0), (175629600,5337777237278,1), (176385600,3288860367278,1), 
  (176674439,7310522715739,1), (176709719,7574096100814,1), (177236100,983828888528,0), (177768119,1469132611189,1), (180171900,2368645071278,1), (180962219,1811517403939,0), 
  (181232100,4166004760403,0), (181768979,9125572927714,1), (181872900,11770747155653,1), (182020619,9718718956189,0), (182723400,9465715676903,0), (182871119,8566203216814,0), 
  (183101400,8441257241903,0), (183573900,7160684198153,1), (184134600,10311792533528,0), (184424400,4855652719403,1), (184890600,8262875663528,1), (185085900,3062850458153,0), 
  (186021479,3362994230839,0), (186591600,3652812706028,0), (186786900,12464952542528,0), (187960500,13954974701153,1), (188811000,11649943222403,1), (189920819,3683849991064,1), 
  (190377900,2732597410028,0), (190587719,7450852980814,1), (191132939,1729920188239,1), (191228400,427565931278,1), (192021239,9867624888364,0), (192644939,9022446679489,1), 
  (193490100,12980776351028,0), (194364839,11362525420489,1), (195096600,8626828002278,1), (195291900,3426802796903,1), (195690719,535758544564,0), (196142400,1121771318153,0), 
  (196465500,4916824955528,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 342790363147, [
  (4014479,14436262786061,0), (21432600,21743187881647,1), (55112400,19341102445897,0), (58174200,779533169647,1), (88213979,24044604529061,0), (88792200,16939017010147,1), 
  (100461179,12143363051936,1), (111177479,17493462431561,1), (114239279,8212677793436,1), (124002900,5256146936272,1), (155573579,21642519093311,0), (159213600,18795173937772,0), 
  (160744500,9514389299647,1), (178537079,15091376995811,0), (181598879,5810592357686,1), (183708000,21634002180022,1), (193846079,19131247955936,1), (196907879,9850463317811,0), 
  (217387800,19231916744272,0), (218918700,9951132106147,0), (219871379,3299321220311,1), (245896679,12689291560061,1), (248958479,3408506921936,0), (249536700,888718871272,0), 
  (251067600,16829831308522,0), (252598500,7549046670397,0), (284747400,14427745872772,1), (316318079,1006421486186,1), (321489000,18685988236147,0), (342343379,10396391825936,1), 
  (345405179,1115607187811,0), (353637900,342790363147,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 14772310528207, [
  (850500,15221185079332,1), (7559039,11360645996816,0), (15853320,10023945681982,1), (20446020,7403488842982,1), (32999400,22099884281707,0), (34530300,12819099643582,1), 
  (34775039,1728040764566,1), (37836839,17669153201816,1), (40898639,8388368563691,1), (50322179,22140914270591,0), (51064020,23562972683482,1), (51308759,7099977284516,1), 
  (58174200,15209053334707,1), (59609639,4918689600941,1), (59705100,5928268696582,1), (62671439,20859802038191,1), (63862139,1837226466191,0), (66923939,17778338903441,1), 
  (74272259,548835187016,0), (76347479,6308987534966,0), (77334059,16489947624266,1), (79409279,22250099972216,0), (82232939,21818209863566,1), (83076840,2121327233257,1), 
  (85634939,14308659940691,1), (89336520,18540430408732,0), (90323100,22087752537082,1), (91854000,12806967898957,1), (94718279,1068073856966,0), (103420800,23956041209332,1), 
  (104005739,9067746262691,1), (113694840,18280811073757,0), (115225740,9000026435632,1), (117681779,19738828834841,0), (128595600,17065210262332,1), (134283539,15376253467691,1), 
  (145979820,3036060777982,1), (149830679,10567229898341,0), (150436440,22539053437132,0), (155029140,19918596598132,0), (156056339,2625789866816,0), (157002300,1791343779457,0), 
  (160064100,8451671578582,0), (160744500,23943909464707,1), (181190520,16575087779482,0), (184116240,20136968001382,1), (185143439,2734975568441,0), (187178040,1575398725132,0), 
  (191164979,23997071198216,0), (192213000,15330370780957,1), (193743900,6049586142832,1), (195274800,21990698580082,0), (208991459,20966561390891,0), (212053259,11685776752766,1), 
  (213339420,23453786981857,0), (214128479,17445929100716,1), (217387800,8439539833957,0), (219326940,8454097927507,0), (224361900,22209069983332,1), (227668439,22364138371691,1), 
  (230730239,13083353733566,1), (235016759,5134634655266,1), (240153779,1614002365091,1), (242290440,20573710807882,1), (242977439,1182112256441,1), (248005800,24599023674457,0), 
  (251067600,6037454398207,0), (252503039,332890132691,0), (253693739,6532211636066,1), (255462779,5653873325216,0), (255564839,16274002569941,0), (256755539,22473324073316,1), 
  (264165300,7905743070457,1), (269240879,1723188066716,0), (274439340,2230512934882,0), (279032040,24831953171257,0), (281488079,15043843664966,1), (283216500,12916153600582,1), 
  (287611679,21704171464091,1), (296314200,14784442272832,1), (296899139,4481946794441,0), (298089839,10681268297816,0), (307615439,9832046174066,1), (308499959,9392877018641,1), 
  (309650040,15769539936382,0), (310575179,15153029366591,0), (311180940,6488755298257,1), (319277700,1682158077832,1), (333538679,8601887269091,1), (337342320,3145246479607,1), 
  (339424139,24111109597691,1), (342921600,4072111768957,0), (343329840,13367454500632,0), (347922540,10746997661632,1), (348949739,23261887473941,0), (349834259,22822718318516,1), 
  (351426600,8560857280207,1), (353637900,14772310528207,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 17043211365412, [
  (73019,15597028111781,0), (9963119,20248685622281,0), (14351699,22920095788706,0), (17413499,13639311150581,0), (17656380,9210957035512,0), (19187280,25152069472762,1), 
  (20475299,4358526512456,1), (20679419,376887926531,0), (22754639,6137040274481,1), (23036519,9045886014281,0), (24494400,19882039607662,1), (26098319,24986998451531,0), 
  (27420120,23443919829562,1), (35988419,4416758886656,0), (39050219,20357871323906,1), (49061819,18435856354031,0), (49805280,16089656237887,0), (52123619,9155071715906,0), 
  (55015200,23018962146412,0), (55928880,4188414760762,0), (56643300,1538841734662,0), (62013719,13806729226406,0), (62630820,11761049755687,1), (67432619,13194942676031,1), 
  (68137319,20467057025531,1), (70212539,1005312298106,0), (72525899,23138467191956,1), (78148919,18545042055656,0), (88077780,11067113963137,1), (88695000,20616876710662,1), 
  (90225900,11336092072537,0), (91100819,13915914928031,0), (93176039,19676067275981,1), (93384900,5797084098037,1), (94162619,4635130289906,1), (106409819,17955785888156,0), 
  (109510380,7245614406262,0), (116421419,16033770918281,0), (119201339,3844140540356,1), (119274120,21478577200312,1), (120187919,14025100629656,1), (120805020,12197792562187,0), 
  (122263139,19785252977606,1), (122374800,18214791274912,0), (124002900,21956567938537,1), (125436600,24875119074037,0), (125533800,12675783300412,1), (127064700,3394998662287,1), 
  (128595600,19336111099537,0), (132435119,2123859152531,0), (134510339,7884011500481,0), (135496919,18064971589781,1), (142446719,201844182656,1), (145508519,16142956619906,0), 
  (151423020,3135379327312,0), (155194499,24776252716331,1), (157585500,6531921201037,1), (158256299,15495468078206,0), (160535639,17273981840231,0), (160647300,13192249000162,1), 
  (160744500,992913226537,1), (161522219,2233044854156,0), (162178200,3911464362037,0), (166659239,23934309639356,0), (174595619,16252142321531,1), (178157999,18225110618831,0), 
  (179931780,9101771333887,1), (181219799,8944325980706,1), (182177100,22393310745037,1), (183708000,13112526106912,1), (186560939,1442055104606,0), (186842819,4350900844406,0), 
  (187547519,11623015193906,1), (191226420,14053949489812,1), (194327100,10790163564412,0), (209018880,9320142737137,0), (210306899,9053511682331,0), (212080680,15980470536262,0), 
  (212868119,13740871184156,1), (213572819,21012985533656,0), (214326000,4050112872037,0), (215648039,1551240806231,1), (215759700,6968664007537,0), (217387800,10710440671162,0), 
  (218709839,17492353243481,1), (218918700,1429656033037,1), (223375320,20932648692187,1), (225820019,9111744056531,1), (228881819,25052856493781,1), (230957039,5591111766356,1), 
  (244229580,22859169738637,0), (247291380,4297600462387,0), (249536700,17589139873537,1), (252598500,24249467672662,1), (254129400,14968683034537,1), (260326019,8609143207781,1), 
  (277666499,6651426246581,0), (280018620,5428279061437,0), (280057500,20726062412287,1), (281549520,21369391498687,1), (281588400,11445277774162,1), (283216500,15187054437787,1), 
  (283289519,2058001110281,1), (283994219,9330115459781,1), (284747400,5906269799662,0), (286069439,15090267807731,0), (286278300,21847382236912,1), (287809200,12566597598787,0), 
  (299303219,13369986419906,1), (302403780,23295912545137,0), (312094739,24480238147481,1), (312167520,12306978263812,0), (315229320,18967306062937,0), (315268200,9043192338412,1), 
  (316799100,24984304775662,0), (318330000,15703520137537,1), (318427200,3504184363912,1), (319000799,20081267546456,0), (322266719,6818844322406,1), (325328519,22759956759656,1), 
  (329717099,209469850706,0), (339145380,2332257833137,1), (341964299,13530125448956,1), (345847320,9904892828062,0), (347378220,624108189937,0), (348292019,16208814662156,0), 
  (348909120,16565220627187,0), (351970920,23225548426312,0), (353429039,12688182371981,0), (353637900,17043211365412,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 26470974534383, [
  (4014479,6485314850704,0), (6055679,21188989336204,0), (6954779,29667345722704,1), (7050240,38098269663833,0), (11887679,9152565561829,1), (14609279,733134792079,1), 
  (14874840,10704790300583,1), (16405740,32760302028833,0), (19323479,32689883240704,1), (29019179,18459346795579,1), (29748179,11700231933079,0), (29918279,26937703182079,1), 
  (32054940,20009838427958,0), (34972560,37088677430183,0), (36673679,31561630990579,1), (39369240,27301016947583,1), (42505679,19525207216204,1), (45227279,11105776446454,0), 
  (45322740,975131111333,0), (45492840,31450073609333,1), (49941479,1026029769454,0), (53147340,15618146873708,0), (57377160,33586069446308,0), (57595979,14128313964454,0), 
  (57814679,3693280480579,0), (60631740,11347772765708,1), (65469179,16795564675579,0), (65590560,15797465613308,1), (65639279,32033035924579,0), (68286240,37552341155708,1), 
  (70815060,2989809502058,0), (74946179,13000061714329,0), (75675179,6240946851829,0), (77981940,9091268265458,1), (80559479,11398671423829,1), (80778179,963637939954,1), 
  (83329679,19343231046829,1), (83499779,34580702295829,1), (85636440,35295836655458,0), (86124060,13362451156433,0), (88432679,14065922134954,1), (93290940,19463909919833,0), 
  (95649660,38499426019433,1), (96087179,27168206329954,1), (96208560,36542748922058,1), (98808779,18748775560204,1), (98904240,16261129338833,0), (99074340,4699576711208,0), 
  (101433060,23735092810808,0), (103863060,20710822186433,1), (106293179,16613588506204,1), (106728840,30904145101208,0), (111396179,11336279594329,0), (118613160,33040140938183,0), 
  (118831979,34873597273204,0), (119050679,24438563789329,1), (119172060,31083463840808,1), (126826560,15251537105183,1), (129256679,13883945965579,0), (131563440,24377266492958,1), 
  (132051060,2443880993933,1), (134481060,41456105495183,0), (136133460,19222083810308,1), (137346840,9612933284333,1), (137781000,35751759172508,1), (139217940,8545339757333,1), 
  (139705560,28648449383933,0), (141576660,27580855856933,1), (142014179,21708921248704,1), (143836679,4811134092454,1), (144565679,40088514355579,1), (145001340,35817501674333,0), 
  (149231160,11748929121308,1), (149790060,9792252023933,0), (153090000,4087905701258,0), (154526940,18917981411708,0), (157493279,21114465762079,1), (159874679,24256587619954,0), 
  (160140240,15715200830708,1), (164540160,22121570775683,0), (164758979,29414312191954,0), (167699279,10559847938329,0), (168399000,14460547355633,0), (172413479,480101261329,0), 
  (172632179,32081562903079,0), (176053500,40665115745633,0), (180456779,18384823221454,1), (182060460,8303513647808,0), (185144940,39663264720458,0), (185632560,17729879221433,1), 
  (187941179,16249636167454,0), (191362500,9001262274383,0), (195158160,830358958808,1), (197369460,18676155302183,1), (200941560,28102520875808,0), (203031479,10852742915704,1), 
  (208596060,12270594140183,0), (218729279,41859749070829,1), (221280779,18202847052079,1), (221980500,29746545583133,1), (223905060,22643235794558,0), (225776160,21575642267558,0), 
  (228935279,31305131247079,0), (234038279,26027822335204,1), (235641960,23589511875308,1), (239214060,33015877448933,0), (243296460,7757585139683,0), (246040740,20203946341958,1), 
  (249177179,36994919476204,1), (249347279,10195895599579,0), (250950960,33962153529683,1), (251898779,28575488706454,0), (257001779,23298179794579,1), (259553279,41677772901454,0), 
  (261349740,30576587996333,1), (264656279,36400463989579,1), (267207779,12743561970829,1), (267907500,18827975420633,1), (269832060,11724665632058,1), (272310779,7466253058954,1), 
  (273914460,28502868448433,1), (274862279,25845846165829,0), (279795179,5331066004954,0), (281568960,12670941712808,0), (282516779,38948130360829,0), (287619779,33670821448954,1), 
  (289223460,38875510102808,0), (295274279,4736610518329,0), (296877960,23043583367183,1), (296926679,14637847238704,1), (297655679,7878732376204,1), (297921240,24995985468833,1), 
  (302880060,29445678316433,0), (302928779,17838894713329,0), (304532460,7211656631558,0), (307276740,19658017833833,0), (307616940,38571407704208,0), (310413179,15703707659329,0), 
  (312235679,40842415628704,1), (313134779,7284276889579,0), (313230240,35368627123208,1), (319890179,11908204698079,0), (320789279,20386561084579,0), (322925940,6907554232958,1), 
  (325503479,10306814407579,0), (325722179,41908276049329,0), (325892279,15109252172704,1), (327544679,25010488893079,1), (328273679,18251374030579,0), (328443779,33488845279579,1), 
  (333546779,28211536367704,1), (341031179,26076349313704,1), (342853679,9178562157454,1), (348685679,39178633508704,0), (350508179,22280846352454,1), (358891679,28624015684954,1), 
  (360858240,34944016061333,0), (361198440,11820910806083,1), (363557160,30856426905683,1), (363994679,23346706773079,0), (366811740,8618130225083,1), (366981840,39093072723083,1), 
  (371430479,4847529326329,0), (371770560,13067823072683,0), (374200679,12792088949329,0), (374370779,28029560198329,1), (374466240,34822698615083,0), (376507440,22193552460458,1), 
  (376995060,260166961433,1), (378866160,41229068560058,1), (379473779,22752251286454,0), (381126179,32653488006829,1), (381855179,25894373144329,0), (382025279,41131844393329,0), 
  (387128279,35854535481454,1), (390379500,17736118404383,1), (391816440,32566194114833,1), (394175160,9565215088808,1), (399470940,16734267379208,0), (402048479,15220170980704,0), 
  (402267179,4785137496829,1), (404818679,23164730603704,1), (407125440,902340643583,0), (407613060,21005450270183,0), (409921679,17887421691829,0), (410043060,17981179645808,1), 
  (411744179,989634535579,1), (417138660,4105930007558,1), (417357479,41424739370704,1), (417576179,30989705886829,1), (417697560,2149252910183,1), (417746279,4190682010204,0), 
  (420997500,38481401713133,0), (425011979,12490528440079,1), (425230679,2055494956204,0), (425400779,17292966205204,0), (427782179,20435088063079,1), (428047740,8072201716958,1), 
  (428652000,22649474977508,1), (430576560,15546165188933,1), (432885179,15157779151204,0), (438231060,41750733578933,1), (440102160,40683140051933,1), (440320979,38695096830079,0), 
  (440661060,38726462954558,1), (447756660,24851213316308,0), (448194179,41362347541204,1), (453540060,10086880107683,0), (455629979,22863170094454,0), (455848679,12428136610579,0), 
  (457622460,26865082924058,1), (461194560,36291448497683,1), (463503179,25530420805579,1), (463624560,33267177873308,1), (466054679,1873518786829,0), (468849060,20459521762058,0), 
  (471157679,38632705000579,1), (474579000,11730904815008,0), (478812179,9698494069954,1), (478982279,24935965318954,1), (483330240,33852159045083,0), (484158060,30832163416433,1), 
  (489188279,14381347495204,1), (491812560,15000236680808,0), (493683660,13932643153808,1), (498639240,2188305573833,0), (507121560,25372878335183,0), (509430179,20071135724329,1), 
  (512851500,16644261388133,0), (513948240,12560947228208,1), (518858460,26319154415933,1), (521602740,38765515618208,1), (524739179,4239208988704,0), (524909279,19476680237704,1), 
  (529257240,22933588882583,0), (535210740,38644198171958,0), (535815000,11184976306883,1), (536911740,7101662146958,0), (537739560,4081666518308,1), (540218279,3644753502079,0), 
  (542769779,22024346608954,0), (543469500,37389544696883,1), (550424279,35126630803954,0), (552220740,17474303801333,0), (567529740,27846945455708,0), (570666179,40816419033079,1), 
  (572488679,23918631876829,0), (574087500,16098332880008,1), (588696779,16565061527704,1), (589396500,26470974534383,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 31214393674291, [
  (2778840,47810315176066,0), (4014479,14640555036983,0), (8048160,54198103850641,0), (11131679,42433300632983,1), (15309000,35497832738041,0), (21603240,9507908831941,0), 
  (23605679,54358183458608,1), (28708679,36748489529858,1), (35512679,13268897624858,1), (35891640,20835225467191,1), (40529160,8024594930641,0), (45356760,34912051671016,1), 
  (46097640,5367251070316,0), (53975160,12077619723766,0), (63938279,43441583408483,0), (66339000,13128762071791,0), (72633240,42109639483816,0), (82573679,15780790902983,1), 
  (84350279,27973609011608,0), (92024640,18217568261566,1), (92779679,35532204363608,0), (97882679,17922510434858,1), (109941840,22823587304191,0), (113672279,21023408061608,1), 
  (120314160,48962789439391,0), (121772279,8777456170358,1), (122472000,10511104866166,0), (136303560,48550310122141,1), (136692479,51525724752608,0), (143809679,24347669030483,0), 
  (145322640,53489838082816,1), (145586279,36540487139108,0), (155868840,35673904495441,0), (158060279,48465369964733,0), (161138160,42061693170016,1), (163163279,30855676035983,0), 
  (168190679,50154067340483,1), (168399000,23361422057416,1), (176695679,20804577459233,0), (178605000,7893447660541,0), (183575279,15387701639108,0), (184899240,36874325072566,1), 
  (188981640,8698814786566,1), (195320279,14122311792233,0), (198446760,22775640990391,1), (201795840,48524221686691,1), (208523279,39237467290358,0), (211925279,27497671337858,1), 
  (214031160,19923036774391,1), (217271160,39444035964391,0), (218340479,44624628483233,1), (223443479,27014934554483,0), (224532000,20743764851791,1), (225457679,17446572761108,1), 
  (230560679,54807680150483,1), (230826240,49724642263816,1), (232337279,12029696940983,0), (237931679,29371455586733,1), (238363560,3812168789641,1), (254579760,20157983784766,0), 
  (255320640,45583984502191,1), (256556279,22689189919733,1), (261659279,5079495990983,0), (263198160,52294353155641,0), (270164160,17305379568766,1), (275562000,53345495503666,0), 
  (278264279,18454855536608,0), (291796679,8403756959858,1), (294496560,1194511584016,0), (295274279,14726677092233,0), (300506760,33008300976016,1), (307105679,10545476491733,1), 
  (311150279,14911763965358,0), (313721640,45636866465941,0), (321489000,11225011376791,0), (326297160,14687722363141,1), (327998279,51007481507858,1), (329537160,34208721553141,1), 
  (329785679,42221772777983,1), (331562279,54414590886608,1), (345526560,33796242235891,0), (348410279,35539507110983,1), (351018479,26538996880733,0), (358135679,54331742476733,1), 
  (359912279,11553759267233,1), (364751640,23267795799691,0), (366845760,14922669373516,1), (370361160,27307625283766,0), (371430479,11071022483858,0), (375297840,5451862212316,1), 
  (378547679,38863768079858,0), (380324279,51056586188483,1), (385670160,31591064347516,1), (391021679,50788650905483,1), (391453560,46646559427141,0), (407669760,8021573104141,1), 
  (409646279,44106385238483,1), (410678640,36118112990941,0), (417357479,17496181079483,1), (423254160,5168968888141,0), (424474679,45288926675483,0), (432666479,19637900611358,0), 
  (433460160,44671795809391,1), (437769479,2028206682608,0), (439783679,47430646207358,0), (443261279,53753566339733,1), (446663279,42013770387233,0), (452257679,4384727714858,0), 
  (457360679,41745835104233,0), (464164679,18266243199233,0), (466811640,33500455785316,1), (474008760,44906742819766,1), (477357840,15684522197941,0), (479549279,38470678815983,1), 
  (482627160,22072310872516,1), (484785000,38591427617416,1), (496397279,19595595040358,0), (504108479,47956192199483,1), (504497279,7349643149108,1), (511225679,20778136477358,0), 
  (519417479,50097911731358,1), (519935760,2786258692891,0), (520676640,28212259410316,0), (521431679,40529549937983,1), (526534679,22919856009233,1), (528387840,48286252849816,1), 
  (535520160,54904455795016,1), (538760160,19454653666891,0), (544111679,17235044906108,1), (556018679,31116560390483,1), (557633279,28162473167858,1), (562736279,10552779239108,0), 
  (563768640,23981702310316,0), (565344479,1552269008858,1), (570058560,23325613413391,0), (572461679,29345014604858,0), (573974640,8513727913441,0), (576068760,168601487266,1), 
  (576809640,25594602204691,1), (584520840,45668595644191,1), (585756479,41055095930108,1), (594650279,26069858316608,0), (594893160,16836996461266,1), (617254679,39683438517983,1), 
  (617633640,18693505935316,0), (625759679,10333948636733,1), (630447840,3548111517316,1), (632201760,52521745599766,0), (637175279,44234812864733,1), (642683160,29917727923141,1), 
  (645923160,49438727113141,1), (649487279,41012790359108,1), (653184000,30738456000541,0), (659478240,4748532094441,1), (660989279,17027042515358,1), (666092279,54388149904733,0), 
  (667015560,13806859938391,1), (683593679,30640622716733,0), (692098679,1291132835483,0), (693875279,13483950944108,1), (696786840,40433281232941,0), (698816160,27300070717516,0), 
  (698978279,50845058333483,1), (704005679,15172648319858,1), (712942560,26657177129641,1), (732167640,16128730693441,0), (737610840,33532184963566,0), (740105640,52961018445316,1), 
  (744743160,40150387908766,1), (747740279,47487053635358,1), (747983160,4700585780641,1), (749932679,21597806915483,0), (750141000,21219702525541,1), (758189160,44203412701891,0), 
  (760214279,4441135142858,0), (773746679,49360837884233,0), (786032640,10840534318441,0), (790265279,10681206865358,0), (793667279,53912212230983,1), (795497760,24917360522266,1), 
  (797474279,25068878288483,1), (804116160,2082928575016,0), (812568240,47582922731941,1), (814079279,38444237834108,1), (816480000,3134070923041,0), (819673679,815195161733,0), 
  (826553279,50369120659733,0), (830311560,41173276179016,0), (860082840,12828896155441,0), (866421479,7025552256983,0), (871913279,3780110595983,0), (875315279,47011115961608,1), 
  (876238560,54023593370266,1), (885257640,3992320012816,0), (888847679,36960017384858,1), (895463640,43495146934066,1), (897833160,28013977228141,1), (908039160,12546002831266,0), 
  (911279160,32067002021266,1), (913304279,25858330461608,1), (918331679,45156721766108,1), (933149279,12346988723483,1), (939122640,53674924955941,0), (941654279,37968300160358,1), 
  (949328640,38206950559066,0), (951596640,40877489728441,0), (953172479,37485563376983,0), (953966160,25396320022516,0), (955186679,27917201583608,1), (958664279,34240121715983,1), 
  (962066279,22500325763483,1), (972763679,22232390480483,0), (977618160,13981370418766,0), (988504560,48788278959016,1), (992420640,33976393459066,1), (998710560,33320304562141,1), 
  (999979679,38255625496733,0), (1004591279,40665280311608,1), (1006697279,17691844345358,1), (1011800279,82150416608,0), (1013172840,692485474816,1), (1014408479,46052441504483,1), 
  (1019900279,42806999843483,1), (1023302279,31067203890983,0), (1025703000,43350804354916,1), (1028405279,13457509962233,1), (1040879279,25382392787858,1), (1041937679,3406411385483,0), 
  (1042203240,1892906051941,1), (1045906679,44680784092358,0), (1050647760,23013609827266,0), (1059099840,13542802666066,0), (1060853760,7545635430391,0), (1061291279,9914418390983,1), 
  (1061594640,32971636147816,1), (1069305840,53045629587316,1), (1076438160,4693031214391,1), (1079678160,24214030404391,0), (1081836000,40733147149291,0), (1086239279,33764184042233,0), 
  (1088130240,14743223243191,0), (1089641279,22024388089733,0), (1094744279,4414694160983,0), (1103173679,11973289512983,0), (1112624640,10602565481566,1), (1120502160,17312934135016,1), 
  (1122527279,18481296518483,0), (1127630279,871602589733,0), (1130708160,1844959738141,0), (1132657679,20169993894233,1), (1137969000,38115489943666,1), (1141162679,45791305331108,0), 
  (1151800560,21183893881516,1), (1157810760,52997683273516,1), (1159787279,39109039664108,1), (1168016760,37529708876641,1), (1173395160,50145079057516,1), (1176635160,14695276929391,0), 
  (1178793000,31214393674291,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 29566068735829, [
  (100440,1244453138554,0), (440640,28261848418429,0), (612360,46436472811354,0), (1778760,71008454996104,0), (1801440,56929160967304,0), (2141640,4544287676554,0), 
  (2313360,22718912069479,1), (2556479,32203902870452,1), (4014479,67411958878577,1), (4500360,48940811523229,0), (5958479,8486342128577,1), (6201360,25223250781354,0), 
  (6224040,11143956752554,1), (6804000,14098094338954,1), (7221960,26873168050354,0), (7244640,12793874021554,1), (7416479,43694398136702,0), (7659479,36328696042952,0), 
  (7902360,1505690039479,1), (8582760,55540480599229,1), (8605440,41461186570429,0), (9360479,64171049957327,1), (9603360,57190397868229,1), (10283760,31822919857354,0), 
  (10818360,62935645501354,0), (11061479,12611135301077,1), (12007440,73428333657304,0), (12324960,35122754395354,0), (12519479,47819191309202,0), (12762479,40453489215452,1), 
  (13005360,9755276384479,1), (14025960,11405193653479,1), (14220479,75661545223577,0), (14463479,68295843129827,0), (15309000,54314827770829,1), (15409440,25993212173554,1), 
  (15726960,67089901482229,0), (16164479,16735928473577,1), (16407360,41722423471354,0), (17010000,30597267028954,1), (17110440,2275651431679,0), (18108360,18004862729479,0), 
  (18711000,6879706287079,0), (19128960,19654779998479,0), (19566479,72420636302327,1), (21267479,20860721646077,1), (22530960,51621927085354,0), (23814000,15129292632079,0), 
  (24231960,27904366343479,0), (24426479,4508862997952,0), (24669479,76545429474827,1), (24912360,2536888332604,0), (27828479,60193570826702,1), (29017440,74459531950429,0), 
  (29529479,8633656170452,0), (29772479,1267954076702,0), (31230479,36476010084827,0), (31473479,29110307991077,0), (32759640,54041805746554,1), (33174479,56952661905452,1), 
  (34875479,5392747249202,1), (35141040,4956766993804,0), (36161640,6606684262804,0), (36333479,40600803257327,0), (36576479,33235101163577,1), (38034360,1063747913854,0), 
  (39735479,16883242515452,0), (40924440,67241143898554,0), (41264640,14856270607804,1), (41436360,33030895000729,0), (41679479,37359894336077,1), (41945040,68891061167554,1), 
  (42625440,43523583156679,1), (42965640,70540978436554,0), (43380479,65202248250452,1), (44303760,33885316443604,1), (45324360,35535233712604,1), (45927000,24410077270204,0), 
  (46027440,75490730243554,1), (46782479,41484687508577,1), (47628000,692516528329,1), (48240479,76692743516702,0), (48483479,69327041422952,1), (48749040,53423086770679,0), 
  (49941479,25132828860452,0), (50184479,17767126766702,1), (50427360,43784820057604,1), (51107760,18417342046729,0), (51130440,4338048017929,0), (51447960,45434737326604,0), 
  (51470640,31355443297804,0), (51885479,45609480681077,0), (52128360,20067259315729,1), (52831440,60022755846679,1), (53586479,73451834595452,0), (53829360,75751967144479,1), 
  (54432000,64626810702079,0), (55287479,21891919939202,0), (55530360,52034406402604,0), (56988479,49734273853577,1), (57911760,2949367649854,0), (57934440,68272342191679,1), 
  (58251960,29966762929729,1), (60147479,33382415205452,1), (60390479,26016713111702,1), (60633360,60283992747604,0), (61236000,49158836305204,0), (61336440,20837220707929,0), 
  (63014760,11198953994854,1), (63549479,9664854463577,0), (63792479,2299152369827,0), (64638000,1723714821454,1), (65493479,30141506284202,1), (67194479,57983860198577,0), 
  (68895479,6423945542327,1), (69138360,21098457608854,1), (70158960,22748374877854,0), (70839360,76783165437604,1), (71859960,78433082706604,1), (71882640,64353788677804,0), 
  (72297479,62108653371077,1), (73143000,41940448253329,1), (73998479,10548738714827,1), (75456479,45756794722952,1), (75699479,38391092629202,0), (76645440,45585979742929,1), 
  (77157360,11375730845104,1), (77157479,73599148637327,0), (78686640,48885814280929,1), (78858479,22039233981077,1), (79101479,14673531887327,1), (80559360,43342877931979,1), 
  (80559479,49881587895452,0), (80802479,42515885801702,0), (81748440,53835566087929,1), (82260360,19625317190104,1), (82260479,77723941809827,1), (82503479,70358239716077,1), 
  (83789640,57135400625929,1), (83961360,75310025018854,1), (84204479,18798325059827,0), (84470040,31767922615054,1), (85490640,33417839884054,1), (85905479,46640678974202,0), 
  (86828760,76164446461729,1), (87191640,9700279142179,1), (87363479,2446466411702,1), (87606479,74483032888577,1), (89550360,54096802988854,1), (89573040,40017508960054,0), 
  (90230760,28729324977979,0), (90570960,55746720257854,0), (92709479,78607826061077,1), (93632760,60696472064854,0), (93655440,46617178036054,0), (94167360,12406929138229,1), 
  (95256000,51221232891454,0), (95356440,22899617294179,0), (95868479,62255967412952,1), (96111479,54890265319202,0), (97057440,78584325122929,1), (97397640,26199451832179,1), 
  (98078040,831973821304,1), (98658000,3786111407704,1), (98758440,54866764381054,0), (99270479,38538406671077,1), (100459440,31149203639179,0), (100971479,66380760585452,0), 
  (101214479,59015058491702,0), (101457360,46878414936979,0), (102477960,48528332205979,1), (102672479,14820845929202,0), (102915479,7455143835452,1), (103838760,77195644754854,0), 
  (104373479,42663199843577,0), (104616479,35297497749827,0), (104859360,78845562023854,0), (105879960,1093210722229,1), (106074479,70505553757952,1), (106317479,63139851664202,0), 
  (107263440,15681229242304,0), (108018479,11579937007952,0), (108261360,31410440540104,0), (109281960,33060357809104,0), (109962360,7692879798229,0), (110565000,75969991926454,1), 
  (110642760,61727670357979,1), (111420479,67264644836702,0), (112266000,52252431184579,0), (113121479,15704730180452,0), (114822479,43547084094827,1), (116523479,71389438009202,1), 
  (117981360,77372421605104,1), (118224479,19829523352952,0), (119682479,55037579361077,0), (119925479,47671877267327,1), (121383360,29937300121354,1), (121383479,3477664704827,0), 
  (123084360,6219739379479,1), (123327479,23954316525452,0), (123593040,42079905546304,0), (124785360,61904447208229,0), (124785479,59162372533577,0), (125028479,51796670439827,0), 
  (126314640,20012262073429,1), (126486479,7602457877327,0), (126729479,236755783577,1), (128430479,28079109697952,1), (128673360,64408785920104,1), (129353760,39041307909229,1), 
  (129376440,24962013880429,1), (130131479,55921463612327,1), (130977000,29566068735829,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 111895925125102, [
  (1589220,42050351727502,0), (2088180,81569105451952,0), (4014479,15948953687726,0), (13049219,2912874156251,1), (27930420,13951498069627,0), (38659680,94792707093202,1), 
  (43156919,45895645362626,1), (44940539,80361238599701,0), (52948080,80016242139952,1), (59520539,114000833338451,0), (60262380,57439065392827,1), (75911580,47260531652452,1), 
  (83225880,24683354905327,1), (84199500,33828148463227,1), (95484420,107088634662127,0), (98875080,14504821164952,0), (105447539,81245122850951,0), (107163000,1072437975727,1), 
  (113831039,31227672868451,0), (127866719,47133083314376,1), (128411039,64867267607201,1), (139370220,97735059556252,1), (141795479,43791307602101,0), (159758039,124581447757826,0), 
  (162333720,64979349068752,1), (167704139,76076999640701,1), (182721539,108203592514076,0), (198383580,82745884680577,1), (199404180,117721704434452,0), (205685039,91825737270326,0), 
  (206963219,46769130975626,1), (210642120,39041679060502,0), (213692580,102945239481202,1), (217956420,16464502313377,1), (221006880,80368062734077,1), (233265420,36663857114002,1), 
  (236594639,26943433909451,1), (236656080,70189528993702,1), (243970380,47612352246577,0), (244944000,56757145804477,1), (256228920,3908146626502,1), (265219920,11767784037127,1), 
  (265647719,74975437228751,0), (277650180,66829035732577,1), (282521639,120297208798826,0), (288183420,105121558926502,1), (288611219,58597581985001,0), (300114720,120664056897502,1), 
  (318718919,101580353191376,0), (323078220,87908346410002,0), (334538219,25841871497501,0), (351922439,48380226661826,0), (355737420,72149210142127,0), (356077620,41771321601127,1), 
  (358046039,27198200546576,1), (358787880,9943285185952,0), (359128080,105674882021827,0), (364645919,68824642703876,1), (366429539,103290235940951,0), (367707719,58233629646251,1), 
  (371279819,24859200182876,1), (374437080,125874236822452,1), (378700920,39393499654627,1), (381009539,10820345302826,0), (394009920,59592854455252,1), (394393979,115853870674601,1), 
  (397849439,15624516174326,0), (403973039,120551975435951,0), (407277720,9840569748127,0), (410572919,36068932216376,1), (410655420,14497426577752,1), (420812939,125356146307451,1), 
  (426936539,104174120192201,1), (435320039,54156670209701,1), (444348180,62582925113827,1), (458283539,37778814965951,0), (463133819,85457264584751,1), (481247039,21400959722201,1), 
  (482525219,102453838804376,0), (501172920,74878852682752,0), (505197000,21817721284477,1), (516481920,95078207483377,0), (516822120,64700318942377,0), (522594180,11690256411952,1), 
  (525472920,102937844894002,0), (528160500,115171496173852,1), (532131120,84899673743002,1), (543469500,9261365597602,1), (545058720,65525277576877,1), (545557680,105044031301327,0), 
  (548353919,63911286130751,1), (548436420,70182134406502,0), (578101979,110940514101476,1), (604010639,17116720763201,1), (605092680,85511922455077,1), (610644539,99260763619076,0), 
  (616330620,6831897081127,0), (617244419,14777720399501,1), (661917420,97807850024002,1), (665941500,44746718625727,0), (670908420,105667487434627,0), (677226420,118007204824627,1), 
  (683338680,34619253753202,1), (686217420,125866842235252,0), (704601180,27643500593827,1), (705803220,88454274918127,0), (735123719,48406916500001,1), (741791639,44959074677576,0), 
  (741853080,106220810529952,1), (748425539,993632156576,1), (761425920,39939428162752,0), (761809979,106027157528351,0), (776734920,60138782963377,0), (784773479,89649302284601,1), 
  (793380420,15043355085877,0), (803722500,100431426454477,1), (831652920,2486999399002,0), (839735219,43857512265626,1), (843584220,18029497370002,0), (846879419,103218138715751,0), 
  (849941219,92627125658126,1), (865345680,50572497935077,1), (866547720,111383272259377,1), (885662219,11101801778126,1), (886206539,28835986070951,1), (888309180,17816787447577,0), 
  (892806419,70462428228251,0), (902597580,3040322494327,0), (903046439,33640156942451,1), (908625719,120833431911251,0), (925220880,662500547827,0), (937819620,52689891763627,1), 
  (943591680,125789314610077,1), (948973439,884446454951,1), (949158000,103161068995102,0), (966056220,53514850398127,1), (978060539,89434050472826,0), (986444039,39416600490326,1), 
  (987817680,86057850963202,0), (991294319,87095050109126,1), (994900439,94238221344326,1), (1001024039,73056195229076,0), (1014408479,51980235223976,0), (1017415080,91480740810577,0), 
  (1024729380,68903564063452,0), (1037328120,120930955279252,0), (1040378580,58725030323077,1), (1046951039,40300484741576,1), (1048666500,45292647133852,1), (1055334539,116392520135951,1), 
  (1056612719,71335913841251,1), (1063280639,67888072018826,0), (1066063680,35165182261327,1), (1079576219,54958058597501,1), (1081372680,55364537061952,1), (1083148319,21583629134126,1), 
  (1086244139,51510216775076,1), (1106262479,112578299625851,0), (1109207639,35132361531326,0), (1110289680,121543203991327,0), (1114869420,60901349768377,0), (1122441419,32793361167626,0), 
  (1129225979,96200444382101,0), (1132171139,18754506287576,1), (1147201380,104388917091577,0), (1163871180,3076717728202,1), (1171138500,80778000161977,1), (1171430219,115556122999376,1), 
  (1175109120,50506177731127,1), (1182423420,27929000984002,0), (1184732039,68142838655951,1), (1191331919,109769280813251,1), (1198072620,17750467243627,1), (1207151219,34030799119376,0), 
  (1214295419,93391425569501,1), (1220695920,15372645297127,0), (1224535439,56569154283701,1), (1226808180,58094179602577,1), (1230659039,35387128168451,1), (1242117180,78293534403202,1), 
  (1253078219,1275088631876,1), (1299549539,112363047814076,1), (1309211219,17288991536876,1), (1312783319,110024047450376,0), (1320204420,83613708812752,1), (1320544620,53235820271752,0), 
  (1322513039,95985192570326,1), (1330896539,45967742587826,0), (1335853620,73435175072377,0), (1335897479,74909232565226,1), (1343167920,50857998325252,1), (1352158920,58717635735877,0), 
  (1358476920,71057353125877,0), (1358860979,58531377321476,0), (1361806139,107194924603826,0), (1368440039,63229482082826,0), (1371744720,21305068418752,1), (1375122420,25961925248377,1), 
  (1378101719,94264911182501,0), (1384769639,90817069360076,0), (1387552680,81023176943827,0), (1404787979,25775666833976,1), (1407733139,74439214116326,0), (1408815180,74047423784452,0), 
  (1410017220,8748712731877,0), (1431206939,35277942466826,0), (1442676420,119099061840877,0), (1450714979,119129441723351,1), (1458325620,108920528100502,1), (1459749719,106093362191876,0), 
  (1461376080,46714603144327,1), (1477133939,2522231979326,1), (1480948920,106542706154002,0), (1481289120,76164817613002,0), (1482713219,89715506948126,1), (1487061180,23154755082577,1), 
  (1489857419,22966648021376,1), (1506221039,91071835997201,0), (1512903420,81646633077127,0), (1529184539,74693980753451,1), (1535784419,116320422910751,1), (1546024439,79498151624951,1), 
  (1551603719,40581941216876,1), (1552148039,58316125509701,1), (1558747919,99942567667001,0), (1568987939,63120296381201,0), (1569559680,96976421125702,0), (1574567219,24204085973126,1), 
  (1580797620,18296395751752,1), (1583848080,82199956172452,1), (1588345319,39599269902251,0), (1591951439,46742441137451,1), (1592136000,68767572983227,0), (1606458539,101652450416576,1), 
  (1607445000,88966927783852,0), (1607736719,56595844121876,1), (1609533180,58640108110702,0), (1611459479,4484455017101,0), (1614404639,53148002299451,0), (1619070120,5740040064877,1), 
  (1629422039,85274595172826,1), (1630408500,56211217296352,1), (1634272319,6843559414751,1), (1657386479,97838229906476,0), (1680199319,100197334304126,1), (1683356580,24331534311202,0), 
  (1699590719,117193908523751,0), (1706258639,113746066701326,1), (1726276979,48704664175226,1), (1741201920,71603281634002,0), (1747314180,114324815939452,0), (1752185639,80990356213826,0), 
  (1752695939,58206939808076,0), (1752880500,91696570324477,1), (1757847420,26507853756502,0), (1758819539,37024913692826,1), (1764165420,38847571146502,1), (1765419419,78651355850126,1), 
  (1768189500,111895925125102,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 12092192899264, [
  (4014479,80340737470232,0), (5414159,16782180758582,1), (7455359,60711228045707,1), (10760040,75282637816864,1), (13068659,23879251364207,0), (15377159,18012686284832,0), 
  (25485959,49404442055207,1), (30525660,47479105485289,0), (45460440,55556421056614,1), (45927000,97257040166764,0), (53489160,90061529119039,0), (68702699,76395956279882,0), 
  (72904979,18104887543982,1), (75432060,88714905465664,1), (78119640,74081595098989,0), (80559479,25201958149607,0), (81959159,87752886814832,1), (86721959,106181006900207,0), 
  (87923999,38168828966507,1), (89613659,94849957420457,0), (94376459,113278077505832,1), (97268159,101947028026082,0), (98395560,5187843722539,0), (99416160,49116891009664,0), 
  (120839040,93246285393739,0), (124046640,33136956989614,1), (135137160,73319721536539,0), (137314440,99776630214739,0), (137781000,15367763948014,1), (158504159,32614107494207,1), 
  (160744500,57950187581764,1), (173813159,46808248705457,1), (178575959,65236368790832,1), (181467659,53905319311082,1), (183241440,58831992105364,0), (190249560,49408052880664,0), 
  (206204940,101414415739114,1), (213213060,91990476514414,0), (214233660,9810038424664,0), (218340479,26839743673982,0), (221792699,92227883015507,0), (225994979,33936814279607,1), 
  (229635000,59587973106139,0), (233649479,41033884885232,0), (242703659,110681884156082,0), (247466459,3000518864582,0), (256322999,68194896913382,0), (261827640,36412528038364,1), 
  (275095440,103052201263489,1), (295881660,119177716219039,0), (302539979,104907520335857,1), (331665959,81068295526457,1), (332249040,40889141804989,1), (334557659,69737246046707,0), 
  (342212159,76834316652332,0), (343985940,104689986787864,0), (344452500,20281120521139,0), (350994060,95266047563164,1), (373957560,11738985820039,0), (386739479,56865811620857,1), 
  (395793659,404325514832,1), (397941660,98250456740914,1), (403448159,7501396120457,0), (408210959,25929516205832,1), (409412999,84026823649007,0), (411102659,14598466726082,1), 
  (424103040,85109350963114,0), (433662660,122453287267789,1), (458803440,65383134202864,1), (465811560,55959194978164,0), (467587199,11855074874882,0), (470030040,44164712853739,1), 
  (479589660,81508649158414,0), (482233500,23556691569889,1), (495302159,92666243387957,1), (505197000,66139115203639,1), (515957040,3220074744364,1), (536477699,75728710325507,1), 
  (538920540,45802498378114,1), (546438960,121397825485414,0), (564192659,30430393461707,0), (569402460,37870763742289,1), (571847159,37527464067332,1), (580109040,62128360430614,0), 
  (584847540,4857860268739,1), (592365960,80453187376039,0), (597051000,110359324361764,1), (604773659,60049181410457,1), (605538299,27662738121257,1), (613022699,20589931004882,0), 
  (626036040,21183722321239,1), (628331699,34784072216132,0), (638292960,39508549266664,0), (648392159,108498170123582,0), (648999540,63766145954989,0), (671963040,106348569588739,1), 
  (684219960,124673396534164,0), (689567699,91560637061132,0), (697222199,98657707666757,0), (717282659,46262320197332,0), (717890040,65403931479364,0), (719430660,63856960729039,0), 
  (722628540,8133431317489,1), (740853540,107986355113114,1), (745592040,50715854951239,1), (749941859,118579649906957,0), (766112699,36421857740507,0), (766282799,50591735462507,0), 
  (773767199,43518928346132,0), (789076199,57713069557382,0), (799037460,85366543949164,0), (832707540,26097078894364,1), (835173299,114465370913132,0), (837446040,94936064109364,0), 
  (842063159,27839399431082,0), (844964460,44421905839789,1), (880175160,109714955411539,0), (881842140,51152597757739,1), (883373040,53991425999989,0), (903138660,26187893668414,1), 
  (918073440,34265209239739,0), (924561540,70317288052489,0), (926262659,105907176092957,1), (927027299,73520732803757,0), (929300040,13046787890614,0), (934511699,66447925687382,0), 
  (964467000,35021190240514,0), (979576859,79272797321957,0), (995153159,43671326166707,0), (1011056699,11309146366757,0), (1048478699,102054596161757,1), (1055854440,37540780288489,1), 
  (1056121859,24134018001332,1), (1063883160,72045888350914,0), (1065550140,13483530697114,0), (1071430859,38328159212582,0), (1078817940,80123203922239,0), (1087601699,82279852423007,0), 
  (1099604160,96248718877789,1), (1102248000,38296761289264,0), (1109810160,31101250241539,0), (1117369199,39818746235507,0), (1140321359,102201794663207,1), (1140588659,52406182296707,1), 
  (1147708440,81760989446614,0), (1147975859,109298865268832,0), (1148243159,59503252902332,0), (1149007799,27116809613132,1), (1150697459,83797938067082,1), (1155897659,66600323507957,0), 
  (1156662299,34213880218757,1), (1164146699,27141073102382,1), (1168494660,97886504402164,0), (1177680060,114919473855664,0), (1194102000,82516970447389,1), (1212380460,95193257095414,1), 
  (1216598940,83398774970989,1), (1225552799,98087515669382,0), (1240029000,41572332338014,0), (1248516299,119378727486257,1), (1262525940,42454136861614,0), (1262992500,84154755971764,0), 
  (1283312160,58579651817164,0), (1285756859,110936650793207,1), (1296716040,63818139146239,0), (1301065859,125130792004457,1), (1301333159,75335179637957,1), (1304234460,13303980876664,0), 
  (1304989499,31617686869007,1), (1308452940,1509498752239,1), (1308919500,43210117862389,0), (1311441959,106726935408332,1), (1316642159,89529320849207,0), (1317406799,57142877560007,1), 
  (1329239160,17635013707789,1), (1332545699,57167141049257,1), (1350161460,98468828144164,1), (1354658699,7608964256132,0), (1354846500,2265479753014,0), (1369967699,21803105467382,0), 
  (1373124960,14941766401039,1), (1375166160,102799860975289,0), (1377610859,69992012683832,1), (1385532659,27293470922957,1), (1388570040,108038348304364,1), (1393187159,34390541528582,0), 
  (1393951799,2004098239382,0), (1396843499,116782534136507,0), (1398129660,19272799232164,1), (1401606299,9101168845007,0), (1406795040,81781786723114,0), (1421093160,61855222865914,0), 
  (1423549199,71482599706757,0), (1431203699,78579670312382,1), (1434497040,67093710194989,1), (1435405979,20288601576482,1), (1438858199,85676740918007,0), (1444056660,104437646499664,0), 
  (1446501359,7756162757582,1), (1450714979,34482742787732,0), (1456877459,115461791538332,1), (1457460540,109676133828739,1), (1458079499,47449613604632,1), (1465733999,54546684210257,0), 
  (1469732159,105361247584832,1), (1470496799,72974804295632,1), (1475685540,83419572247489,1), (1478151299,80071874901257,1), (1487942460,101744399192914,0), (1489983660,63493008390289,1), 
  (1503387540,68731495719364,1), (1510905960,18217337449789,1), (1515403199,30537961597382,0), (1519605479,98356378238357,0), (1523153160,40927963387789,1), (1524820140,108475091110864,0), 
  (1526351040,111313919353114,0), (1530712199,44732102808632,1), (1533869460,60799761083539,1), (1535910660,22548370280914,0), (1541076959,67420082823332,1), (1544576040,85057357771864,1), 
  (1546277159,50222468264207,0), (1547041799,17836024975007,1), (1547783640,24948029367739,1), (1549314540,27786857609989,0), (1567539540,1530296028739,0), (1570747140,67530453001489,0), 
  (1588495979,36120528312107,1), (1593710640,110112876635239,0), (1595241540,112951704877489,1), (1596150479,43217598917732,0), (1611459479,57411740128982,1), (1616674140,26585814892114,1), 
  (1617621959,12281303502707,0), (1618205040,29424643134364,0), (1620513659,950254022957,0), (1622554859,44879301310082,1), (1625276459,19378374108332,1), (1626478499,77475681551507,1), 
  (1628168159,8047324628582,0), (1630476659,2180759549207,0), (1632930959,26475444713957,1), (1671650460,64075332132289,1), (1672695479,114188304973982,0), (1676147699,53466958938632,0), 
  (1682357040,88332928820614,0), (1685564640,28223600416489,0), (1687095540,31062428658739,1), (1694166959,83252009558957,1), (1699099859,115850007366332,1), (1704713159,79018030684832,0), 
  (1706861160,3258896327164,1), (1707786299,40765022316257,0), (1708528140,70806024050239,1), (1721795940,11336211898489,1), (1731491640,113388447683989,0), (1756894979,66146596258982,0), 
  (1768189500,12092192899264,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 63508358554442, [
  (4014479,20382936819646,0), (4058219,83879101701796,0), (5589119,36274135793296,1), (15309000,120284923399442,1), (26244000,88777049501942,1), (32635019,120055964173546,0), 
  (34029839,113114179899121,0), (45927000,107728567712567,1), (49941479,105547784087146,0), (55598519,36528902430421,0), (56862000,76220693815067,0), (56993339,29587118155996,0), 
  (66689039,64380961740496,1), (72171000,6887773283192,1), (72948719,85516887226171,0), (74479619,37911921317671,1), (75874439,30970137043246,0), (76545000,95172212025692,0), 
  (79956839,72169541789746,0), (87480000,63664338128192,0), (95912219,1989825483046,0), (109309500,83904132077567,0), (118875719,44572249116796,0), (124489019,38166687954796,1), 
  (125883839,31224903680371,1), (139927500,71347776390692,1), (141795479,23658507868396,0), (144463500,78829018909442,1), (147582000,99736058813192,0), (164758979,66240931502146,0), 
  (166333619,82132130475796,0), (171810839,116389750947871,1), (181506539,25074109155496,1), (181602000,29735892326942,0), (193379519,39804473479171,0), (199462500,11902227728192,0), 
  (205699500,53716307535692,0), (207021539,30351418067371,0), (227433539,110238956422996,1), (227529000,73956101485067,0), (233649479,67878717026521,0), (233693219,5265396531796,0), 
  (239306519,124969320746671,1), (260698500,112899001731317,0), (273360539,69294318313621,1), (276007500,43566081199442,1), (279620219,90430243799296,0), (285233519,84024682637296,1), 
  (286628339,77082898362871,1), (296324039,111876741947371,0), (319287539,28349680204246,1), (321489000,120830851907567,0), (332555339,36138260253496,0), (342251039,70932103837996,1), 
  (348466979,28571864441521,1), (367416000,38941575688817,0), (367766039,76209412749871,1), (381874500,78551721889442,1), (388178039,29987465728621,0), (390729539,118791836383621,0), 
  (398034000,26385220001942,0), (411520500,46376602037567,0), (412492500,65995366202567,0), (413343000,83161784846942,0), (417401219,93705814848046,0), (426829500,103153166882567,0), 
  (434105039,115152312996121,0), (457447500,90596811195692,0), (467775119,34584357077671,1), (469071000,30949066789442,1), (472756500,21263890663817,0), (477859500,124262402530067,0), 
  (486247979,31847435490271,1), (487822619,47738634463921,1), (508477500,111706046843192,1), (509211479,74429859124021,1), (523786500,42373126311317,1), (530307000,5836355415692,0), 
  (536665619,36222142602046,1), (539095500,99149691156317,0), (545616000,62612920260692,0), (551474039,38540345689246,1), (560925000,119389485105692,0), (566878500,113444930239442,1), 
  (576234000,50056564573817,0), (579676619,91958843622046,1), (597401039,123705192956746,1), (601065479,118650068282146,0), (605556119,37859928126421,0), (606852000,37500208886942,0), 
  (625603619,51014205512671,0), (626697000,101758016250692,1), (628114500,88332218865692,0), (628519619,80442351760171,0), (637470000,24943853200067,1), (642978000,52043859883817,1), 
  (657315000,89201660563817,0), (663835500,52664889668192,1), (671530619,10069567403296,1), (672745500,22321085552567,0), (687933000,76645304876942,0), (688054500,79097650397567,0), 
  (694453500,40108533981317,0), (694494119,52651991037046,1), (698576519,93851395783546,0), (699971339,86909611509121,1), (703242000,7312384345067,1), (703363500,9764729865692,0), 
  (704214000,26931148510067,1), (709762500,96885098826317,1), (718672500,66541294710692,1), (740421119,11707352927671,1), (741815939,4765568653246,0), (743337119,41135499175171,0), 
  (750141000,71151357668192,1), (755689500,14995822607567,1), (764779439,47347992286996,0), (778936500,21809819171942,0), (790430519,11962119564796,0), (790560000,88271560142567,0), 
  (791825339,5020335290371,0), (799348500,55475410506317,0), (801521039,39814178874871,1), (829966500,42919054819442,0), (836487000,6382283923817,1), (837752339,90185182557871,0), 
  (840172500,122806593175067,0), (845275500,99695619664442,1), (851796000,63158848768817,1), (856633439,91568201445121,0), (860715839,6658120814746,0), (875893500,87139263977567,0), 
  (878202119,14982923976421,1), (879596939,8041139701996,0), (882284519,56182328722921,1), (901165619,57565347610171,1), (906511500,74582908290692,1), (928211519,15237690613546,0), 
  (948186000,32971024226942,1), (948307500,35423369747567,0), (950008619,46048855748296,1), (951175019,57820114247296,0), (962265539,85672173557371,1), (968481479,43311934160896,0), 
  (975533339,93460753606621,0), (993019619,101785556768296,1), (994113000,77191233385067,0), (994234500,79643578905692,1), (998496839,9933691863496,1), (1003185000,92153718422567,0), 
  (1010394000,27477077018192,0), (1010744039,7422420726121,1), (1017377939,11316710750746,1), (1020065519,59457899771671,0), (1021460339,52516115497246,0), (1024731000,64634877698192,0), 
  (1025703000,84253641863192,1), (1031251500,28098106802567,1), (1037415719,108445884567421,1), (1038946619,60840918658921,1), (1040161500,123863788063817,1), (1040341439,53899134384496,0), 
  (1041012000,14920721331317,1), (1046560500,84874671647567,1), (1054498500,34912103366942,0), (1061869500,15541751115692,0), (1064421000,67041007048817,0), (1077178500,72318315960692,1), 
  (1084873619,19896280549546,1), (1088956019,61095685296046,1), (1095039000,54484651361942,1), (1100046539,88947744606121,0), (1100425500,79132312525067,1), (1106262479,46587505209646,0), 
  (1115734500,9799391993192,1), (1132195439,98119343542621,1), (1136146500,43464983327567,0), (1145973539,48003106496746,1), (1151455500,100241548172567,1), (1157976000,63704777276942,0), 
  (1159241339,55791686545996,1), (1161661500,54019601151317,1), (1173285000,120481342121942,1), (1188594000,51148421590067,1), (1194452039,95862839042371,0), (1197382500,18352271953817,0), 
  (1198116479,90807714367771,0), (1203773519,21788832711046,0), (1203903000,107924986435067,0), (1221123719,70776817506796,0), (1234521000,95368630748192,0), (1244043479,49863076258396,1), 
  (1267006979,92445499892146,1), (1280448000,13479354529442,1), (1285105500,23412942568817,0), (1286306039,13973562823621,1), (1300293000,77737161893192,0), (1306813500,41200390997567,0), 
  (1309269539,56555986457371,0), (1312933979,51500861782771,1), (1315723500,10856586881942,0), (1324674000,23366726398817,1), (1346220000,121957371051317,1), (1346341500,124409716571942,0), 
  (1347192000,15466649839442,0), (1352740500,85420600155692,1), (1355196539,15611348347996,1), (1358860979,10556223673396,1), (1376959500,111853360885067,0), (1377810000,2910294152567,0), 
  (1385910000,124363500401942,1), (1409278619,14930930785171,0), (1442326500,44010911835692,1), (1452289619,70667631805171,0), (1455205619,100095778052671,0), (1457635500,100787476680692,1), 
  (1470014039,102413981139871,0), (1472944500,31454556148817,0), (1478169119,16568716309546,1), (1488253500,88231120993817,1), (1501132619,59151139943296,0), (1518871500,75674765306942,1), 
  (1544143619,114887840963296,0), (1547059619,18206501833921,1), (1549489500,63118409620067,1), (1556010000,26581638724442,0), (1570023119,60788925467671,0), (1582659000,102061309866317,0), 
  (1590070619,73943202853921,1), (1591164000,21506525556317,0), (1591285500,23958871076942,0), (1597968000,32728389334442,0), (1613034119,116525626487671,1), (1613277000,89504954179442,1), 
  (1628302500,98522884350692,1), (1637091000,65726734714442,0), (1652400000,122503299559442,1), (1653722039,64744914079246,0), (1658961119,75580988378296,0), (1661877119,105009134625796,1), 
  (1663043519,116780393124796,1), (1667709000,53170379027567,0), (1670827500,74077418931317,1), (1680393719,39658892543671,0), (1681924619,118163412012046,1), (1692090000,124909428910067,1), 
  (1698448500,43066368861317,1), (1703357219,82241316177421,1), (1704847500,4077252445067,1), (1704888119,34636350268921,1), (1707399000,55576508378192,1), (1720156500,60853817290067,0), 
  (1726320719,124823739811171,1), (1749284219,41296678068046,1), (1750815119,119801197536421,1), (1753731119,23119858407046,1), (1765988039,62743176216121,0), (1768189500,63508358554442,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 94459601737208, [
  (1376039,64280699583454,1), (2313479,193519635884929,1), (3006720,203385568486808,1), (4014479,195582032471179,0), (8109720,215759948004308,1), (10206000,119208360772208,0), 
  (14176919,88976643806404,0), (16482719,112946275242154,0), (18183719,115008671828404,1), (18711000,139832326634708,1), (19323479,214143601747429,1), (19506719,222482449489654,0), 
  (20566080,40931353238483,0), (24382919,101351023323904,1), (28052039,43689470174704,0), (29071080,61555319100983,1), (31036680,45147808481483,1), (32701439,33446233796329,1), 
  (34174080,73929698618483,0), (38034479,236829964196179,1), (39541680,65771774343983,0), (43900920,233735534758433,1), (44608439,47883009900079,1), (45062039,64313436037204,1), 
  (46401120,170983026565058,1), (47303039,119965407412204,1), (48539639,190280036421829,1), (49897919,132286972117654,1), (50407920,64242545467808,0), (52203719,156256603553404,1), 
  (52405920,16152694909058,0), (53149680,98770119723983,1), (55227719,27585972089029,1), (59689080,135801596205983,0), (60103919,144661351635154,1), (61654680,119394085586483,1), 
  (62072039,84937401899704,1), (66013920,49151040289058,0), (66907919,152910937980154,0), (68080680,29106946143983,0), (68422439,76756562107579,0), (69213719,176880569415904,0), 
  (70123439,78818958693829,1), (72520920,117864856710308,0), (77019120,7022497958183,1), (77623920,130239236227808,1), (79621920,82149385669058,1), (81648000,54242868305333,0), 
  (81688680,62105291523983,0), (82141319,49630700044279,1), (83024039,163275735723454,0), (85090680,70354877868983,1), (87924719,199566931864654,1), (90948719,70896300400279,0), 
  (91528920,111022937876558,0), (92612880,99182599041233,0), (95824919,187971679946404,1), (97793039,128247730210954,0), (100034039,183899701585954,1), (101117880,119806564903733,0), 
  (103761000,107865179547833,0), (105616080,8964206151608,1), (107163000,116114765892833,1), (111476639,28381904401204,1), (112266000,128489145410333,1), (116050439,134503666522579,0), 
  (116504039,150934092659704,0), (117044039,204523667448454,1), (118164719,103894645780279,0), (118745039,206586064034704,0), (122626080,50212137876608,1), (122854439,142753252867579,1), 
  (123230880,173428876146233,1), (126486479,105867780969304,0), (128951039,218960443552204,0), (131131080,70836103739108,1), (133514039,171558058522204,1), (136234080,83210483256608,1), 
  (140560920,44649777898433,1), (140655719,25294420326529,1), (143679719,134830594574029,0), (149065920,65273743760933,0), (150070439,175751598247579,1), (150106680,95676524844608,1), 
  (150524039,192182024384704,0), (152225039,194244420970954,0), (152765039,9627190047829,1), (153564120,192638190720683,0), (155209680,108050904362108,1), (157570920,85897709623433,1), 
  (159568920,37807859064683,0), (162069120,213262156583183,1), (162431039,206618800488454,1), (164207639,92316198574954,0), (164601720,118827308450558,1), (166852080,157456760361608,0), 
  (167266919,36385530857029,1), (168073920,58431824927183,0), (169235039,214868386833454,1), (171476039,32313552496579,1), (172413479,161552488798054,1), (175203000,42899687080958,1), 
  (175243680,50762110299608,1), (175677120,8053696251308,1), (179441039,227242766350954,1), (179683920,139520020865933,0), (180346680,63136489817108,1), (182918639,115002561023704,0), 
  (183708000,63523652943458,1), (186582719,80979128155279,0), (186714720,172449619693058,0), (188188920,160143986728433,1), (189606719,190515302402779,0), (192213000,84147618805958,0), 
  (192687120,49301627976308,0), (193124639,127376940541204,1), (195219720,193073585555558,1), (197316000,96521998323458,0), (197356680,104384421542108,0), (199928639,135626526886204,0), 
  (200322720,205447965073058,1), (200393039,67374294462829,1), (206616719,211139268265279,1), (207197039,75623880807829,1), (212779080,30619370307233,1), (214326000,137769930048458,0), 
  (215162039,32346288950329,1), (217332720,8489091086183,0), (218146680,22461446032733,0), (218296919,98257428444529,0), (219997919,100319825030779,0), (221284080,51243336169733,0), 
  (221512439,24165449158204,1), (221966039,40595875295329,0), (222303719,124289456466529,1), (223626719,231763234127779,0), (225144479,225486782971804,1), (226845479,227549179558054,0), 
  (228845639,170687268852454,0), (230393880,195084040301858,1), (231754680,55459791412733,0), (232172039,52970254812829,1), (233873039,55032651399079,0), (234892080,84241681549733,0), 
  (235649639,178936855197454,1), (237007919,120943790893279,0), (239313719,144913422329029,1), (240259680,76083757275233,1), (240334319,3226776853654,0), (242620920,53930562536558,1), 
  (243855479,9966339708679,0), (247119120,181295009496308,1), (250883039,75656617261579,0), (251125920,74554528399058,0), (253867680,109082102655233,1), (255624120,201918975358808,1), 
  (256228920,86928907916558,1), (257269680,117331689000233,0), (259045319,25913139302404,1), (259630920,95178494261558,1), (259928039,139558174981579,0), (260727120,214293354876308,1), 
  (262372680,129706068517733,1), (264129120,222542941221308,0), (269594039,98342979710329,1), (269836920,119927253296558,1), (271254719,51303532830904,1), (271370639,222247183508704,0), 
  (273238920,128176839641558,0), (275236920,80086989082808,1), (276867720,152856852123683,1), (278341920,140551219159058,1), (279576479,53276668019929,1), (282366000,64554851236583,0), 
  (282406680,72417274455233,0), (282840120,29708860406933,1), (284903039,116904548986579,1), (286261319,58911484682404,1), (286604039,118966945572829,0), (286846920,161175185021558,0), 
  (289738919,184878085067029,0), (290871000,85178817099083,0), (292954439,110786105780704,1), (293877720,194104783848683,0), (296586479,73900633882429,1), (298586639,17038723176829,1), 
  (299416680,113665206180233,0), (299850120,70956792131933,1), (299944919,197252464584529,1), (300287639,19101119763079,1), (304479000,118177162479083,1), (305854920,154333266187808,0), 
  (306938880,142492927352483,0), (310755719,231534078951529,1), (311776319,89847433476154,1), (313596479,94524599744929,0), (314839080,39900154945358,0), (317297639,39725085625579,0), 
  (320170439,143784451160704,0), (321982319,102221812993654,0), (322325039,162277273884079,0), (325459919,228188413378279,1), (325503479,108961375848679,0), (329051880,196115238594983,1), 
  (332307479,117210962193679,1), (332453880,204364824939983,1), (334307639,60349051488079,0), (336008639,62411448074329,1), (337556880,216739204457483,0), (338881439,166470813609454,1), 
  (338992319,122845778856154,1), (339672719,28388015205904,0), (341576039,346405409704,0), (342696719,137924189453404,1), (345343680,225034621837733,0), (345457080,114146432050358,0), 
  (347422680,97738921430858,1), (350560080,126520811567858,1), (351781920,27495876133433,1), (353848680,7451781988358,0), (354886920,87960106209683,0), (355891439,187094779471954,0), 
  (356814720,108515325519308,1), (357703319,145532141304904,1), (358288920,96209692554683,1), (358586039,20970371272204,0), (359523479,150209307573679,0), (360286920,48119841995933,0), 
  (361224479,152271704159929,1), (363391920,108584072072183,0), (363486719,57261567413404,1), (364432680,138986853155858,1), (365319720,129139291381808,0), (365389920,60494221513433,1), 
  (366793920,116833658417183,0), (367890120,235948519031933,0), (370858680,48699713713358,1), (371292120,5991299665058,0), (371386919,45666315495154,1), (371896920,129208037934683,0), 
  (373894920,81118187375933,0), (375056039,226211568057829,1), (375393719,71698343517154,1), (375961680,61074093230858,1), (376395120,18365679182558,0), (376716719,179172121178404,1), 
  (378417719,181234517764654,0), (378927720,162137636761808,0), (380401920,149832003797183,0), (381024000,65586049529708,0), (382197719,79947929862154,1), (382399920,101742153238433,1), 
  (384030720,174512016279308,0), (385262039,379141863454,1), (387503039,56031113238454,0), (388396919,66290281357654,0), (388739639,126345742248079,0), (390904920,122366119100933,0), 
  (391612439,230405107783204,1), (392931000,94459601737208,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1827566845113356, [
  (4014479,1920746524601578,1), (25929720,2008501879718681,0), (26269920,1483415708859431,0), (30618000,1734758998732106,1), (38517120,1875064820588306,1), (49478159,2082790006476853,0), 
  (65250479,1827938678220328,0), (66572280,878487291491156,0), (76535399,1020669513868678,0), (87505920,1297800016096931,1), (91854000,1549143305969606,1), (92184599,377614258275928,0), 
  (109013159,1873456752972478,0), (127808280,692871598728656,1), (153090000,1363527613207106,1), (153579359,1067472167065978,1), (158426280,600063752347406,0), (160989120,1503833435063306,0), 
  (170249159,1780648906591228,1), (177380399,1191111860318053,0), (177999120,975859908983306,1), (187722479,1642322985457828,1), (189044280,507255905966156,0), (191607120,1411025588682056,0), 
  (199007399,835053821106178,0), (206297280,1135550294563031,0), (222225120,1318217742300806,1), (252843120,1225409895919556,0), (260243399,742245974724928,1), (300471120,604628523458306,1), 
  (310194479,1456707292695328,0), (321479399,649438128343678,0), (337287359,789048627922228,0), (361088399,912688321174303,1), (390102480,1041210382146281,1), (398024399,1605358946070553,1), 
  (420720480,948402535765031,0), (451338480,855594689383781,1), (459260399,1512551099689303,0), (485199720,616384183999931,1), (487837199,897544437669553,0), (509211479,83151166252828,0), 
  (520496399,1419743253308053,1), (521335559,962702420484478,1), (549073199,804736591288303,1), (554675159,245194648128103,1), (570447479,2134204571278453,1), (577053720,337960644856181,1), 
  (581732399,1326935406926803,0), (610309199,711928744907053,1), (615911159,152386801746853,1), (631683479,2041396724897203,1), (642978000,2022463322513981,0), (677147159,59578955365603,0), 
  (678592080,1691277786132281,0), (681495120,2069961297988931,1), (704204399,1141319714164303,1), (705043559,684278881340728,0), (709550280,1073383768891781,1), (734832000,1744039783370231,0), 
  (738383159,2110632360391228,0), (739828080,1505662093369781,0), (750471599,451860535380928,1), (770786280,887768076129281,1), (773349120,1791537758845181,0), (796068000,1558424090607731,0), 
  (801064080,1320046400607281,0), (801404280,794960229748031,0), (803967120,1698729912463931,1), (809326199,1482233869871428,0), (826676399,955704021401803,0), (826686000,1465616244226481,1), 
  (828536159,1854895183696228,1), (831682080,1227238554226031,1), (862640280,609344536985531,0), (872943599,266244842618428,1), (912831120,892332847240181,0), (923876280,423728844223031,1), 
  (943449120,799525000858931,1), (995415599,80629149855928,0), (1021354920,611021952875681,0), (1054270199,1111002484346428,1), (1056651599,2131682554881553,0), (1071960599,1036549967582803,1), 
  (1073480159,1483663798171228,0), (1082590920,425406260113181,1), (1109528280,541580077723031,1), (1170764280,355964384960531,0), (1179282359,584871365883478,1), (1255668599,758126428439053,1), 
  (1264319399,615703212754303,1), (1285956000,73498548507731,0), (1289970479,2115643002002203,0), (1301754359,399255673120978,0), (1316904599,665318582057803,0), (1321570080,1886174263532906,1), 
  (1333733159,17299825347478,1), (1335434159,133825232470603,1), (1340864399,1571624030481178,0), (1362491399,1215565991269303,0), (1378140599,572510735676553,0), (1383146280,1175472399911156,1), 
  (1386791399,430087519991803,1), (1408428000,1846128414389606,0), (1413424080,1607750724389156,1), (1413764280,1082664553529906,0), (1416327120,1986434236245806,1), (1439535359,1262368644466603,1), 
  (1446945120,1893626389864556,0), (1449666720,1980659525804306,1), (1463336399,1386008337718678,0), (1463955120,1365652863784556,1), (1473678479,1837219462858453,0), (1474660080,1422135031626656,0), 
  (1477563120,1800818543483306,0), (1484963399,1029950298506803,0), (1485802559,572909465683228,1), (1500282000,1567704875245856,0), (1505618280,804241014386156,1), (1508181120,1708010697102056,0), 
  (1510902720,1795043833041806,0), (1541520720,1702235986660556,1), (1546199399,937142452125553,0), (1578677159,1789929691229353,1), (1580378159,1906455098352478,0), (1584204480,1709426876091281,1), 
  (1585808399,1200392644956178,0), (1586427120,994421478259556,0), (1596150479,1651603770095953,0), (1608274559,387293772920728,1), (1614822480,1616619029710031,0), (1617045120,901613631878306,0), 
  (1633374720,1423812447516806,1), (1641614159,1813647251971228,1), (1657386479,1558795923714703,1), (1668671399,751526759363053,1), (1669510559,294485926539478,1), (1676058480,1431003336947531,1), 
  (1691270280,922092247886156,1), (1702850159,1720839405589978,1), (1706676480,1338195490566281,0), (1708280399,1014776952193678,0), (1721888280,829284401504906,0), (1752506280,736476555123656,0), 
  (1764086159,1628031559208728,0), (1783124280,643668708742406,1), (1791143399,565911066600553,0), (1806452399,1614639730708678,0), (1807291559,1157598897885103,0), (1853218559,16062387395728,1), 
  (1856403479,185239797272203,0), (1911574199,1955553886415803,0), (1928924399,1429024037946178,1), (1978875479,2143485355916578,0), (1990160399,1336216191564928,0), (1995506280,1463176723693031,0), 
  (2020788000,2133832738171481,1), (2025784080,1895455048171031,1), (2026124280,1370368877311781,1), (2036427599,646757012781553,1), (2051396399,1243408345183678,0), (2051406000,2041024891790231,1), 
  (2056742280,1277561030930531,1), (2082024000,1948217045408981,0), (2087360280,1184753184549281,1), (2095282199,1677130347272053,0), (2113471559,693559665978853,1), (2117638080,1617031509027281,0), 
  (2148596280,999137491786781,1), (2156518199,1584322500890803,1), (2174707559,600751819597603,1), (2184498720,1897132464061181,1), (2184838920,1372046293201931,1), (2198787120,1282125802041431,1), 
  (2209832280,813521799024281,1), (2215116720,1804324617679931,0), (2220135599,368333473637803,0), (2242394280,1395412264430531,0), (2245734720,1711516771298681,0), (2276352720,1618708924917431,1), 
  (2276692920,1093622754058181,0), (2298200159,1771368121953103,1), (2319036480,1625899814348156,1), (2321259120,910894416516431,0), (2334248280,1116988725286781,1), (2340226199,1305898961747053,1), 
  (2342607599,182717780875303,0), (2357916599,1231446444983428,0), (2359436159,1678560275571853,0), (2368546920,815199214914431,1), (2426102280,838565186143031,1), (2427803399,996215382917428,0), 
  (2441508480,1254668428823156,0), (2442030120,1021232633880806,0), (2489039399,903407536536178,0), (2550275399,810599690154928,0), (2565584399,1859328354263053,1), (2575926479,166678227995953,1), 
  (2602860599,860215059458428,1), (2606081159,1423854297169978,1), (2607526080,132105966927281,0), (2611511399,717791843773678,1), (2621390159,328721709871228,1), (2694384000,92060117783981,1), 
  (2699380080,1997543679190406,1), (2699720280,1472457508331156,0), (2709683399,1317654622288678,1), (2725491359,1457265121867228,1), (2729998080,1904735832809156,1), (2735622720,226591229198681,0), 
  (2755620000,2050305676428356,0), (2760616080,1811927986427906,0), (2760956280,1286841815568656,1), (2770919399,1224846775907428,0), (2791574280,1194033969187406,1), (2805098159,50298170727478,0), 
  (2820870479,1939308093877828,0), (2822192280,1101226122806156,1), (2827476720,2092028941461806,0), (2847963359,1271649429104728,1), (2866334159,2101351575753103,1), (2870160480,2099219830892531,0), 
  (2876041199,1565760931614553,0), (2915990280,1497500895449906,1), (2919670920,1288519231458806,1), (2931918120,1680168343187681,1), (2937277199,1472953085233303,0), (2954627399,946423236763678,1), 
  (2955466559,489382403940103,1), (2962014480,1820796291748781,0), (2977226280,1311885202687406,1), (2992632480,1727988445367531,1), (2994236399,1209673429594303,1), (3004578479,1660884554734078,1), 
  (3016702559,396574557558853,1), (3038462280,1126269509924906,1), (3059749199,1287337392470803,0), (3071400120,780963431582681,1), (3077938559,303766711177603,1), (3078959159,1659998706295603,0), 
  (3084486480,1449564906223781,0), (3093247559,1352495375285728,1), (3099698280,940653817162406,1), (3120985199,1194529546089553,1), (3139174559,210958864796353,1), (3193872120,409732046057681,0), 
  (3250504080,327002444327906,0), (3255108120,224116353295181,1), (3276955559,1074071836141978,0), (3323903159,1288767320770603,1), (3372976080,2099632310209781,1), (3378600720,421487706599306,1), 
  (3400448159,100826887090603,0), (3444855599,656037797419678,0), (3446375159,1103151628008103,0), (3506250359,1345895706209728,1), (3528350280,1785205219231781,0), (3530051399,1469535399461803,1), 
  (3531690720,2101309726099931,1), (3536379000,1827566845113356,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (4014479,1700058831808838,1), (7559039,1404827742580763,1), (9963119,530467835184788,0), (34632479,1607250985427588,0), (36135839,31890335114138,0), (71199119,344852142422288,1), 
  (71879519,56941578981788,0), (95868479,1421635292665088,1), (97371839,1990135893758513,0), (97734719,1979507676684038,1), (101817119,252044296041038,0), (127989839,1897328047377263,1), 
  (128352719,1886699830302788,0), (130031039,1033596357055763,1), (132435119,159236449659788,0), (133115519,2015187137626163,1), (154791119,499826514474788,1), (157104479,1236019599902588,0), 
  (157927439,2092430764436513,0), (158970719,1793891983921538,1), (164051039,1645096944878888,0), (191267039,847980664293263,0), (194351519,1829571444863663,0), (216027119,314210821712288,1), 
  (219163439,1906815071674013,0), (219843839,1618904508233513,1), (224969519,1736763598482413,0), (646992479,1894955309209463,0), (650537039,1599724219981388,1), (652941119,725364312585413,1), 
  (653939039,160171402778888,1), (714177119,539748619822913,1), (714857519,251838056382413,1), (736533119,880338684637913,1), (738846479,1616531770065713,1), (744795119,446940773441663,1), 
  (767151119,787530838256663,0), (770967839,2092224524777888,0), (773009039,1228492834456388,0), (797769119,694722991875413,1), (800082479,1430916077303213,0), (801585839,1999416678396638,0), 
  (806031119,261325080679163,0), (806711519,2117275768645538,0), (828387119,601915145494163,0), (830700479,1338108230921963,0), (832203839,1906608832015388,0), (862821839,1813800985634138,0), 
  (867267119,75709387916663,1), (867947519,1931660075883038,1), (1287657119,1353658701182288,0), (1289970479,2089851786610088,0), (1291836719,503862919222163,1), (1296917039,355067880179513,0), 
  (1321411439,709593853355888,1), (1322091839,421683289915388,0), (1322454719,411055072840913,0), (1326537119,827452943604788,0), (1357155119,734645097223538,0), (1379511119,1075235162038538,0), 
  (1383690719,225439380078413,0), (1385369039,1516197158238263,0), (1412442479,1718620401085088,1), (1413265439,431170314212138,1), (1413945839,143259750771638,1), (1414308719,132631533697163,0), 
  (1415987039,1423389311857013,1), (1419071519,261118841020538,1), (1419389039,2127697746061388,0), (1449009119,456221558079788,1), (1450007039,2034889899680138,0), (1471365119,796811622894788,0), 
  (1480625039,1942082053298888,0), (1504296479,1440196861941338,0), (1505119439,152746775068388,1), (1510925519,2126556553283663,0), (1511243039,1849274206917638,0), (1936493039,1989517174782638,1), 
  (1938897119,1115157267386663,0), (1939895039,549964357580138,0), (1961253119,1455747332201663,1), (1965069839,616579767316013,0), (1969515119,1022349421005413,0), (2000133119,929541574624163,1), 
  (2000813519,641631011183663,1), (2022489119,1270131639439163,0), (2024802479,2006324724866963,1), (2026668719,420335857479038,0), (2030751119,836733728242913,1), (2031749039,271540818436388,0), 
  (2055420479,1913516878485713,0), (2056243439,626066791612763,1), (2058965039,1618285789257638,1), (2062367039,178732972055138,0), (2083725119,1084515946676663,0), (2086038479,1820709032104463,1), 
  (2089583039,1525477942876388,1), (2091987119,651118035480413,1), (2092667519,363207472039913,0), (2118159839,152540535409763,1), (2123285519,270399625658663,0), (2144961119,898900253914163,1), 
  (2148777839,59732689028513,0), (2149140719,49104471954038,1), (2153223119,465502342717913,0), (2153903519,177591779277413,0), (2573613119,1743451655983538,0), (2577792719,893655874023413,1), 
  (2608047839,811476244716638,0), (2643111119,1124438052024788,1), (2643791519,836527488584288,1), (2669646719,615232334879663,1), (2671325039,1905990113039513,1), (2674727039,466437295837013,0), 
  (2698398479,2108413355886338,0), (2699221439,820963269013388,1), (2699901839,533052705572888,0), (2700264719,522424488498413,1), (2704347119,938822359262288,0), (2705345039,373629449455763,1), 
  (2734965119,846014512881038,1), (2735963039,280821603074513,0), (2759634479,1922797663123838,1), (2760457439,635347576250888,0), (2765583119,753206666499788,0), (2766263519,465296103059288,1), 
  (2766581039,188013756693263,0), (2787939119,1093796731314788,0), (2792118719,244000949354663,0), (2793797039,1534758727514513,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [1239, 2333, 3075, 10689, 11153, 21975, 22185, 29589, 30053, 30165, 31425, 39503, 39615, 40133, 40875, 41085, 47775, 48489, 48743, 49065, 50633, 59033, 59985, 66675, 67643, 67853, 69435, 199689, 200783, 201525, 201833, 220425, 220635, 227325, 228039, 229875, 236775, 237953, 238583, 246225]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,9),(2,0,10),(7,0,32),(18,0,9),(8,0,5),(16,0,1),(19,0,3),(13,0,1),(3,0,9),(4,0,16),(9,0,3),(10,0,3),(20,0,1),(21,0,1),(11,0,4),(12,0,7),(17,0,2),(22,0,4),(23,0,1),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,16,13),(7,72,105),(18,54,65),(8,81,87),(16,79,82),(19,166,168),(14,0,2),(5,0,12),(6,0,10),(9,150,153),(10,81,85),(20,215,218),(21,150,152),(11,21,36),(12,240,252),(17,215,217),(22,237,247),(23,238,240),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,22,15),(7,8,85),(18,209,18),(8,110,123),(16,119,123),(19,193,196),(15,0,2),(3,137,2),(4,41,66),(9,103,109),(10,105,109),(20,53,55),(21,72,74),(11,131,145),(12,96,111),(17,88,92),(22,160,165),(23,8,9),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,20,4),(7,88,74),(18,78,133),(8,26,73),(16,248,9),(19,88,93),(13,12,17),(3,93,19),(4,133,58),(9,211,224),(10,114,132),(20,10,16),(21,4,9),(11,20,70),(12,244,36),(17,116,121),(22,114,138),(23,4,7),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,24),(7,61,27),(18,120,182),(8,148,192),(16,89,99),(19,62,70),(14,58,70),(5,50,10),(6,64,24),(9,162,176),(10,31,40),(20,156,160),(21,98,106),(11,175,229),(12,142,188),(17,167,176),(22,76,97),(23,110,117),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,31,4),(7,82,58),(18,149,56),(8,154,231),(16,106,138),(19,102,110),(15,117,14),(3,10,22),(4,144,157),(9,36,61),(10,80,119),(20,67,75),(21,75,86),(11,185,16),(12,73,175),(17,35,57),(22,154,201),(23,14,25),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,19,30),(7,79,95),(18,152,58),(8,47,144),(16,102,131),(19,87,94),(15,23,51),(3,13,27),(4,95,111),(9,181,207),(10,229,12),(20,256,7),(21,92,105),(11,232,65),(12,30,113),(17,96,114),(22,164,208),(23,55,63),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,29,24),(7,54,40),(18,14,172),(8,66,190),(16,242,21),(19,242,249),(13,10,21),(3,129,41),(4,69,149),(9,140,180),(10,88,139),(20,29,44),(21,8,27),(11,85,215),(12,218,79),(17,66,89),(22,109,173),(23,11,22),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,16,13),(7,23,105),(18,59,212),(8,186,59),(16,76,112),(19,211,225),(14,46,77),(5,72,23),(6,25,77),(9,81,129),(10,14,48),(20,168,190),(21,103,121),(11,237,107),(12,118,251),(17,126,146),(22,71,131),(23,121,130),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,25,1),(7,81,78),(18,210,160),(8,9,143),(16,135,181),(19,50,72),(15,91,123),(3,91,14),(4,67,153),(9,92,141),(10,101,149),(20,216,238),(21,228,244),(11,190,60),(12,161,33),(17,81,106),(22,233,43),(23,35,41),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,19,30),(7,64,95),(18,10,180),(8,172,44),(16,101,146),(19,176,187),(15,45,88),(3,103,32),(4,109,34),(9,236,41),(10,199,242),(20,72,83),(21,77,91),(11,216,88),(12,66,204),(17,151,170),(22,29,86),(23,17,29),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,4,36),(18,129,125),(8,200,119),(16,66,117),(19,38,58),(14,93,34),(5,33,29),(6,6,4),(9,50,98),(10,133,183),(20,177,208),(21,110,126),(11,5,174),(12,105,25),(17,221,252),(22,197,28),(23,122,137),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,27),(7,62,6),(18,76,71),(8,36,196),(16,127,190),(19,123,141),(15,17,66),(3,29,21),(4,36,27),(9,59,116),(10,219,26),(20,228,251),(21,232,253),(11,224,136),(12,146,58),(17,188,210),(22,95,183),(23,37,45),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,21),(7,104,44),(18,135,134),(8,164,69),(16,47,103),(19,227,247),(14,78,14),(5,35,34),(6,22,18),(9,237,52),(10,47,106),(20,253,12),(21,167,185),(11,149,54),(12,193,103),(17,137,164),(22,220,54),(23,246,250),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,24),(7,42,27),(18,87,92),(8,188,105),(16,97,152),(19,257,21),(15,102,22),(3,38,45),(4,79,83),(9,199,10),(10,62,128),(20,77,94),(21,80,99),(11,244,161),(12,61,228),(17,249,19),(22,150,242),(23,23,32),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,28,18),(7,39,69),(18,90,95),(8,88,245),(16,93,149),(19,240,252),(15,13,59),(3,44,51),(4,26,31),(9,101,161),(10,207,18),(20,9,33),(21,97,119),(11,22,209),(12,9,178),(17,45,80),(22,156,257),(23,62,76),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,26,7),(7,89,52),(18,197,33),(8,95,37),(16,205,2),(19,5,27),(15,114,38),(3,88,146),(4,134,29),(9,102,172),(10,148,208),(20,207,242),(21,58,79),(11,32,242),(12,74,35),(17,150,181),(22,31,124),(23,87,91),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,16,12),(18,164,203),(8,106,55),(16,229,35),(19,135,158),(13,6,22),(3,1,61),(4,4,70),(9,65,133),(10,68,145),(20,43,60),(21,18,41),(11,148,92),(12,196,145),(17,16,52),(22,102,205),(23,15,31),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,97,36),(18,201,45),(8,76,19),(16,64,128),(19,131,156),(14,11,53),(5,25,63),(6,51,89),(9,108,179),(10,97,171),(20,23,47),(21,90,117),(11,247,193),(12,155,97),(17,17,55),(22,60,159),(23,81,89),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,21),(7,41,44),(18,151,194),(8,50,244),(16,121,201),(19,205,226),(15,76,3),(3,126,31),(4,161,74),(9,24,86),(10,78,154),(20,234,3),(21,234,2),(11,249,199),(12,133,77),(17,28,70),(22,223,72),(23,38,50),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,28,18),(7,75,69),(18,5,61),(8,179,141),(16,8,87),(19,201,223),(14,59,7),(5,36,88),(6,84,36),(9,196,23),(10,129,192),(20,153,176),(21,243,13),(11,156,110),(12,151,107),(17,245,22),(22,129,251),(23,194,200),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,70,17),(18,73,173),(8,194,189),(16,30,114),(19,126,154),(14,66,25),(5,56,47),(6,79,70),(9,168,239),(10,33,116),(20,8,41),(21,171,196),(11,208,194),(12,172,166),(17,86,130),(22,215,81),(23,248,255),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,4,36),(18,28,125),(8,133,130),(16,80,156),(19,132,164),(15,124,71),(3,75,70),(4,128,127),(9,31,110),(10,189,25),(20,28,52),(21,101,135),(11,87,84),(12,237,232),(17,256,41),(22,152,27),(23,67,80),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,3,27),(7,56,22),(18,136,64),(8,138,167),(16,186,15),(19,161,188),(15,99,53),(3,121,12),(4,71,123),(9,35,125),(10,131,218),(20,227,6),(21,63,94),(11,98,126),(12,63,78),(17,103,152),(22,22,161),(23,88,103),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,27),(7,62,6),(18,142,71),(8,113,145),(16,52,147),(19,39,77),(14,3,62),(5,45,80),(6,9,41),(9,38,131),(10,76,179),(20,36,65),(21,95,130),(11,46,73),(12,131,164),(17,229,18),(22,56,195),(23,86,94),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,21),(7,59,44),(18,143,75),(8,3,38),(16,42,140),(19,16,49),(14,32,89),(5,17,46),(6,46,83),(9,184,29),(10,224,61),(20,209,254),(21,116,145),(11,96,130),(12,70,101),(17,23,79),(22,62,202),(23,133,150),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,25,1),(7,93,78),(18,103,46),(8,149,184),(16,73,165),(19,214,248),(15,55,9),(3,15,84),(4,96,159),(9,234,83),(10,51,153),(20,35,64),(21,107,138),(11,122,160),(12,221,14),(17,112,163),(22,25,168),(23,74,83),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,12,15),(7,48,100),(18,81,67),(8,171,235),(16,118,145),(19,116,208),(13,13,7),(3,100,82),(4,137,122),(9,204,228),(10,180,200),(20,127,233),(21,52,144),(11,94,171),(12,26,86),(17,173,51),(22,63,229),(23,53,93),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,28,18),(7,10,69),(18,126,121),(8,229,63),(16,198,223),(19,29,121),(14,44,31),(5,57,51),(6,80,75),(9,95,130),(10,22,42),(20,102,180),(21,202,38),(11,128,207),(12,12,75),(17,133,9),(22,52,214),(23,21,73),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,21),(7,59,44),(18,77,75),(8,11,99),(16,239,5),(19,65,148),(15,61,36),(3,79,73),(4,13,8),(9,62,85),(10,35,58),(20,165,34),(21,122,214),(11,222,43),(12,122,210),(17,246,142),(22,235,143),(23,59,100),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,21),(7,104,44),(18,135,134),(8,232,69),(16,157,196),(19,180,20),(14,80,65),(5,4,2),(6,65,61),(9,90,127),(10,228,6),(20,27,110),(21,29,123),(11,100,183),(12,227,60),(17,145,21),(22,84,9),(23,226,6),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,20,17),(18,12,113),(8,58,211),(16,227,17),(19,213,73),(15,47,50),(3,109,94),(4,113,98),(9,233,42),(10,20,63),(20,185,54),(21,124,223),(11,17,184),(12,100,20),(17,199,107),(22,225,179),(23,64,116),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,31,4),(7,19,58),(18,15,114),(8,202,120),(16,225,11),(19,189,45),(15,87,90),(3,112,97),(4,62,51),(9,137,185),(10,162,212),(20,121,243),(21,139,241),(11,64,233),(12,49,212),(17,254,160),(22,238,190),(23,96,160),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,29,24),(7,71,40),(18,127,53),(8,210,157),(16,74,130),(19,219,78),(15,57,72),(3,161,34),(4,6,48),(9,138,192),(10,89,158),(20,84,173),(21,100,212),(11,69,6),(12,126,64),(17,100,255),(22,98,70),(23,139,192),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,9,30),(7,102,2),(18,97,17),(8,221,170),(16,100,163),(19,100,202),(13,27,28),(3,67,117),(4,40,89),(9,88,160),(10,28,82),(20,140,13),(21,56,174),(11,180,123),(12,245,182),(17,225,141),(22,182,151),(23,60,113),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,31,4),(7,3,58),(18,93,26),(8,79,20),(16,224,25),(19,41,142),(15,105,119),(3,48,104),(4,81,140),(9,191,13),(10,137,197),(20,195,66),(21,128,229),(11,47,252),(12,83,43),(17,50,211),(22,90,67),(23,68,123),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,17,18),(7,50,83),(18,199,175),(8,227,203),(16,62,139),(19,46,150),(15,115,10),(3,92,50),(4,138,92),(9,93,173),(10,209,34),(20,91,186),(21,102,215),(11,104,75),(12,115,84),(17,198,117),(22,228,213),(23,143,195),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,16,13),(7,55,105),(18,205,188),(8,115,96),(16,183,249),(19,147,7),(14,39,56),(5,1,73),(6,86,62),(9,242,76),(10,54,140),(20,80,174),(21,158,7),(11,101,80),(12,130,110),(17,140,39),(22,16,7),(23,172,229),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,27),(7,43,6),(18,211,192),(8,64,45),(16,161,243),(19,95,199),(14,27,41),(5,5,82),(6,2,81),(9,194,30),(10,235,55),(20,120,246),(21,211,60),(11,241,228),(12,217,202),(17,31,201),(22,40,33),(23,30,85),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,31,12),(18,66,85),(8,243,12),(16,57,148),(19,117,241),(15,44,79),(3,30,58),(4,101,135),(9,60,152),(10,69,167),(20,96,205),(21,108,221),(11,138,150),(12,104,121),(17,49,220),(22,91,100),(23,144,196),(24,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [246939, 247403, 248775, 248985, 255675, 256389, 256853, 266303, 267675, 267885, 397425, 398139, 398715, 400283, 407843, 408053, 408165, 409425, 418875, 425775, 427065, 427583, 435939, 436193, 436403, 436515, 437033, 437985, 438083, 447225, 447533, 454125, 456983, 464289, 464543, 466335, 466433, 597683, 598425, 598733]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,8,9),(2,17,18),(7,68,83),(18,35,55),(8,7,32),(16,92,180),(19,254,114),(13,24,30),(3,101,139),(4,139,10),(9,17,104),(10,11,90),(20,155,42),(21,61,187),(11,240,258),(12,219,241),(17,185,104),(22,174,185),(23,66,129),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,35,36),(18,69,100),(8,137,160),(16,177,6),(19,230,98),(14,85,10),(5,55,81),(6,66,92),(9,210,55),(10,177,16),(20,86,187),(21,164,19),(11,133,157),(12,119,139),(17,236,159),(22,132,146),(23,176,235),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,24),(7,77,27),(18,31,60),(8,118,146),(16,212,41),(19,191,64),(15,93,126),(3,80,131),(4,15,63),(9,124,209),(10,118,204),(20,217,81),(21,132,245),(11,108,141),(12,67,91),(17,3,184),(22,82,99),(23,75,136),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,28,18),(7,75,69),(18,32,61),(8,10,39),(16,206,33),(19,173,37),(15,125,33),(3,83,134),(4,129,21),(9,22,114),(10,10,94),(20,132,21),(21,147,6),(11,159,181),(12,22,45),(17,60,234),(22,92,108),(23,105,177),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,26,7),(7,13,52),(18,140,206),(8,17,80),(16,50,153),(19,198,74),(15,101,16),(3,128,69),(4,73,18),(9,25,128),(10,190,38),(20,101,223),(21,111,224),(11,165,219),(12,89,149),(17,162,82),(22,219,1),(23,146,202),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,46,12),(18,107,179),(8,34,92),(16,86,189),(19,86,194),(13,3,14),(3,36,147),(4,103,55),(9,225,79),(10,126,226),(20,159,51),(21,64,192),(11,8,66),(12,209,18),(17,27,207),(22,48,74),(23,72,135),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,25,1),(7,18,78),(18,146,8),(8,158,204),(16,168,12),(19,57,172),(14,33,63),(5,18,89),(6,48,23),(9,175,32),(10,36,147),(20,93,206),(21,166,25),(11,162,223),(12,106,171),(17,90,8),(22,13,39),(23,179,239),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,27),(7,107,6),(18,6,131),(8,178,15),(16,158,18),(19,128,258),(14,75,20),(5,75,96),(6,26,44),(9,139,2),(10,157,23),(20,97,224),(21,168,32),(11,188,23),(12,92,200),(17,189,129),(22,125,181),(23,180,245),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,16,13),(7,37,105),(18,177,98),(8,162,246),(16,200,56),(19,99,220),(15,81,8),(3,111,148),(4,115,156),(9,49,164),(10,92,215),(20,236,100),(21,137,3),(11,167,11),(12,52,158),(17,213,156),(22,79,134),(23,78,147),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,35,36),(18,178,100),(8,54,168),(16,188,51),(19,83,200),(15,112,39),(3,115,154),(4,64,102),(9,190,66),(10,240,107),(20,145,46),(21,156,24),(11,214,58),(12,253,94),(17,12,200),(22,88,145),(23,114,187),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,12,15),(7,66,100),(18,193,159),(8,65,199),(16,214,247),(19,104,30),(15,75,24),(3,133,77),(4,77,23),(9,198,240),(10,182,225),(20,191,123),(21,140,69),(11,79,227),(12,184,68),(17,197,219),(22,55,122),(23,178,258),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,23,21),(7,98,63),(18,157,124),(8,78,214),(16,237,24),(19,235,163),(13,29,18),(3,43,152),(4,108,59),(9,163,206),(10,110,159),(20,31,200),(21,96,30),(11,187,71),(12,46,185),(17,75,102),(22,126,203),(23,92,198),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,19,30),(7,15,95),(18,145,115),(8,22,173),(16,129,185),(19,48,232),(15,29,118),(3,6,125),(4,107,61),(9,122,167),(10,120,169),(20,225,136),(21,62,248),(11,26,182),(12,239,124),(17,95,119),(22,3,66),(23,126,223),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,27),(7,43,6),(18,211,192),(8,153,45),(16,16,77),(19,44,228),(14,30,91),(5,60,41),(6,47,27),(9,53,96),(10,161,206),(20,139,92),(21,70,257),(11,191,89),(12,2,150),(17,43,72),(22,158,243),(23,5,98),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,53,17),(18,62,80),(8,62,239),(16,72,126),(19,56,245),(14,26,96),(5,16,30),(6,94,11),(9,171,227),(10,5,57),(20,14,188),(21,184,113),(11,57,248),(12,250,177),(17,183,209),(22,206,50),(23,173,256),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,31,4),(7,49,58),(18,63,83),(8,208,150),(16,60,122),(19,33,221),(14,48,29),(5,79,3),(6,30,49),(9,70,134),(10,146,201),(20,181,124),(21,198,131),(11,109,31),(12,187,116),(17,232,7),(22,216,57),(23,210,44),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,24),(7,106,27),(18,4,34),(8,42,223),(16,124,195),(19,119,67),(15,92,56),(3,102,135),(4,76,105),(9,80,146),(10,236,43),(20,230,146),(21,66,254),(11,62,251),(12,222,160),(17,193,223),(22,117,210),(23,131,227),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,21),(7,87,44),(18,19,51),(8,195,139),(16,95,154),(19,250,182),(15,48,15),(3,119,158),(4,117,158),(9,221,43),(10,77,150),(20,79,22),(21,177,104),(11,83,18),(12,135,72),(17,258,32),(22,169,15),(23,102,207),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,22,15),(7,73,85),(18,96,169),(8,212,193),(16,90,160),(19,82,17),(15,107,89),(3,54,8),(4,86,35),(9,186,16),(10,198,27),(20,85,32),(21,179,112),(11,118,91),(12,123,99),(17,115,155),(22,44,153),(23,106,214),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,9,30),(7,9,2),(18,202,110),(8,128,135),(16,191,10),(19,92,24),(15,116,103),(3,98,108),(4,143,155),(9,87,174),(10,29,112),(20,222,150),(21,148,89),(11,169,173),(12,153,162),(17,257,44),(22,170,51),(23,185,20),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,16,13),(7,72,105),(18,154,65),(8,84,94),(16,111,210),(19,25,222),(15,78,68),(3,136,157),(4,9,28),(9,6,89),(10,216,49),(20,248,166),(21,68,15),(11,125,140),(12,206,216),(17,157,191),(22,111,259),(23,138,237),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,4,36),(18,1,125),(8,200,213),(16,26,117),(19,122,79),(14,28,16),(5,6,22),(6,5,20),(9,188,33),(10,45,141),(20,11,197),(21,246,199),(11,44,56),(12,256,16),(17,98,144),(22,244,113),(23,77,182),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,9,30),(7,25,2),(18,40,195),(8,161,198),(16,218,55),(19,40,244),(13,25,23),(3,106,37),(4,145,72),(9,8,107),(10,65,176),(20,57,258),(21,109,55),(11,42,95),(12,3,48),(17,239,29),(22,118,20),(23,104,217),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,24),(7,106,27),(18,72,34),(8,124,174),(16,48,151),(19,35,243),(14,55,54),(5,94,48),(6,33,90),(9,57,159),(10,95,196),(20,38,240),(21,191,134),(11,152,195),(12,215,13),(17,241,30),(22,73,224),(23,181,16),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,28,18),(7,103,69),(18,74,38),(8,16,72),(16,39,143),(19,12,217),(14,87,86),(5,58,20),(6,68,29),(9,202,56),(10,241,83),(20,212,151),(21,206,149),(11,192,245),(12,157,207),(17,33,94),(22,78,239),(23,219,58),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,51,36),(18,20,190),(8,102,159),(16,105,217),(19,106,52),(15,5,4),(3,72,7),(4,142,75),(9,214,69),(10,75,184),(20,257,183),(21,71,23),(11,158,202),(12,192,246),(17,253,47),(22,248,133),(23,141,244),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,25,1),(7,93,78),(18,79,46),(8,219,23),(16,19,125),(19,204,151),(14,67,68),(5,61,26),(6,82,42),(9,157,4),(10,168,17),(20,24,213),(21,251,207),(11,72,132),(12,243,40),(17,196,250),(22,103,12),(23,79,189),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,19,30),(7,30,95),(18,37,204),(8,165,205),(16,68,173),(19,209,159),(15,127,129),(3,87,33),(4,131,80),(9,12,117),(10,64,178),(20,37,239),(21,197,142),(11,221,15),(12,50,102),(17,122,175),(22,45,198),(23,158,254),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,31,4),(7,82,58),(18,89,56),(8,222,28),(16,245,98),(19,103,51),(14,5,8),(5,7,68),(6,67,37),(9,154,241),(10,125,223),(20,163,126),(21,78,33),(11,48,112),(12,211,19),(17,205,4),(22,148,53),(23,18,125),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,19,30),(7,15,95),(18,106,115),(8,22,121),(16,67,185),(19,63,10),(15,21,32),(3,20,39),(4,152,2),(9,74,187),(10,44,164),(20,103,63),(21,186,133),(11,198,35),(12,87,189),(17,174,226),(22,157,77),(23,119,228),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,19,30),(7,64,95),(18,161,180),(8,240,90),(16,244,104),(19,178,130),(14,50,60),(5,62,76),(6,50,58),(9,113,219),(10,239,100),(20,175,130),(21,81,39),(11,77,176),(12,201,42),(17,61,125),(22,21,194),(23,24,134),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,65,12),(18,3,57),(8,183,51),(16,164,32),(19,71,19),(15,30,54),(3,65,144),(4,42,125),(9,220,97),(10,127,2),(20,247,184),(21,161,114),(11,257,127),(12,117,248),(17,65,132),(22,38,226),(23,191,34),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,24),(7,42,27),(18,27,92),(8,8,155),(16,238,110),(19,2,215),(14,97,17),(5,24,84),(6,28,87),(9,73,195),(10,103,233),(20,182,138),(21,83,45),(11,113,246),(12,186,65),(17,168,228),(22,141,80),(23,27,140),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,80,12),(18,48,147),(8,207,134),(16,199,81),(19,18,238),(13,2,8),(3,76,71),(4,43,38),(9,151,39),(10,174,53),(20,74,40),(21,115,73),(11,139,40),(12,220,132),(17,40,118),(22,250,196),(23,118,234),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,51,36),(18,84,190),(8,182,97),(16,22,171),(19,13,231),(14,90,19),(5,71,66),(6,74,71),(9,189,78),(10,195,79),(20,58,19),(21,194,153),(11,236,151),(12,181,80),(17,42,120),(22,193,149),(23,190,33),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,16,13),(7,84,105),(18,47,153),(8,209,142),(16,43,197),(19,186,152),(15,40,82),(3,55,64),(4,32,46),(9,155,44),(10,173,56),(20,56,18),(21,203,170),(11,45,230),(12,24,191),(17,180,248),(22,162,120),(23,168,12),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,28,18),(7,26,69),(18,102,208),(8,35,201),(16,232,116),(19,90,47),(14,42,69),(5,83,95),(6,8,17),(9,40,178),(10,220,111),(20,192,152),(21,85,51),(11,143,53),(12,180,90),(17,13,91),(22,17,231),(23,28,145),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,19,30),(7,1,95),(18,68,30),(8,52,13),(16,167,241),(19,6,31),(14,35,81),(5,86,43),(6,39,3),(9,7,77),(10,136,203),(20,117,131),(21,36,57),(11,50,14),(12,54,23),(17,194,110),(22,187,167),(23,112,253),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,25,1),(7,47,78),(18,23,191),(8,86,49),(16,222,27),(19,36,68),(15,49,109),(3,122,57),(4,120,54),(9,217,45),(10,152,222),(20,202,241),(21,213,233),(11,154,120),(12,173,137),(17,64,224),(22,112,93),(23,156,36),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,25,1),(7,93,78),(18,79,46),(8,57,23),(16,136,220),(19,155,181),(14,73,23),(5,27,91),(6,31,93),(9,5,75),(10,84,166),(20,50,71),(21,120,143),(11,19,254),(12,27,249),(17,203,124),(22,232,212),(23,56,203),(24,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [605325, 606503, 607875, 617325, 617535, 624225, 624939, 625515, 626775, 627083, 634389, 634643, 635483, 636533, 643125, 643839, 644933, 645675, 645885, 653753, 655335, 662025, 663203, 663315, 664575, 664785, 794325, 795615, 804953, 815775, 815985, 823965, 824483, 825533, 832839, 833093, 833303, 833415, 834675, 834983]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,10,9),(2,12,15),(7,94,100),(18,132,128),(8,238,233),(16,58,142),(19,42,76),(15,60,1),(3,11,3),(4,12,1),(9,123,197),(10,227,52),(20,95,115),(21,195,219),(11,204,196),(12,199,194),(17,208,131),(22,258,255),(23,224,99),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,99,17),(18,139,141),(8,125,129),(16,179,3),(19,144,175),(14,94,49),(5,40,42),(6,12,14),(9,28,105),(10,67,160),(20,82,108),(21,235,12),(11,200,201),(12,213,214),(17,147,58),(22,34,35),(23,252,149),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,27),(7,29,6),(18,99,105),(8,107,112),(16,216,36),(19,113,137),(15,108,52),(3,56,68),(4,88,99),(9,183,18),(10,19,96),(20,211,252),(21,216,239),(11,177,186),(12,165,170),(17,171,85),(22,249,254),(23,159,39),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,21),(7,11,44),(18,170,11),(8,132,175),(16,208,44),(19,185,224),(15,34,120),(3,153,81),(4,52,141),(9,148,235),(10,134,232),(20,226,5),(21,218,250),(11,211,256),(12,148,198),(17,14,192),(22,106,127),(23,163,43),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,22,15),(7,8,85),(18,171,18),(8,24,74),(16,203,37),(19,169,203),(15,74,26),(3,156,86),(4,160,97),(9,47,145),(10,24,124),(20,137,172),(21,230,10),(11,255,39),(12,85,140),(17,71,247),(22,115,139),(23,201,84),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,20,4),(7,60,74),(18,70,166),(8,31,108),(16,45,155),(19,192,234),(15,46,12),(3,40,23),(4,112,93),(9,48,156),(10,205,60),(20,104,129),(21,201,227),(11,2,76),(12,179,257),(17,169,97),(22,252,26),(23,231,111),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,0,10),(7,90,32),(18,43,130),(8,40,122),(16,83,194),(19,81,112),(13,26,11),(3,113,99),(4,147,130),(9,0,112),(10,143,3),(20,162,214),(21,151,193),(11,115,189),(12,37,109),(17,38,222),(22,65,101),(23,157,42),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,28,18),(7,10,69),(18,24,121),(8,237,70),(16,231,91),(19,136,177),(15,6,97),(3,78,66),(4,146,132),(9,208,72),(10,151,13),(20,118,143),(21,118,159),(11,218,34),(12,225,55),(17,59,240),(22,184,222),(23,183,70),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,22,15),(7,101,85),(18,39,138),(8,147,224),(16,202,53),(19,15,55),(15,94,62),(3,89,90),(4,22,24),(9,103,213),(10,1,109),(20,231,20),(21,220,255),(11,238,63),(12,138,224),(17,128,48),(22,240,24),(23,165,49),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,22,15),(7,38,85),(18,94,196),(8,117,197),(16,115,234),(19,133,174),(14,6,82),(5,11,13),(6,69,73),(9,143,1),(10,187,46),(20,68,99),(21,125,172),(11,119,205),(12,247,71),(17,10,195),(22,89,135),(23,65,216),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,20,4),(7,76,74),(18,112,50),(8,61,181),(16,75,204),(19,149,190),(13,4,31),(3,52,110),(4,114,11),(9,211,84),(10,7,132),(20,171,232),(21,157,200),(11,144,1),(12,28,136),(17,153,83),(22,191,2),(23,162,47),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,19,30),(7,45,95),(18,150,86),(8,27,151),(16,162,29),(19,145,184),(14,4,84),(5,54,97),(6,16,55),(9,11,135),(10,32,155),(20,154,204),(21,226,17),(11,243,105),(12,236,93),(17,154,84),(22,140,200),(23,225,108),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,35,36),(18,155,100),(8,137,242),(16,141,6),(19,75,107),(14,13,95),(5,28,69),(6,60,7),(9,106,229),(10,91,221),(20,134,178),(21,44,82),(11,172,28),(12,15,127),(17,111,37),(22,175,246),(23,128,13),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,20,17),(18,165,113),(8,140,1),(16,108,240),(19,216,4),(14,51,36),(5,64,19),(6,52,1),(9,100,222),(10,50,181),(20,73,109),(21,129,178),(11,147,13),(12,231,98),(17,123,54),(22,217,30),(23,69,221),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,29,24),(7,21,40),(18,7,198),(8,71,218),(16,28,172),(19,101,138),(15,31,18),(3,74,46),(4,45,19),(9,215,99),(10,188,66),(20,112,147),(21,204,240),(11,59,220),(12,154,56),(17,127,63),(22,241,59),(23,236,127),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,9,30),(7,57,2),(18,186,168),(8,82,230),(16,65,209),(19,233,23),(13,19,15),(3,145,123),(4,82,56),(9,177,64),(10,123,8),(20,179,245),(21,163,208),(11,170,67),(12,17,168),(17,251,190),(22,61,137),(23,164,52),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,25,1),(7,18,78),(18,21,8),(8,158,60),(16,132,12),(19,139,183),(14,57,47),(5,90,78),(6,40,35),(9,71,203),(10,211,93),(20,141,194),(21,46,87),(11,197,106),(12,258,163),(17,206,158),(22,49,123),(23,132,19),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,31,4),(7,67,58),(18,183,176),(8,185,98),(16,184,69),(19,170,218),(15,84,73),(3,124,116),(4,121,110),(9,36,166),(10,231,119),(20,249,45),(21,222,16),(11,29,206),(12,114,32),(17,78,15),(22,230,58),(23,169,57),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,19,30),(7,64,95),(18,184,180),(8,85,241),(16,178,59),(19,146,195),(15,113,106),(3,127,120),(4,68,60),(9,181,68),(10,122,12),(20,157,221),(21,236,35),(11,81,250),(12,62,226),(17,138,73),(22,245,64),(23,205,90),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,16,13),(7,7,105),(18,91,123),(8,215,169),(16,144,38),(19,28,91),(14,24,22),(5,44,77),(6,13,45),(9,81,231),(10,156,48),(20,111,148),(21,249,49),(11,86,24),(12,159,95),(17,161,109),(22,144,256),(23,259,167),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,24),(7,42,27),(18,49,92),(8,104,56),(16,170,71),(19,229,26),(15,42,43),(3,59,132),(4,37,104),(9,144,46),(10,238,142),(20,161,235),(21,237,43),(11,117,61),(12,53,6),(17,233,187),(22,104,207),(23,209,95),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,9),(2,6,13),(7,92,12),(18,156,29),(8,111,89),(16,14,187),(19,255,59),(15,19,28),(3,105,63),(4,148,100),(9,147,54),(10,175,73),(20,122,167),(21,209,256),(11,124,99),(12,129,108),(17,76,24),(22,234,87),(23,243,142),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,9),(2,5,7),(7,97,36),(18,162,45),(8,234,220),(16,137,46),(19,109,162),(14,64,74),(5,8,85),(6,91,76),(9,50,205),(10,21,183),(20,116,158),(21,252,53),(11,121,103),(12,143,125),(17,1,212),(22,19,130),(23,2,171),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,27),(7,43,6),(18,109,192),(8,68,53),(16,211,109),(19,197,253),(15,110,121),(3,143,114),(4,14,150),(9,59,218),(10,113,26),(20,135,199),(21,127,190),(11,68,52),(12,183,167),(17,216,178),(22,171,41),(23,193,82),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,24),(7,28,27),(18,116,207),(8,217,206),(16,169,85),(19,80,125),(15,69,80),(3,155,138),(4,53,30),(9,199,119),(10,210,128),(20,4,61),(21,225,31),(11,97,82),(12,88,76),(17,25,243),(22,221,85),(23,175,71),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,28,18),(7,26,69),(18,117,208),(8,127,116),(16,159,78),(19,54,108),(15,98,111),(3,160,141),(4,3,154),(9,101,19),(10,99,18),(20,170,250),(21,242,48),(11,146,137),(12,41,34),(17,87,36),(22,236,94),(23,212,101),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,3,27),(7,56,22),(18,136,64),(8,138,167),(16,186,15),(19,85,188),(15,63,96),(3,16,60),(4,17,65),(9,115,200),(10,37,138),(20,227,88),(21,231,94),(11,9,27),(12,229,8),(17,11,62),(22,192,75),(23,257,197),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,5,17),(18,88,22),(8,93,126),(16,107,213),(19,22,134),(15,20,58),(3,53,107),(4,49,106),(9,34,126),(10,234,71),(20,255,106),(21,165,21),(11,226,253),(12,31,59),(17,165,202),(22,128,23),(23,222,152),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,22,15),(7,38,85),(18,2,196),(8,29,101),(16,34,150),(19,9,127),(14,40,79),(5,9,92),(6,96,78),(9,223,82),(10,9,115),(20,219,89),(21,34,155),(11,30,111),(12,235,51),(17,46,108),(22,96,14),(23,40,242),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,27),(7,62,6),(18,42,71),(8,36,152),(16,61,190),(19,53,179),(15,95,25),(3,95,151),(4,25,84),(9,94,216),(10,59,185),(20,105,237),(21,5,136),(11,38,164),(12,176,39),(17,182,242),(22,180,105),(23,206,148),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,21),(7,59,44),(18,44,75),(8,187,48),(16,54,182),(19,32,157),(15,128,64),(3,96,159),(4,136,33),(9,238,120),(10,202,70),(20,49,149),(21,28,154),(11,90,212),(12,112,234),(17,231,34),(22,188,116),(23,247,188),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,24),(7,61,27),(18,101,182),(8,156,46),(16,94,228),(19,1,129),(15,67,7),(3,18,142),(4,116,78),(9,165,51),(10,72,214),(20,15,128),(21,173,42),(11,49,203),(12,255,144),(17,214,26),(22,5,199),(23,230,166),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,28,18),(7,103,69),(18,158,38),(8,16,177),(16,4,143),(19,105,236),(14,15,71),(5,31,15),(6,63,43),(9,95,232),(10,165,42),(20,39,142),(21,84,217),(11,235,135),(12,44,195),(17,166,230),(22,119,69),(23,174,97),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,9),(2,2,21),(7,87,44),(18,167,51),(8,21,180),(16,235,113),(19,251,124),(14,52,9),(5,67,53),(6,54,38),(9,90,226),(10,121,6),(20,189,78),(21,180,50),(11,213,114),(12,21,169),(17,177,244),(22,163,110),(23,107,46),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,0,10),(7,14,32),(18,189,104),(8,216,166),(16,193,84),(19,14,143),(13,20,5),(3,149,25),(4,87,119),(9,169,67),(10,186,74),(20,76,196),(21,205,76),(11,234,166),(12,47,230),(17,53,134),(22,10,227),(23,204,151),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,31,4),(7,96,58),(18,13,144),(8,191,131),(16,20,175),(19,11,140),(14,45,12),(5,21,39),(6,97,21),(9,212,111),(10,213,108),(20,59,169),(21,22,162),(11,74,10),(12,10,190),(17,56,136),(22,209,178),(23,3,208),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,19,30),(7,91,95),(18,16,148),(8,91,25),(16,13,166),(19,246,120),(14,76,38),(5,87,14),(6,34,56),(9,118,9),(10,104,4),(20,244,113),(21,40,181),(11,129,51),(12,203,134),(17,113,186),(22,218,189),(23,48,249),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,28,18),(7,39,69),(18,174,95),(8,176,109),(16,88,233),(19,89,212),(15,122,77),(3,118,150),(4,85,124),(9,132,27),(10,194,87),(20,26,133),(21,175,47),(11,78,12),(12,242,174),(17,69,149),(22,121,83),(23,232,170),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,22,15),(7,24,85),(18,185,111),(8,77,6),(16,49,207),(19,207,96),(15,86,35),(3,130,17),(4,126,5),(9,26,170),(10,41,191),(20,114,2),(21,11,146),(11,102,37),(12,152,81),(17,143,204),(22,172,142),(23,213,153),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,9),(2,22,15),(7,73,85),(18,36,169),(8,41,228),(16,230,120),(19,84,210),(14,1,61),(5,32,59),(6,32,59),(9,58,201),(10,237,135),(20,198,90),(21,183,54),(11,239,178),(12,5,197),(17,20,105),(22,36,8),(23,109,51),(24,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [844125, 844433, 851739, 851993, 853575, 853785, 853883, 860475, 861765, 862283]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,5,17),(18,52,22),(8,93,75),(16,40,213),(19,34,171),(15,11,104),(3,62,28),(4,91,50),(9,233,149),(10,163,63),(20,119,17),(21,14,160),(11,134,116),(12,141,120),(17,238,67),(22,46,37),(23,215,155),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,9),(2,11,10),(7,53,17),(18,108,80),(8,62,43),(16,226,126),(19,153,43),(14,43,18),(5,93,65),(6,15,88),(9,21,182),(10,98,15),(20,210,98),(21,184,59),(11,7,248),(12,250,223),(17,139,209),(22,155,147),(23,115,54),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,9,30),(7,86,2),(18,122,137),(8,2,18),(16,176,96),(19,167,66),(13,16,9),(3,24,47),(4,20,39),(9,88,14),(10,172,82),(20,87,229),(21,210,88),(11,25,41),(12,29,38),(17,5,99),(22,6,11),(23,211,154),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,9),(2,8,24),(7,61,27),(18,163,182),(8,225,236),(16,7,192),(19,165,61),(14,37,21),(5,38,52),(6,57,72),(9,142,63),(10,193,117),(20,70,203),(21,26,176),(11,142,153),(12,238,254),(17,6,101),(22,204,211),(23,10,220),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,31,4),(7,96,58),(18,118,144),(8,114,136),(16,31,219),(19,111,256),(15,70,41),(3,4,35),(4,57,94),(9,191,121),(10,30,197),(20,125,30),(21,20,169),(11,163,179),(12,128,147),(17,93,179),(22,166,177),(23,218,161),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,9),(2,19,30),(7,91,95),(18,119,148),(8,4,33),(16,23,215),(19,97,239),(15,100,85),(3,5,42),(4,7,47),(9,91,20),(10,170,86),(20,69,201),(21,37,188),(11,210,231),(12,69,82),(17,148,227),(22,176,186),(23,251,199),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,9),(2,31,4),(7,33,58),(18,181,200),(8,83,103),(16,221,134),(19,237,118),(14,88,72),(5,49,74),(6,95,19),(9,230,158),(10,217,144),(20,220,107),(21,189,67),(11,33,55),(12,233,4),(17,235,68),(22,32,42),(23,120,61),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,9),(2,17,18),(7,34,83),(18,25,82),(8,14,67),(16,133,70),(19,115,8),(15,83,65),(3,49,140),(4,118,44),(9,93,37),(10,102,34),(20,25,144),(21,247,141),(11,217,3),(12,156,205),(17,237,77),(22,47,68),(23,26,233),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,9),(2,25,1),(7,93,78),(18,187,46),(8,226,30),(16,63,246),(19,69,206),(15,37,27),(3,85,26),(4,151,90),(9,15,193),(10,39,230),(20,48,164),(21,182,65),(11,168,225),(12,208,11),(17,135,218),(22,253,18),(23,241,186),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,9),(2,14,27),(7,29,6),(18,41,105),(8,100,163),(16,236,174),(19,160,60),(14,92,83),(5,70,37),(6,85,53),(9,194,136),(10,130,55),(20,62,193),(21,93,238),(11,93,155),(12,1,57),(17,74,172),(22,107,136),(23,184,124),(24,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [863025, 863333, 992775, 993489, 995325, 1002939, 1003193, 1003403, 1014225, 1021125, 1021839, 1023983, 1030575, 1032383, 1033335, 1033433, 1040025, 1040739, 1040993, 1041315, 1041833, 1042883, 1049475, 1050443, 1050765, 1051283, 1052333, 1058925, 1060103, 1061475, 1191939, 1201643, 1203225, 1219575, 1220289, 1229025, 1230315, 1230833, 1231575, 1238475, 1239443, 1239653, 1239765, 1241025, 1241333, 1248639, 1248893, 1249103, 1249215, 1249733, 1250685, 1259183, 1259925, 1260135, 1260233, 1390389, 1390965, 1392225, 1399125, 1400093, 1400303, 1411125, 1418739, 1419203, 1420785, 1428443, 1429283, 1430235, 1438103, 1438215, 1438733, 1439783, 1446375, 1447553, 1448183, 1449135, 1449233, 1455825, 1456539, 1457115, 1458375, 1588839, 1590675, 1597575, 1598289, 1598543, 1598753, 1609785]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1616475, 1617189, 1617653, 1617765, 1619025, 1619235, 1625925, 1626639, 1627733, 1628475, 1628685, 1636089, 1636553, 1637183, 1637925, 1638135, 1638233, 1645539, 1646003, 1646115, 1647375, 1647585, 1654989, 1655243, 1656083, 1656825, 1657035, 1657133, 1787289, 1788383, 1789125, 1796025, 1796739, 1796993, 1797203, 1797315, 1798575, 1808025, 1808235, 1814925, 1815639, 1816103, 1816215, 1816733, 1817783, 1824375, 1825343, 1826183, 1826925, 1834793, 1835633, 1836585, 1843989, 1844243, 1844453, 1844565, 1845825, 1846035, 1853439, 1855485, 1855583, 1985025, 1985739, 1986833, 1987575, 1987883, 1994475, 2006475, 2014553, 2022825, 2024003, 2025585, 2025683, 2032989, 2033243, 2033565, 2034825, 2035133, 2041725, 2043015, 2043533, 2044275, 2044485, 2051889, 2052353, 2052465, 2053725, 2054033]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [3383, 12525, 28875, 31635, 39293, 48953, 50535, 57225, 57939, 58193, 59775, 67389, 68483, 198975, 200265, 208425, 209603, 209715, 228503, 229133, 230085, 230183, 237489, 237743, 238065, 239535, 247193, 257483, 258435, 266093, 266415, 267983, 399233, 406875, 419085, 426489, 426953, 428535, 435225, 444675, 446483, 455093, 455303, 456885, 465383, 595875, 597165, 625403, 626033, 633675, 634853, 636225, 644093, 653543, 655433, 662993, 663833, 664883, 797183, 803775, 806325, 822675, 825225, 832125, 834885, 842753, 842865, 843383, 844335, 851025, 852203, 861189, 861443, 863235, 994583, 995633, 1002225, 1003515, 1004775, 1022303, 1023885, 1031289, 1033125, 1041203, 1042575, 1042785, 1050189, 1052025, 1052235, 1060215, 1061685, 1061783, 1192515, 1193033, 1200675, 1201853, 1212675, 1212885, 1220753, 1220865, 1222125, 1222335, 1222433, 1229993, 1231883, 1239189, 1247925, 1250783, 1257375, 1258665, 1392533, 1399839, 1400415, 1418025, 1419833, 1420575, 1420883, 1427475, 1428189, 1428653, 1428765, 1430025, 1430333, 1437639, 1439475, 1439685, 1447343, 1447665, 1448925, 1456793, 1457633, 1588125, 1590983, 1598865, 1600125, 1618283, 1626893, 1627103, 1628783, 1636343, 1644825, 1646633, 1817685, 1825089, 1825553, 1825665, 1827233, 1835115, 1836375, 1836683, 1846133, 1852725, 1853693, 1853903, 1854015, 1854533, 1986315, 1995189, 1995443, 2013375, 2015925, 2016135, 2023539, 2023793, 2033453, 2042439, 2044583]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [525, 1815, 9975, 10943, 11265, 30683, 31733, 38325, 39039, 41183, 49583, 50325, 58403, 58515, 60083, 67965, 69225, 69533, 209139, 209393, 210975, 228615, 239325, 239633, 247515, 248033, 249083, 256643, 256965, 258225, 258533, 265125, 265839, 266933, 399975, 407589, 428325, 428633, 437775, 445389, 445643, 445853, 445965, 447435, 454839, 455415, 455933, 456675, 463575, 464753, 464865, 466125, 596589, 606039, 606293, 606615, 626985, 634965, 636435, 644303, 644415, 645983, 652575, 653289, 653865, 654383, 655125, 662739, 795039, 796133, 796875, 804489, 804743, 805065, 823389, 823853, 825435, 833933, 841575, 842289, 842543, 852315, 852833, 861653, 994065, 1014435, 1022415, 1022933, 1023675, 1031543, 1031753, 1031865, 1050653, 1059639, 1059893, 1060733, 1191225, 1193775, 1194083, 1201389, 1201965, 1221383, 1229739, 1230203, 1231785, 1240283, 1241235, 1250475, 1258089, 1258343, 1258553, 1389675, 1391483, 1401675, 1411335, 1419315, 1436925, 1437893, 1447089, 1457003, 1458585, 1458683, 1589415, 1589933, 1609575, 1619333, 1627215, 1635375, 1636665, 1645793, 1647683, 1654275, 1655453, 1655565, 1786575, 1787865, 1789433, 1817475, 1827135, 1833825, 1834539, 1835003, 1843275, 1845083, 1855275, 1995653, 1995765, 1997025, 2006685, 2014089, 2014665, 2015183, 2016233, 2024115, 2024633, 2025375, 2032275, 2034083, 2035035, 2042693, 2042903, 2051175, 2052143, 2052983, 2053935]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([525, 1239, 1815, 2333, 3075, 3383, 9975, 10689, 10943, 11153, 11265, 12525, 21975, 22185, 28875, 29589, 30053, 30165, 30683, 31425, 31635, 31733, 38325, 39039, 39293, 39503, 39615, 40133, 40875, 41085, 41183, 47775, 48489, 48743, 48953, 49065, 49583, 50325, 50535, 50633, 57225, 57939, 58193, 58403, 58515, 59033, 59775, 59985, 60083, 66675, 67389, 67643, 67853, 67965, 68483, 69225, 69435, 69533] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([525, 1239, 1815, 2333, 3075, 3383, 9975, 10689, 10943, 11153, 11265, 12525, 21975, 22185, 28875, 29589, 30053, 30165, 30683, 31425, 31635, 31733, 38325, 39039, 39293, 39503, 39615, 40133, 40875, 41085, 41183, 47775, 48489, 48743, 48953, 49065, 49583, 50325, 50535, 50633, 57225, 57939, 58193, 58403, 58515, 59033, 59775, 59985, 60083, 66675, 67389, 67643, 67853, 67965, 68483, 69225, 69435, 69533] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([863025, 863333, 992775, 993489, 995325, 1002939, 1003193, 1003403, 1014225, 1021125, 1021839, 1023983, 1030575, 1032383, 1033335, 1033433, 1040025, 1040739, 1040993, 1041315, 1041833, 1042883, 1049475, 1050443, 1050765, 1051283, 1052333, 1058925, 1060103, 1061475, 1191939, 1201643, 1203225, 1219575, 1220289, 1229025, 1230315, 1230833, 1231575, 1238475, 1239443, 1239653, 1239765, 1241025, 1241333, 1248639, 1248893, 1249103, 1249215, 1249733, 1250685, 1259183, 1259925, 1260135, 1260233, 1390389, 1390965, 1392225, 1399125, 1400093, 1400303, 1411125, 1418739, 1419203, 1420785, 1428443, 1429283, 1430235, 1438103, 1438215, 1438733, 1439783, 1446375, 1447553, 1448183, 1449135, 1449233, 1455825, 1456539, 1457115, 1458375, 1588839, 1590675, 1597575, 1598289, 1598543, 1598753, 1609785] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1616475, 1617189, 1617653, 1617765, 1619025, 1619235, 1625925, 1626639, 1627733, 1628475, 1628685, 1636089, 1636553, 1637183, 1637925, 1638135, 1638233, 1645539, 1646003, 1646115, 1647375, 1647585, 1654989, 1655243, 1656083, 1656825, 1657035, 1657133, 1787289, 1788383, 1789125, 1796025, 1796739, 1796993, 1797203, 1797315, 1798575, 1808025, 1808235, 1814925, 1815639, 1816103, 1816215, 1816733, 1817783, 1824375, 1825343, 1826183, 1826925, 1834793, 1835633, 1836585, 1843989, 1844243, 1844453, 1844565, 1845825, 1846035, 1853439, 1855485, 1855583, 1985025, 1985739, 1986833, 1987575, 1987883, 1994475, 2006475, 2014553, 2022825, 2024003, 2025585, 2025683, 2032989, 2033243, 2033565, 2034825, 2035133, 2041725, 2043015, 2043533, 2044275, 2044485, 2051889, 2052353, 2052465, 2053725, 2054033] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([3383, 12525, 28875, 31635, 39293, 48953, 50535, 57225, 57939, 58193, 59775, 67389, 68483, 198975, 200265, 208425, 209603, 209715, 228503, 229133, 230085, 230183, 237489, 237743, 238065, 239535, 247193, 257483, 258435, 266093, 266415, 267983, 399233, 406875, 419085, 426489, 426953, 428535, 435225, 444675, 446483, 455093, 455303, 456885, 465383, 595875, 597165, 625403, 626033, 633675, 634853, 636225, 644093, 653543, 655433, 662993, 663833, 664883, 797183, 803775, 806325, 822675, 825225, 832125, 834885, 842753, 842865, 843383, 844335, 851025, 852203, 861189, 861443, 863235, 994583, 995633, 1002225, 1003515, 1004775, 1022303, 1023885, 1031289, 1033125, 1041203, 1042575, 1042785, 1050189, 1052025, 1052235, 1060215, 1061685, 1061783, 1192515, 1193033, 1200675, 1201853, 1212675, 1212885, 1220753, 1220865, 1222125, 1222335, 1222433, 1229993, 1231883, 1239189, 1247925, 1250783, 1257375, 1258665, 1392533, 1399839, 1400415, 1418025, 1419833, 1420575, 1420883, 1427475, 1428189, 1428653, 1428765, 1430025, 1430333, 1437639, 1439475, 1439685, 1447343, 1447665, 1448925, 1456793, 1457633, 1588125, 1590983, 1598865, 1600125, 1618283, 1626893, 1627103, 1628783, 1636343, 1644825, 1646633, 1817685, 1825089, 1825553, 1825665, 1827233, 1835115, 1836375, 1836683, 1846133, 1852725, 1853693, 1853903, 1854015, 1854533, 1986315, 1995189, 1995443, 2013375, 2015925, 2016135, 2023539, 2023793, 2033453, 2042439, 2044583] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([525, 1815, 9975, 10943, 11265, 30683, 31733, 38325, 39039, 41183, 49583, 50325, 58403, 58515, 60083, 67965, 69225, 69533, 209139, 209393, 210975, 228615, 239325, 239633, 247515, 248033, 249083, 256643, 256965, 258225, 258533, 265125, 265839, 266933, 399975, 407589, 428325, 428633, 437775, 445389, 445643, 445853, 445965, 447435, 454839, 455415, 455933, 456675, 463575, 464753, 464865, 466125, 596589, 606039, 606293, 606615, 626985, 634965, 636435, 644303, 644415, 645983, 652575, 653289, 653865, 654383, 655125, 662739, 795039, 796133, 796875, 804489, 804743, 805065, 823389, 823853, 825435, 833933, 841575, 842289, 842543, 852315, 852833, 861653, 994065, 1014435, 1022415, 1022933, 1023675, 1031543, 1031753, 1031865, 1050653, 1059639, 1059893, 1060733, 1191225, 1193775, 1194083, 1201389, 1201965, 1221383, 1229739, 1230203, 1231785, 1240283, 1241235, 1250475, 1258089, 1258343, 1258553, 1389675, 1391483, 1401675, 1411335, 1419315, 1436925, 1437893, 1447089, 1457003, 1458585, 1458683, 1589415, 1589933, 1609575, 1619333, 1627215, 1635375, 1636665, 1645793, 1647683, 1654275, 1655453, 1655565, 1786575, 1787865, 1789433, 1817475, 1827135, 1833825, 1834539, 1835003, 1843275, 1845083, 1855275, 1995653, 1995765, 1997025, 2006685, 2014089, 2014665, 2015183, 2016233, 2024115, 2024633, 2025375, 2032275, 2034083, 2035035, 2042693, 2042903, 2051175, 2052143, 2052983, 2053935] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([525, 1239, 1815, 2333, 3075, 3383, 9975, 10689, 10943, 11153, 11265, 12525, 21975, 22185, 28875, 29589, 30053, 30165, 30683, 31425, 31635, 31733, 38325, 39039, 39293, 39503, 39615, 40133, 40875, 41085, 41183, 47775, 48489, 48743, 48953, 49065, 49583, 50325, 50535, 50633, 57225, 57939, 58193, 58403, 58515, 59033, 59775, 59985, 60083, 66675, 67389, 67643, 67853, 67965, 68483, 69225, 69435, 69533] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
