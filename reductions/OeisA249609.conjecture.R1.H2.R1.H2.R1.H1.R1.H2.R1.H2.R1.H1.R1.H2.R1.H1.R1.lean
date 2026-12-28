import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 545 on 44 classes mod 198450.
   Unconditionally proves 130/484 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (110 col-22 checks), H2 (115 col-23 checks), and H3 (129 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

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
private def orb1 : Orbit := (3556553, 1612152, [
  (360,1935475,1), (720,2258798,1), (815,35670,1), (1080,2582121,1), (1440,2905444,0), (1800,3228767,1), 
  (2160,3552090,1), (2520,318860,1), (2880,642183,1), (3240,965506,1), (3600,1288829,1), (3960,1612152,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 7458943556, [
  (6935,3307674493,1), (7560,8375564261,1), (14495,2391053788,1), (15120,9292184966,1), (22055,1474433083,0), (22680,125977916,0), 
  (29615,557812378,0), (30240,1042598621,1), (37175,9724019428,1), (37800,1959219326,0), (44735,8807398723,1), (45360,2875840031,0), 
  (52295,7890778018,1), (52920,3792460736,0), (59855,6974157313,0), (60480,4709081441,0), (67415,6057536608,1), (68040,5625702146,0), 
  (74975,5140915903,1), (75600,6542322851,1), (82535,4224295198,0), (83160,7458943556,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 552686201684, [
  (22680,415193095934,1), (68040,140206884434,0), (90720,2713778684,1), (97655,694660540837,0), (113400,923917587209,0), (136080,786424481459,0), 
  (158760,648931375709,0), (181440,511438269959,0), (204120,373945164209,1), (226800,236452058459,1), (249480,98958952709,0), (256415,598415366812,0), 
  (272160,1020162761234,0), (340200,607683443984,1), (362880,470190338234,1), (385560,332697232484,0), (408240,195204126734,0), (415175,502170192787,1), 
  (430920,57711020984,1), (453600,978914829509,0), (476280,841421723759,1), (498960,703928618009,1), (544320,428942406509,0), (567000,291449300759,0), 
  (573935,405925018762,1), (589680,153956195009,1), (635040,937666897784,1), (657720,800173792034,0), (680400,662680686284,0), (703080,525187580534,0), 
  (725760,387694474784,1), (732695,309679844737,0), (748440,250201369034,0), (793800,1033912071809,1), (816480,896418966059,1), (861840,621432754559,1), 
  (884520,483939648809,0), (891455,213434670712,1), (975240,992664140084,1), (997920,855171034334,1), (1020600,717677928584,0), (1043280,580184822834,0), 
  (1050215,117189496687,0), (1065960,442691717084,0), (1088640,305198611334,1), (1134000,30212399834,1), (1156680,951416208359,1), (1202040,676429996859,1), 
  (1208975,20944322662,0), (1224720,538936891109,1), (1247400,401443785359,0), (1270080,263950679609,1), (1292760,126457573859,0), (1315440,1047661382384,0), 
  (1338120,910168276634,0), (1360800,772675170884,1), (1367735,983396062912,1), (1406160,497688959384,1), (1428840,360195853634,1), (1451520,222702747884,1), 
  (1474200,85209642134,0), (1496880,1006413450659,0), (1519560,868920344909,0), (1526495,887150888887,1), (1542240,731427239159,1), (1564920,593934133409,0), 
  (1587600,456441027659,0), (1610280,318947921909,1), (1632960,181454816159,1), (1655640,43961710409,0), (1678320,965165518934,0), (1685255,790905714862,1), 
  (1723680,690179307434,1), (1746360,552686201684,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 530059148074, [
  (2501735,48388687232,0), (2551500,642044483074,0), (3012035,549523061357,1), (4032635,473932960232,1), (4542935,975067334357,0), (5053235,398342859107,1), 
  (5103000,754029818074,1), (7604735,748297030982,0), (7654500,866015153074,0), (8625335,672706929857,1), (9135635,95982454607,1), (9355500,940672043074,1), 
  (10666535,521526727607,1), (11176835,1022661101732,1), (13218035,871480899482,1), (14458500,86783863699,0), (14748935,219166323107,1), (15259235,720300697232,1), 
  (15309000,124112308699,1), (17010000,198769198699,1), (17810735,1070254869107,0), (19561500,310754533699,0), (19851935,919074666857,0), (20362235,342350191607,1), 
  (20872535,843484565732,0), (21382835,266760090482,0), (21893135,767894464607,1), (22963500,460068313699,1), (23934335,616714262357,1), (24664500,534725203699,1), 
  (25465235,1042258535357,0), (25515000,572053648699,0), (26996135,389943958982,1), (27216000,646710538699,0), (27506435,891078333107,1), (28016735,314353857857,1), 
  (28066500,684038983699,1), (28527035,815488231982,0), (29767500,758695873699,1), (32609435,513127827482,1), (33169500,908009653699,1), (35721000,1019994988699,1), 
  (36181535,787491898232,0), (37422000,16793029324,0), (37712435,135177321857,0), (38272500,54121474324,1), (39753635,1061855968982,0), (40263935,485131493732,1), 
  (40774235,986265867857,1), (40824000,166106809324,0), (41284535,409541392607,0), (41794835,910675766732,0), (42525000,240763699324,0), (43375500,278092144324,0), 
  (45366935,107180988107,1), (45927000,390077479324,1), (46897835,532725261107,1), (47628000,464734369324,1), (50469935,807089331857,1), (51030000,614048149324,0), 
  (55282500,800690374324,0), (55572935,429138826232,1), (57834000,912675709324,0), (58634735,202368522857,1), (59145035,703502896982,0), (60385500,1024661044324,0), 
  (61236000,1061989489324,0), (62937000,58787529949,1), (63227435,401142492482,0), (64758335,826686765482,1), (66799535,675506563232,1), (68040000,282758199949,0), 
  (68890500,320086644949,0), (70591500,394743534949,1), (71902535,297556057607,0), (73143000,506728869949,0), (73943735,146375855357,0), (74454035,647510229482,1), 
  (74964335,70785754232,0), (75694500,618714204949,0), (76545000,656042649949,1), (77005535,997464401357,1), (79046735,846284199107,1), (79096500,768027984949,1), 
  (80797500,842684874949,1), (81087935,695103996857,1), (82618835,42789420482,0), (84660035,969468067607,1), (86190935,317153491232,0), (88452000,100782030574,0), 
  (89763035,591517561982,0), (91003500,212767365574,1), (91804235,440337359732,1), (91854000,250095810574,1), (92314535,941471733857,1), (92824835,364747258607,1), 
  (93845435,289157157482,1), (94355735,790291531607,1), (94866035,213567056357,1), (95376335,714701430482,0), (96106500,436738035574,0), (96957000,474066480574,0), 
  (98658000,548723370574,1), (98948435,989065501232,0), (99508500,586051815574,0), (99969035,913475400107,0), (100479335,336750924857,0), (101209500,660708705574,0), 
  (102520535,185570722607,1), (104611500,810022485574,1), (107163000,922007820574,1), (108864000,996664710574,1), (109664735,734298864107,0), (111705935,583118661857,0), 
  (112216235,6394186607,1), (112266000,68119641199,0), (112726535,507528560732,0), (114817500,180104976199,0), (116808935,205168156232,0), (117369000,292090311199,1), 
  (117829535,129578055107,0), (119070000,366747201199,1), (119870735,1056256702232,0), (121621500,478732536199,0), (122472000,516060981199,0), (125023500,628046316199,1), 
  (127525235,1028260368482,0), (127575000,740031651199,1), (128035535,451535893232,0), (129276000,814688541199,1), (129566435,877080166232,1), (130076735,300355690982,0), 
  (130126500,852016986199,0), (131827500,926673876199,0), (132628235,650309862857,0), (132678000,964002321199,1), (134379000,1038659211199,0), (140332500,222099476824,1), 
  (142884000,334084811824,0), (143854835,896677599857,0), (145385735,244363023482,1), (145435500,446070146824,1), (146406335,168772922357,0), (147136500,520727036824,1), 
  (147426935,93182821232,0), (147987000,558055481824,0), (149688000,632712371824,1), (150488735,944271367232,0), (150538500,670040816824,1), (151509335,868681266107,0), 
  (152239500,744697706824,0), (153090000,782026151824,0), (153550535,717501063857,1), (155591735,566320861607,0), (157632935,415140659357,1), (158193000,1005996821824,1), 
  (160184435,765094831232,0), (160744500,40123307449,0), (161715335,112780254857,0), (162445500,114780197449,1), (163246235,538324527857,0), (163756535,1039458901982,1), 
  (164266835,462734426732,1), (165287435,387144325607,0), (165797735,888278699732,1), (165847500,264093977449,1), (166308035,311554224482,0), (167548500,338750867449,0), 
  (168349235,160374022232,0), (169369835,84783921107,1), (170390435,9193819982,1), (170950500,488064647449,1), (171411035,1011462568232,0), (171921335,434738092982,0), 
  (172651500,562721537449,0), (173452235,860282365982,1), (173962535,283557890732,1), (175203000,674706872449,1), (175493435,709102163732,0), (176053500,712035317449,1), 
  (178044935,1059056335607,0), (178555235,482331860357,1), (181106735,832286032232,0), (181617035,255561556982,0), (182857500,1010662877449,1), (183147935,681105829982,1), 
  (184168535,605515728857,1), (185409000,44789363074,0), (185699435,1031060001857,1), (186209735,454335526607,0), (186259500,82117808074,1), (187740635,879879799607,0), 
  (187960500,156774698074,0), (188761235,804289698482,1), (188811000,194103143074,0), (189781835,728699597357,1), (190512000,268760033074,1), (191312735,76385020982,1), 
  (191362500,306088478074,0), (193063500,380745368074,0), (193353935,1003063668107,0), (195905435,275158990607,0), (196465500,530059148074,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 475437771308, [
  (680400,885117455183,0), (3307500,939969531308,0), (3987900,271790365808,0), (4202735,1054474810219,1), (4542935,495481346344,0), (5393435,714785960719,0), 
  (6829835,869595317344,0), (8625335,254712876094,0), (9381335,449650311094,1), (9551435,709083003844,0), (10111500,725330972558,1), (10401935,928387618219,1), 
  (10572035,109961461594,0), (11176835,912626719219,1), (11907000,638749718183,0), (13097700,547295027933,1), (13343400,785056484558,0), (13803935,727747226344,1), 
  (15138900,698475230183,0), (15819300,30296064683,0), (16065000,268057521308,1), (16620035,591602092219,0), (18056435,746411448844,1), (18396635,187417984969,0), 
  (18540900,591155950808,1), (20607935,326466442594,0), (20702435,350833621969,1), (21168000,646008026933,0), (21893135,11144772469,1), (22403435,789442850719,0), 
  (22479035,1024508364094,0), (22869000,53418962558,1), (23424035,190321308469,1), (24399900,705733538933,1), (25200635,863996050594,1), (25295135,888363229969,0), 
  (25855200,953241867308,0), (27045900,861787177058,0), (27846635,468418223719,1), (29453135,882660273094,0), (31203900,491094980183,0), (31468500,830057998808,1), 
  (32999400,404513725808,1), (33585300,308185599683,0), (33679800,814193409683,1), (35116200,960500176058,0), (35671235,545874747094,0), (36571500,130149655058,1), 
  (37542335,166057819219,0), (38007900,276456421433,0), (38612700,281329857308,0), (38903135,85801662469,0), (39803400,189875167058,1), (39923735,564538969594,0), 
  (40729500,837316307558,1), (41334300,842189743433,0), (41870435,419787555094,1), (42260400,411772034558,0), (42550835,379659476719,0), (43035300,249600679058,0), 
  (43621200,153272552933,0), (44226000,158145988808,0), (44346335,842635884844,1), (45272435,219147163219,0), (45832500,137407963808,1), (46122935,438451777594,1), 
  (46897835,422690878594,1), (46947600,719005874933,0), (47628000,50826709433,0), (48768935,42873950719,0), (49064400,197133475808,0), (49524935,237811385719,0), 
  (50519700,444641804183,1), (52170935,920092408219,0), (52341035,101666251594,0), (53487000,165404297558,0), (54432000,914047000058,1), (56423435,938756630719,0), 
  (56473200,1065227202308,0), (59100300,42220429058,1), (59145035,778244317219,0), (59730935,713749059469,1), (63522900,10491250808,1), (64153535,991845974719,1), 
  (64248035,1016213154094,1), (64808100,425044370558,1), (65174135,392724432469,0), (67435200,479896446683,1), (68625900,388441756433,0), (70421400,301860502058,0), 
  (70931700,878584977308,1), (71007300,205532375933,1), (71347500,949301642558,0), (71612100,210405811808,1), (71978135,1069302498094,1), (72802800,118951121558,1), 
  (74869835,90364027969,0), (75474635,893029285594,0), (75644735,74603128969,1), (76960800,826117774058,0), (77421335,748277871094,0), (78026135,473084279344,1), 
  (78661800,233528709683,0), (78756300,739536519683,1), (79216835,133395429844,0), (79342200,643208393558,1), (80067335,352700044219,1), (80823335,547637479219,0), 
  (81843935,1026374786344,1), (82618835,1010613887344,0), (84489935,630796959469,1), (85245935,825734394469,0), (85806000,762659417558,0), (86486400,94480252058,0), 
  (87261300,1010167745933,1), (87891935,430156567594,0), (88281900,7898997683,1), (88792200,584623472933,0), (91123835,1047942332344,0), (92049935,424453610719,0), 
  (92144435,448820790094,1), (92610000,548020858808,0), (93070535,903190917844,1), (94525835,847301940469,1), (95716535,507613090969,1), (96786900,278530223933,0), 
  (99288635,566405391844,1), (99874535,501910134094,0), (99969035,526277313469,0), (100895135,980647441219,0), (101209500,246801045683,0), (102350435,924758463844,0), 
  (103541135,585069614344,0), (105121800,716206241558,1), (105147635,999311663719,0), (106558200,862513007933,1), (107163000,867386443808,0), (110345135,183788830594,0), 
  (110470500,254059354433,0), (112171500,739329139433,0), (113142335,258342030469,1), (113702400,313784866433,0), (114503135,178085873719,1), (114647400,1062427568933,0), 
  (114937835,721318438594,1), (115157700,561293194808,0), (115353635,397390488094,0), (115788335,940623052969,0), (116204135,616695102469,0), (116348400,469838504558,1), 
  (116544335,57701638594,1), (117149135,860366896219,0), (119070000,1030698390683,0), (120260700,939243700433,1), (120506400,99146307683,1), (123612935,1018079576344,0), 
  (125219435,354462776344,0), (126844835,558006491719,1), (127915200,967240034183,1), (128331000,1037956699433,0), (128451335,972248541094,0), (129105900,875785343933,0), 
  (129642035,632559691594,0), (130032000,445367635058,1), (130587035,876231485344,0), (130636800,450241070933,1), (130712400,855047318933,1), (131437535,17677250344,0), 
  (131853335,771608149219,1), (132798335,1015279942969,0), (133648835,156725707969,1), (135135000,823318140683,0), (135425435,830400450094,1), (135690035,36341472844,0), 
  (136616135,490711600594,0), (138366900,883043652683,1), (138631500,144147821933,1), (138827435,629760058219,1), (138877200,381909278558,1), (139092035,913559930344,1), 
  (139262135,95133773719,1), (139822200,52693131683,1), (140162400,796462398308,1), (140748300,700134272183,1), (140868635,509375823094,0), (141088500,366044689433,1), 
  (141473435,234182231344,0), (141643535,493614924094,1), (142449300,107545207808,0), (142543800,613553017808,1), (142884000,279463435058,0), (143420135,89430816844,0), 
  (143734500,522098327558,1), (144244800,20963953433,1), (145170900,668405093933,1), (145775700,673278529808,0), (147892500,151406130683,1), (148402800,728130605933,1), 
  (148497300,156279566558,0), (149468135,571071447469,1), (150198300,641549351558,0), (150318635,790376061844,1), (152069400,959774345183,1), (152825400,696401427683,0), 
  (154110600,33095698058,1), (154476635,784673104969,0), (155327135,1003977719344,1), (156227400,589082148308,1), (157682700,836590476683,0), (158022900,502500893933,0), 
  (158608800,406172767808,0), (160404300,319591513433,0), (160694735,447887578969,1), (160914600,896315988683,1), (162105300,804861298433,1), (162565835,68070651094,1), 
  (164172335,482312700469,1), (164826900,287862335183,0), (165287435,985417186969,1), (165967835,945289108594,1), (166893935,321800386969,0), (167964300,919438886558,0), 
  (168519335,525344102344,0), (168644700,251259721058,1), (170125835,939586151719,0), (170295935,121159995094,0), (170390435,145527174469,0), (170685900,402439923308,1), 
  (171146435,340464609469,1), (174352500,634083662558,0), (174548435,139824217594,0), (174598200,871845119183,1), (174813035,423624089719,0), (175108500,370710745058,1), 
  (176053500,41494598183,0), (177364535,3679083469,1), (178170300,597481048433,1), (178775100,602354484308,0), (178800935,158488440094,1), (179141135,677353825594,1), 
  (179285400,101220110183,1), (179965800,510899794058,1), (181787135,281775998719,1), (182373035,217280740969,1), (182637635,501080613094,0), (183223535,436585355344,0), 
  (184123800,140207597183,0), (185919300,53626342808,1), (185945135,276073041844,0), (186795635,495377656219,1), (188546400,108478418933,1), (188591135,958354064344,1), 
  (190197635,294737264344,1), (192843635,977018286844,1), (192969000,76749240683,0), (194424300,324257569058,1), (194670000,562019025683,1), (195955200,976572145433,0), 
  (196415735,1035810587719,1), (196465500,475437771308,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 545502181384, [
  (592835,856713651062,0), (1833300,433102085884,0), (2501735,131815987187,1), (2721600,1000909210384,1), (4032635,137415253937,0), (4214700,831583236259,0), 
  (4505135,32688227687,0), (4542935,498567959312,1), (5015435,393840933062,0), (5223335,261532333562,0), (5613300,945849754009,1), (6974100,95694419134,1), 
  (8077235,405039466562,0), (10168200,210997838134,1), (11566800,325264355884,0), (14030735,1025624864687,1), (15101100,497493653509,1), (15271200,1064886017509,1), 
  (15819300,497908414009,0), (16449935,661879906187,1), (17640635,785996985812,0), (18453335,562752146687,1), (18881100,1010241321634,0), (19681835,74890108562,1), 
  (20362235,915713332187,1), (22875935,99879428687,0), (23083835,1045429678562,0), (23303700,672418894384,1), (23606100,842781769759,0), (24576935,585149213687,0), 
  (25987500,163404070759,0), (27556200,845062952509,1), (27858600,1015425827884,1), (28028700,504959342509,0), (29257200,51833496259,0), (29679935,963099719312,0), 
  (30360335,726064093562,0), (30398135,114084975812,0), (31588835,238202055437,0), (32111100,110211036634,0), (34360200,905721675634,0), (36011435,853188186812,1), 
  (36483935,748461160562,1), (36571500,736810462009,0), (36741600,226343976634,1), (37044000,396706852009,0), (37542335,858787453562,1), (38222735,621751827812,0), 
  (39123000,624825127009,0), (39715835,161471362937,1), (39935700,341647395634,0), (40313700,285136277509,0), (41114435,153279843062,1), (41296500,569350910134,0), 
  (42437435,291187709312,1), (42695100,683617427884,1), (43155635,520031815187,1), (44346335,644148894812,1), (45549000,741994968259,1), (45877235,649748161562,0), 
  (47117700,345795000634,1), (47540435,669138214937,1), (47578235,57159097187,0), (48768935,181276176812,1), (49241435,76549150562,1), (50772335,82148417312,1), 
  (50992200,574950176884,1), (51490535,310992523187,1), (52170935,73956897437,0), (52353000,802653691384,0), (52390800,689216694634,0), (52693200,859579570009,1), 
  (53581500,349527845134,1), (54261900,463379602384,0), (54432000,1030771966384,0), (55062635,683343762062,0), (57576335,945368707937,0), (57796200,635608900009,1), 
  (58974935,937177188062,1), (59024700,182483053759,1), (59194800,749875417759,1), (59957735,115744017812,0), (61016135,226070310812,0), (61368300,694401200884,0), 
  (61488635,121343284562,0), (62766900,808667718634,0), (63277200,355127111884,1), (63749700,15023501884,0), (64380335,730730149187,1), (65148300,129290019634,0), 
  (67101935,860446495562,1), (68632835,866045762312,1), (69351035,17031018812,0), (69993635,391974510812,1), (71442000,643489349509,1), (72204935,160538151812,0), 
  (72462600,814266985384,1), (74964335,756134229812,1), (75436835,651407203562,0), (75474635,39428085812,0), (75486600,362178040384,1), (76155035,880251309437,0), 
  (76885200,476444558134,1), (77187600,646807433509,0), (77345735,1004368389062,0), (79569000,1045288583884,1), (79859435,188534485562,1), (82120500,933303248884,0), 
  (83299235,547094937812,1), (83349000,480177402634,1), (83519100,1047569766634,0), (83991600,707466156634,1), (85472735,927637696562,1), (85692600,992095549759,0), 
  (87601500,652821460759,1), (88074000,312717850759,1), (89895335,464764978562,0), (90625500,200732515759,0), (91804235,817726164062,1), (92024100,314999033509,0), 
  (92704500,428850790759,1), (92824835,462172725437,1), (93335135,823325430812,1), (93807635,718598404562,0), (93895200,89161941259,1), (94998335,842715484187,0), 
  (96276600,487643091634,0), (97089300,204465360259,0), (97379735,13090794062,1), (97719935,972431830562,0), (101329835,732803951687,0), (103080600,548301814759,1), 
  (103333235,633676192187,1), (103420800,605227693384,0), (104573700,378975840634,1), (105034235,41087127812,1), (105714635,881910351437,1), (105752435,269931233687,0), 
  (105972300,493242358384,1), (106274700,663605233759,0), (107843400,267405266134,0), (109664735,523764659687,0), (110697300,325782806509,1), (111705935,890516631812,1), 
  (112178435,785789605562,0), (112858835,548753979812,0), (112908600,156871592884,0), (114949800,498426864634,1), (116348400,612693382384,1), (116858700,159152775634,0), 
  (117161100,329515651009,0), (117841500,443367408259,0), (118729800,1011174532759,1), (118982435,571151046812,1), (119190335,438842447312,0), (119700635,799995152687,0), 
  (120891335,924112232312,0), (122982300,105959741509,0), (123492600,730277984134,0), (123612935,1053828578687,0), (123662700,219811498759,1), (124803635,100086808937,1), 
  (126346500,788655524509,0), (130769100,450833097259,1), (131997600,1075566100384,0), (132458135,128083142687,0), (132930635,23356116437,1), (133150500,849314247634,1), 
  (133648835,252200222312,1), (134719200,453114280009,1), (134851500,56084791384,0), (135021600,623477155384,1), (135179735,257799489062,1), (135702000,737328912634,1), 
  (136842935,277189542437,1), (136930500,284203066384,0), (138543935,762459327437,1), (140074835,768058594187,1), (141353100,1024239488509,0), (143174435,167278009937,0), 
  (144207000,4758179509,0), (144365135,291395089562,1), (144705335,172877276687,0), (144717300,629076422134,1), (146418300,913705815259,1), (146878835,553420035437,0), 
  (147086735,421111435937,1), (147426935,302593623062,1), (148277435,545228515562,1), (148459500,177402237634,1), (148497300,63965240884,1), (148787735,906381220937,1), 
  (150318635,911980487687,0), (153040235,1041696834062,1), (154703435,1061086887437,1), (154741235,449107769687,1), (154791000,578164570759,1), (156404435,468497823062,0), 
  (156612335,336189223562,1), (157002300,409253357134,1), (157084835,231462197312,1), (157985100,693467989759,1), (158653535,702941195687,0), (161424900,71430929884,0), 
  (161507435,846448328687,0), (162225635,1075292434562,0), (162565835,956774621687,0), (164739335,259458531062,0), (164947235,127149931562,0), (165249635,620611236437,0), 
  (165457535,488302636937,0), (166187700,868393230634,0), (166490100,1038756106009,0), (166648235,612419716562,0), (167120735,507692690312,0), (167460935,389174877437,0), 
  (168821735,992962475312,1), (168871500,359378407009,1), (169369835,742136062937,0), (169929900,416719046134,0), (170440200,1041037288759,0), (170742600,133541314759,1), 
  (170912700,700933678759,1), (171543335,44819972312,1), (171593100,814785436009,0), (172141200,247807832509,1), (172311300,815200196509,0), (172821600,361659589759,0), 
  (173294100,21555979759,1), (174264935,174536318687,0), (174775235,535689024062,0), (176563800,987844254634,0), (177074100,534303647884,0), (177376500,704666523259,0), 
  (178895435,657213850562,1), (179197835,72816306062,1), (179455500,932784798259,0), (179928000,592681188259,1), (180438300,139140581509,1), (180596435,64624786187,0), 
  (181326600,706947706009,1), (182007000,820799463259,0), (182599835,1043355876062,1), (183197700,481110613759,0), (183318035,194341132562,1), (183828335,555493837937,0), 
  (184350600,254858761009,1), (184508735,318458212187,1), (184981235,213731185937,0), (186259500,993443521384,0), (186732000,653339911384,0), (188433000,937969304509,0), 
  (190001700,541769336884,1), (190462235,939043610312,0), (190512000,88228730134,0), (192383100,940250487259,0), (192855600,600146877259,1), (194336735,726997304687,0), 
  (195017135,489961678937,1), (196465500,545502181384,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 1038078612061, [
  (793800,3137181502561,1), (1594535,485977214573,1), (3572100,783311974936,0), (4542935,3026488967198,0), (9135635,951960636323,1), (10269635,2675290513823,0), 
  (10716300,273778700686,1), (11510100,2372881591186,1), (14288400,19012063561,0), (15372635,729545318198,1), (17860500,2997821974561,0), (25798500,1353815042686,0), 
  (28016735,2483360092448,0), (33233135,2003378503823,0), (38336135,57633308198,0), (39293100,1469222151811,0), (42865200,1214455514686,0), (43659000,79981857061,1), 
  (44970035,1731814066448,1), (46387535,652399865198,1), (53581500,450155603311,0), (54665735,945117088073,0), (55176035,1073900223323,1), (57614135,252052292573,0), 
  (60725700,3174198877186,0), (62717135,1539883645073,0), (64297800,2919432240061,0), (65091600,1784958582436,1), (70881935,366837260948,1), (72235800,1275425308186,0), 
  (75014100,2155132328686,0), (75474635,1525885478198,1), (75984935,1654668613448,1), (80577635,2813716830698,0), (81598235,3071283101198,0), (82952100,511125396811,1), 
  (86814635,2591301512573,1), (87324935,2720084647823,1), (91804235,2413369258073,0), (92874600,881299143061,0), (94866035,3186068069573,0), (97240500,2725635396436,1), 
  (98041235,2190953939948,1), (102633935,116425609073,0), (107736935,1404256961573,0), (108247235,1533040096823,0), (110175035,582409030823,1), (111195635,839975301323,0), 
  (117879300,2331509231311,0), (118673100,1197035573686,1), (120891335,53278322948,1), (124463435,954760269698,1), (129056135,2113808486948,1), (129566435,2242591622198,1), 
  (132961500,177969025186,0), (135179735,425629561823,0), (139262135,1455894643823,1), (142884000,548142771436,0), (143677800,2647245661936,1), (145385735,3001292266823,1), 
  (145499135,1233479325698,1), (146456100,293376134311,1), (148447535,540414530198,0), (150822000,2137712387686,1), (153040235,1699462747448,0), (153550535,1828245882698,0), 
  (153600300,3017419408186,0), (156215435,704348617823,0), (160744500,2507886133936,0), (161318435,1992179970323,0), (164316600,2253119496811,1), (165110400,1118645839186,0), 
  (167888700,1998352859686,0), (173962535,512418196448,1), (174472835,641201331698,1), (175096535,2235748073948,0), (179398800,99579290686,0), (182177100,979286311186,0), 
  (182637635,2701731495698,0), (182970900,3078389201686,0), (183147935,2830514630948,0), (187740635,755986300073,0), (189321300,469753036936,1), (190115100,2568855927436,0), 
  (190405535,2865665583323,1), (192893400,214986399811,0), (199080635,1821402334448,1), (200037600,2939029673686,0), (200831400,1804556016061,1), (206621735,2287385756198,1), 
  (207181800,2429496399436,1), (209796935,1292271626573,1), (214899935,2580102979073,0), (215119800,785489467561,0), (225105935,1922189135948,1), (228054335,1229124340448,1), 
  (228614400,900896576686,1), (228678035,2823671082698,1), (232647035,2388172557698,1), (233270735,749142751823,1), (235758600,391363302436,0), (246425135,2631740661323,0), 
  (246474900,2860639939186,0), (247559135,1121493990698,0), (249090035,1507843396448,1), (252548735,943561736198,0), (260203235,2875308764948,0), (260763300,1841573390686,0), 
  (263378435,1880194635323,1), (265306235,929563569323,1), (268481435,3168025987823,1), (268991735,63232574948,1), (270919535,2346178057073,1), (271479600,1077273479311,1), 
  (275051700,822506842186,0), (275845500,2921609732686,0), (278623800,567740205061,1), (279417600,2666843095561,0), (281125535,1688264213948,1), (282195900,312973567936,1), 
  (283790435,564366949073,0), (286561800,2157309821311,0), (286852235,1337065760573,0), (289340100,3037016841811,1), (289800635,644000965073,1), (291331535,1030350370823,1), 
  (293706000,1647776547061,1), (297568535,807935052698,0), (300006635,3219663670073,1), (300516935,114870257198,1), (302671535,2095766405198,1), (311566500,373943361436,1), 
  (316959935,2468117644073,1), (318887735,1517486578073,1), (322062935,522372448448,0), (323480435,2676534795323,0), (324501035,2934101065823,1), (325854900,2588453361061,0), 
  (326031935,86873923448,1), (332205300,3213393744436,0), (332268935,3098035153448,0), (332999100,2078920086811,1), (335777400,2958627107311,0), (339349500,2703860470186,1), 
  (339810035,330442027073,1), (350065800,1939560558811,1), (350859600,805086901186,1), (353588135,574010130698,0), (353637900,1684793921686,1), (356253035,2683689413948,0), 
  (357210000,1430027284561,0), (358003800,295553626936,0), (360782100,1175260647436,0), (361575900,40786989811,0), (365148000,3019596900811,1), (377061935,30881255948,1), 
  (378642600,3135004009936,0), (383008500,1745763715186,0), (386580600,1490997078061,0), (388288535,2864110231448,0), (389358900,2370704098561,0), (390443135,1611429831323,1), 
  (393724800,981463803811,0), (396503100,1861170824311,1), (398494535,2206196388323,1), (400869000,471930529561,1), (407169635,1161933139448,0), (409834535,38035874573,1), 
  (411585300,2941207166311,0), (417935700,332571001561,1), (418729500,2431673892061,1), (420040535,2613698579573,1), (421507800,77804364436,1), (429445800,1667373980686,0), 
  (430643435,618804264698,1), (432684635,1133936805698,0), (433017900,1412607343561,1), (439368300,2037547726936,1), (440162100,903074069311,0), (442940400,1782781089811,1), 
  (444024635,2199352840073,1), (444534935,2328135975323,0), (445952435,1248721774073,0), (446512500,1528014452686,1), (447306300,393540795061,1), (447596735,3100834786823,0), 
  (449637935,382390779698,1), (450084600,1273247815561,0), (452076035,2794119397073,1), (458022600,2862817431811,1), (460800900,508947904186,1), (462395435,368392612823,1), 
  (463416035,625958883323,1), (464373000,254181267061,0), (465166800,2353284157561,0), (468738900,2098517520436,0), (472311000,1843750883311,0), (475089300,2723457903811,0), 
  (475549835,2250990522323,1), (482233500,2213924629561,0), (483828035,2543707745198,0), (486266135,1721859814448,0), (486379535,3187623421448,1), (490171500,569917697686,0), 
  (494941235,677596565573,1), (496521900,1194858081061,0), (500887800,3039194334436,1), (503219435,970313788448,0), (503666100,685324806811,1), (504459900,2784427697311,1), 
  (504636935,3124476135323,0), (508032000,2529661060186,1), (511604100,2274894423061,1), (515976935,956315621573,0), (516997535,1213881892073,1), (517954500,2899834806436,0), 
  (518748300,1765361148811,0), (521526600,2645068169311,0), (523518035,1422299043323,0), (525098700,2390301532186,0), (525892500,1255827874561,0), (526693235,427184913698,0), 
  (527203535,555968048948,1), (528670800,2135534895061,0), (529131335,2838913531073,1), (536608800,491527963186,0), (540357935,2438565958448,1), (544950635,364037627573,1), 
  (545064035,1829801234573,1), (546084635,2087367505073,1), (548012435,1136736439073,0), (548522735,1265519574323,1), (550103400,606935072311,0), (551187635,141622309448,1), 
  (551697935,270405444698,1), (553675500,352168435186,0), (554469300,2451271325686,0), (556800935,1558236797198,0), (557247600,97401798061,0), (559239035,736388866448,0), 
  (561613500,1941738051436,0), (563831735,1895437083698,1), (564391800,2821445071936,0), (567963900,2566678434811,0), (571536000,2311911797686,1), (572329800,1177438140061,1), 
  (580785035,1143891057698,1), (582712835,193259991698,0), (589396500,1038078612061,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 388848269539, [
  (2551500,416844603289,0), (4542935,2273596532852,1), (6123600,1749470089789,0), (9185400,2429780999914,0), (11226600,1805462757289,1), (11687135,1548491488727,0), 
  (11793600,733825315414,0), (12247200,3110091910039,0), (13834800,109507072789,0), (15259235,2802727240727,1), (15656135,786369069977,1), (19228235,2040604821977,1), 
  (26372435,1315499777852,0), (33679800,1405115184664,1), (36288000,2942736048289,0), (36741600,2085426094789,1), (42411600,1069781320414,1), (47004300,473459411539,0), 
  (47408135,1156542816227,0), (47805035,2373761193602,1), (49045500,3082717717039,1), (54148500,3138710384539,1), (57210300,585444746539,1), (58124435,1685673524102,1), 
  (62093435,923551105352,1), (65665535,2177786857352,0), (68436900,2002059234289,1), (69237635,198446061227,1), (69457500,73111838914,1), (74560500,129104506414,0), 
  (75984935,1489699187852,1), (79953935,727576769102,1), (83129135,764594143727,0), (83526035,1981812521102,1), (86240700,688409040664,1), (88281900,64090798039,1), 
  (97467300,2105023528414,0), (97814435,531602432852,0), (100529100,2785334438539,0), (100989635,568619807477,0), (101386535,1785838184852,0), (102570300,2161016195914,1), 
  (104958635,3040073936852,0), (108530735,1060733140727,0), (108693900,288061468039,0), (112833000,549049512664,0), (115278035,2351986267352,1), (118850135,372645471227,1), 
  (119247035,1589863848602,1), (120430800,2356990532164,1), (120997800,1285353090289,1), (122422235,1626881223227,0), (123039000,661034847664,0), (126554400,484035804289,1), 
  (129566435,901776179102,1), (133138535,2156011931102,1), (133535435,139653760352,0), (136710635,176671134977,0), (142884000,1956642959539,0), (143451000,885005517664,1), 
  (146512800,1565316427789,0), (147426935,705801842852,1), (150999035,1960037594852,0), (151395935,3177255972227,1), (154110600,139680899164,0), (154571135,3214273346852,1), 
  (154677600,2301620005414,0), (157172400,819991809289,0), (163296000,2180613629539,0), (164373300,1761290764039,0), (165287435,509827506602,0), (169256435,2981281635977,1), 
  (169929900,959973478039,1), (172828535,1001940839852,1), (172991700,1640284388164,0), (174579300,1873276099039,0), (175599900,3177905251789,1), (177641100,2553587009164,0), 
  (179115300,3000906208414,1), (183147935,313853170352,0), (184218300,3056898875914,0), (186259500,2432580633289,1), (186720035,1568088922352,0), (190292135,2822324674352,1), 
  (190689035,805966503602,0), (193864235,842983878227,0), (197486100,615618572914,0), (201568500,2600558635789,1), (203156100,2833550346664,1), (204580535,1372114586102,0), 
  (204977435,2589332963477,0), (208152635,2626350338102,0), (208259100,2889543014164,0), (209733300,103285665289,0), (209790000,1612910195164,1), (212121635,1864227919352,1), 
  (217954800,2349213772789,1), (218975400,420266377414,0), (226013135,2430376001852,0), (226410035,414017831102,1), (227593800,299260001539,1), (229585235,451035205727,0), 
  (229982135,1668253583102,0), (230202000,1836880865164,1), (233263800,2517191775289,0), (235305000,1892873532664,1), (240301535,980165913602,1), (243873635,2234401665602,1), 
  (246985200,2452178066914,1), (247445735,255060869477,0), (251414735,2726514998852,1), (254589935,2763532373477,0), (255150000,3188481644539,1), (256170600,1259534249164,1), 
  (258162035,784191577352,0), (261273600,1315526916664,0), (263314800,691208674039,0), (269275235,2530540662602,1), (269438400,2051830494289,1), (272556900,1008189386164,1), 
  (274031100,1455508585414,1), (276022535,588217241102,1), (276419435,1805435618477,1), (279991535,3059671370477,0), (281742300,3049122116539,1), (283563635,1080330574352,1), 
  (287298900,2247804830539,0), (294279935,1609461282227,0), (297852035,2863697034227,0), (301027235,2900714408852,0), (304599335,921373612727,0), (304649100,1791464590414,0), 
  (310319100,775819816039,1), (312140435,1413486945977,1), (315315635,1450504320602,1), (315422100,831812483539,1), (315712535,2667722697977,0), (322056000,2844748880164,0), 
  (324040500,710806107664,1), (333282600,1027786819789,0), (333736200,170476866289,1), (336748235,2508765736352,0), (337145135,492407565602,1), (338385600,1083779487289,1), 
  (340320335,529424940227,1), (340717235,1746643317602,0), (343892435,1783660692227,1), (347861435,1021538273477,1), (351433535,2275774025477,0), (354608735,2312791400102,0), 
  (355735800,627439247164,1), (361752935,1587686355977,1), (361859400,1988061067414,1), (367416000,1186743781414,0), (368493300,767420915914,1), (372866135,100458893102,0), 
  (375070500,1270732782664,0), (376438235,1354694645102,1), (379719900,2184035403664,0), (386297100,2687347270414,0), (388338300,2063029027789,0), (390946500,367073343289,0), 
  (396049500,423066010789,1), (401046035,2449973435477,1), (401442935,433615264727,1), (404618135,470632639352,0), (405015035,1687851016727,1), (408190235,1724868391352,0), 
  (410791500,1662681455164,0), (411762335,2979104143352,1), (415334435,999763347227,0), (415440900,2575984076164,0), (415894500,1718674122664,0), (418956300,2398985032789,0), 
  (419523300,1327347590914,1), (422018100,3079295942914,0), (422478635,274658303102,0), (428652000,1858655791414,1), (429219000,787018349539,0), (430182900,582022972414,1), 
  (434322000,843011017039,1), (434775600,3219277611664,1), (439878600,41693731039,0), (440339135,78683966852,1), (440445600,2203632837289,1), (440736035,1295902344227,1), 
  (442486800,1579314594664,1), (447483335,2587155470852,1), (448043400,777997308664,1), (452125800,2762937371539,1), (454627535,1862050426727,1), (455024435,3079268804102,1), 
  (458596535,1099928007977,0), (461771735,1136945382602,0), (462331800,2874922706539,0), (465393600,321657068539,0), (472488035,1666076090477,1), (472884935,2883294467852,0), 
  (476060135,2920311842477,0), (477697500,1318948690789,0), (480029135,2158189423727,0), (485862300,2055252268414,1), (486776435,215866002227,1), (490348535,1470101754227,0), 
  (491418900,1253934982414,0), (494027100,2791555846039,0), (495501300,5298497164,1), (497889635,1962215087477,1), (500604300,61291164664,1), (501461735,3216450839477,0), 
  (503212500,1598912028289,1), (505707300,117283832164,1), (508605935,2491345795352,1), (514892700,2158216562539,0), (515353235,549022373852,0), (516480300,2391208273414,0), 
  (516933900,1533898319914,0), (517954500,2838527472664,1), (518925335,1803258125852,1), (519322235,3020476503227,0), (522603900,518253545539,1), (526069535,1078153081727,1), 
  (529237800,2531189942164,1), (529641635,2332388833727,1), (530038535,316030662977,1), (533610635,1570266414977,0), (547041600,1217539748539,1), (549649800,2755160612164,1), 
  (551074235,157073701352,1), (551471135,1374292078727,1), (551691000,2130842369539,0), (554646335,1411309453352,0), (554752800,2811153279664,0), (555206400,1953843326164,0), 
  (556794000,2186835037039,0), (558218435,2665545205352,0), (561790535,686204409227,0), (565362635,1940440161227,1), (565759535,3157658538602,0), (568934735,3194675913227,1), 
  (569494800,817192175914,0), (571536000,192873933289,0), (572103000,2354813039539,0), (572556600,1497503086039,1), (577659600,1553495753539,1), (579651035,490230072977,1), 
  (580047935,1707448450352,1), (585824400,2289799331164,1), (589396500,388848269539,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 7287415447709, [
  (1518935,10287486843787,0), (2369435,10772756628787,0), (2891700,8039583614459,1), (3609900,10699131630584,1), (3692435,5299991831287,1), (4542935,5785261616287,0), 
  (4592700,1063830455084,0), (5393435,6270531401287,0), (5771435,12713835768787,1), (5783400,8791751781209,0), (6243935,6755801186287,1), (7094435,7241070971287,1), 
  (7352100,957340696709,1), (7472435,13684375338787,1), (10584000,5919224248334,0), (10874435,1613289436912,0), (13047935,10637959466287,0), (15977435,4524908146912,0), 
  (18150935,13549578176287,0), (19001435,22682919412,1), (21552935,1478492274412,0), (21640500,9619406358959,0), (21980700,13829121743834,0), (23631935,8892336211912,1), 
  (23814000,7712026509584,0), (25212600,4778840253584,0), (25332935,9862875781912,0), (26743500,2704311922709,0), (27045900,12673910061209,1), (27506435,4875380769412,1), 
  (30435935,12774494491912,0), (31846500,9801382528334,0), (32136935,13745034061912,0), (33377400,7726854197459,0), (35160935,9242808834412,1), (35550900,5819474348084,1), 
  (36011435,9728078619412,1), (36861935,10213348404412,0), (37251900,12855886230584,1), (37712435,10698618189412,1), (38090435,3129757515037,1), (38442600,6571642514834,1), 
  (38782800,10781357899709,0), (38940935,3615027300037,0), (39501000,13440905915834,1), (39791435,4100297085037,1), (39841200,3638456258834,0), (40263935,12154427544412,0), 
  (41031900,11366377584959,1), (42815435,13610236899412,1), (43243200,3699114981959,0), (43545600,13668713120459,0), (44906400,2483244576209,1), (45076500,11594184789584,0), 
  (45366935,1053881212537,0), (46217435,1539150997537,0), (46475100,8660998533584,1), (47445935,8467725150037,1), (47968200,12346352956334,1), (49146935,9438264720037,0), 
  (49536900,4511941871834,0), (49997435,9923534505037,0), (51237900,11548353754334,0), (53109000,13683540808334,0), (55950935,13320423000037,0), (56801435,13805692785037,0), 
  (58174200,12528329125709,0), (58892400,1175712099959,0), (58974935,8818197772537,1), (59364900,6244085409959,1), (59825435,9303467557537,0), (64165500,3371557877084,1), 
  (64505700,7581273261959,0), (64808100,3538706358584,0), (65828700,2155687471334,1), (66629435,13185625837537,0), (67007435,5616765163162,0), (67359600,81159140459,0), 
  (67699800,4290874525334,0), (69268500,10468628482709,0), (69558935,7072574518162,0), (70031435,1114539935662,0), (70289100,9085609595459,0), (70409435,7557844303162,1), 
  (70591500,5043042692084,1), (71442000,8561248633334,1), (72582935,2570349290662,1), (75051900,11972964816209,1), (75134435,4026158645662,0), (75562200,11281455372584,0), 
  (75694500,12140113297709,0), (77225400,10065584966834,0), (78536435,5967237785662,1), (80325000,156645551459,1), (80627400,10126243689959,0), (81087935,7423047140662,0), 
  (81938435,7908316925662,1), (82026000,7193057433959,0), (82366200,11402772818834,0), (84917700,7945225600709,1), (85340435,9849396065662,1), (87129000,277962997709,0), 
  (87419435,3251074961287,0), (90443435,12761014775662,0), (90833400,10308219859334,0), (91293935,13246284560662,0), (92194200,13134916356959,1), (92994935,204659088787,1), 
  (93422700,1090789887584,0), (95256000,8985859695209,1), (95596200,13195575080084,0), (96396935,2145738228787,1), (96774935,8589042596287,0), (96824700,1151448610709,0), 
  (97127100,11121046749209,1), (98185500,3978145108334,1), (98487900,13947743246834,0), (99798935,4086817368787,1), (101027435,11015391521287,0), (101877935,11500661306287,1), 
  (102728435,11985931091287,1), (103250700,2822933425709,0), (103578935,12471200876287,0), (104479200,4790971998209,1), (104781600,748405094834,1), (104819400,9000687383084,1), 
  (106652700,2883592148834,1), (106690500,11135874437084,0), (106992900,7093307533709,0), (107453435,8454245433787,0), (108303935,8939515218787,1), (108681935,1370654544412,0), 
  (109154435,9424785003787,1), (109532435,1855924329412,0), (110224800,12055191085334,0), (110382935,2341194114412,0), (110943000,702574059584,1), (111415500,5770947369584,0), 
  (112473900,12640210770584,1), (112556435,11365864143787,1), (113456700,3004909595084,1), (114635435,4767543039412,0), (114987600,930381264209,1), (116808935,13792213068787,0), 
  (118389600,991039987334,0), (118887935,7193891964412,1), (119738435,7679161749412,0), (120978900,5785775057459,0), (122679900,12822186939959,0), (122850000,7920962111459,1), 
  (123990935,10105510674412,0), (124173000,2495376320834,1), (124853400,10914807090584,1), (126542435,11561320029412,0), (127392935,12046589814412,1), (127442700,1697377118834,0), 
  (129566435,7059094801912,1), (131267435,8029634371912,0), (132495935,946043482537,0), (132507900,542165436209,1), (135607500,4645391062709,0), (135897935,2887122622537,0), 
  (135947700,8855106447584,1), (136250100,4812539544209,0), (136748435,3372392407537,1), (137220935,11426522866912,1), (138801600,1354992326084,1), (138921935,12397062436912,0), 
  (139141800,5564707710959,1), (139772435,12882332221912,1), (143174435,811246320037,0), (144875435,1781785890037,1), (145435500,6377534600834,1), (145775700,10587249985709,1), 
  (146576435,2752325460037,1), (147004200,12555288558209,0), (148667400,11339418152459,1), (149127935,4208134815037,1), (149177700,10647908708834,0), (151767000,1430478737084,1), 
  (152069400,11400076875584,1), (152529935,6149213955037,0), (153468000,8466890619584,1), (153638100,3565665791084,0), (154608935,13563057892537,1), (156309935,521432420662,1), 
  (156832200,275267054459,0), (157160435,1006702205662,0), (158010935,1491971990662,0), (158861435,1977241775662,0), (160184435,10516642020037,0), (160744500,13656581375834,0), 
  (161034935,11001911805037,1), (162275400,11582053044959,1), (162735935,11972451375037,0), (163466100,5297809329209,0), (163964435,4888860485662,0), (164436935,12942990945037,0), 
  (164864700,2364623073209,1), (166515935,6344669840662,1), (166698000,10259692880834,0), (167038200,457243223834,1), (167838935,871905043162,0), (168266700,2425281796334,1), 
  (168569100,12394879934834,0), (169627500,5251978293959,0), (171240935,2812984183162,0), (171498600,7387165347959,1), (172469435,9741558335662,1), (172519200,6004146460709,1), 
  (172991700,11072519770709,0), (173319935,10226828120662,1), (174170435,10712097905662,0), (174730500,12349048899584,0), (175020935,11197367690662,1), (175921200,6064805183834,0), 
  (176223600,2022238280459,1), (177452100,3990276852959,1), (178044935,6695142463162,0), (178094700,4157425334459,1), (178132500,12409707622709,0), (179745935,7665682033162,0), 
  (180123935,96821358787,0), (180974435,582091143787,1), (181024200,13161875789459,1), (181666800,13329024270959,1), (181824935,1067360928787,0), (182214900,6877632073709,1), 
  (182857500,7044780555209,1), (184558500,69027395834,1), (185699435,11062570528162,0), (186089400,12006664106834,0), (186127200,6246781353209,1), (188250935,12518379883162,0), 
  (190329935,5920058778787,0), (190802435,13974189238162,1), (191180435,6405328563787,1), (192383100,12819490996709,1), (192723300,3017041339709,0), (195054935,2388373121287,0), 
  (195312600,7811776409834,0), (195615000,3769209506459,1), (195955200,7978924891334,1), (196295400,12188640276209,1), (196465500,7287415447709,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 12030936526003, [
  (378000,9355212850378,0), (1701000,6996262506628,1), (3692435,13876484232854,0), (4032635,4074034575854,1), (4202735,13184974789229,1), (4542935,3382525132229,1), 
  (5481000,8263355834128,0), (5953500,1415659979128,0), (7642535,7485750758729,1), (8883000,12206172837253,1), (9343535,509997599354,1), (11434500,11660244329128,1), 
  (11517035,12614782791854,1), (12235235,1262165766104,1), (13986000,11114315821003,1), (14408735,13366950958604,1), (15126935,2014333932854,1), (15309000,8755365477253,0), 
  (15637235,1322824489229,0), (17388000,1044967782253,1), (17860500,8209436969128,0), (18238500,5533713293503,1), (19171535,2242141137479,0), (19889735,4901689153604,0), 
  (20362235,9970062463604,1), (20412000,7663508461003,0), (22963500,7117579952878,0), (23083835,1611290416979,0), (23291735,4962347876729,1), (23341500,4441856277253,0), 
  (23814000,11606325464128,0), (25465235,3054968027354,0), (25515000,6571651444753,0), (26183435,5714516043479,0), (28066500,6025722936628,0), (28356935,3807136194104,1), 
  (28394735,12059418482354,1), (30738335,5250813804479,1), (31286435,12811586649104,0), (31846500,7292816264128,1), (32949635,11595716243354,0), (33169500,4933865920378,0), 
  (33497735,5144324046104,1), (33547500,2258142244753,0), (34398000,6746887756003,1), (35331035,13039393853729,0), (36389435,5896492212854,0), (38272500,3842008904128,1), 
  (38733035,13100052576854,1), (40944335,5432789973854,1), (41674500,7784825907253,1), (43325735,6876467584229,0), (43375500,2750151887878,0), (44043935,9536015600354,1), 
  (44226000,7238897399128,0), (44346335,5493448696979,0), (44604000,4563173723503,0), (45454500,9051919234753,0), (46727735,6937126307354,1), (46777500,6692968891003,1), 
  (48428735,13973538189854,0), (48939035,13282028746229,0), (49329000,6147040382878,0), (49619435,7689294474104,0), (49707000,3471316707253,0), (51030000,1112366363503,0), 
  (52731000,10089857386003,1), (53959500,11902879221628,0), (57651935,9778650492854,1), (58684500,13486745881003,0), (61236000,12940817372878,0), (62206835,9314948253854,1), 
  (62464500,741674166628,1), (62937000,7906143353503,0), (63315000,5230419677878,0), (64638000,2871469334128,1), (64758335,5857401035729,0), (65016000,195745658503,0), 
  (65488500,7360214845378,0), (65816735,12726664436729,1), (67567500,13661982192253,1), (68708435,13478832603479,1), (68878535,8577607774979,1), (70969500,3592634153503,0), 
  (72753035,13706639808104,0), (73143000,5722429321003,1), (73811435,6563738167229,1), (75134435,1138152376604,0), (75474635,5347867761479,0), (75694500,5176500812878,1), 
  (75984935,4656358317854,1), (76072500,2500777137253,1), (78624000,1954848629128,0), (79594835,8068074500729,0), (79947000,13608063327253,1), (80237435,8235222982229,0), 
  (80325000,10932339651628,1), (80797500,4084643796628,1), (82498500,13062134819128,0), (82876500,10386411143503,0), (82959035,13888615977479,1), (83349000,3538715288503,0), 
  (83677235,2535998951729,0), (83727000,862991612878,0), (84867935,10263920277854,0), (85050000,12516206311003,1), (85428000,9840482635378,1), (86568935,3288167118479,0), 
  (86739035,12399107331854,0), (87079235,2596657674854,0), (88452000,2446858272253,0), (88830000,13783299638503,1), (88912535,10491727482479,1), (89302500,6935603783503,1), 
  (89422835,9800218038854,1), (91003500,1900929764128,0), (91671935,10385237724104,0), (91804235,11243895649229,0), (93933000,12691442622253,0), (94525835,2885123602604,0), 
  (95256000,10332492278503,0), (96484500,12145514114128,1), (97455335,11889574057604,0), (98658000,263144239753,1), (99798935,5080969379729,0), (102010235,11425871818604,1), 
  (102180335,6524646990104,0), (102728435,73254792854,1), (103408835,8492685562604,0), (104391635,12869549428979,1), (106312500,12637523757253,1), (106690500,9961800081628,0), 
  (107541000,438380551003,0), (108341735,6478815954854,0), (108864000,12091595249128,0), (109664735,1053230164229,0), (110175035,361720720604,1), (111233435,7230984121604,0), 
  (111415500,11545666741003,1), (111793500,8869943065378,0), (114345000,8324014557253,0), (114817500,1476318702253,0), (115195500,12812760068503,1), (115485935,10809848785979,0), 
  (115668000,5965064213503,0), (115958435,1866057054104,0), (116506535,9426829898729,1), (116518500,10453809724753,0), (118219500,5419135705378,0), (118339835,3309734664479,1), 
  (118680035,7519450049354,1), (119398235,10178998065479,0), (119448000,7232157541003,1), (120381035,543696889979,1), (121269335,12314185119479,0), (122472000,13850698219753,0), 
  (124161035,13066353286229,0), (124173000,8816024200378,1), (126202235,10300315511729,1), (127392935,4016071795979,1), (128035535,4183220277479,1), (128715935,12602651047229,1), 
  (128753735,6842768293604,1), (129654000,5048443508503,0), (129774335,5459749406354,1), (132666035,6211917573104,0), (132678000,11666984187253,1), (133056000,8991260511628,1), 
  (134367035,13248329455604,1), (134379000,6632310167878,0), (135229500,11121055679128,0), (136030235,12032459049854,0), (136080000,1597636148503,1), (136458000,12934077514753,1), 
  (137258735,14000497622354,0), (139432235,12093117772979,0), (140150435,740500747229,1), (140332500,10029198662878,1), (140660735,48991303604,0), (142021535,2875687801229,0), 
  (142411500,2318800967878,0), (142494035,7944061111229,1), (143262000,6807546479128,1), (144585000,4448596135378,1), (146916635,6621700947104,0), (147086735,1720476118604,0), 
  (147514500,1226943951628,1), (147634835,9281248963229,0), (148315235,3688514691104,0), (148365000,5715689462878,1), (149978435,2472644285354,1), (150066000,681015443503,1), 
  (150488735,1781134841729,1), (150916500,5169760954753,1), (152239500,2810810611003,0), (153090000,7299556122253,1), (155641500,6753627614128,1), (156309935,11537753463479,1), 
  (157292735,1902452287979,1), (157973135,10321883057729,1), (158010935,4562000304104,1), (158181035,13672940517479,0), (158193000,6207699106003,1), (160354535,11765560668104,1), 
  (160864835,11074051224479,1), (161122500,2986046922253,0), (162445500,627096578503,0), (163756535,11826219391229,0), (165287435,9751691060354,0), (165967835,4158956788229,1), 
  (166225500,1894189906003,0), (168777000,1348261397878,1), (168897335,13163407243229,1), (170950500,3478056565378,1), (171240935,6354802565354,1), (171278735,594919811729,1), 
  (173029500,9779823912253,1), (173880000,256404381628,1), (173962535,12008195560604,0), (174170435,1347087978479,1), (178983000,13176712407253,0), (179273435,8444158584104,1), 
  (179783735,7752649140479,0), (181156500,1294342532878,0), (181617035,1635553906229,0), (182675435,8504817307229,1), (186259500,202485516628,1), (186637500,11538926882878,0), 
  (187230335,8041115068229,1), (187400435,3139890239729,0), (187488000,2015507352253,1), (187948535,10700663084354,0), (188811000,13668722050378,1), (189101435,10176302122229,1), 
  (189611735,9484792678604,1), (189781835,4583567850104,1), (190039500,1469578844128,0), (190122035,8793283234979,0), (190840235,11452831251104,0), (192591000,923650336003,1), 
  (192711335,13588018305104,1), (193013735,9545451401729,0), (194292000,9901141358503,1), (195603035,328021429979,1), (196465500,12030936526003,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 16765476593188, [
  (2161535,567212725559,1), (3012035,17988398007059,0), (4304795,12184571378459,1), (4542935,19080255023309,0), (7978955,24893787047609,0), (11346935,7118354823059,1), 
  (13184015,13472962657634,0), (14408735,9302068855559,0), (14953055,21460503318734,0), (15259235,1501357061684,0), (17894520,12330110758288,0), (18064620,11808445739413,1), 
  (18627215,8947821912509,1), (18813060,9513119656363,1), (19595520,7113460569538,1), (19901700,6174463535563,1), (21432600,1479478365688,1), (21738780,540481331713,0), 
  (21757055,9498603118484,1), (22063235,14761353936809,0), (25855200,13138084950313,1), (26331480,11677422897463,0), (27386100,8443099780438,1), (27998460,6565105712488,1), 
  (28168560,6043440693613,0), (29343515,16590821026259,0), (30754080,23336029482088,0), (31060260,22397032448113,1), (34922795,8799814628084,0), (42203075,10629281717534,1), 
  (42577295,14259099709334,0), (47408135,24430354402934,0), (49601160,15979339541488,1), (50213520,14101345473538,1), (53225555,23535031649609,0), (53275320,4711375133788,0), 
  (53581500,3772378099813,1), (54212135,12468454202684,0), (58004100,15430984684438,1), (58480380,13970322631588,0), (58736795,17376958077959,1), (59535000,10735999514563,0), 
  (60317460,8336340427738,0), (60759720,6980011378663,0), (61542180,4580352291838,1), (63209160,24689932182238,1), (63397535,19019596300184,0), (64127700,21872941080313,1), 
  (66270960,15299961842488,0), (66459335,21203310332684,0), (68534555,9231704736734,1), (71596355,11415418769234,1), (77481815,8887163189384,1), (79912980,23906221479463,1), 
  (80169395,7441059230084,1), (82312655,19058417882984,0), (83280960,13577254105738,1), (84335580,10342930988713,0), (85374455,21242131915484,1), (85424220,7004274867913,1), 
  (86648940,3248286732013,1), (86973395,20701056105209,1), (88792200,21897204569563,1), (89116655,7096517682734,1), (90885695,15084058343834,0), (93078720,8751246093913,0), 
  (94253675,22530523194659,1), (95051880,2699931874963,1), (95546435,16726696566059,0), (96446700,23644175795563,1), (98914415,24173161416884,1), (100683455,6938805002609,1), 
  (100989635,12201555820934,0), (106194695,780731430959,0), (107487455,20198801877734,1), (108644135,17660840902184,0), (109256495,2964445463459,1), (109630715,6594263455259,0), 
  (110855435,2423369653184,0), (111705935,19844554934684,1), (111755700,1916221172188,0), (112061880,977224138213,1), (113592780,21504136043713,0), (113898960,20565139009738,0), 
  (115073915,2069122710134,1), (115429860,15870153839863,0), (116060495,16224442338584,0), (117709200,8879842586938,1), (118321560,7001848518988,1), (121553460,22312110235738,1), 
  (123526620,16260796016788,0), (124445160,13443804914863,0), (125057520,11565810846913,0), (125245895,22775584436084,0), (125790215,9712121823884,0), (126758520,6349160658163,0), 
  (129956400,21763755378688,0), (133138535,9908656086809,0), (136880735,20984938929434,1), (137731235,13184227135559,0), (138649775,3750582515159,1), (139942535,23168652961934,1), 
  (144467195,2855259761834,0), (146490120,21501709694788,1), (148633380,14928730456963,1), (149672255,16656332447234,0), (150028200,10651077302188,1), (150640560,8773083234238,0), 
  (151271195,16115256636959,0), (153702360,24605009969863,0), (155183495,10498258875584,1), (156594060,15736704648988,0), (156764160,15215039630113,1), (157070340,14276042596138,0), 
  (157376520,13337045562163,0), (157394795,20482684701959,1), (158245295,12681972908084,1), (158907420,8642060392288,0), (159844235,12140897097809,1), (160744500,3008078188438,1), 
  (162906035,14324611130309,1), (163212215,19587361948634,1), (163756535,6523899336434,0), (164981255,2353005534359,0), (168043055,4536719566859,1), (168111095,2903786740334,0), 
  (171785255,15613002409484,1), (175697555,9996004648109,1), (178809120,23272944410038,1), (180169920,19099624259038,0), (181870920,13882974070288,0), (182007000,13465642055188,1), 
  (182483280,12004980002338,1), (183420095,13822356902834,1), (185495315,1850751306884,0), (185851260,1676012628613,0), (186599700,24602583620938,1), (188130600,19907598451063,0), 
  (188742960,18029604383113,1), (188913060,17507939364238,0), (190700375,15651823992284,1), (193149815,7310036388134,0), (194866560,24471560778988,1), (195361115,17294462214509,0), 
  (196517795,14756501238959,1), (197130155,60105800234,0), (203934155,13320102675359,1), (204240335,18582853493684,0), (205090835,10782141699809,0), (211520615,20412320583134,0), 
  (212795100,19931861940313,0), (213237360,18575532891238,0), (214019820,16175873804413,1), (214326000,15236876770438,0), (218748600,1673586279688,0), (219224880,212924226838,0), 
  (220279500,22200498185188,1), (220585680,21261501151213,0), (221386415,10634134415384,0), (221692595,15896885233709,0), (222236915,2833422621509,1), (223341300,12810527845438,1), 
  (223647480,11871530811463,0), (223953660,10932533777488,1), (227015460,1542563437738,1), (227816195,20264313298709,0), (228666695,12463601504834,0), (234484115,11568278751509,0), 
  (237239735,8489241965684,0), (246118955,9777633244859,1), (246168720,18468773538538,0), (246425135,15040384063184,1), (247393440,14712785402638,1), (247717895,9236557434584,0), 
  (250897500,3966486013813,1), (251373780,2505823960963,1), (252428400,24493397919313,1), (253653120,20737409783413,0), (254435580,18337750696588,1), (255490200,15103427579563,0), 
  (256290935,5262197895434,1), (259352735,7445911927934,0), (260203235,24867097209434,1), (264489755,22879917439859,0), (265170155,6550589174609,1), (266939195,14538129835709,0), 
  (268231955,8734303207109,1), (270000995,16721843868209,0), (271599935,16180768057934,1), (272144255,3117305445734,1), (272450435,8380056264059,1), (272500200,13380719842813,1), 
  (272806380,12441722808838,0), (273062795,18905557900709,0), (274643460,6807740604988,0), (275206055,5301019478234,1), (276804995,4759943667959,1), (277228980,24100329393463,0), 
  (278948255,16377302320859,0), (279066060,18466347189613,0), (279236160,17944682170738,1), (279542340,17005685136763,0), (279866795,6943657700459,1), (281942015,20193949179884,0), 
  (282010055,18561016353359,1), (283658760,4381391679988,1), (284271120,2503397612038,1), (285684215,6048334947134,0), (285802020,23030309517538,1), (285972120,22508644498663,1), 
  (286584480,20630650430713,1), (289170000,12701342143813,1), (289596515,431337185759,0), (290700900,8006356973938,0), (292113995,15678513830459,1), (292964495,7877802036584,1), 
  (299088095,12245230101584,0), (299394275,17507980919909,1), (299768495,21137798911709,0), (304649100,15673619576938,0), (306486180,10039637373088,0), (307234620,7744311290038,0), 
  (307967315,13533621380759,1), (308765520,3049326120163,0), (309241800,1588664067313,0), (310416755,5191833776609,1), (310602600,22637240991688,0), (311403335,19347153405059,1), 
  (315807660,6674291414113,0), (315977760,6152626395238,0), (317338560,1979306244238,1), (317814840,518644191388,0), (318139295,9018186031334,0), (318989795,1217474237459,0), 
  (319651920,20106559062913,0), (321318900,14994241877938,0), (322849800,10299256708063,1), (323650535,2860112459684,0), (329774135,7227540524684,0), (330930815,4689579549134,1), 
  (336442055,23753403052859,0), (337360595,14319758432459,1), (339553620,9515546005288,0), (339859800,8576548971313,0), (340914420,5342225854288,0), (341084520,4820560835413,1), 
  (343246055,11791502852609,0), (343533960,22530481638988,0), (344164595,2357858232209,1), (346239815,15608149711634,0), (346307855,13975216885109,0), (348126660,8445526129363,0), 
  (349181280,5211203012338,1), (349487460,4272205978363,1), (349963740,2811543925513,0), (350269920,1872546891538,0), (351444875,4187325321659,0), (352549260,20104132713988,1), 
  (352737635,23605395768434,0), (353637900,16765476593188,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 37482658489928, [
  (1991435,10092494351629,1), (2721600,28286796064178,1), (4542935,28472087458504,1), (6123600,37810215594803,1), (9185400,16955746584428,0), (9645935,23194778546629,1), 
  (11907000,7759884158678,0), (12197435,41574371653504,0), (13778100,6692290631678,1), (16499700,39532923331553,1), (19851935,12640160722879,1), (27506435,25742444917879,1), 
  (27556200,17938417899053,0), (28746900,40188037541303,0), (36741600,39448001119178,0), (38272500,8002519051178,1), (39803400,18593532108803,1), (40263935,33567420201004,1), 
  (42815435,9910518182254,1), (45927000,18921089213678,0), (47918435,4633209270379,1), (50179500,20316239845553,0), (50469935,23012802377254,1), (53581500,29839659376178,1), 
  (57834000,31234810008053,1), (59705100,30167216481053,1), (65778935,7180875641629,0), (67019400,10707898102553,0), (70881935,1903566729754,0), (73143000,11035455207428,0), 
  (73433435,20283159836629,1), (78075900,31149887795678,1), (79266600,11363012312303,1), (81087935,33385444031629,0), (82328400,32545038427553,1), (86190935,28108135119754,1), 
  (88792200,21213988947803,1), (90323100,31805002005428,1), (96396935,17553517296004,1), (101499935,12276208384129,1), (104051435,30655801491004,1), (109884600,13000797836678,1), 
  (111415500,23591810894303,0), (111705935,1721590560379,1), (116348400,1669748356928,1), (119360435,14823874755379,1), (120600900,3064898988803,0), (124463435,9546565843504,0), 
  (127014935,27926158950379,0), (132117935,22648850038504,1), (134669435,41028443145379,0), (134719200,2652419671553,1), (142373700,13570989834053,0), (145435500,34753015949303,0), 
  (148497300,13898546938928,0), (149978435,25196516409754,0), (155081435,19919207497879,1), (157632935,38298800604754,0), (160744500,14553661148678,0), (162735935,33021491692879,0), 
  (164997000,15948811780553,0), (165287435,9364589674129,1), (166868100,14881218253553,0), (178044935,17189564957254,0), (180596435,35569158064129,0), (192553200,38441066315303,0), 
  (193353935,1357638221629,1), (195905435,19737231328504,0), (195955200,5927990720303,0), (200207700,7323141352178,0), (202078800,6255547825178,0), (203559935,32839515523504,0), 
  (208662935,27562206611629,1), (209733300,17174117987678,0), (212454900,7978255561928,1), (216317435,40664490806629,1), (217047600,39751294734803,1), (220449600,7238219139803,0), 
  (223511400,28420245255053,0), (223971935,11730279876004,0), (226233000,19224382829303,1), (226523435,30109872982879,0), (227763900,29815395886928,1), (230825700,8960926876553,1), 
  (231626435,24832564071004,1), (234177935,1175662052254,1), (235758600,29075359464803,1), (241832435,14277946247254,0), (253789200,41716637364053,0), (254589935,22102921530379,0), 
  (256851000,20862168353678,1), (263314800,9531118873928,0), (264505500,31780738516178,0), (267907500,41304158046803,1), (269898935,6270994794754,1), (272160000,662813553053,0), 
  (274031100,41631715151678,1), (277092900,20777246141303,1), (279814500,11581383715553,1), (280104935,37752872096629,0), (281685600,10513790188553,0), (284407200,1317927762803,1), 
  (285207935,32475563184754,0), (304649100,1233005550428,0), (307370700,34073638250303,1), (307710900,22415031665678,0), (308171435,29745920644129,0), (310432500,13219169239928,0), 
  (313834500,22742588770553,0), (315025200,2955713287178,1), (318087000,24137739402428,0), (318377435,19191302820379,1), (318427200,12479132817803,0), (323480435,13913993908504,0), 
  (324210600,24465296507303,1), (326031935,32293587015379,0), (326081700,23397702980303,1), (327612600,33988716037928,1), (330674400,13134247027553,1), (333396000,3938384601803,0), 
  (333686435,3359376084754,1), (334926900,14529397659428,1), (337988700,35711423774678,0), (341050500,14856954764303,0), (341340935,16461660279754,1), (341390700,3198348179678,0), 
  (345983400,34971387352553,0), (346443935,11184351367879,1), (348995435,29563944474754,1), (356699700,25035488504678,1), (361292400,14772032551928,1), (361752935,37388919757879,0), 
  (367416000,15099589656803,0), (369407435,8454708827254,1), (371958935,26834301934129,0), (372008700,4836133704053,0), (376261200,6231284335928,0), (379663200,15754703866553,1), 
  (387267935,11002375198504,1), (391570200,28068424660928,0), (392370935,5725066286629,1), (394632000,7213955650553,1), (394972200,37591844191553,1), (398034000,16737375181178,0), 
  (399564900,27328388238803,1), (400025435,18827350481629,1), (402576935,37206943588504,0), (402626700,6473919228428,1), (403817400,28723538870678,1), (407679935,31929634676629,0), 
  (410281200,17392489390928,1), (422988935,16097707941004,0), (425540435,34477301047879,1), (428652000,18375160705553,1), (430643435,29199992136004,0), (431373600,9179298279803,0), 
  (433194935,5543090117254,0), (433244700,8111704752803,0), (437837400,39884743925678,0), (440849435,18645374312254,0), (442089900,41279894557553,0), (448503935,31747658507254,0), 
  (452806200,31343995709678,0), (453606935,26470349595379,1), (454337100,41935008767303,1), (461261435,39572633790379,1), (466924500,30931516392428,0), (468115200,11144640909053,1), 
  (469986300,10077047382053,1), (482233500,10732161591803,0), (484224935,36842991249754,1), (486486000,12127312223678,1), (488357100,11059718696678,0), (494430935,26288373426004,1), 
  (495671400,33636895443803,0), (499533935,21011064514129,0), (502085435,39390657621004,1), (503666100,32896859021678,1), (506387700,23700996595928,0), (506727900,12042390011303,1), 
  (507188435,34113348709129,0), (509739935,10456446690379,1), (512851500,12369947116178,0), (514042200,34619566758428,0), (514842935,5179137778504,1), (521696700,3501641795303,1), 
  (522036900,33879530336303,1), (522497435,18281421973504,0), (525048935,36661015080379,1), (529351200,14420211957803,1), (531222300,13352618430803,0), (532413000,35602238073053,1), 
  (533943900,4156756005053,1), (537806435,2449495237879,1), (540357935,20829088344754,0), (545000400,24598745698178,1), (545460935,15551779432879,0), (547722000,15402883272428,0), 
  (548012435,33931372539754,1), (553115435,28654063627879,1), (555666935,4997161609129,0), (560309400,4399390897553,1), (563321435,18099445804129,0), (571025700,36499987175303,1), 
  (575278200,37895137807178,0), (575618400,26236531222553,1), (576078935,25924421087254,0), (582932700,6777212844053,1), (583733435,39026705282254,1), (585994500,27959238959303,0), 
  (586284935,15369803263504,0), (589396500,37482658489928,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 43996255248031, [
  (4542935,1885999668533,0), (19851935,44006483795408,0), (33453000,49099364749906,0), (39803400,49136382124531,0), (41844600,67207960906,1), (46500935,17565501920408,1), 
  (55572935,50669611227908,1), (63050400,24731355853906,1), (65778935,5455532221658,1), (66339000,15915932496781,1), (71442000,30670000383031,0), (72015935,14471907041033,0), 
  (73483200,36571627537531,1), (75984935,15212254533533,0), (81648000,5207334837406,0), (89586000,46481707544281,0), (95936400,46518724918906,1), (97530935,11378312161658,1), 
  (99792000,21019041998656,0), (101499935,12118659654158,0), (101833200,26920669153156,0), (123045935,8284717282283,1), (127014935,9025064774783,1), (134719200,48708038218156,0), 
  (138354935,50405201409158,0), (141636600,32060796029656,0), (145719000,43864050338656,0), (152069400,43901067713281,1), (152529935,5931469895408,1), (156151800,733520704156,0), 
  (157632935,38295231710408,0), (158766935,14947844714783,1), (166357800,30241656476656,0), (170213400,4741973556406,1), (178605000,10680618085531,1), (185522400,49004177215156,1), 
  (204693935,31367694459158,1), (208662935,32108041951658,0), (209796935,8760654956033,1), (214099200,21685354741906,1), (214326000,4017490653031,1), (218868935,41864764263533,0), 
  (220002935,18517377267908,1), (223971935,19257724760408,0), (224305200,51193490514406,0), (234177935,29014447072283,1), (236779200,13964588034406,0), (238820400,19866215188906,0), 
  (240414935,38030821891658,0), (245517935,15423782388533,0), (248799600,12071413732156,0), (251067600,305176797781,0), (257985000,38628735927406,0), (260826935,2573465197283,1), 
  (268191000,13166070381781,1), (269898935,35677574504783,1), (271032935,12330187509158,0), (284520600,5408286299656,1), (290310935,220217810408,0), (292685400,29014794917656,1), 
  (294953400,17248557983281,0), (321262200,1695972444406,0), (327612600,1732989819031,1), (337371935,48263481877283,1), (341340935,49003829369783,0), (341901000,43044379900531,1), 
  (348818400,26397137712031,1), (351546935,3789750363533,1), (354942000,44102019175531,1), (356649935,36153512178533,1), (362886935,45169886997908,1), (365148000,18639353629906,0), 
  (371958935,23303194987283,1), (373092935,54926609309783,1), (375354000,48147489402406,0), (382164935,33059917299158,1), (387267935,10452877796033,1), (388401935,42076292118533,0), 
  (391683600,40389705320281,1), (393504935,19469252615408,1), (402116400,52229977003906,0), (407679935,29966322419783,0), (410281200,20865684303781,0), (417425400,41521379344531,0), 
  (417885935,39723044731658,0), (421281000,16021696424281,0), (422988935,17116005228533,1), (424122935,48739419551033,0), (438297935,4265688037283,1), (444534935,13282062856658,1), 
  (446002200,14202556871281,1), (448503935,14022410349158,1), (455981400,6407755414531,0), (459843935,431745665408,1), (467208000,38866704764281,1), (468455400,24149654252656,1), 
  (470496600,30051281407156,0), (484224935,20685537781658,1), (504636935,40198982405408,0), (510300000,35191408283656,0), (526182935,36365040033533,1), (528444000,51003115444906,1), 
  (530151935,37105387526033,1), (530485200,1933941281281,1), (531285935,13758000530408,0), (535588200,16688009167531,0), (553165200,49183975891906,1), (555666935,34011792646658,1), 
  (556227000,3065615305531,1), (556800935,10664405651033,0), (558268200,8967242460031,1), (577212935,30177850274783,0), (580721400,18914339841406,0), (581181935,30918197767283,0), 
  (584803800,30717594150406,0), (586284935,8311158264158,0), (591387935,40674920079158,1), (592521935,17327533083533,1), (592968600,54324102768406,1), (595009800,5254928604781,1), 
  (601927200,43578487734406,1), (602727935,27084255395408,1), (607257000,40664691531781,0), (607830935,4477215892283,1), (616902935,37581325199783,0), (632211935,24731008008533,1), 
  (632545200,22161292415656,0), (633345935,1383621012908,0), (637314935,2123968505408,0), (642751200,51669428188156,0), (649101600,51706445562781,0), (652623935,44244452632283,0), 
  (652957200,26206762642531,0), (654998400,32108389797031,0), (658860935,53260827451658,1), (667472400,49850288635156,1), (675637200,18485995935031,0), (686637000,13642008055531,0), 
  (687884400,53895758862031,0), (689478935,27560193069158,0), (694581935,4953153566033,0), (698884200,49051770982531,1), (703653935,38057262873533,1), (708756935,15450223370408,0), 
  (740508935,21373003310408,0), (746058600,2208927492781,1), (750141000,14012181801781,1), (767491200,9205211296906,0), (777697200,38713347069406,0), (781332935,5429091239783,0), 
  (783594000,19115291303656,0), (789944400,19152308678281,0), (790404935,38533200547283,0), (791985600,25053935832781,1), (793800000,48623427076156,1), (795507935,15926161044158,1), 
  (805713935,25682883356033,0), (806847935,2335496360408,0), (813191400,49718083725781,1), (815919935,35439605667908,0), (822156935,44455980487283,1), (825438600,30157045334656,1), 
  (830768400,27243249132031,0), (836331935,54953050291658,0), (849933000,46005769870531,1), (851974200,51907397025031,0), (852774935,18755346104783,0), (873186935,38268790728533,0), 
  (874654200,44186630317531,0), (883392935,48025513040408,0), (884860200,18723964771906,1), (891777600,2076722583406,1), (897107400,54133727698906,1), (899148600,5064553535281,0), 
  (902670935,35915543341658,0), (903804935,12568156346033,1), (908907935,44931918161033,0), (916498800,257583030406,0), (920354400,29728701428281,1), (923082935,458186647283,1), 
  (924216935,32081600969783,0), (930787200,41568973111906,0), (932601600,10167663037156,0), (938952000,10204680411781,1), (946890000,51479053118656,0), (954034200,17163946841281,0), 
  (954834935,6380966587283,0), (964240200,46672082613781,0), (970143935,48501450714158,1), (974112935,49241798206658,0), (988961400,44852943060781,0), (990555935,13044094019783,1), 
  (997126200,13488650360656,0), (1001208600,25291904669656,0), (1004730935,23541163824158,0), (1009373400,48898413287656,0), (1013455800,5730866278531,0), (1014936935,33297886136033,1), 
  (1018332000,38152798253656,0), (1020039935,10690846632908,0), (1020373200,44054425408156,0), (1021173935,42314260955408,0), (1021620600,29337374896531,1), (1030245935,20447568944783,0), 
  (1034661600,30395014171531,1), (1035909000,15677963659906,0), (1036482935,29463943764158,1), (1042826400,54001522789531,1), (1045094400,42235285855156,1), (1045554935,7597251753533,0), 
  (1053259200,10870993155031,0), (1061197200,52145365861906,1), (1065966935,27110696377283,0), (1071403200,26682700316281,1), (1072203935,36127071196658,0), (1076172935,36867418689158,1), 
  (1077753600,26719717690906,0), (1083650400,7121661925156,0), (1086712200,15974102656906,1), (1087512935,23276754005408,1), (1092042000,13060306454281,1), (1094083200,18961933608781,0), 
  (1098959400,51383865583906,0), (1101687935,33773823809783,0), (1102821935,10426436814158,0), (1108371600,5302522372156,0), (1111433400,14154963103906,1), (1115289000,43626081501781,1), 
  (1116996935,20923506618533,1), (1118130935,52546920941033,0), (1122099935,53287268433533,1), (1123233935,29939881437908,0), (1132305935,8073189427283,1), (1138542935,17089564246658,1), 
  (1147614935,50193673554158,0), (1148175000,10442649248656,0), (1160422200,45852412175656,1), (1161216000,11500288523656,0), (1168026935,14736316859783,0), (1169160935,46359731182283,0), 
  (1171422000,41008424296156,0), (1173463200,46910051450656,0), (1174263935,23752691679158,1), (1174710600,32193000939031,0), (1178793000,43996255248031,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 56578955330614, [
  (340200,54722798402989,0), (1140935,63971790942827,1), (3742200,36161229126739,0), (4542935,25817454097202,1), (7824600,13887345995239,1), (7944935,67065385822202,1), 
  (9185400,6462718284739,0), (9645935,8287083114077,0), (10206000,894247501864,0), (10546200,78440359144864,1), (10886400,76584202217239,1), (11346935,28911048976577,0), 
  (11907000,71015731434364,0), (13047935,49535014839077,0), (13948200,59878789868614,0), (14748935,70158980701577,0), (15309000,52454162158114,1), (16449935,11380677993452,0), 
  (17690400,39461063664739,0), (18030600,37604906737114,0), (19391400,30180279026614,1), (19731600,28324122098989,1), (19851935,52628609718452,1), (20752200,22755651316114,0), 
  (21432600,19043337460864,0), (21552935,73252575580952,0), (22113000,15331023605614,0), (22793400,11618709750364,0), (23253935,14474272872827,1), (23814000,6050238967489,1), 
  (24154200,4194082039864,0), (24954935,35098238735327,0), (26655935,55722204597827,0), (28917000,57610153623739,0), (29257200,55753996696114,0), (29597400,53897839768489,1), 
  (29937600,52041682840864,1), (30057935,17567867752202,0), (31758935,38191833614702,0), (32999400,35336270492239,0), (33459935,58815799477202,0), (34700400,26055485854114,0), 
  (35721000,20487015071239,1), (36061200,18630858143614,0), (36861935,20661462631577,1), (38442600,5637759650239,1), (38782800,3781602722614,0), (39463200,69288867364,0), 
  (40263935,61909394356577,1), (40824000,72046929727489,1), (41164200,70190772799864,0), (41504400,68334615872239,0), (41844600,66478458944614,1), (41964935,3131091648452,0), 
  (42525000,62766145089364,1), (43545600,57197674306489,0), (43665935,23755057510952,0), (43885800,55341517378864,0), (44906400,49773046595989,1), (45366935,44379023373452,1), 
  (45927000,44204575813114,1), (46267200,42348418885489,0), (46947600,38636105030239,1), (47628000,34923791174989,1), (47968200,33067634247364,0), (48768935,6224686527827,0), 
  (49669200,23786849609239,0), (50349600,20074535753989,0), (51030000,16362221898739,0), (52170935,47472618252827,0), (53871935,68096584115327,0), (55452600,71634450410239,0), 
  (55572935,9318281407202,0), (56473200,66065979627364,0), (56813400,64209822699739,1), (57273935,29942247269702,1), (57834000,58641351916864,1), (58514400,54929038061614,0), 
  (59535000,49360567278739,1), (60675935,71190178994702,1), (62376935,12411876286577,1), (64077935,33035842149077,0), (65778935,53659808011577,0), (67019400,8525114870989,1), 
  (67359600,6668957943364,1), (67479935,74283773874077,0), (68380200,1100487160489,1), (68720400,78646598803489,0), (69180935,15505471165952,1), (70421400,69365814165364,0), 
  (70881935,36129437028452,0), (71782200,61941186454864,0), (72122400,60085029527239,1), (72582935,56753402890952,1), (74283935,77377368753452,0), (74503800,47091931033864,0), 
  (75984935,18599066045327,0), (76545000,35954989468114,0), (76885200,34098832540489,0), (77225400,32242675612864,1), (77685935,39223031907827,0), (79386935,59846997770327,1), 
  (80287200,15537263264239,0), (80627400,13681106336614,0), (81087935,1068695062202,0), (81648000,8112635553739,0), (81988200,6256478626114,0), (82328400,4400321698489,1), 
  (82668600,2544164770864,0), (82788935,21692660924702,0), (83689200,76377962558614,0), (84029400,74521805630989,1), (84489935,42316626787202,0), (86190935,62940592649702,1), 
  (87891935,4162289941577,0), (88452000,50391765571864,1), (88792200,48535608644239,1), (89132400,46679451716614,0), (89472600,44823294788989,1), (89592935,24786255804077,1), 
  (90153000,41110980933739,0), (90833400,37398667078489,0), (91173600,35542510150864,1), (91513800,33686353223239,0), (92194200,29974039367989,0), (92994935,66034187529077,0), 
  (93555000,22549411657489,1), (94575600,16980940874614,0), (94695935,7255884820952,0), (95256000,13268627019364,1), (95596200,11412470091739,1), (96396935,27879850683452,0), 
  (97977600,77821640168989,0), (98097935,48503816545952,0), (98658000,74109326313739,1), (100359000,64828541675614,0), (100699200,62972384747989,0), (101039400,61116227820364,0), 
  (101379600,59260070892739,0), (102400200,53691600109864,1), (103200935,30973445562827,0), (104781600,40698501616489,0), (104901935,51597411425327,0), (105462000,36986187761239,0), 
  (107163000,27705403123114,0), (107503200,25849246195489,0), (108303935,13443074579702,1), (110004935,34067040442202,0), (111705935,54691006304702,1), (112266000,79265317779364,1), 
  (112606200,77409160851739,1), (113406935,75314972167202,1), (114647400,66272219285989,1), (114987600,64416062358364,0), (115107935,16536669459077,0), (115668000,60703748503114,1), 
  (116008200,58847591575489,0), (116348400,56991434647864,1), (116808935,37160635321577,0), (118509935,57784601184077,0), (119410200,40286022299239,0), (119750400,38429865371614,1), 
  (120210935,78408567046577,1), (121911935,19630264338452,1), (122131800,25436766878239,0), (124173000,14299825312489,1), (124513200,12443668384864,0), (124853400,10587511457239,0), 
  (125313935,60878196063452,0), (125874000,5019040674364,0), (126554400,1306726819114,1), (127014935,2099893355327,1), (127234800,76996681534489,0), (127915200,73284367679239,1), 
  (128715935,22723859217827,0), (129616200,64003583041114,1), (130416935,43347825080327,0), (130977000,56578955330614,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 2742618729541, [
  (3969000,50865205742041,0), (4523400,32884162912291,1), (4542935,6005889666713,1), (4636800,18378640255666,1), (4649400,43234338372916,1), (4977000,54264340856416,1), 
  (5216400,50108993660416,1), (5443200,21097948347166,1), (5790335,45328917911213,1), (6017135,38041783306463,1), (6458135,6227406337088,1), (7151135,1606110282713,0), 
  (7592135,49194001883963,0), (7705535,45550434581588,1), (8285135,44572705829588,0), (8398535,40929138527213,0), (8511935,37285571224838,1), (8625335,33642003922463,1), 
  (8726135,12758328860213,1), (8845200,62345880072166,1), (8952935,5471194255463,1), (9298800,4323789445666,1), (9639000,40209490046416,1), (9759335,76608599469338,0), 
  (9986135,69321464864588,1), (10306800,7722924560041,1), (11214000,50483280448291,1), (11220935,12002116778588,1), (11907000,67708111196416,0), (14742000,22679119063291,0), 
  (16317000,32952909465166,0), (16783200,79188785526541,0), (16997400,25322042096041,0), (17130335,77983530526838,0), (17451000,46702220040166,0), (18491135,34260722898338,1), 
  (18591935,13377047836088,1), (20512800,52064451164416,1), (20966400,73444629108541,1), (20973335,16264403056838,1), (21092400,4392535998541,1), (21426935,1690133847338,0), 
  (21546000,25772713942666,0), (21772800,76163937200041,0), (21893135,4355972397713,1), (22006535,712405095338,0), (22793400,25016501861041,1), (23133600,60902202461791,1), 
  (23808335,4577489068088,0), (24035135,76692623033963,1), (26749800,48283390756291,0), (27090000,4766822786416,1), (27329400,611475590416,0), (28337400,4010610704791,0), 
  (28450800,68907356618791,1), (29717735,70558902816338,1), (29831135,66915335513963,0), (30511535,45053931699713,1), (31065935,9595987427963,1), (31985735,77089825339463,1), 
  (32313335,48919015672463,1), (32325935,66159123432338,0), (32540135,41631881067713,0), (33333935,16126909951088,1), (33679800,61727161096291,0), (33894000,7860417665791,0), 
  (34480535,76333613257838,0), (34593935,72690045955463,1), (34808135,48162803590838,0), (35034935,40875668986088,1), (36282335,796428659963,0), (38543400,48352137309166,1), 
  (38770200,19341091995916,1), (39803400,72451623344791,0), (40131000,4079357257666,1), (40370400,79326278632291,1), (40597200,50315233319041,0), (41050800,71695411263166,0), 
  (41378400,3323145176041,0), (42179135,49537734648338,1), (43313135,13102061624588,0), (43539935,5814927019838,1), (44119535,4837198267838,0), (44232935,1193630965463,0), 
  (44326800,23190898956916,0), (44346335,76952332233713,0), (44447135,56068657171463,0), (44560535,52425089869088,1), (44673935,48781522566713,1), (45014135,37850820659588,0), 
  (46708200,36183997450291,0), (46947600,32028650254291,0), (47395535,40738175880338,0), (48189335,15233204763713,1), (50563800,19409838548791,1), (51256800,36634669296916,1), 
  (52151400,54539327067916,0), (52718400,61413982355416,1), (52844400,71764157816041,0), (54325535,73927483907213,1), (54879935,38469539635463,0), (56127335,77792567879963,1), 
  (56820335,73171271825588,1), (56926800,25978953601291,1), (57147935,45000462158588,1), (57708000,58389134028916,0), (58048200,14872566059041,1), (58842000,72138444603916,0), 
  (59302535,55174951984088,1), (59529335,47887817379338,1), (62811000,40858763045791,0), (63617400,43578071137291,0), (63945000,54608073620791,1), (64058400,40102550964166,1), 
  (64864800,42821859055666,1), (64978200,28316336399041,0), (65098535,45397664464088,0), (65192400,53851861539166,0), (65438735,34466962556963,1), (65993135,78411286855838,1), 
  (66686135,73789990801463,0), (67127135,41975613832088,1), (68034335,12827075413088,0), (68160335,26423615870588,0), (68261135,5539940808338,1), (68374535,1896373505963,0), 
  (68487935,77655074774213,1), (68954135,918644753963,0), (69294335,69390211417463,1), (69514200,3911310128416,0), (69627600,68808056042416,0), (70201535,40241672998463,1), 
  (70314935,36598105696088,1), (70421400,46671666016666,1), (70529135,12070863331463,1), (70749000,57701668500166,1), (72003335,44106756971213,1), (74491200,55433032255291,0), 
  (74831400,11916464285416,0), (74957400,22266639746041,0), (75411000,43646817690166,1), (76078800,11160252203791,0), (76658400,42890605608541,1), (76665335,70765142474963,0), 
  (76771800,28385082951916,1), (77459135,45260171358338,1), (78026135,27042334846463,1), (78126935,6158659784213,0), (79034135,56412389935838,0), (79953935,44503959276713,0), 
  (80067335,40860391974338,0), (80394935,12689582307338,1), (80520935,26286122764838,0), (81201335,4424718950588,0), (81307800,3980056681291,0), (81522000,29515581821416,0), 
  (81635400,15010059164791,1), (82429200,72275937709666,1), (83008800,24604022543791,1), (83116535,4646235620963,0), (83343335,76761369586838,0), (86625000,11985210838291,0), 
  (87759000,25734521413291,1), (87872400,11228998756666,1), (87885000,36084696873916,0), (87891935,27661053822338,1), (87998400,21579174217291,1), (88326000,32609176700791,1), 
  (88792200,78845052762166,0), (88912535,74271216671588,0), (89139335,66984082066838,1), (90046535,37835543647838,0), (91520735,69871437287588,1), (91848335,41700627620588,0), 
  (92194200,40690715916541,0), (92427935,40722898868588,1), (92534400,76576416517291,1), (92647800,62070893860666,1), (92868935,8908521899213,0), (93328200,54440026491541,1), 
  (93441600,39934503834916,1), (98091000,1023954907666,1), (98305200,26559480047791,1), (98431200,36909655508416,1), (98645400,62445180648541,1), (98884800,58289833452541,0), 
  (99225000,14773265482666,1), (99338400,267742826041,0), (99798935,42097829926088,0), (99892800,61688968566916,1), (100132200,57533621370916,0), (100346400,3666877940416,0), 
  (100585800,78913799315041,1), (100800000,25047055884541,0), (101046335,2018589599963,1), (101159735,77777290868213,1), (101273135,74133723565838,0), (102507935,16814375479838,0), 
  (102961535,2240106270338,1), (103074935,77998807538588,0), (103541135,1262377518338,0), (103982135,48850269119588,1), (104208935,41563134514838,1), (104901935,36941838460463,1), 
  (105015335,33298271158088,0), (105121800,54508773044416,1), (105336000,642029613916,0), (106243200,43402385502166,1), (106817135,37163355130838,0), (106822800,75132738906916,0), 
  (107163000,31616170937041,0), (110098800,26628226600666,0), (110565000,72864102662041,1), (111686400,61757715119791,0), (112386335,34673202215588,1), (113847935,49468988095463,0), 
  (114540935,44847692041088,0), (114868535,16676882374088,0), (115768800,15972510905041,1), (115788335,4768451714963,0), (116008200,11817163709041,1), (116229335,52356343316213,0), 
  (116348400,47702864309791,0), (116355335,65952883773713,1), (116456135,45069208711463,0), (116461800,33197341653166,0), (116802000,69083042253916,0), (117149135,40447912657088,0), 
  (117255600,11060951627416,1), (117262535,36804345354713,0), (117469800,36596476767541,1), (117583200,22090954110916,0), (121905000,51552671270791,0), (122245200,8036103300916,0), 
  (123039000,65301981845791,1), (123480000,61826461672666,1), (123946200,28660069163416,1), (124160400,54195594303541,1), (124286400,64545769764166,0), (124614000,75575772247666,1), 
  (124633535,38179276412213,0), (124727400,61070249591041,0), (124860335,30892141807463,1), (125767535,1743603388463,1), (126221135,66571602749588,0), (127241735,33779497028213,1), 
  (127355135,30135929725838,0), (127796135,77723821327088,0), (128148935,4630958609213,1), (128489135,73102525272713,0), (128589935,52218850210463,0), (128935800,25635220836916,0), 
  (129150000,51170745977041,1), (129263400,36665223320416,0), (129736535,33023284946588,1), (129849935,29379717644213,1), (130290935,76967609245463,0), (130296600,10373486098666,0), 
  (130636800,46259186699416,1), (130977000,2742618729541,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 35059888664737, [
  (4542935,25243637132591,1), (9185400,17371805001487,0), (13728335,39328592642216,1), (18321035,109425813085466,0), (19561500,34756595049112,1), (32099135,67498503661466,1), 
  (36401400,44364936792112,0), (41284535,81583459171091,1), (48988800,108869422963237,0), (50469935,95668414680716,0), (50519700,63884913893737,1), (52511135,84786239752091,0), 
  (64248035,53741105256716,1), (75474635,56943885837716,1), (80067335,931620904091,1), (82618835,81911016275966,1), (82668600,1976621072362,1), (93845435,85113796856966,1), 
  (96106500,55501878357862,0), (107163000,38881388221612,1), (119070000,11281669199737,1), (121401635,1259178008966,0), (124002900,48489729964612,0), (146916635,54396219466466,0), 
  (146966400,4269520806487,1), (148497300,85394497113862,1), (158873400,102779287161487,0), (165287435,82566130485716,1), (185699435,99853866576341,1), (198676800,68167419746362,1), 
  (206621735,82893687590591,1), (208662935,72011512661966,1), (217848335,86096468171591,1), (224992535,111063598609841,1), (245404535,2241849323591,1), (263314800,116512422076987,0), 
  (267907500,107668380245362,1), (279814500,80068661223487,0), (300516935,86751582381341,1), (305839800,71988919303237,0), (312253835,55706447885966,0), (319617900,45456793808362,1), 
  (327612600,118805321811112,0), (328073135,2896963533341,0), (330624635,83876358905216,0), (335217335,27864093971591,1), (337988700,10080626481862,0), (352107000,29600603583487,0), 
  (364014000,2000884561612,0), (371958935,84203916010091,0), (376551635,28191651076466,0), (392370935,101491652100716,0), (396162900,66202077117112,1), (399515135,349297162091,0), 
  (404107835,70446517605341,1), (415334435,73649298186341,1), (419927135,17637033252716,1), (442890635,115904164715216,0), (460460700,68494976851237,0), (463862700,24578061308737,0), 
  (470446835,32049545867216,0), (471517200,51874486714987,0), (482233500,115311379359112,0), (486776435,71101631815091,0), (488357100,61482828457987,0), (506727900,26106661131487,0), 
  (511781135,32377102972091,1), (512851500,98387595607237,0), (526289400,25803367515862,0), (530151935,60547013991341,1), (539337335,74631969500966,1), (545000400,36479302785862,1), 
  (556907400,8879583763987,1), (564561900,36176009170237,1), (564852335,1659525581591,1), (566893535,116886836029841,1), (569494800,73384069935112,1), (584803800,1867435370737,1), 
  (586334700,82992411678112,0), (589857035,89044482115466,0), (603635135,47117172691466,0), (605896200,82689118062487,0), (609298200,38772202519987,1), (622005935,75287083710716,0), 
  (624607200,93365053332487,0), (631191335,89372039220341,1), (633742835,44241949215341,0), (639576000,101905801548487,0), (647520935,2314639791341,1), (649562135,117541950239591,1), 
  (652163400,40300802342737,1), (662539500,57685592390362,1), (667472400,94893653155237,1), (667932935,19602375881966,0), (677848500,112278443202862,0), (679379400,67293934133362,0), 
  (684262535,58654461829841,0), (684312300,104501994898237,1), (685503000,13465383232237,0), (691966800,5688934927612,1), (705744900,105266294809612,0), (718452635,34014888496466,1), 
  (726837300,59978492124487,1), (727638035,48099844006091,0), (730239300,16061576581987,0), (736823435,62184799515716,0), (739374935,17054709510716,0), (741416135,6172534582091,0), 
  (742146300,114571342936987,0), (747079200,25669918324987,0), (750141000,61810385562862,0), (782750435,6500091686966,1), (789894635,31467222125216,0), (789944400,27198518147737,1), 
  (791935835,20585047196591,0), (800320500,44583308195362,1), (801851400,125708284502737,0), (803672735,115649398078091,0), (803722500,666392652862,0), (811377000,27962818059112,1), 
  (817450835,73722088654091,0), (823284000,363099037237,1), (828216900,37571159802112,0), (840123900,9971440780237,1), (841654800,91096417087612,0), (845056800,47179501545112,0), 
  (854242200,29491417881862,1), (867970535,88134601268591,0), (886391100,93692610437362,1), (922792500,102997658564737,0), (925124135,35652674020841,1), (949158000,14860533864112,0), 
  (950639135,88789715478341,0), (952680335,77907540549716,0), (955231835,32777450544716,0), (962595900,68385791149612,0), (973602635,60947361563966,1), (973652400,51765301013362,0), 
  (989421935,8137877211341,1), (991973435,89117272583216,0), (996566135,33105007649591,0), (1000868400,78758432803987,0), (1002399300,33773923734487,0), (1014986700,98278409905612,0), 
  (1035348935,78562654759466,1), (1039941635,22550389825841,1), (1049127035,36635345335466,1), (1058312435,50720300845091,1), (1060863935,5590210840091,0), (1062905135,120817521288341,0), 
  (1071630000,73274884233487,1), (1073160900,28290375163987,0), (1083537000,45675165211612,1), (1097605535,61930032878591,1), (1106790935,76014988388216,1), (1109562300,37595423291362,0), 
  (1111433400,38663016818362,1), (1115976335,90099943897841,0), (1123340400,11063297796487,1), (1125161735,104184899407466,0), (1138939835,62257589983466,1), (1141711200,101796615846862,1), 
  (1177722635,107715237093341,1), (1187978400,59408300127112,0), (1189459535,76670102597966,0), (1194102000,5579749225987,0), (1212472800,96313067276362,1), (1221318000,32572881016612,0), 
  (1221608435,62912704193216,0), (1227781800,24796432711987,1), (1233905400,97077367187737,0), (1246613135,24188175350216,0), (1267585200,116294050673737,1), (1272128135,77325216807716,1), 
  (1275239700,17480990703112,0), (1292079600,27089332446112,0), (1293610500,108214308753487,0), (1299684335,119580083336591,0), (1310910935,122782863917591,1), (1316574000,63994099595362,0), 
  (1318055135,21640508978966,1), (1328481000,36394380573487,1), (1331833235,105822684931841,1), (1343059835,109025465512841,0), (1345320900,46002722316487,0), (1348722900,2085806773987,1), 
  (1350204035,7883110574216,1), (1369815300,82907489465737,0), (1373217300,38990573923237,1), (1382062500,101359873040362,0), (1393579535,123437978127341,0), (1409618700,48295622050612,0), 
  (1419094535,50465534207966,1), (1425728435,109680579722591,1), (1431051300,49059921961987,0), (1434913835,123765535232216,1), (1446650735,92720400736841,0), (1451243435,36708135803216,1), 
  (1460428835,50793091312841,0), (1463200200,113261114517487,1), (1465021535,120890311756091,1), (1466262000,23292096378487,0), (1481571000,77884947190987,0), (1487985035,93047957841716,0), 
  (1495689300,97404924292612,0), (1497170435,107132913351341,1), (1501763135,51120648417716,0), (1506065400,114789714340237,0), (1510948535,65205603927341,1), (1521374400,43273079775862,1), 
  (1524726635,23278294503341,0), (1526767835,12396119574716,0), (1529028900,70569505182112,1), (1529319335,93375514946591,1), (1530559800,25584996112612,0), (1531360535,82493340017966,1), 
  (1533961800,107777565946987,1), (1540545935,96578295527591,1), (1545138635,40566030593966,1), (1549270800,36260931382612,1), (1550801700,117385907689987,1), (1568102135,12723676679591,1), 
  (1573765200,73165698531862,1), (1585672200,45565979509987,0), (1586472935,40893587698841,1), (1593617135,65860718137091,1), (1611987935,94030629156341,0), (1615099500,119678807424112,0), 
  (1616580635,38018364222716,1), (1621173335,108115584665966,1), (1627006500,92079088402237,0), (1632399935,111318365246966,0), (1642315500,20562453837862,1), (1645377300,56702921075737,0), 
  (1648779300,12786005533237,0), (1653322235,94358186261216,0), (1655363435,83476011332591,1), (1656433800,40082430939487,1), (1671693035,122528097280466,0), (1690063835,24588522922841,1), 
  (1690113600,59299114425487,0), (1705883135,97888523947091,1), (1706613300,22855353571987,0), (1711546200,60063414336862,0), (1726515000,68604162552862,1), (1731107700,59760120721237,0), 
  (1731447900,105812223317737,0), (1751009400,105508929702112,0), (1754361635,123183211490216,0), (1755942300,16607505090112,0), (1756402835,112301036561591,0), (1758954335,67170946556591,0), 
  (1766318400,33992295137737,1), (1768189500,35059888664737,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 108989521112404, [
  (1481135,115101612115547,0), (4542935,49153448334047,1), (4592700,60183512486029,1), (10496435,117091218234047,1), (36741600,96869908232029,1), (54091800,52613303840029,1), 
  (58684500,3807295213654,1), (59655335,123181354035797,1), (78075900,35944286725279,0), (87041435,107810433595922,1), (87261300,64441754849404,0), (90833400,40493690959654,0), 
  (93165035,102023591409797,0), (95426100,117797167710154,0), (99288635,96236749223672,0), (102350435,30288585442172,1), (145945800,85369014327529,1), (146966400,60511069590904,1), 
  (148447535,102326885025422,0), (156102035,63565960948547,1), (159723900,65060473825279,0), (168909300,93557941949404,0), (171240935,59768724880922,1), (173502000,44751933323029,0), 
  (203559935,50245305350297,0), (205090835,17271223459547,0), (215856900,85077852456529,0), (218868935,98832942573422,1), (219429000,61129788566779,1), (220399835,65858860682672,1), 
  (224992535,93046100387297,0), (227884235,100822548691922,1), (229635000,64769311954279,0), (238820400,93266780078404,1), (242392500,69318716188654,1), (247785935,50487940242797,0), 
  (270969300,3843690447529,1), (321489000,97525022441779,1), (353637900,8101932810904,0), (357210000,110263354298029,1), (358230600,85405409561404,0), (364304435,119032297374047,0), 
  (365835335,86058215483297,1), (367366235,53084133592547,1), (367416000,113902877685529,0), (371958935,80271373297172,1), (379613435,41510449220297,0), (380974235,82260979415672,0), 
  (385737035,35723607034172,0), (387267935,2749525143422,0), (388628735,43500055338797,1), (399564900,24479788054654,1), (403137000,531724164904,1), (408530435,119274932266547,0), 
  (408750300,52977256178779,1), (416915100,106332669039529,0), (430133135,88351115217422,0), (456158435,32229664582172,0), (462842100,122710524283279,0), (473048100,240562293904,0), 
  (477420935,22645586328422,1), (481212900,53595975154654,0), (482233500,28738030418029,1), (514332635,40309406502422,0), (517954500,41476362274279,0), (520456235,34522564316297,0), 
  (525048935,61709804020922,1), (526579835,28735722130172,0), (527940635,69486252325547,1), (528110735,121871125616297,1), (540357935,110297441244047,1), (560309400,81802281407779,1), 
  (563881500,57854217518029,1), (574087500,61493740905529,1), (587865600,41185200403279,0), (590877635,31028621864297,1), (606016535,27231385796672,0), (616902935,101016656605922,1), 
  (624607200,29065587522904,1), (665941500,94249451393029,1), (675077135,109096398526172,0), (679719600,73940910890779,1), (681200735,103309556340047,0), (688685135,12163758972422,0), 
  (697069800,29684306498779,0), (701662500,106987783249279,0), (738404100,94868170368904,0), (748610100,98507693756404,0), (763699235,35857056225047,1), (765960300,54251089364404,1), 
  (785351700,86388080876029,0), (788923800,62440016986279,1), (789944400,37582072249654,1), (794537100,114885549000154,0), (802701900,42131476484029,0), (808315200,94577008497904,0), 
  (812858135,41947192026797,0), (814389035,8973110136047,0), (822093300,74268467995654,1), (826686000,25462459369279,0), (835821635,51773905173047,0), (840464100,5153918867029,0), 
  (841945235,45987062986922,1), (849599735,7226138910047,0), (853221600,9703323101404,0), (863207735,36402984733172,1), (870862235,123751546033172,0), (881798400,70337782737154,1), 
  (889403135,32666407388672,1), (890934035,125801810874797,0), (890983800,98835250861279,1), (899148600,26081178345154,0), (909354600,29720701732654,1), (912196535,116217732621047,1), 
  (913947300,107024178483154,1), (919851035,77456808544172,0), (924443735,104644048248797,1), (926704800,111573582717529,0), (927505535,38695884467297,0), (936910800,115213106105029,1), 
  (949668300,119762510339404,0), (950688900,94904565602779,0), (955281600,46098556976404,1), (964467000,74596025100529,0), (967479035,116521026236672,1), (969009935,83546944345922,0), 
  (969059700,25790016474154,0), (972631800,1841952584404,1), (977224500,79145429334904,1), (982837800,5481475971904,1), (987210635,13801544496797,0), (988741535,106936947982922,0), 
  (995595300,10030880206279,1), (1002689735,114774055010672,1), (1005801300,13670403593779,1), (1010174135,23628257643047,0), (1013966100,67025816454529,1), (1019579400,119471348468404,0), 
  (1042542900,1550790713404,1), (1051728300,30048258837529,1), (1056271235,95666557226297,1), (1066817435,64682081454047,0), (1071580235,18144709072547,1), (1072941035,58895239267922,1), 
  (1073111135,111280112558672,1), (1088250035,107482876491047,0), (1097655300,46426114081279,0), (1110412800,50975518315654,0), (1124190900,30666977813404,1), (1126692635,92172614774297,1), 
  (1134347135,53411690697422,0), (1135878035,20437608806672,0), (1137969000,10358437311154,0), (1140470735,47624848511297,1), (1143362435,55401296815922,1), (1143582300,62803969325029,0), 
  (1156339800,67353373559404,1), (1160932500,18547364933029,0), (1161953100,119798905573279,1), (1166545800,70992896946904,0), (1170918635,92415249666797,1), (1206859500,34925220176779,0), 
  (1210892135,44130906059297,0), (1212423035,11156824168547,1), (1216044900,63422688300904,0), (1217015735,38344063873172,1), (1224500135,73307751882422,1), (1229823000,43114147798654,1), 
  (1232324735,86931701096297,0), (1233685535,1572745914797,0), (1233855635,53957619205547,0), (1241340035,88921307214797,1), (1247463635,83134465028672,1), (1266564600,30994534918279,1), 
  (1276770600,34634058305779,0), (1281313535,40636963607297,1), (1285956000,63131526429904,1), (1287437135,34850121421172,1), (1288968035,1876039530422,0), (1294921535,69813809430422,0), 
  (1295091635,122198682721172,1), (1296452435,36839727539672,1), (1296622535,89224600830422,1), (1301215235,116411840535047,0), (1308699635,25266043167422,0), (1310230535,118401446653547,0), 
  (1311761435,85427364762797,1), (1318104900,99817922175904,1), (1321677000,75869858286154,0), (1331883000,79509381673654,0), (1340047800,6755309157529,0), (1344640500,84058785908029,1), 
  (1364031900,116195777419654,1), (1367604000,92247713529904,0), (1371466535,60533024792297,1), (1377760235,107131055896922,1), (1381382100,71939173027654,0), (1385244635,15985258529297,0), 
  (1385974800,23133164401279,1), (1390567500,100436641151779,0), (1391588100,75578696415154,0), (1394430035,70359737938547,1), (1402084535,31598813861672,0), (1406677235,58786053566297,1), 
  (1408208135,25811971675547,1), (1437515100,91956551658904,1), (1445679900,19202479142779,1), (1448181635,103637113444922,1), (1455836135,64876189368047,0), (1457196935,105626719563422,1), 
  (1464851435,66865795486547,0), (1469444135,94053035191172,0), (1472505935,28104871409672,0), (1482421500,7082866262404,1), (1483442100,108334406902654,0), (1500792300,64077802510654,0), 
  (1504824935,18581451879047,0), (1510948535,12794609692922,1), (1533741935,96345934925297,0), (1533961800,75906253520029,1), (1542126600,3152181003904,1), (1549050935,18824086771547,0), 
  (1552332600,6791704391404,0), (1555174535,13037244585422,1), (1562829035,100385805885422,0), (1569682800,88644585376279,0), (1581369935,9300667240922,0), (1589074200,120781576887904,1), 
  (1592646300,96833512998154,1), (1595148035,90862386354797,1), (1602632435,125826074364047,0), (1607445000,51667027759279,1), (1610457035,13340538201047,0), (1611987935,106475941687172,0), 
  (1616580635,7553696014922,1), (1617941435,48304226210297,0), (1618111535,100689099501047,0), (1630408500,59855955381154,0), (1633250435,96891863433422,1), (1644186600,39547414878904,0), 
  (1653372000,68044883003029,0), (1656944100,44096819113279,0), (1661536800,121400295863779,1), (1666129500,72594287237404,0), (1667100335,54394362012047,0), (1694486435,39023441572172,1), 
  (1694706300,7119261496279,0), (1700610035,33236599386047,1), (1715919035,81824236609172,0), (1717669800,15308189118154,0), (1753390800,28046520974404,1), (1763376935,68503581010922,1), 
  (1763547035,120888454301672,0), (1768189500,108989521112404,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 97711540301267, [
  (4542935,113600464253131,0), (9135635,39572558551381,0), (19561500,18673224069392,1), (38272500,102078968366267,1), (41284535,25815160146631,1), (42525000,46515577983767,0), 
  (45927000,27286762753142,1), (57834000,23040652134392,1), (68890500,55129116667517,0), (73143000,125675211661892,0), (76545000,106446396431267,0), (80797500,50883006048767,1), 
  (82618835,116220921092131,0), (91804235,94274595065506,0), (96106500,27408080199392,0), (99508500,8179264968767,1), (107163000,59496544732517,1), (112216235,59517146714881,0), 
  (114817500,110813824496267,0), (116808935,111598726390006,1), (119070000,55250434113767,1), (122472000,36021618883142,0), (134379000,31775508264392,1), (149688000,8300582415017,1), 
  (151509335,14678218580881,1), (153550535,23813422283506,1), (181106735,84083929580506,1), (204070235,92272857202381,1), (217848335,122408110850881,0), (220399835,39245001446506,0), 
  (234177935,69380255095006,1), (243363335,47433929068381,0), (256851000,96195072223142,1), (268368035,64758060392881,1), (275512235,33676530663631,1), (275562000,53491331143142,1), 
  (314295035,81135915636631,0), (321489000,109176038971892,1), (326031935,102135965582506,1), (329143500,34383833358767,0), (341851235,15296937556756,0), (358180835,88378567177756,0), 
  (362773535,14350661476006,0), (364014000,57980076654392,0), (364814735,23485865178631,0), (367416000,38751261423767,0), (371668500,109297356418142,0), (371958935,118513820826256,1), 
  (379323000,34505150805017,1), (382725000,15276335574392,1), (387778235,31674792800506,1), (392370935,83756372475631,0), (398034000,117910895101892,0), (402286500,62347504719392,0), 
  (404107835,104756422421506,0), (409941000,113664784483142,0), (410741735,39863720422381,0), (413293235,82810096394881,1), (428652000,70961043403142,1), (429112535,122080553746006,1), 
  (440559000,66714932784392,1), (443961000,47486117553767,1), (455868000,43240006935017,0), (477591035,55295299585381,0), (486776435,33348973558756,1), (501795000,98924714763767,0), 
  (525559235,80808358531756,0), (539337335,110943612180256,0), (540067500,103292142828767,1), (553115435,14969380451881,0), (564852335,35969430397756,0), (571486235,97186213775506,0), 
  (576078935,23158308073756,0), (578630435,66104684046256,0), (592408535,96239937694756,1), (597051000,64955829813767,0), (612360000,41480903964392,1), (622005935,39536163317506,0), 
  (629150135,8454633588256,1), (631191335,17589837290881,1), (631921500,88552073109392,0), (644969435,47725090939381,0), (650632500,45848332029392,1), (662539500,41602221410642,1), 
  (665941500,22373406180017,0), (670484435,98860394533756,0), (681250500,125007965707517,0), (681711035,86049272209756,0), (684262535,2886162805381,0), (719523000,3265908395642,0), 
  (723775500,73812003390017,1), (734832000,105900467923142,0), (736823435,80480801426881,0), (739084500,50337077540642,0), (742486500,31108262310017,0), (750141000,82425542073767,1), 
  (753153035,27452945671006,1), (755194235,36588149373631,0), (759786935,88669729048756,0), (762048000,78179431455017,0), (765450000,58950616224392,1), (777357000,54704505605642,1), 
  (780759000,35475690375017,1), (782750435,96858656670631,0), (789894635,65777126941381,0), (794487335,117858706616506,0), (796528535,884424942256,0), (799080035,43830800914756,0), 
  (800320500,82546859520017,1), (801121235,52966004617381,0), (805713935,105047584292506,0), (811377000,114635324053142,0), (812858135,73966054563256,1), (815629500,59071933670642,1), 
  (823284000,110389213434392,0), (826636235,104101308211756,0), (831228935,30073402510006,1), (845007035,60208656158506,0), (846247500,12122081971892,1), (853902000,63439361735642,1), 
  (860826335,99479113509631,0), (861556500,114756641499392,0), (884520000,16489510036892,1), (886341335,24504931727131,1), (895526735,2558605700506,0), (897567935,11693809403131,1), 
  (913897535,84775439024131,1), (915938735,93910642726756,0), (918490235,10747533322381,0), (933849000,52945402635017,1), (941453735,18936460944256,0), (955231835,49071714592756,1), 
  (957273035,58206918295381,0), (959824535,101153294267881,0), (969009935,79206968241256,1), (973602635,5179062539506,0), (984829235,118477425592381,1), (987380735,35314316188006,0), 
  (1007792735,556867837381,1), (1010344235,43503243809881,0), (1010394000,61680258765017,0), (1024122335,73638497458381,1), (1025703000,38205332915642,1), (1033357500,89522612679392,0), 
  (1037610000,33959222296892,1), (1047085835,81827425080256,0), (1052919000,10484296447517,1), (1056271235,59881099053631,0), (1072090535,99151556404756,0), (1076683235,25123650703006,1), 
  (1079284500,19097835131267,1), (1081275935,77205230378131,1), (1083537000,89643930125642,0), (1086939000,70415114895017,0), (1094593500,121732394658767,1), (1102198235,76258954297381,0), 
  (1114155000,42694078426892,1), (1132866000,126099822723767,0), (1144773000,121853712105017,0), (1148125235,92636809541131,1), (1166496035,48744157487881,0), (1167736500,23586580642517,0), 
  (1168537235,57879361190506,0), (1171088735,100825737163006,1), (1171138500,4357765411892,0), (1175391000,74903860406267,0), (1178793000,55675045175642,0), (1194102000,32200119326267,1), 
  (1198354500,102746214320642,1), (1201756500,83517399090017,0), (1206009000,27954008707517,1), (1221318000,4479082858142,1), (1237427735,82446144056131,0), (1242020435,8418238354381,1), 
  (1259590500,8846510923142,1), (1267245000,60163790686892,0), (1274169335,120770325326506,1), (1278762035,46742419624756,1), (1281313535,89688795597256,0), (1290498935,67742469570631,1), 
  (1293610500,68777329370642,1), (1308919500,45302403521267,1), (1322647835,53985071165881,1), (1324228500,21827477671892,1), (1329281735,115201854543631,1), (1336425935,84120324814381,1), 
  (1343059835,19227622815256,0), (1352245235,123390782165506,0), (1354846500,100987111350017,0), (1356837935,49362876463756,0), (1368574835,70362926409631,1), (1377810000,2719979887517,1), 
  (1396131035,4523948329756,1), (1402764935,65740731707506,0), (1408428000,81879613565642,0), (1416082500,7087407952517,1), (1425728435,73929659329381,0), (1435644000,54158577097517,1), 
  (1442058035,20901803573506,0), (1454355000,11454836017517,1), (1466262000,7208725398767,0), (1487985035,37279658817256,1), (1492627500,15822264082517,1), (1496880000,86368359076892,1), 
  (1500282000,67139543846267,1), (1504534500,11576153463767,1), (1515591000,43664617996892,0), (1527498000,39418507378142,0), (1538504735,105739093736131,1), (1540545935,114874297438756,0), 
  (1542807000,15943581528767,1), (1556875535,61846441682881,0), (1561518000,99349325825642,1), (1565770500,43785935443142,0), (1581079500,20311009593767,1), (1586472935,5142667305631,0), 
  (1588734000,71628289357517,1), (1593617135,100170622953256,1), (1596388500,122945569121267,1), (1600251035,35277920954131,0), (1607445000,28924548277517,1), (1611987935,56277970900006,1), 
  (1627006500,75995717422517,0), (1634951435,64466898521881,0), (1646178035,51655776197881,0), (1648729535,94602152170381,1), (1657914935,72655826143756,0), (1664548835,7763124144631,0), 
  (1676335500,112451610020642,1), (1699249235,36952101712381,0), (1699299000,14184478558142,1), (1701290435,46087305415006,0), (1714608000,116819038085642,0), (1722212735,45141029334256,1), 
  (1722262500,42026832472517,1), (1729917000,93344112236267,1), (1737571500,18551906623142,1), (1747217435,62465160658756,1), (1768189500,97711540301267,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 595511102461076, [
  (4542935,1226667202657843,1), (10666535,1373303599940218,0), (24834600,1113585124927076,1), (27556200,2110135155403076,0), (34020000,189218974969826,0), (36741600,1185769005445826,0), 
  (53531735,255897129509968,1), (58174200,458155489816826,1), (86070600,2097348296568326,1), (88792200,950037075637451,0), (95256000,1172982146611076,1), (96056735,1155102041114968,1), 
  (108644135,1575624705051343,1), (125874000,1664863732431701,0), (147306600,937250216802701,0), (148107335,1329580792311718,0), (153090000,911057780157326,0), (154230935,1476217189594093,1), 
  (171460800,1206186731649701,0), (199357200,701518286994326,0), (202078800,1698068317470326,0), (214326000,1894820951798576,0), (220789800,2117766022772201,0), (228054335,1219242574947343,0), 
  (229975200,1193399872814951,1), (244944000,242841286212326,1), (269778600,760915308678326,0), (270579335,2118447486552343,1), (288950135,414495426992593,0), (289290335,541745296364218,1), 
  (292352135,1686994120708843,1), (310722935,2126903312555968,1), (350526335,2008109269187968,1), (356309735,2027495797098718,0), (417545735,1349998518515593,0), (433194935,771908755389718,1), 
  (435115800,1273214620702826,0), (465393600,1640527452713951,1), (469596335,1524477269712343,0), (476060135,1798363536366343,0), (486826200,912913937084951,1), (494430935,94411476806593,0), 
  (496011600,2132409038534576,0), (515523335,1552319623626718,1), (517444200,1404795522905576,0), (526629600,480429372948326,0), (528110735,1972842287563093,1), (537296135,1120866257783218,1), 
  (569494800,1169063593097201,0), (592068335,169482712546093,1), (610439135,609391904393218,0), (628809935,1049301096240343,1), (630730800,8965513331576,1), (642978000,205718147659826,0), 
  (652163400,1425213249109451,1), (667812600,723792170125826,1), (690045935,371803817657218,1), (717602135,2103598231131343,1), (731770200,560244120836201,0), (738234000,783189191809826,0), 
  (768852000,1275070777630451,1), (774635400,1248878340985076,1), (786882600,1445630975313326,0), (790284600,547457262001451,0), (820902600,1039338847822076,1), (842335200,311725332193076,1), 
  (845056800,1308275362669076,0), (857304000,1505027996997326,0), (860706000,606854283685451,1), (871032335,1609035529748593,1), (873753935,483173233314718,1), (887922000,1996909582817951,0), 
  (895526735,51719867471218,1), (909354600,1269296067188951,1), (910835735,1490241486380593,1), (925003800,567874988205326,0), (934989935,1949537206138468,1), (953360735,245585146578718,0), 
  (999627935,400677369864718,0), (1001208600,601079573243951,0), (1011534935,566700295057843,0), (1014596735,1711949119402468,1), (1017998735,840586561711843,1), (1026043200,1119153595709951,0), 
  (1039091135,154633457125093,0), (1051678535,575156121061468,0), (1072770935,2033064267881593,1), (1115976335,1042907666822968,0), (1160422200,1015002568104326,1), (1192521335,1803932007149218,1), 
  (1195242935,678069710715343,0), (1217015735,246616344871843,1), (1253757335,1126434728566093,0), (1272128135,1566343920413218,0), (1274849735,440481623979343,1), (1278251735,1712980317695593,1), 
  (1289358000,1061612730953576,1), (1290498935,2006253112260343,1), (1295141400,1035420294308201,1), (1296622535,9028258135843,0), (1299684335,1154277082480468,1), (1311591335,1320300007673593,0), 
  (1313512200,1330549245800576,1), (1314993335,448937449982968,0), (1319976000,1553494316774201,0), (1344130200,1822430831621201,1), (1372026600,1317762386965826,0), (1381212000,393396237008576,0), 
  (1394600135,211349363246968,0), (1417613400,859085386183826,1), (1433262600,157664307200201,1), (1434063335,2109166701914218,0), (1440186935,111941847789718,0), (1481911200,820106090703701,0), 
  (1491096600,2039601192153326,0), (1500282000,1115235042196076,0), (1503684000,217061328884201,0), (1552332600,879503112387701,1), (1553813735,1880034441181843,0), (1556535335,754172144747968,1), 
  (1559937335,2026670838464218,0), (1561518000,2098998213837326,1), (1610847000,866716253552951,1), (1613568600,1863266284028951,0), (1622754000,938900134071701,1), (1633080335,1515196485074218,1), 
  (1635001200,1135652768399951,0), (1644186600,211286618442701,1), (1654512935,956493249859093,1), (1669021200,729360640908701,1), (1696237200,2119415940041201,1), (1697378135,1982948030835718,1), 
  (1699639200,1221242226729326,0), (1703501735,2129584428118093,1), (1719150935,1551494664992218,1), (1733319000,690381345428576,1), (1762016135,434088194561968,1), (1780386935,873997386409093,0), 
  (1801479335,188044281822343,0), (1814066735,608566945758718,1), (1823252135,1900452167385718,1), (1859993735,636409299673093,0), (1878024335,949068622148593,0), (1896395135,1388977813995718,1), 
  (1899456935,390365386933468,0), (1914765935,1828887005842843,1), (1938119400,645627339506951,0), (1939260335,271571343565468,0), (1953768600,2088067511930201,1), (1982465735,1425275993913718,1), 
  (2016145535,1159845553263343,0), (2018867135,33983256829468,1), (2037237935,473892448676593,1), (2060591400,469292431382576,0), (2072838600,666045065710826,0), (2076240600,1911732603805826,0), 
  (2106858600,259752938219576,0), (2124889200,430313135902451,1), (2128291200,1676000673997451,0), (2149723800,948387158368451,1), (2159709935,1262759142917218,0), (2176939800,194581206094076,1), 
  (2181482735,831305777073718,1), (2184204335,1849304732046718,1), (2220945935,585261864334093,0), (2223207000,2128902964337951,1), (2229330600,83418030095201,0), (2236595135,7172101208218,1), 
  (2238175800,1178344377735326,0), (2239316735,1025171056181218,1), (2242718735,153808498490593,0), (2245440335,1171807453463593,0), (2259948600,575299615915826,0), (2261089535,593717690337718,1), 
  (2265732000,549107179270451,0), (2277979200,745859813598701,0), (2279460335,1033626882184843,0), (2285583935,1180263279467218,1), (2303954735,1620172471314343,0), (2325047135,934219366727593,1), 
  (2330029800,510127883790326,0), (2336493600,733072954763951,1), (2342617200,831449271928076,0), (2345679000,1952568056213576,0), (2359067135,796038795448843,1), (2364049800,103835756299076,1), 
  (2376297000,300588390627326,0), (2397729600,1716836126405201,1), (2398530335,549994882709218,1), (2401932335,1822493576425468,0), (2468151000,1776233148089201,0), (2521002335,1338861576949843,1), 
  (2524404335,467499019259218,0), (2542775135,907408211106343,1), (2558084135,202068578608843,0), (2560805735,1220067533581843,0), (2585640335,1933862992082968,1), (2597547335,2099885917276093,1), 
  (2606732735,1247909887496218,0), (2680556135,990935272849468,1), (2715816600,276252110909576,0), (2723421335,2017390053826093,0), (2737249200,1692499846687451,0), (2746434600,768133696730201,0), 
  (2771269200,1286207719196201,1), (2777052600,1260015282550826,0), (2792701800,558594203567201,1), (2839769735,515759099377468,0), (2842491335,1533758054350468,1), (2853937800,1542357375208451,0), 
  (2866185000,1739110009536701,0), (2879232935,269715186637843,1), (2881153800,788551422934076,1), (2896803000,87130343950451,1), (2897943935,836874247856593,1), (2899524600,1083680374426451,1), 
  (2903727335,856260775767343,0), (2907129335,2128759469483593,1), (2908710000,159314224469201,1), (2920957200,356066858797451,0), (2928221735,1442806364896843,1), (2954977200,2093635982713076,1), 
  (2973007800,120334928989076,1), (2979471600,343279999962701,0), (2982193200,1339830030438701,0), (2988657000,1562775101412326,1), (3005106935,187219323187843,1), (3007027800,1857904052904701,1), 
  (3019275000,2054656687232951,1), (3040707600,1327043171603951,0), (3064861800,1595979686450951,0), (3095479800,2087861272271576,1), (3100022735,1388152855361218,1), (3109208135,536176825581343,1), 
  (3123376200,1583192827616201,0), (3124176935,1847448575119093,0), (3127578935,976086017428468,0), (3145949735,1415995209275593,0), (3161258735,710655576778093,1), (3163179600,1150708263479576,1), 
  (3185412935,1169951296535968,0), (3214890000,790407579861701,1), (3250050935,1764952711669093,0), (3265019735,932363209799968,0), (3302101535,1939431462865843,1), (3307084200,246759839726201,0), 
  (3326595935,382115800588468,1), (3369120935,1281320712193468,0), (3380227200,1302706891886201,0), (3387831935,1848479773412218,0), (3429216000,2089717429199201,0), (3442944335,1024346097546718,0), 
  (3445665935,2042345052519718,1), (3459834000,437737763612951,0), (3462895800,1558856547898451,1), (3481266600,1853985499390826,0), (3506901935,1364847773936593,0), (3509163000,1349317054735451,0), 
  (3524131800,398758468132826,0), (3536379000,595511102461076,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (4542935,1654827078817868,0), (43665935,1926032229909743,1), (59655335,2111441683013618,0), (62036735,1363616680839368,0), (68160335,1890765248284868,0), (71902535,1021877566497743,1), 
  (84149735,2076174701388743,1), (120891335,951343603247993,1), (123272735,203518601073743,0), (141643535,1784964303410243,1), (157632935,1970373756514118,1), (166137935,1749697321785368,0), 
  (206621735,1899839793264368,1), (212745335,283127109302993,1), (218868935,810275676748493,1), (224992535,1337424244193993,1), (249486935,1302157262569118,1), (282486335,1046213846215493,1), 
  (286228535,177326164428368,1), (298475735,1231623299319368,1), (325351535,448531315520243,0), (647520935,1265034124016618,1), (656025935,1044357689287868,1), (705014735,973823726038118,1), 
  (714880535,632084611696493,1), (754003535,903289762788368,1), (763869335,561550648446743,1), (766250735,1957586897679368,0), (772374335,340874213717993,1), (778497935,868022781163493,0), 
  (784621535,1395171348608993,1), (788363735,526283666821868,1), (809115935,1359904366984118,0), (849599735,1510046838463118,1), (855723335,2037195405908618,1), (861846935,420482721947243,0), 
  (867970535,947631289392743,0), (888722735,1781251989554993,0), (892464935,912364307767868,0), (900969935,691687873039118,1), (910835735,349948758697493,1), (941453735,841830344518118,0), 
  (947577335,1368978911963618,1), (978195335,1860860497784243,0), (1286756735,1744128851002493,1), (1299003935,654564734486618,0), (1327240535,1894271322481493,1), (1329621935,1146446320307243,1), 
  (1345611335,1331855773411118,1), (1347992735,584030771236868,0), (1363982135,769440224340743,1), (1370105735,1296588791786243,1), (1396981535,513496807987118,0), (1406847335,171757693645493,0), 
  (1409228735,1567793942878118,1), (1421475935,478229826362243,0), (1452093935,970111412182868,1), (1486454135,593105316216368,0), (1504824935,30689767145993,1), (1510948535,557838334591493,0), 
  (1531700735,1391459034753743,0), (1566060935,1014452938787243,1), (1572184535,1541601506232743,0), (1580689535,1320925071503993,0), (1590555335,979185957162368,1), (1621173335,1471067542982993,1), 
  (1627296935,1998216110428493,0), (1929734735,1354335896201243,1), (1941981935,264771779685368,1), (1970218535,1504478367680243,0), (1988589335,942062818609868,1), (1997094335,721386383881118,0), 
  (2003217935,1248534951326618,0), (2006960135,379647269539493,1), (2013083735,906795836984993,1), (2043701735,1398677422805618,0), (2049825335,1925825990251118,0), (2052206735,1178000988076868,0), 
  (2064453935,88436871560993,1), (2074319735,1890559008626243,0), (2082824735,1669882573897493,1), (2095071935,580318457381618,1), (2129432135,203312361415118,0), (2153926535,168045379790243,0), 
  (2184544535,659926965610868,0), (2196791735,1714224100501868,1), (2211420335,2020696233218618,0), (2215162535,1151808551431493,1), (2223667535,931132116702743,1), (2254285535,1423013702523368,0), 
  (2264151335,1081274588181743,1), (2270274935,1608423155627243,0), (2613196535,1114685412878993,0), (2633948735,1948306113041243,1), (2640072335,331593429079868,0), (2643814535,1606566998699618,0), 
  (2649938135,2133715566145118,0), (2682937535,1877772149791493,0), (2695184735,788208033275618,1), (2701308335,1315356600721118,1), (2707431935,1842505168166618,0), (2738049935,190525502580368,1), 
  (2772410135,1957380658020743,0), (2778533735,340667974059368,1), (2829903935,1666170260042243,1), (2854398335,1630903278417368,1), (2858140535,762015596630243,1), (2870387735,1816312731521243,1), 
  (2897263535,1033220747722118,1), (2913252935,1218630200825993,1), (3215690735,574749986598743,1), (3219432935,1849723556218493,1), (3258555935,2120928707310368,1), (3286792535,1216774043898368,1), 
  (3289173935,468949041724118,1), (3299039735,127209927382493,1), (3325915535,1487979194990243,0), (3329657735,619091513203118,0), (3338162735,398415078474368,0), (3350409935,1452712213365368,0), 
  (3360275735,1110973099023743,1), (3368780735,890296664294993,1), (3433758935,1005172154149118,1), (3439882535,1532320721594618,1), (3464376935,1497053739969743,1), (3470500535,2024202307415243,0), 
  (3472881935,1276377305240993,1), (3491252735,713961756170618,0), (3509623535,151546207100243,1), (3521870735,1205843341991243,1), (3536379000,1,1)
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

private def list22_0 : List ℕ := [1402, 13477, 18412, 19147, 21037, 22192, 25972, 37312, 38047, 43717, 48652, 51277, 63772, 65662, 67552, 69442, 77002, 87187, 88342, 92122, 100417, 199852, 202477, 217597, 220642, 232717, 235762, 236497, 238387, 240277, 242167, 243322, 249727, 262222, 264112, 266002, 267892, 274297, 275452, 278077]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,0,43),(14,0,4),(4,0,5),(12,0,3),(16,0,1),(11,0,4),(5,0,5),(6,0,8),(7,0,4),(8,0,2),(17,0,2),(18,0,1),(9,0,6),(10,0,6),(13,0,1),(15,0,3),(19,0,1),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,2,3),(3,37,38),(14,166,45),(4,22,69),(12,43,57),(16,190,194),(11,236,6),(5,257,57),(6,234,30),(7,212,235),(8,22,38),(17,7,16),(18,169,174),(9,150,200),(10,104,160),(13,185,192),(15,108,198),(19,123,129),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,66,4),(14,109,12),(4,142,10),(12,38,56),(16,85,97),(11,211,250),(5,91,165),(6,19,100),(7,86,106),(8,205,229),(17,93,104),(18,92,106),(9,145,219),(10,224,56),(13,226,239),(15,8,117),(19,162,168),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,6,5),(3,58,25),(14,24,110),(4,72,132),(12,123,146),(16,142,150),(11,46,94),(5,204,24),(6,151,236),(7,246,19),(8,97,124),(17,216,225),(18,120,128),(9,114,190),(10,93,179),(13,104,118),(15,33,149),(19,182,189),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,40,43),(14,37,134),(4,147,26),(12,77,103),(16,200,216),(11,68,122),(5,179,13),(6,128,210),(7,89,112),(8,120,146),(17,95,107),(18,24,29),(9,184,27),(10,12,94),(13,79,94),(15,91,218),(19,23,29),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,33,43),(14,138,54),(4,116,187),(12,159,182),(16,220,230),(11,256,51),(5,60,145),(6,226,63),(7,16,48),(8,5,33),(17,159,171),(18,155,161),(9,36,130),(10,60,151),(13,163,175),(15,115,9),(19,114,119),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,71,12),(14,161,94),(4,84,161),(12,69,100),(16,101,113),(11,43,103),(5,19,127),(6,165,24),(7,198,240),(8,50,90),(17,220,237),(18,200,209),(9,179,38),(10,135,242),(13,107,129),(15,239,146),(19,63,70),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,39,57),(14,56,41),(4,180,107),(12,26,65),(16,244,13),(11,176,13),(5,159,75),(6,15,166),(7,9,56),(8,189,240),(17,108,134),(18,101,124),(9,115,21),(10,124,28),(13,174,200),(15,77,58),(19,169,185),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,35,4),(14,151,143),(4,103,31),(12,105,155),(16,42,58),(11,24,109),(5,17,175),(6,147,50),(7,163,215),(8,76,129),(17,229,249),(18,123,139),(9,90,2),(10,240,152),(13,62,90),(15,97,87),(19,188,192),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,16,21),(3,55,64),(14,7,23),(4,144,95),(12,193,36),(16,243,15),(11,91,185),(5,222,141),(6,72,258),(7,190,6),(8,144,201),(17,174,205),(18,69,88),(9,61,237),(10,231,166),(13,218,6),(15,26,40),(19,235,244),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,4,15),(3,13,32),(14,135,169),(4,81,45),(12,183,34),(16,132,155),(11,63,172),(5,62,6),(6,115,64),(7,58,130),(8,82,147),(17,33,50),(18,11,31),(9,54,11),(10,111,64),(13,10,44),(15,165,217),(19,17,32),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,14,9),(3,60,72),(14,61,105),(4,85,59),(12,22,76),(16,5,29),(11,175,47),(5,140,109),(6,218,177),(7,64,133),(8,235,57),(17,35,54),(18,175,197),(9,94,62),(10,143,105),(13,102,141),(15,253,64),(19,136,145),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,22,43),(14,51,159),(4,138,148),(12,52,125),(16,157,181),(11,248,145),(5,162,181),(6,159,169),(7,49,137),(8,14,107),(17,250,20),(18,207,234),(9,127,144),(10,178,193),(13,24,65),(15,112,15),(19,74,88),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,16,21),(3,3,64),(14,68,2),(4,32,52),(12,9,82),(16,223,4),(11,18,168),(5,146,168),(6,134,156),(7,143,232),(8,36,130),(17,138,169),(18,112,142),(9,196,222),(10,86,115),(13,244,38),(15,180,83),(19,181,194),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,59,12),(14,79,18),(4,111,131),(12,170,44),(16,37,64),(11,37,191),(5,131,156),(6,110,138),(7,236,81),(8,59,152),(17,38,71),(18,17,39),(9,25,56),(10,8,36),(13,206,14),(15,235,150),(19,22,36),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,4,15),(3,41,32),(14,88,39),(4,195,25),(12,131,211),(16,105,135),(11,60,226),(5,115,148),(6,87,119),(7,78,167),(8,87,177),(17,201,235),(18,165,193),(9,95,133),(10,171,208),(13,173,231),(15,44,220),(19,127,142),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,2,3),(3,46,38),(14,144,126),(4,125,179),(12,167,49),(16,120,149),(11,151,76),(5,42,111),(6,237,42),(7,194,52),(8,173,31),(17,45,78),(18,22,48),(9,138,198),(10,74,146),(13,66,117),(15,23,249),(19,26,42),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,29,12),(14,119,148),(4,66,143),(12,42,141),(16,246,35),(11,105,53),(5,61,163),(6,239,94),(7,72,186),(8,172,44),(17,149,204),(18,33,68),(9,218,77),(10,20,129),(13,51,105),(15,73,109),(19,37,58),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,19,12),(14,36,71),(4,28,117),(12,119,12),(16,9,46),(11,34,241),(5,194,49),(6,80,192),(7,3,125),(8,65,184),(17,215,1),(18,170,202),(9,70,178),(10,67,182),(13,139,190),(15,104,154),(19,131,150),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,56,49),(14,65,113),(4,191,93),(12,37,139),(16,138,174),(11,84,41),(5,150,29),(6,23,157),(7,178,63),(8,117,237),(17,11,49),(18,213,14),(9,211,93),(10,142,25),(13,83,144),(15,223,45),(19,80,101),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,54,4),(14,28,114),(4,53,173),(12,161,64),(16,195,251),(11,11,247),(5,189,97),(6,51,217),(7,213,104),(8,93,226),(17,221,15),(18,81,133),(9,228,142),(10,174,83),(13,93,150),(15,219,94),(19,246,12),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,34,18),(14,64,49),(4,126,186),(12,94,116),(16,119,198),(11,120,73),(5,137,219),(6,73,144),(7,200,227),(8,178,203),(17,124,234),(18,38,135),(9,86,157),(10,21,91),(13,147,42),(15,211,189),(19,54,98),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,10,57),(14,170,172),(4,130,202),(12,142,166),(16,233,70),(11,237,189),(5,234,64),(6,171,9),(7,204,238),(8,95,123),(17,129,239),(18,206,52),(9,128,212),(10,57,138),(13,3,140),(15,35,37),(19,166,212),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,14,9),(3,20,72),(14,87,160),(4,200,115),(12,10,50),(16,7,108),(11,164,160),(5,83,240),(6,222,117),(7,195,247),(8,23,74),(17,85,203),(18,166,18),(9,204,103),(10,122,19),(13,21,158),(15,238,81),(19,224,16),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,65,18),(14,19,101),(4,50,167),(12,45,88),(16,78,178),(11,115,124),(5,201,105),(6,35,196),(7,218,24),(8,183,238),(17,41,145),(18,196,43),(9,129,37),(10,76,238),(13,81,229),(15,78,195),(19,158,208),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,29,12),(14,11,148),(4,66,38),(12,83,141),(16,30,134),(11,93,127),(5,198,151),(6,14,231),(7,179,10),(8,206,28),(17,56,161),(18,119,220),(9,34,1),(10,190,147),(13,34,181),(15,190,123),(19,20,78),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,4,15),(3,1,32),(14,123,89),(4,110,87),(12,118,177),(16,110,209),(11,40,85),(5,51,22),(6,90,57),(7,206,35),(8,127,194),(17,9,103),(18,154,13),(9,205,175),(10,148,120),(13,97,7),(15,32,244),(19,213,13),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,68,49),(14,35,8),(4,34,8),(12,205,60),(16,159,22),(11,139,174),(5,155,130),(6,213,186),(7,122,193),(8,9,85),(17,92,224),(18,171,28),(9,176,155),(10,15,239),(13,214,135),(15,54,19),(19,230,28),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,14,9),(3,48,72),(14,46,32),(4,112,100),(12,165,21),(16,224,80),(11,158,208),(5,136,123),(6,185,167),(7,210,43),(8,27,111),(17,12,106),(18,66,177),(9,13,235),(10,183,165),(13,183,101),(15,107,88),(19,76,132),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,34,18),(14,64,49),(4,197,186),(12,120,188),(16,38,148),(11,177,238),(5,122,112),(6,163,154),(7,55,135),(8,53,134),(17,158,23),(18,214,73),(9,72,66),(10,92,82),(13,155,80),(15,163,152),(19,184,236),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,2,3),(3,16,38),(14,75,73),(4,80,78),(12,75,150),(16,109,212),(11,207,5),(5,103,101),(6,140,136),(7,147,230),(8,78,156),(17,59,173),(18,122,225),(9,148,147),(10,10,9),(13,134,54),(15,231,222),(19,25,82),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,2,3),(3,6,38),(14,174,177),(4,46,49),(12,158,19),(16,123,229),(11,136,186),(5,241,243),(6,241,246),(7,83,160),(8,212,47),(17,99,233),(18,4,116),(9,3,8),(10,55,59),(13,222,143),(15,5,12),(19,115,177),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,22,43),(14,127,159),(4,12,40),(12,111,194),(16,122,232),(11,39,119),(5,32,66),(6,31,65),(7,18,109),(8,163,13),(17,162,36),(18,215,78),(9,180,215),(10,168,198),(13,19,177),(15,207,251),(19,187,241),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,53,18),(14,117,26),(4,73,135),(12,148,31),(16,25,141),(11,108,216),(5,53,133),(6,233,58),(7,7,113),(8,195,56),(17,115,253),(18,9,129),(9,220,55),(10,203,32),(13,171,108),(15,74,201),(19,118,190),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,2,3),(3,37,38),(14,133,45),(4,149,29),(12,101,199),(16,83,201),(11,133,240),(5,37,125),(6,200,38),(7,97,205),(8,217,86),(17,27,143),(18,158,30),(9,42,131),(10,116,205),(13,146,87),(15,130,16),(19,223,31),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,21,57),(14,145,70),(4,42,114),(12,59,157),(16,151,28),(11,154,10),(5,15,116),(6,176,20),(7,184,54),(8,242,112),(17,177,47),(18,59,180),(9,110,207),(10,31,125),(13,123,59),(15,187,84),(19,68,135),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,2,4),(14,158,86),(4,120,3),(12,17,112),(16,217,87),(11,171,35),(5,256,107),(6,150,3),(7,31,148),(8,16,135),(17,75,209),(18,203,75),(9,181,40),(10,196,49),(13,96,31),(15,252,151),(19,176,238),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,19,12),(14,107,71),(4,90,198),(12,184,80),(16,213,90),(11,89,219),(5,50,185),(6,202,89),(7,217,98),(8,216,100),(17,128,13),(18,176,51),(9,124,16),(10,58,189),(13,133,71),(15,185,135),(19,240,44),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,8,12),(14,27,175),(4,60,155),(12,54,162),(16,228,107),(11,16,149),(5,177,70),(6,44,180),(7,151,29),(8,113,236),(17,190,58),(18,62,186),(9,229,108),(10,98,230),(13,221,157),(15,227,176),(19,72,138),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,56,49),(14,136,113),(4,61,171),(12,96,209),(16,99,225),(11,132,20),(5,11,157),(6,152,43),(7,155,38),(8,15,148),(17,192,61),(18,223,99),(9,22,165),(10,133,34),(13,75,18),(15,52,28),(19,191,248),(20,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [281122, 290572, 292462, 301912, 397147, 400927, 409642, 410377, 415312, 416047, 420982, 422872, 431167, 434212, 434947, 438727, 448177, 458782, 464452, 466342, 472747, 483352, 485242, 487867, 490912, 500362, 502252, 595597, 599377, 608092, 613762, 616387, 618277, 619432, 621322, 630772, 632662, 633397, 637177, 640222]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,2,3),(2,14,9),(3,30,72),(14,67,57),(4,105,36),(12,136,41),(16,171,51),(11,86,234),(5,126,36),(6,228,131),(7,173,66),(8,174,63),(17,135,19),(18,16,140),(9,187,101),(10,90,5),(13,137,82),(15,140,128),(19,124,193),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,6,5),(3,17,25),(14,131,163),(4,118,77),(12,130,46),(16,2,133),(11,195,111),(5,38,245),(6,97,39),(7,140,41),(8,42,191),(17,140,31),(18,19,148),(9,59,12),(10,167,118),(13,237,180),(15,177,228),(19,128,197),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,0,43),(14,142,4),(4,0,159),(12,87,3),(16,62,193),(11,221,142),(5,16,233),(6,71,21),(7,233,134),(8,68,215),(17,39,184),(18,167,42),(9,125,82),(10,79,38),(13,203,153),(15,234,46),(19,231,40),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,14,9),(3,60,72),(14,22,105),(4,19,14),(12,78,11),(16,144,34),(11,82,26),(5,182,174),(6,191,182),(7,191,107),(8,180,102),(17,52,196),(18,168,55),(9,238,234),(10,156,150),(13,63,23),(15,20,132),(19,232,48),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,16,21),(3,3,64),(14,31,2),(4,92,1),(12,110,152),(16,210,146),(11,49,215),(5,142,35),(6,40,178),(7,226,23),(8,223,20),(17,226,146),(18,201,137),(9,73,209),(10,1,134),(13,212,240),(15,118,80),(19,3,102),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,4,15),(3,41,32),(14,55,39),(4,63,181),(12,30,67),(16,95,32),(11,97,8),(5,113,10),(6,252,145),(7,158,208),(8,21,72),(17,24,213),(18,8,190),(9,221,120),(10,73,226),(13,151,176),(15,240,216),(19,211,52),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,2,3),(3,37,38),(14,21,45),(4,149,109),(12,145,199),(16,126,55),(11,118,52),(5,166,110),(6,244,173),(7,209,26),(8,3,66),(17,175,101),(18,235,179),(9,105,50),(10,33,219),(13,136,160),(15,259,34),(19,203,47),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,31,57),(14,116,147),(4,76,35),(12,25,73),(16,168,112),(11,212,148),(5,21,221),(6,116,55),(7,127,182),(8,138,198),(17,29,222),(18,10,194),(9,80,24),(10,153,87),(13,16,49),(15,27,59),(19,214,57),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,6,5),(3,58,25),(14,63,110),(4,2,170),(12,15,72),(16,60,8),(11,179,135),(5,118,81),(6,158,123),(7,244,60),(8,73,142),(17,122,70),(18,192,132),(9,74,35),(10,26,229),(13,52,85),(15,169,241),(19,255,94),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,51,43),(14,157,29),(4,124,98),(12,102,164),(16,124,57),(11,28,233),(5,228,192),(6,33,1),(7,152,223),(8,202,26),(17,243,172),(18,204,150),(9,51,18),(10,141,110),(13,166,202),(15,192,13),(19,9,112),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,8,12),(14,96,175),(4,60,47),(12,92,162),(16,17,197),(11,255,218),(5,68,47),(6,86,68),(7,17,96),(8,141,219),(17,79,30),(18,144,79),(9,43,30),(10,18,4),(13,197,2),(15,92,196),(19,55,151),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,4,15),(3,63,32),(14,111,14),(4,136,127),(12,53,121),(16,72,24),(11,25,242),(5,43,39),(6,56,47),(7,108,189),(8,161,246),(17,247,183),(18,40,230),(9,111,104),(10,184,176),(13,169,213),(15,143,10),(19,155,252),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,61,57),(14,78,16),(4,188,13),(12,175,48),(16,143,86),(11,209,187),(5,80,108),(6,88,113),(7,142,234),(8,140,230),(17,197,136),(18,162,107),(9,126,154),(10,211,232),(13,179,234),(15,142,61),(19,66,170),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,35,4),(14,5,143),(4,41,70),(12,4,86),(16,221,165),(11,156,150),(5,196,236),(6,153,193),(7,161,13),(8,54,150),(17,139,83),(18,195,146),(9,52,89),(10,170,210),(13,5,56),(15,237,172),(19,259,109),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,6,5),(3,28,25),(14,99,60),(4,151,190),(12,89,171),(16,27,222),(11,254,249),(5,41,87),(6,29,77),(7,77,168),(8,187,34),(17,251,202),(18,208,163),(9,23,65),(10,40,80),(13,130,168),(15,2,202),(19,15,120),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,16,21),(3,67,64),(14,130,97),(4,122,164),(12,7,90),(16,153,106),(11,42,50),(5,2,72),(6,238,36),(7,12,111),(8,231,91),(17,40,4),(18,21,210),(9,161,227),(10,119,177),(13,72,124),(15,113,89),(19,226,71),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,53,18),(14,9,26),(4,137,17),(12,210,95),(16,231,179),(11,155,181),(5,164,12),(6,106,198),(7,221,92),(8,106,213),(17,53,10),(18,23,216),(9,28,123),(10,194,39),(13,165,232),(15,156,179),(19,229,77),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,33,43),(14,173,54),(4,116,33),(12,71,182),(16,65,31),(11,202,257),(5,214,99),(6,74,211),(7,115,248),(8,109,232),(17,96,68),(18,155,113),(9,239,130),(10,60,200),(13,120,175),(15,229,60),(19,62,174),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,4,15),(3,52,32),(14,30,115),(4,158,97),(12,154,62),(16,20,227),(11,17,80),(5,153,74),(6,255,160),(7,144,33),(8,169,62),(17,63,28),(18,96,65),(9,201,118),(10,51,215),(13,35,99),(15,141,17),(19,116,227),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,36,49),(14,40,141),(4,56,184),(12,106,23),(16,77,41),(11,36,106),(5,134,63),(6,221,142),(7,239,129),(8,196,92),(17,223,181),(18,7,212),(9,29,195),(10,214,137),(13,4,73),(15,206,86),(19,220,73),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,50,57),(14,176,120),(4,20,176),(12,66,197),(16,74,44),(11,200,31),(5,195,135),(6,17,224),(7,169,76),(8,151,49),(17,22,248),(18,217,188),(9,216,162),(10,75,29),(13,45,112),(15,139,69),(19,27,139),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,29,12),(14,156,148),(4,199,189),(12,144,68),(16,166,140),(11,244,100),(5,235,227),(6,250,240),(7,69,231),(8,154,71),(17,74,46),(18,103,74),(9,173,170),(10,197,191),(13,236,70),(15,213,204),(19,122,237),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,4,15),(3,13,32),(14,168,169),(4,81,82),(12,98,34),(16,238,199),(11,12,128),(5,215,216),(6,212,214),(7,157,79),(8,176,99),(17,240,208),(18,11,226),(9,10,11),(10,111,113),(13,196,44),(15,22,24),(19,225,83),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,14,9),(3,60,72),(14,93,105),(4,85,91),(12,149,76),(16,103,71),(11,130,251),(5,44,59),(6,67,82),(7,159,87),(8,89,11),(17,242,212),(18,175,149),(9,49,62),(10,143,157),(13,60,141),(15,95,110),(19,84,199),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,34,18),(14,25,49),(4,126,140),(12,178,116),(16,175,154),(11,83,213),(5,154,180),(6,139,162),(7,180,110),(8,248,168),(17,188,154),(18,205,183),(9,217,240),(10,102,127),(13,119,195),(15,184,230),(19,19,137),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,22,43),(14,85,159),(4,138,196),(12,173,125),(16,11,239),(11,193,95),(5,73,129),(6,11,76),(7,149,90),(8,119,52),(17,193,166),(18,207,191),(9,78,144),(10,178,236),(13,217,65),(15,221,67),(19,21,141),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,16,21),(3,3,64),(14,98,2),(4,32,86),(12,133,82),(16,68,50),(11,220,123),(5,48,121),(6,242,53),(7,245,175),(8,139,80),(17,80,67),(18,112,86),(9,152,222),(10,86,162),(13,184,38),(15,30,133),(19,125,243),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,2,3),(3,37,38),(14,92,45),(4,22,183),(12,208,57),(16,73,102),(11,165,29),(5,34,249),(6,114,66),(7,174,2),(8,155,225),(17,90,119),(18,3,27),(9,163,119),(10,22,223),(13,127,37),(15,79,11),(19,56,198),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,2,4),(14,121,86),(4,185,157),(12,124,185),(16,203,237),(11,214,79),(5,255,226),(6,59,26),(7,116,187),(8,200,25),(17,153,187),(18,49,70),(9,64,31),(10,97,69),(13,69,230),(15,194,148),(19,258,146),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,71,12),(14,84,94),(4,84,88),(12,32,100),(16,235,16),(11,235,125),(5,56,67),(6,52,60),(7,164,5),(8,182,19),(17,60,81),(18,36,64),(9,194,203),(10,53,62),(13,48,204),(15,210,215),(19,249,140),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,14,9),(3,20,72),(14,128,160),(4,128,150),(12,104,189),(16,173,204),(11,45,204),(5,258,33),(6,232,5),(7,191,39),(8,4,102),(17,18,44),(18,231,25),(9,164,191),(10,48,72),(13,194,126),(15,116,170),(19,49,195),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,2,3),(3,69,38),(14,53,95),(4,134,163),(12,156,29),(16,47,76),(11,163,71),(5,88,128),(6,84,124),(7,196,46),(8,159,12),(17,21,51),(18,157,187),(9,208,14),(10,78,123),(13,58,225),(15,208,14),(19,160,51),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,50,57),(14,69,120),(4,20,62),(12,108,197),(16,116,145),(11,180,99),(5,76,120),(6,54,107),(7,42,141),(8,181,32),(17,168,211),(18,56,82),(9,32,84),(10,243,47),(13,27,189),(15,6,82),(19,5,153),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,39,57),(14,165,41),(4,180,27),(12,191,65),(16,129,160),(11,114,30),(5,205,259),(6,149,203),(7,220,75),(8,75,170),(17,228,8),(18,189,218),(9,135,182),(10,42,89),(13,115,46),(15,48,119),(19,99,245),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,24,4),(14,1,66),(4,67,113),(12,151,27),(16,186,226),(11,140,55),(5,183,252),(6,127,183),(7,67,165),(8,101,197),(17,111,152),(18,83,125),(9,202,20),(10,207,16),(13,91,20),(15,99,197),(19,201,90),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,4,15),(3,13,32),(14,62,169),(4,81,154),(12,143,34),(16,23,54),(11,252,188),(5,90,200),(6,256,98),(7,27,145),(8,209,83),(17,120,164),(18,85,131),(9,67,166),(10,27,126),(13,182,125),(15,134,36),(19,204,93),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,68,49),(14,72,8),(4,156,57),(12,97,201),(16,79,128),(11,22,223),(5,79,188),(6,227,83),(7,120,242),(8,234,110),(17,34,66),(18,236,32),(9,143,5),(10,195,50),(13,154,98),(15,191,100),(19,53,200),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,14,9),(3,60,72),(14,167,105),(4,85,169),(12,186,76),(16,136,172),(11,112,62),(5,176,40),(6,104,208),(7,30,150),(8,125,239),(17,121,170),(18,12,45),(9,109,224),(10,65,175),(13,40,220),(15,214,125),(19,64,209),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,2,3),(3,27,38),(14,13,149),(4,58,145),(12,99,207),(16,21,56),(11,157,121),(5,139,18),(6,46,175),(7,212,93),(8,162,38),(17,189,236),(18,61,93),(9,15,136),(10,140,17),(13,228,161),(15,75,21),(19,11,161),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,73,57),(14,125,91),(4,94,6),(12,138,39),(16,93,137),(11,110,74),(5,1,138),(6,120,10),(7,243,119),(8,81,204),(17,130,179),(18,87,138),(9,174,69),(10,95,235),(13,47,233),(15,167,121),(19,206,104),(20,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [642847, 646627, 657232, 664792, 674242, 678022, 682537, 683692, 686317, 695767, 698812, 700702, 806542, 812947, 814837, 815992, 817882, 828067, 831847, 833737, 835627, 845077, 855682, 857572, 873427, 880987, 882142, 885922, 894217, 899152, 992497, 993652, 1005727, 1014442, 1015177, 1018222, 1026517, 1027672, 1030297, 1034077]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,5,3),(2,6,5),(3,47,25),(14,48,33),(4,101,21),(12,179,85),(16,208,12),(11,229,197),(5,89,250),(6,229,126),(7,246,128),(8,233,124),(17,133,186),(18,15,57),(9,225,121),(10,132,37),(13,142,88),(15,254,225),(19,65,217),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,16,21),(3,14,64),(14,77,76),(4,68,201),(12,93,1),(16,92,139),(11,21,259),(5,55,229),(6,168,91),(7,171,68),(8,30,165),(17,194,246),(18,63,104),(9,116,33),(10,212,128),(13,86,32),(15,106,105),(19,14,165),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,65,18),(14,58,101),(4,50,11),(12,169,88),(16,176,236),(11,61,67),(5,94,54),(6,141,102),(7,73,225),(8,35,188),(17,3,43),(18,196,2),(9,79,37),(10,76,41),(13,33,229),(15,181,246),(19,110,2),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,6,5),(3,70,25),(14,104,6),(4,172,162),(12,206,135),(16,189,252),(11,153,170),(5,20,8),(6,32,25),(7,188,102),(8,132,40),(17,88,151),(18,46,97),(9,117,106),(10,233,225),(13,152,116),(15,155,18),(19,4,163),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,56,49),(14,171,113),(4,191,15),(12,202,139),(16,26,75),(11,15,56),(5,190,220),(6,161,187),(7,153,82),(8,245,166),(17,94,163),(18,50,108),(9,232,17),(10,63,85),(13,17,224),(15,186,103),(19,8,171),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,23,18),(14,15,155),(4,152,194),(12,113,58),(16,152,207),(11,57,117),(5,144,202),(6,111,155),(7,91,20),(8,37,222),(17,160,230),(18,95,164),(9,122,168),(10,139,186),(13,193,164),(15,53,250),(19,216,121),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,54,4),(14,139,114),(4,53,96),(12,115,64),(16,82,147),(11,198,7),(5,224,31),(6,184,259),(7,177,123),(8,221,158),(17,62,117),(18,172,228),(9,241,60),(10,84,155),(13,26,243),(15,183,160),(19,186,85),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,44,4),(14,52,38),(4,7,65),(12,196,147),(16,100,161),(11,129,190),(5,96,158),(6,28,105),(7,114,53),(8,116,48),(17,102,178),(18,53,118),(9,92,158),(10,131,204),(13,113,89),(15,226,205),(19,10,179),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,22,43),(14,162,159),(4,12,75),(12,35,194),(16,215,33),(11,245,64),(5,184,7),(6,135,215),(7,118,61),(8,17,208),(17,105,185),(18,215,34),(9,139,215),(10,168,244),(13,208,177),(15,51,49),(19,130,34),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,14,9),(3,9,72),(14,42,81),(4,30,121),(12,28,200),(16,40,115),(11,104,199),(5,92,217),(6,6,129),(7,84,37),(8,136,96),(17,112,198),(18,219,37),(9,4,113),(10,237,109),(13,67,50),(15,85,137),(19,133,35),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,53,18),(14,154,26),(4,73,174),(12,63,31),(16,127,187),(11,54,161),(5,209,85),(6,81,206),(7,103,65),(8,45,10),(17,72,141),(18,9,71),(9,167,55),(10,203,77),(13,131,108),(15,175,255),(19,67,234),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,2,3),(3,37,38),(14,166,45),(4,149,69),(12,20,199),(16,180,10),(11,81,183),(5,193,78),(6,49,189),(7,194,156),(8,69,31),(17,238,42),(18,158,224),(9,242,131),(10,116,3),(13,100,87),(15,233,68),(19,175,79),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,31,57),(14,153,147),(4,9,71),(12,127,8),(16,98,214),(11,96,184),(5,199,14),(6,125,194),(7,124,228),(8,121,224),(17,206,64),(18,76,199),(9,39,112),(10,71,154),(13,191,9),(15,159,144),(19,41,233),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,16,21),(3,45,64),(14,103,129),(4,178,64),(12,84,181),(16,96,219),(11,258,116),(5,251,95),(6,172,22),(7,59,172),(8,70,186),(17,6,116),(18,47,173),(9,233,81),(10,192,43),(13,242,57),(15,98,122),(19,107,39),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,29,12),(14,119,148),(4,66,143),(12,42,141),(16,162,35),(11,27,144),(5,232,84),(6,148,7),(7,154,22),(8,98,210),(17,149,32),(18,198,68),(9,57,159),(10,100,213),(13,205,25),(15,158,199),(19,207,144),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,19,12),(14,36,71),(4,28,117),(12,119,12),(16,170,46),(11,210,72),(5,104,223),(6,253,109),(7,88,202),(8,227,108),(17,215,76),(18,77,202),(9,153,19),(10,149,13),(13,61,114),(15,193,243),(19,45,239),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,4,15),(3,1,32),(14,47,89),(4,110,4),(12,74,177),(16,241,118),(11,232,101),(5,86,213),(6,220,93),(7,170,51),(8,8,131),(17,91,245),(18,229,105),(9,226,96),(10,66,185),(13,30,92),(15,258,56),(19,147,86),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,54,4),(14,28,114),(4,53,173),(12,161,64),(16,125,251),(11,178,75),(5,100,9),(6,223,133),(7,50,181),(8,7,143),(17,221,84),(18,6,133),(9,63,223),(10,7,169),(13,8,78),(15,55,174),(19,159,95),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,22,43),(14,51,159),(4,12,148),(12,70,194),(16,253,131),(11,231,134),(5,71,253),(6,164,99),(7,237,131),(8,51,193),(17,17,144),(18,54,185),(9,199,134),(10,81,14),(13,188,22),(15,164,63),(19,111,50),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,16,21),(3,3,64),(14,68,2),(4,92,52),(12,33,152),(16,59,191),(11,253,159),(5,46,244),(6,143,85),(7,80,222),(8,77,220),(17,165,48),(18,201,80),(9,26,209),(10,1,188),(13,162,240),(15,232,126),(19,210,152),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,59,12),(14,79,18),(4,175,131),(12,198,107),(16,130,18),(11,23,182),(5,28,231),(6,118,62),(7,166,70),(8,104,247),(17,65,210),(18,100,232),(9,98,44),(10,164,108),(13,138,207),(15,31,203),(19,60,253),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,2,3),(3,46,38),(14,144,126),(4,193,179),(12,192,114),(16,202,94),(11,137,69),(5,197,173),(6,251,230),(7,132,44),(8,211,128),(17,73,219),(18,102,238),(9,206,188),(10,228,220),(13,241,74),(15,66,42),(19,61,257),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,16,21),(3,26,64),(14,124,152),(4,166,192),(12,55,203),(16,43,183),(11,173,141),(5,238,4),(6,204,245),(7,25,199),(8,214,145),(17,127,26),(18,237,136),(9,169,193),(10,99,130),(13,178,29),(15,131,173),(19,154,100),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,8,12),(14,137,175),(4,60,83),(12,13,162),(16,114,6),(11,201,167),(5,218,254),(6,179,219),(7,117,47),(8,241,164),(17,37,176),(18,144,35),(9,243,30),(10,18,52),(13,149,2),(15,188,247),(19,256,202),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,11,43),(14,150,80),(4,44,119),(12,172,134),(16,182,84),(11,227,228),(5,172,23),(6,108,205),(7,18,214),(8,60,13),(17,86,252),(18,115,20),(9,45,146),(10,206,54),(13,55,145),(15,162,70),(19,69,18),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,15,49),(14,20,164),(4,168,79),(12,2,176),(16,192,104),(11,58,78),(5,106,246),(6,2,137),(7,138,100),(8,153,118),(17,207,89),(18,211,121),(9,83,213),(10,112,241),(13,172,39),(15,138,93),(19,228,180),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,5,49),(14,118,83),(4,133,51),(12,79,51),(16,205,121),(11,243,9),(5,242,119),(6,103,248),(7,71,32),(8,39,6),(17,5,150),(18,90,5),(9,177,71),(10,158,46),(13,28,132),(15,178,129),(19,59,7),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,42,18),(14,146,132),(4,102,24),(12,204,174),(16,91,249),(11,33,65),(5,203,98),(6,45,199),(7,7,219),(8,94,56),(17,55,218),(18,151,58),(9,75,231),(10,227,136),(13,211,77),(15,41,25),(19,6,218),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,40,43),(14,108,134),(4,147,106),(12,122,103),(16,156,61),(11,222,19),(5,237,161),(6,78,13),(7,36,14),(8,67,43),(17,14,167),(18,24,178),(9,88,27),(10,12,202),(13,223,94),(15,38,71),(19,183,134),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,10,7),(3,71,12),(14,50,94),(4,84,55),(12,109,100),(16,48,206),(11,192,2),(5,77,27),(6,121,79),(7,151,136),(8,1,236),(17,100,25),(18,200,117),(9,85,38),(10,135,88),(13,15,129),(15,182,256),(19,219,178),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,31,57),(14,44,147),(4,76,141),(12,190,73),(16,53,14),(11,143,166),(5,58,143),(6,257,92),(7,94,201),(8,18,137),(17,118,77),(18,84,41),(9,99,185),(10,68,159),(13,186,128),(15,242,120),(19,149,126),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,21,57),(14,145,70),(4,42,114),(12,59,157),(16,63,28),(11,70,98),(5,191,30),(6,95,188),(7,21,139),(8,157,24),(17,177,126),(18,221,180),(9,192,48),(10,114,209),(13,41,216),(15,29,166),(19,242,215),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,56,49),(14,136,113),(4,61,171),(12,96,209),(16,19,225),(11,48,102),(5,186,82),(6,70,216),(7,241,121),(8,179,64),(17,192,142),(18,145,99),(9,102,9),(10,217,117),(13,238,170),(15,136,101),(19,97,81),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,50,57),(14,100,120),(4,146,99),(12,5,129),(16,36,3),(11,66,146),(5,248,170),(6,61,254),(7,40,176),(8,160,58),(17,82,57),(18,130,89),(9,244,171),(10,173,101),(13,209,156),(15,145,171),(19,89,75),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,44,4),(14,17,38),(4,74,23),(12,91,6),(16,88,52),(11,162,239),(5,93,26),(6,190,130),(7,197,95),(8,46,192),(17,200,155),(18,147,111),(9,214,151),(10,44,222),(13,95,43),(15,168,200),(19,105,87),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,6,5),(3,17,25),(14,131,163),(4,118,77),(12,130,46),(16,164,133),(11,113,194),(5,210,152),(6,12,207),(7,224,126),(8,207,115),(17,140,98),(18,181,148),(9,141,87),(10,2,199),(13,148,103),(15,7,57),(19,38,24),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,15,49),(14,90,164),(4,168,153),(12,47,176),(16,234,196),(11,44,147),(5,247,225),(6,34,16),(7,8,162),(8,185,103),(17,87,69),(18,44,26),(9,149,132),(10,30,11),(13,159,122),(15,4,102),(19,205,196),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,5,49),(14,10,83),(4,133,123),(12,126,51),(16,247,211),(11,230,77),(5,117,102),(6,132,122),(7,178,99),(8,79,237),(17,147,110),(18,182,156),(9,7,236),(10,70,61),(13,13,210),(15,47,147),(19,43,30),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,53,18),(14,117,26),(4,137,135),(12,168,95),(16,117,81),(11,92,203),(5,208,206),(6,247,243),(7,185,105),(8,228,149),(17,148,114),(18,91,67),(9,47,41),(10,107,103),(13,106,64),(15,114,248),(19,156,143),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,18,11),(3,21,57),(14,145,70),(4,108,114),(12,81,18),(16,245,218),(11,138,1),(5,160,178),(6,181,195),(7,127,45),(8,29,198),(17,214,182),(18,153,126),(9,183,197),(10,187,201),(13,53,12),(15,236,127),(19,108,91),(20,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [1037122, 1039747, 1059802, 1061692, 1069252, 1071142, 1071877, 1077547, 1083217, 1086997]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,66,4),(14,74,12),(4,142,165),(12,117,56),(16,66,45),(11,90,217),(5,25,52),(6,4,27),(7,146,74),(8,190,122),(17,156,125),(18,184,160),(9,107,140),(10,145,172),(13,111,76),(15,76,245),(19,46,33),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,40,43),(14,3,134),(4,147,182),(12,163,103),(16,185,163),(11,206,87),(5,114,147),(6,112,146),(7,152,85),(8,105,26),(17,157,132),(18,94,72),(9,156,186),(10,181,216),(13,201,167),(15,157,90),(19,157,148),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,6,5),(3,7,25),(14,43,82),(4,139,48),(12,24,195),(16,111,89),(11,107,32),(5,69,187),(6,197,69),(7,11,211),(8,218,171),(17,232,217),(18,233,222),(9,230,97),(10,121,234),(13,11,235),(15,1,62),(19,251,247),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,13),(3,62,43),(14,59,102),(4,37,129),(12,187,153),(16,167,158),(11,131,59),(5,45,171),(6,170,48),(7,101,57),(8,244,199),(17,113,97),(18,141,127),(9,53,172),(10,35,161),(13,227,198),(15,65,124),(19,103,92),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,20,1),(3,68,49),(14,106,8),(4,156,89),(12,16,201),(16,177,169),(11,225,169),(5,230,132),(6,75,235),(7,216,183),(8,88,55),(17,241,227),(18,236,227),(9,91,5),(10,195,96),(13,109,98),(15,43,153),(19,254,250),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,14,9),(3,48,72),(14,122,32),(4,54,177),(12,180,160),(16,250,240),(11,246,196),(5,212,124),(6,41,209),(7,62,34),(8,114,84),(17,123,109),(18,143,134),(9,160,76),(10,106,23),(13,84,68),(15,96,224),(19,106,96),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,8,17),(3,42,18),(14,34,132),(4,160,104),(12,61,40),(16,49,39),(11,88,38),(5,65,239),(6,174,96),(7,221,192),(8,243,213),(17,244,231),(18,159,152),(9,137,58),(10,221,144),(13,199,187),(15,111,257),(19,117,113),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,12,19),(3,66,4),(14,74,12),(4,16,165),(12,140,128),(16,248,242),(11,152,126),(5,3,207),(6,101,37),(7,1,229),(8,61,41),(17,191,180),(18,109,98),(9,100,46),(10,218,163),(13,121,110),(15,39,209),(19,167,164),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,16,21),(3,14,64),(14,112,76),(4,68,43),(12,14,1),(16,188,184),(11,224,205),(5,211,169),(6,18,249),(7,28,15),(8,133,126),(17,137,131),(18,63,60),(9,68,33),(10,212,180),(13,36,32),(15,212,161),(19,222,221),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,4,15),(3,52,32),(14,140,115),(4,39,18),(12,137,132),(16,69,67),(11,14,3),(5,167,149),(6,225,201),(7,207,203),(8,175,167),(17,199,195),(18,114,110),(9,210,189),(10,45,24),(13,219,215),(15,72,50),(19,173,172),(20,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [1092667, 1095712, 1097602, 1190947, 1194727, 1203442, 1204177, 1209112, 1209847, 1214782, 1224967, 1228012, 1230637, 1232527, 1234417, 1238197, 1252582, 1254472, 1258252, 1260142, 1266547, 1269592, 1273372, 1275997, 1277152, 1277887, 1281667, 1291117, 1294162, 1296052, 1389397, 1390552, 1393177, 1401892, 1402627, 1408297, 1410187, 1411342, 1415122, 1427197, 1429087, 1430977, 1434022, 1437802, 1440427, 1452922, 1456702, 1464997, 1466152, 1474447, 1480117, 1483162, 1483897, 1601077, 1606747, 1611682, 1621867, 1623022, 1624912, 1629427, 1631317, 1632472, 1636252, 1649482, 1651372, 1653262, 1655152, 1666492, 1667227, 1674787, 1679722, 1688017, 1787452, 1807087, 1808242, 1821472, 1823362, 1825987, 1829767, 1833547, 1847932, 1849822, 1855492, 1864942, 1868722, 1871347, 1872502, 1873237, 1880062, 1880797, 1891402, 1985902, 2005537, 2006692, 2018767, 2019922, 2029372, 2031997, 2035777, 2060347, 2061502, 2063392, 2064127, 2071687, 2076622, 2078512, 2079247, 2084917, 2087962, 2089852]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [4027, 12742, 61882, 78892, 79627, 82672, 85297, 86452, 90967, 103462, 105352, 211192, 221377, 222532, 233872, 245947, 247102, 260332, 277342, 284902, 285637, 286792, 293197, 298867, 303802, 398302, 417937, 419092, 419827, 432322, 436837, 441772, 445552, 460672, 462562, 473902, 476527, 482197, 484087, 491647, 497317, 596752, 639067, 659122, 661012, 671197, 674977, 680647, 795202, 797827, 816727, 831112, 842452, 879097, 884767, 887812, 897262, 1004992, 1032187, 1035967, 1054132, 1057912, 1068097, 1074922, 1079437, 1080592, 1084372, 1216672, 1228747, 1241977, 1256362, 1270327, 1282822, 1285447, 1423417, 1432867, 1436647, 1451032, 1454812, 1468777, 1471822, 1475602, 1494502, 1587847, 1589002, 1591627, 1606012, 1608637, 1610527, 1627537, 1635097, 1670272, 1675942, 1786297, 1799527, 1804462, 1805197, 1812022, 1820317, 1824097, 1834702, 1853602, 1865677, 1874392, 1889512, 1984747, 1988527, 1997242, 1997977, 2008582, 2033152, 2053942, 2067172, 2072842, 2075467]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [247, 22927, 24082, 34267, 35422, 39937, 41827, 44872, 47497, 75847, 94012, 94747, 198697, 211927, 216862, 219487, 224422, 283747, 289417, 440617, 444397, 475792, 479572, 489022, 608827, 614497, 617542, 629617, 635287, 644002, 662902, 672352, 681802, 687472, 689362, 690097, 794047, 807277, 812212, 819772, 829222, 837517, 838672, 841297, 859462, 861352, 863242, 869647, 870802, 872692, 876472, 880252, 888547, 996277, 1010662, 1011397, 1013287, 1016332, 1029562, 1040902, 1043527, 1056022, 1078702, 1086262, 1192102, 1211737, 1212892, 1213627, 1226122, 1235572, 1239352, 1267702, 1279042, 1284712, 1407562, 1412077, 1413232, 1424572, 1426462, 1458592, 1468042, 1476337, 1477492, 1481272, 1489567, 1492612, 1600342, 1609792, 1613572, 1625647, 1638877, 1657042, 1663447, 1664602, 1672897, 1674052, 1678567, 1681612, 1682347, 1691062, 1692952, 1790077, 1798792, 1808977, 1810132, 1827877, 1830922, 1837327, 1851712, 1861897, 1863052, 1877017, 1878172, 1886467, 2002912, 2003647, 2007427, 2010472, 2021812, 2022547, 2024437, 2026327, 2028217, 2046382, 2048272, 2050162, 2052052, 2069797, 2070952]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([247, 1402, 4027, 12742, 13477, 18412, 19147, 21037, 22192, 22927, 24082, 25972, 34267, 35422, 37312, 38047, 39937, 41827, 43717, 44872, 47497, 48652, 51277, 61882, 63772, 65662, 67552, 69442, 75847, 77002, 78892, 79627, 82672, 85297, 86452, 87187, 88342, 90967, 92122, 94012, 94747, 100417, 103462, 105352] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([247, 1402, 4027, 12742, 13477, 18412, 19147, 21037, 22192, 22927, 24082, 25972, 34267, 35422, 37312, 38047, 39937, 41827, 43717, 44872, 47497, 48652, 51277, 61882, 63772, 65662, 67552, 69442, 75847, 77002, 78892, 79627, 82672, 85297, 86452, 87187, 88342, 90967, 92122, 94012, 94747, 100417, 103462, 105352] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([1092667, 1095712, 1097602, 1190947, 1194727, 1203442, 1204177, 1209112, 1209847, 1214782, 1224967, 1228012, 1230637, 1232527, 1234417, 1238197, 1252582, 1254472, 1258252, 1260142, 1266547, 1269592, 1273372, 1275997, 1277152, 1277887, 1281667, 1291117, 1294162, 1296052, 1389397, 1390552, 1393177, 1401892, 1402627, 1408297, 1410187, 1411342, 1415122, 1427197, 1429087, 1430977, 1434022, 1437802, 1440427, 1452922, 1456702, 1464997, 1466152, 1474447, 1480117, 1483162, 1483897, 1601077, 1606747, 1611682, 1621867, 1623022, 1624912, 1629427, 1631317, 1632472, 1636252, 1649482, 1651372, 1653262, 1655152, 1666492, 1667227, 1674787, 1679722, 1688017, 1787452, 1807087, 1808242, 1821472, 1823362, 1825987, 1829767, 1833547, 1847932, 1849822, 1855492, 1864942, 1868722, 1871347, 1872502, 1873237, 1880062, 1880797, 1891402, 1985902, 2005537, 2006692, 2018767, 2019922, 2029372, 2031997, 2035777, 2060347, 2061502, 2063392, 2064127, 2071687, 2076622, 2078512, 2079247, 2084917, 2087962, 2089852] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([4027, 12742, 61882, 78892, 79627, 82672, 85297, 86452, 90967, 103462, 105352, 211192, 221377, 222532, 233872, 245947, 247102, 260332, 277342, 284902, 285637, 286792, 293197, 298867, 303802, 398302, 417937, 419092, 419827, 432322, 436837, 441772, 445552, 460672, 462562, 473902, 476527, 482197, 484087, 491647, 497317, 596752, 639067, 659122, 661012, 671197, 674977, 680647, 795202, 797827, 816727, 831112, 842452, 879097, 884767, 887812, 897262, 1004992, 1032187, 1035967, 1054132, 1057912, 1068097, 1074922, 1079437, 1080592, 1084372, 1216672, 1228747, 1241977, 1256362, 1270327, 1282822, 1285447, 1423417, 1432867, 1436647, 1451032, 1454812, 1468777, 1471822, 1475602, 1494502, 1587847, 1589002, 1591627, 1606012, 1608637, 1610527, 1627537, 1635097, 1670272, 1675942, 1786297, 1799527, 1804462, 1805197, 1812022, 1820317, 1824097, 1834702, 1853602, 1865677, 1874392, 1889512, 1984747, 1988527, 1997242, 1997977, 2008582, 2033152, 2053942, 2067172, 2072842, 2075467] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([247, 22927, 24082, 34267, 35422, 39937, 41827, 44872, 47497, 75847, 94012, 94747, 198697, 211927, 216862, 219487, 224422, 283747, 289417, 440617, 444397, 475792, 479572, 489022, 608827, 614497, 617542, 629617, 635287, 644002, 662902, 672352, 681802, 687472, 689362, 690097, 794047, 807277, 812212, 819772, 829222, 837517, 838672, 841297, 859462, 861352, 863242, 869647, 870802, 872692, 876472, 880252, 888547, 996277, 1010662, 1011397, 1013287, 1016332, 1029562, 1040902, 1043527, 1056022, 1078702, 1086262, 1192102, 1211737, 1212892, 1213627, 1226122, 1235572, 1239352, 1267702, 1279042, 1284712, 1407562, 1412077, 1413232, 1424572, 1426462, 1458592, 1468042, 1476337, 1477492, 1481272, 1489567, 1492612, 1600342, 1609792, 1613572, 1625647, 1638877, 1657042, 1663447, 1664602, 1672897, 1674052, 1678567, 1681612, 1682347, 1691062, 1692952, 1790077, 1798792, 1808977, 1810132, 1827877, 1830922, 1837327, 1851712, 1861897, 1863052, 1877017, 1878172, 1886467, 2002912, 2003647, 2007427, 2010472, 2021812, 2022547, 2024437, 2026327, 2028217, 2046382, 2048272, 2050162, 2052052, 2069797, 2070952] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h22d h23 hrem q hq
  have hq' : q % 198450 ∈ ([247, 1402, 4027, 12742, 13477, 18412, 19147, 21037, 22192, 22927, 24082, 25972, 34267, 35422, 37312, 38047, 39937, 41827, 43717, 44872, 47497, 48652, 51277, 61882, 63772, 65662, 67552, 69442, 75847, 77002, 78892, 79627, 82672, 85297, 86452, 87187, 88342, 90967, 92122, 94012, 94747, 100417, 103462, 105352] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 545) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22d _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
