import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 545 on 62 classes mod 198450.
   Unconditionally proves 130/682 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (206 col-22 checks), H2 (165 col-23 checks), and H3 (181 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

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
private def orb2 : Orbit := (10082827755, 7851781001, [
  (2615,557812378,1), (7560,8768401706,0), (10175,9724019428,0), (15120,9685022411,0), (17735,8807398723,0), (22680,518815361,1), 
  (25295,7890778018,0), (30240,1435436066,0), (32855,6974157313,1), (37800,2352056771,0), (40415,6057536608,0), (45360,3268677476,1), 
  (47975,5140915903,0), (52920,4185298181,0), (55535,4224295198,1), (60480,5101918886,0), (63095,3307674493,0), (68040,6018539591,0), 
  (70655,2391053788,0), (75600,6935160296,0), (78215,1474433083,1), (83160,7851781001,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 91102203809, [
  (22680,1012306012334,0), (68040,737319800834,1), (90720,599826695084,1), (113400,462333589334,1), (123575,254682602437,0), (136080,324840483584,0), 
  (158760,187347377834,1), (181440,49854272084,1), (204120,971058080609,1), (226800,833564974859,0), (272160,558578763359,0), (282335,158437428412,1), 
  (294840,421085657609,1), (317520,283592551859,1), (340200,146099446109,0), (362880,8606340359,0), (385560,929810148884,0), (408240,792317043134,1), 
  (430920,654823937384,0), (441095,62192254387,0), (453600,517330831634,1), (476280,379837725884,1), (498960,242344620134,0), (521640,104851514384,1), 
  (567000,888562217159,1), (589680,751069111409,0), (599855,1024643994637,0), (612360,613576005659,0), (635040,476082899909,0), (657720,338589794159,0), 
  (680400,201096688409,1), (703080,63603582659,0), (725760,984807391184,1), (758615,928398820612,0), (771120,709821179684,1), (793800,572328073934,0), 
  (816480,434834968184,1), (839160,297341862434,0), (861840,159848756684,0), (884520,22355650934,0), (907200,943559459459,0), (917375,832153646587,1), 
  (929880,806066353709,1), (952560,668573247959,1), (975240,531080142209,0), (997920,393587036459,1), (1020600,256093930709,1), (1043280,118600824959,0), 
  (1065960,1039804633484,0), (1076135,735908472562,0), (1088640,902311527734,1), (1111320,764818421984,1), (1134000,627325316234,0), (1156680,489832210484,1), 
  (1224720,77352893234,0), (1234895,639663298537,1), (1247400,998556701759,0), (1270080,861063596009,0), (1292760,723570490259,0), (1315440,586077384509,0), 
  (1338120,448584278759,1), (1360800,311091173009,1), (1383480,173598067259,1), (1393655,543418124512,1), (1406160,36104961509,0), (1428840,957308770034,0), 
  (1451520,819815664284,1), (1474200,682322558534,0), (1519560,407336347034,0), (1542240,269843241284,0), (1552415,447172950487,0), (1564920,132350135534,1), 
  (1587600,1053553944059,1), (1610280,916060838309,0), (1632960,778567732559,0), (1655640,641074626809,1), (1678320,503581521059,0), (1701000,366088415309,1), 
  (1711175,350927776462,1), (1746360,91102203809,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 864282046699, [
  (202955,961549104632,1), (1223555,885959003507,0), (1701000,938938936699,1), (2244155,810368902382,1), (2551500,976267381699,1), (3775055,158054326007,0), 
  (5103000,10393867324,1), (6326555,508008497882,0), (6804000,85050757324,0), (7347155,432418396757,1), (8878055,857962669757,1), (9355500,197036092324,0), 
  (10206000,234364537324,0), (10919255,706782467507,0), (11907000,309021427324,1), (13981055,480012164132,1), (15309000,458335207324,1), (17010000,532992097324,1), 
  (18063455,177651759632,0), (18573755,678786133757,1), (19084055,102061658507,0), (19561500,644977432324,0), (20104655,26471557382,1), (20412000,682305877324,0), 
  (20614955,527605931507,1), (21635555,452015830382,1), (22963500,794291212324,1), (24187055,801970002257,1), (24664500,868948102324,0), (25207655,726379901132,0), 
  (25717955,149655425882,1), (27216000,980933437324,0), (28269455,499609597757,0), (29767500,15059922949,0), (30618000,52388367949,1), (31331255,272839294382,0), 
  (32319000,127045257949,1), (34393055,46068991007,0), (34870500,239030592949,0), (34903355,547203365132,1), (35721000,276359037949,0), (35923955,471613264007,1), 
  (36434255,972747638132,1), (36944555,396023162882,0), (39496055,745977334757,1), (39973500,463001262949,1), (40824000,500329707949,1), (43068155,1020341405507,0), 
  (45927000,724300377949,0), (46129955,793571102132,1), (47628000,798957267949,0), (49191755,566800798757,0), (49702055,1067935172882,0), (50179500,910942602949,0), 
  (50212355,491210697632,0), (51030000,948271047949,1), (51232955,415620596507,0), (52253555,340030495382,1), (52731000,1022927937949,1), (53784455,765574768382,1), 
  (54294755,188850293132,1), (55282500,57054423574,0), (56133000,94382868574,1), (56335955,37670090882,1), (56846255,538804465007,0), (57356555,1039938839132,0), 
  (58377155,964348738007,0), (58684500,206368203574,0), (60385500,281025093574,1), (60928655,236444060507,1), (61236000,318353538574,1), (61438955,737578434632,0), 
  (62459555,661988333507,0), (62937000,393010428574,1), (63787500,430338873574,0), (63990455,9673757132,1), (65488500,504995763574,1), (66031655,936352404257,1), 
  (66541955,359627929007,1), (67562555,284037827882,1), (68072855,785172202007,0), (68890500,654309543574,0), (69093455,709582100882,0), (71442000,766294878574,0), 
  (71644955,1059536272757,0), (72155255,482811797507,0), (73143000,840951768574,0), (73993500,878280213574,1), (74196455,331631595257,0), (74706755,832765969382,0), 
  (75217055,256041494132,0), (76237655,180451393007,1), (76545000,990265548574,0), (77768555,605995666007,1), (80320055,955949837882,1), (80797500,99048924199,0), 
  (81850955,303635261507,0), (83349000,211034259199,0), (83892155,152455059257,1), (84402455,653589433382,1), (85900500,323019594199,1), (86751000,360348039199,0), 
  (88452000,435004929199,0), (88995155,852363403007,1), (89302500,472333374199,0), (89505455,275638927757,1), (90015755,776773301882,1), (91003500,546990264199,1), 
  (91036355,701183200757,0), (95629055,899957170382,0), (96106500,770960934199,1), (98180555,172052492882,1), (98658000,882946269199,0), (99508500,920274714199,1), 
  (101209500,994931604199,1), (102060000,1032260049199,1), (103283555,871960836632,0), (103761000,29058089824,0), (104304155,796370735507,1), (106855655,68466058007,1), 
  (107163000,178371869824,0), (107365955,569600432132,1), (107876255,1070734806257,0), (108896855,995144705132,1), (109917455,919554604007,0), (110427755,342830128757,0), 
  (111958655,768374401757,0), (113489555,116059825382,0), (113967000,476999429824,1), (114817500,514327874824,1), (115020455,541604098382,1), (117061655,390423896132,1), 
  (117369000,626313209824,0), (119070000,700970099824,1), (119613155,740378068007,1), (121621500,812955434824,0), (122472000,850283879824,1), (122674955,513607764632,1), 
  (123695555,438017663507,1), (125023500,962269214824,0), (125736755,286837461257,1), (126724500,1036926104824,0), (126757355,211247360132,1), (127575000,1074254549824,1), 
  (127777955,135657259007,0), (128288255,636791633132,1), (128798555,60067157882,0), (129276000,71052590449,0), (130126500,108381035449,0), (131827500,183037925449,1), 
  (132678000,220366370449,0), (135432455,107660925257,0), (136930500,407008595449,0), (139004555,382024996007,1), (140332500,556322375449,1), (140535455,807569269007,0), 
  (142033500,630979265449,0), (143597255,580798965632,0), (144585000,742964600449,1), (145435500,780293045449,0), (147136500,854949935449,0), (147679655,278438561132,0), 
  (149688000,966935270449,0), (151762055,1053937006007,0), (152239500,1061756074,0), (152782655,978346904882,0), (153292955,401622429632,1), (153803255,902756803757,1), 
  (154313555,326032328507,0), (154791000,113047091074,0), (154823855,827166702632,0), (155641500,150375536074,1), (156865055,675986500382,1), (157885655,600396399257,1), 
  (158395955,23671924007,0), (159894000,337017761074,1), (160744500,374346206074,1), (160947455,373626095882,0), (162445500,449003096074,0), (162988655,222445893632,0), 
  (165540155,572400065507,0), (165847500,598316876074,0), (167548500,672973766074,1), (169622555,270039661007,1), (170100000,784959101074,0), (170643155,194449559882,0), 
  (170950500,822287546074,1), (171663755,118859458757,0), (172651500,896944436074,1), (172684355,43269357632,1), (173502000,934272881074,1), (175203000,1008929771074,1), 
  (175746155,894357903632,0), (176053500,1046258216074,0), (178605000,80384701699,0), (179318255,90863125007,1), (179828555,591997499132,1), (180849155,516407398007,1), 
  (184931555,214046993507,0), (185409000,379012261699,1), (186259500,416340706699,1), (186462455,639591266507,0), (187483055,564001165382,0), (187960500,490997596699,0), 
  (188811000,528326041699,0), (189013955,989545438382,1), (189524255,412820963132,0), (190512000,602982931699,1), (190544855,337230862007,1), (192075755,762775135007,0), 
  (193914000,752296711699,0), (195137555,536004831632,1), (195647855,1037139205757,1), (196465500,864282046699,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 85441435733, [
  (32855,113401011169,1), (202955,372833703919,0), (359100,930412264358,0), (1871100,403666429358,0), (2357555,66118314169,1), (2513700,610942989233,0), 
  (3175200,919421111108,0), (3378155,544855621294,0), (3704400,519488298983,1), (3775055,431626004794,1), (4625555,650930619169,1), (6780155,344215229419,0), 
  (7163100,715773705608,1), (7309355,911814973669,0), (7479455,93388817044,1), (8216555,499024586044,0), (8694000,290229432608,1), (9067055,718329200419,0), 
  (9331655,1002129072544,1), (9860855,491869967419,1), (10716300,340208072858,0), (10848600,1048619006858,1), (12039300,957164316608,1), (12280055,468954449794,1), 
  (12549600,456029942483,0), (13740300,364575252233,0), (15133955,989271497044,1), (15682055,268314057919,1), (16461900,925435138358,1), (17685455,569326490794,0), 
  (18219600,636450759983,1), (19273055,116408024794,0), (21144155,814449946294,0), (22075200,802251269858,0), (22302000,938811164483,1), (23128655,248301863794,0), 
  (23979155,467606478169,0), (24796800,285252306608,1), (26530655,47661471919,0), (26649000,502275738233,0), (26989200,168186155483,1), (27381155,266966086294,0), 
  (28255500,481537713233,0), (28576800,46246568483,0), (28690200,653455940483,0), (29087100,622971043733,0), (29767500,1032650727608,1), (30953255,325758387169,0), 
  (33358500,859488218858,0), (34355255,125117995294,0), (34676555,854681714794,0), (34832700,130339259858,0), (35059500,266899154483,1), (35721000,575377276358,0), 
  (35753855,701324019919,0), (36023400,38884569608,1), (36774455,102202477669,1), (37228055,434736708544,0), (39099155,54919780669,0), (39935700,508289765483,0), 
  (41159255,801696060919,1), (41636700,993559550483,0), (42203700,796029862358,1), (42727955,559475928919,1), (42746855,348777594919,1), (43578455,778780543294,1), 
  (44226000,846008502608,1), (44509500,208314233858,0), (45052655,512193231919,0), (45581855,1934126794,1), (45903155,731497846294,0), (46980455,578140151419,1), 
  (47150555,837572844169,1), (48001055,1056877458544,1), (48780900,444831408983,0), (49329000,146100158858,0), (52920000,1050796499483,0), (53354700,144855877358,1), 
  (53406455,79390650169,1), (54994055,704331033544,0), (56865155,324514105669,0), (57267000,614261073233,1), (57356555,235651668544,0), (58968000,21672008858,0), 
  (59246555,722995256044,1), (59416655,982427948794,0), (60895800,643501688483,0), (62086500,552046998233,0), (62251655,635584480669,0), (64146600,804428762483,0), 
  (65677500,378884489483,0), (66641400,150869904608,0), (67699800,428863129733,1), (70397555,364745874169,0), (71474855,211388179294,1), (72802800,806813635358,0), 
  (72916200,336164157983,1), (73313100,305679261233,0), (73672200,72791240483,1), (74636100,922635504983,1), (75826800,831180814733,0), (75916355,278786760544,1), 
  (76828500,805569353858,0), (77371655,222897783169,1), (77428355,668661630544,0), (77730755,531064834669,1), (77900855,790497527419,0), (78222155,442202397544,0), 
  (78448955,69540088294,0), (79299455,288844702669,1), (81302855,589857135544,0), (81454055,1059988162294,0), (81624155,241562005669,1), (81780300,373907363483,1), 
  (82290600,950631838733,0), (82720355,955364826169,1), (83481300,859177148483,1), (84161700,190997982983,1), (84483000,833565687608,0), (85560300,134901625358,1), 
  (85673700,742110997358,1), (87261300,620171410358,0), (88163555,634340199169,1), (88584300,159268804733,1), (89661600,538463591858,0), (90342000,948143275733,0), 
  (90715055,214395192919,0), (90776700,42202653608,0), (91173600,11717756858,0), (91816200,218994316733,1), (93006900,127539626483,1), (93928055,1042879291669,0), 
  (94230455,905282495794,0), (94405500,71443268858,1), (95137655,492492108169,0), (96238800,187265138483,1), (96781955,485337489544,1), (97127100,632303154983,1), 
  (97996500,976139609483,0), (98369555,32419023544,1), (99187200,884684919233,0), (100151100,656670334358,1), (101209500,934663559483,1), (101341800,565215644108,0), 
  (102343500,539604183233,1), (104776655,822226705669,0), (105121800,326209905983,1), (105764400,533486465858,1), (106345355,580006573669,1), (107195855,799311188044,1), 
  (108670055,532723876669,1), (109520555,752028491044,1), (110338200,233510934233,1), (111377700,410302597358,1), (111637355,866709769294,0), (112431155,640250536294,0), 
  (112601255,899683229044,0), (113149355,178725789919,0), (113281655,859555150669,1), (113451755,41128994044,0), (114099300,971162483483,0), (114188855,446764763044,0), 
  (114326100,29863528733,1), (115020455,876767711419,0), (115951500,110327065733,1), (116291700,854096332358,1), (117023855,99921294919,1), (117047700,590723414858,0), 
  (117175055,570052321669,0), (118422455,676127319544,1), (120903300,756523924733,0), (122845055,954224234794,1), (123624900,239524961483,0), (124848455,177377818294,1), 
  (125226455,274846535794,0), (125325900,724794746483,1), (126076955,494151150169,0), (126724500,668698388858,0), (128709000,516273905108,1), (129100955,196042040794,0), 
  (129238200,116341092983,0), (129649055,552943451044,1), (129838055,601677809794,0), (132186600,813760873733,1), (132502955,1073260498294,0), (133240055,401037417919,0), 
  (133812000,894224410733,0), (134090555,620342032294,0), (134152200,560134827983,1), (135904955,872620106419,0), (136042200,979561383608,1), (136609200,782031695483,1), 
  (137492555,419701640419,0), (137662655,679134333169,0), (138631500,832010335733,1), (142222500,658847826983,0), (143186400,430833242108,1), (144244800,708826467233,1), 
  (144750155,350955087544,1), (148152155,150314695669,1), (148799700,307649373608,1), (149909855,1034687771794,0), (150198300,251553015983,1), (151389000,160098325733,1), 
  (152896055,80116481044,1), (153713700,751443108608,1), (154143455,186191478919,1), (154162355,1053351994294,0), (154980000,1064794666358,0), (155603700,93010814858,1), 
  (155976755,227771219044,1), (157002300,36914457233,1), (159378755,27130827169,0), (159856200,228326427983,0), (159870155,1016127239419,0), (160083000,364886322608,1), 
  (160517700,536804549858,0), (161117555,44343387919,0), (161273700,273431632358,1), (161784000,850156107608,1), (161797955,4215309544,0), (162105300,414864962858,1), 
  (162974700,758701417358,1), (164821955,783965049544,1), (165370055,63007610419,1), (166131000,413620681358,1), (166409555,331046583544,0), (166674155,614846455669,0), 
  (168223955,583324657669,0), (168961055,988960426669,1), (169249500,943995670733,1), (169811555,130406191669,1), (170076155,414206063794,1), (171082800,1059817540358,1), 
  (171309600,118518585608,1), (171625955,382684265794,0), (172840500,770833161983,1), (180471155,938878096294,1), (180476100,697627933733,1), (181038155,7222323169,1), 
  (181118700,904904493608,1), (183873155,738237704419,1), (184440155,884440780669,1), (185290655,25886545669,1), (186429600,240354482483,1), (187275155,537597312544,1), 
  (187299000,584190936983,0), (188489700,492736246733,0), (188617055,668039489794,0), (189453600,264721661858,1), (189883355,563416153669,1), (190644300,173266971608,0), 
  (191697755,815694227794,0), (192836700,56200820483,0), (194079155,136316528794,0), (194424300,1012120082858,1), (195099755,615053835919,1), (195421055,266758706044,1), 
  (195591155,526191398794,0), (196465500,85441435733,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 626196799234, [
  (391955,883053905387,0), (1733855,714972212762,0), (2319755,930025532012,0), (3775055,3865335512,1), (4951800,855974116234,0), (5646155,968805638762,1), 
  (5896800,175766896234,1), (6005255,544298267012,0), (7333200,176596417234,1), (7484400,800707279609,0), (8726855,674014613387,1), (9771300,404922072484,0), 
  (11202755,470159827637,1), (13036055,969220399262,1), (14491355,43060202762,0), (15115055,723993253637,1), (15530855,459376054637,1), (16953300,409069677484,1), 
  (17860500,920158303609,0), (18252455,589092401012,1), (18389700,409899198484,1), (19953455,1074362186012,0), (20260800,184062106234,0), (20752200,865098847234,1), 
  (20771100,808380348859,0), (21168000,695150732359,0), (22769555,751989587387,1), (23303700,753113512234,1), (23865755,250336762637,1), (23960255,876106667012,0), 
  (24262655,291709122512,0), (25004700,1037742905359,0), (25023600,981024406984,0), (25793555,297308389262,1), (29063255,176198323262,0), (29257200,132528114109,1), 
  (30353400,76431756484,1), (30669755,35698203887,1), (32351855,826957547762,0), (32734800,474912906859,0), (32862155,110251403762,0), (33542555,951074627387,0), 
  (33788255,206786910137,0), (34605900,249075814609,1), (35154000,759957060484,0), (36477000,23238722359,0), (36514800,987660574984,1), (36571500,817505079859,1), 
  (36590400,760786581484,0), (37813955,780400681637,0), (38291400,1045415974609,1), (39406500,932601118609,0), (39496055,493801176137,1), (40630055,458028083012,1), 
  (40729500,195882780484,1), (43110900,594363930859,0), (43205400,310771438984,1), (43427255,441645043262,1), (45492300,992845081234,1), (47476800,426696998734,0), 
  (47628000,1050807861109,1), (48001055,764432402387,0), (48624755,367506603887,1), (49347900,200859906484,0), (49777655,25743951887,0), (50231255,227006484512,1), 
  (50458055,866567175512,1), (50463000,88045050484,0), (51729300,599341056859,1), (51880500,145593069859,1), (52296300,1053503804359,0), (53104055,64524058637,0), 
  (54110700,997822207234,0), (54238055,28750965512,1), (54483755,362322097637,1), (54578255,988092002012,0), (55981800,771985114984,1), (56662200,885836872234,0), 
  (58112555,894563509262,1), (58533300,659999779984,0), (59024700,263177671609,0), (59303255,1018680588887,1), (63277200,435821729734,0), (64670855,346353818387,0), 
  (65167200,153266139109,0), (65710355,762669670262,1), (65861555,470470898012,1), (66995555,434697804887,1), (67019400,1062006394609,0), (69419700,325910197234,1), 
  (71474855,131715259637,0), (71801100,724391347609,1), (72098555,812648310512,1), (72438755,694130497637,0), (74442155,595002738137,1), (74749500,499176396109,0), 
  (75746255,1038900163262,0), (76053600,897035405734,1), (76577855,509665765262,0), (77088155,870818470637,1), (77163755,724719084512,1), (79039800,558383457484,1), 
  (81553500,559835119234,1), (82838700,1014412627234,1), (83254500,844464512359,1), (83349000,560872020484,1), (84081155,829860871262,1), (85271855,953977950887,0), 
  (85806000,732479177359,0), (86184000,675968059234,1), (86316300,278938570609,1), (87601500,733516078609,1), (88735500,563982724234,1), (89335355,915612604637,1), 
  (90058500,905123235484,0), (90153000,621530743609,1), (91036355,323023540262,0), (92000255,885438778262,0), (92302655,301041233762,0), (92988000,736626782359,0), 
  (93606755,744938658887,0), (94254300,170063939359,1), (94797455,869055738512,1), (94948655,576856966262,0), (96106500,945345484,1), (96725255,916027365137,1), 
  (96786900,114797102734,0), (97372800,512241351859,0), (98180555,1067726018012,1), (98804255,670800219512,0), (99073800,796870744984,1), (100902155,119583515012,0), 
  (101941655,535899366887,1), (102003300,628374291859,0), (102338555,577271726762,1), (102929400,4885570234,0), (103132355,660016446512,1), (103326300,969514803109,0), 
  (103642655,1021169151887,1), (104417555,332044581137,1), (104833355,67427382137,0), (104984555,853087459262,0), (105310800,403366720609,1), (105745500,176700107359,0), 
  (107554955,197143728512,0), (107692200,801847870984,1), (108896855,29062035887,0), (110508300,973662408109,0), (113022000,975114069859,0), (113059800,861677073109,0), 
  (113168255,936246939512,1), (114326100,295114230109,1), (114760800,68447616859,0), (115096055,983218566137,1), (115889855,1065963285887,0), (116858700,239847393484,1), 
  (117274500,69899278609,0), (118748700,1035150652234,1), (120199055,283310222387,0), (120600900,866032058359,1), (121389755,407427302012,1), (121900055,768580007387,0), 
  (123001200,129935860984,1), (123090755,892697087012,0), (125382600,528417011359,1), (125817300,301750398109,0), (125925755,264334929512,0), (127116455,388452009137,0), 
  (127915200,473150174734,1), (128331000,303202059859,0), (130032000,587831452984,1), (130499555,587122288637,1), (131028755,642285435137,0), (131123255,190196490137,1), 
  (131425655,683657795012,0), (132167700,645794232859,0), (132729755,49696370762,0), (132956555,689257061762,1), (137927255,1053416780762,1), (138650400,592808578984,1), 
  (139330800,706660336234,0), (139873955,794398848512,0), (141183000,537541742359,1), (141768900,934985991484,0), (142317000,368008387984,0), (142406555,750434235512,0), 
  (145435500,710185800484,0), (146134800,767319059359,0), (147415055,502614836762,0), (147835800,1051948452484,1), (148019855,411678597137,1), (148516200,87941360359,1), 
  (148605755,626731916387,1), (150217200,372570753484,1), (150273900,202415258359,1), (150368400,996681615859,0), (152069400,203452159609,0), (153973355,1032263995262,0), 
  (155164055,78522225512,1), (155584800,432399955609,0), (156940655,417692624387,1), (157734455,500437344137,1), (158722200,717858869734,0), (159837300,605044013734,0), 
  (160777355,817625436512,1), (161273700,605873534734,0), (161401055,420699638012,1), (161741255,302181825137,0), (163442255,787451610137,0), (163636200,1061073183484,1), 
  (163655100,1004354685109,0), (163744655,203054065637,0), (164089800,777688071859,0), (165275555,208653332387,1), (165729155,409915865012,0), (165880355,117717092762,0), 
  (166187700,949087848484,1), (166919855,534032944637,1), (167907600,99139893859,0), (170440200,43873057234,1), (172873355,76759493387,1), (173024555,862419570512,0), 
  (173237400,272406092734,1), (173383655,437912198762,1), (174574355,562029278387,1), (174801155,123731120012,1), (175254755,324993652637,1), (177489900,445050150859,0), 
  (178038000,955931396734,0), (178883555,857235064262,0), (178964100,332442675109,1), (179261555,126738133637,1), (179361000,219213058609,1), (179398800,105776061859,1), 
  (179677355,939979784012,1), (181855800,277383218734,0), (181912500,107227723609,0), (182290500,50716605484,0), (182909255,352989986387,0), (183216600,505086733234,1), 
  (183613500,391857116734,0), (184099955,477107066012,1), (184251155,184908293762,0), (184837055,399961613012,1), (185994900,790338267109,1), (187331855,967976117762,0), 
  (188106755,278851547012,1), (189940055,777912118637,1), (190204655,805493691887,0), (190360800,622671334984,0), (191244155,143950694387,1), (191641055,185323054262,0), 
  (192019055,532684973012,1), (192231900,396834242734,1), (192434855,268067774012,0), (193720055,1017954758012,0), (194613300,795315393109,1), (194764500,341567406109,0), 
  (195048000,568648779859,0), (196465500,626196799234,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 292194066886, [
  (3175200,2221452532636,1), (3264755,1402897139648,1), (3572100,37427429761,1), (3775055,1531680274898,1), (10319400,1711919258386,1), (11907000,2676548491261,0), 
  (13243955,1047032630648,1), (16532555,1517682108023,1), (21635555,2805513460523,1), (24607800,692852709886,0), (28179900,438086072761,0), (28212755,513235867148,0), 
  (32125055,2578432086773,1), (35721000,978104243761,1), (37705500,2992284921886,0), (41026955,1232119503773,1), (42468300,2652596072386,0), (46040400,2397829435261,0), 
  (47434055,3208349596148,0), (47944355,103556183273,0), (51993900,1973218373386,1), (52196855,98890127648,1), (53954555,183190199273,1), (56756700,1633529523886,1), 
  (56846255,1990820148398,0), (62119355,2243720363273,0), (66825455,1634955639398,1), (67222355,297975167648,1), (69854400,699385187761,0), (70114055,2105605116773,1), 
  (75014100,1409247783511,0), (78586200,1154481146386,1), (79776900,1069558934011,1), (83349000,814792296886,0), (88905600,2574206337886,1), (91287000,2404361913136,0), 
  (91489955,314461897523,1), (97637400,3029302296511,1), (101015555,562696056773,0), (101525855,691479192023,1), (106118555,1850527409273,0), (106766100,1300373152261,1), 
  (110338200,1045606515136,0), (114307200,1840391323261,0), (115700855,2831643372023,0), (115984355,28899293273,1), (120293555,757115041148,0), (124626600,26539966636,1), 
  (125906855,2173729528898,1), (128198700,3005349877636,1), (128288255,618999794648,1), (128595600,821324774761,0), (128741855,14901126398,0), (131770800,2750583240511,0), 
  (133358400,481635925261,1), (134152200,2580738815761,1), (134355155,1431515614148,0), (136930500,226869288136,0), (139004555,89869086773,0), (140818955,907050961898,1), 
  (142884000,3035834774386,1), (145071455,902384906273,0), (149494055,3096364261148,0), (149631300,1476750054886,0), (152012700,1306905630136,1), (153203400,1221983417761,1), 
  (154597055,1150619065523,1), (158339255,1017169874648,0), (160347600,712450143511,1), (160744500,1762001588761,1), (161117555,1359036216773,0), (164316600,1507234951636,1), 
  (165313355,621488357648,1), (173875055,1345038049898,1), (174385355,1473821185148,1), (179488355,2761652537648,0), (181869755,1206922803398,1), (182177100,233401766011,0), 
  (182380055,1335705938648,1), (185749200,3212211677011,0), (186939900,3127289464636,0), (187733700,1992815807011,0), (187936655,2019438622898,0), (190512000,2872522827511,0), 
  (192586055,677792095523,1), (193549955,202476562523,1), (196068600,1398360320386,0), (198450000,1228515895636,0), (198652955,1490307915023,0), (203212800,888827046136,0), 
  (208178555,1738542074273,0), (213929100,124527134761,1), (214326000,1174078580011,0), (216310500,3188259258136,0), (217501200,3103337045761,1), (221470200,664545305761,1), 
  (223487555,2368459583648,0), (227456555,1932961058648,1), (231789600,2084270497261,1), (232186500,3133821942511,0), (236755355,2483244552023,0), (238933800,1574737223011,0), 
  (240521400,2539366455886,1), (241315200,1404892798261,1), (246167555,1265715104273,1), (247981955,2082896979398,1), (250047000,1859988756886,1), (251724155,1949447788523,0), 
  (252234455,2078230923773,1), (256794300,300904037386,0), (256827155,3702592898,0), (257191200,1350455482636,0), (260366400,46137400261,0), (266319900,2855102886511,1), 
  (267510600,2770180674136,0), (269892000,2600336249386,0), (271479600,331388934136,0), (277069055,2956382592398,1), (278226900,2005880762761,0), (279814500,2970509995636,0), 
  (280811255,2822933401523,0), (281038055,2520884067398,0), (284180400,1581269700886,1), (285233855,1783336208273,1), (287752500,1326503063761,1), (289032755,2382768820898,0), 
  (289486355,1778670152648,0), (291073955,2897901361898,0), (291244055,1862970224273,1), (292912200,2036365659511,0), (294102900,1951443447136,1), (294589355,3066501505148,0), 
  (294896700,816969789511,0), (296087400,732047577136,0), (296347055,3150801576773,1), (296857355,46008163898,0), (299238755,1724854977773,1), (299749055,1853638113023,0), 
  (301563455,2670819988148,1), (304341755,3012686330273,1), (305305655,2537370797273,1), (305613000,52669878136,0), (307063355,2621670868898,1), (310408655,591625601648,1), 
  (312166355,675925673273,0), (313947900,2691790939636,0), (321092100,2182257665386,0), (329289755,2123025057773,0), (330650555,310729053023,0), (334392755,177279862148,0), 
  (334449455,910161665648,1), (338815355,2371259217023,0), (339495755,1465111214648,0), (342921600,1703209287886,0), (344655455,252247822523,1), (344825555,2450893233023,1), 
  (347684400,1363520438386,0), (349668900,144124568386,1), (350438855,633931172648,1), (352820255,2312777986523,0), (357210000,684142739386,0), (358887155,3125293806023,0), 
  (359194500,2698323417511,1), (363536555,1783647278648,0), (363990155,1179548610398,0), (365544900,89687252761,1), (365747855,1263848682023,0), (366338700,2188790143261,1), 
  (367529400,2103867930886,0), (374196155,521634767273,1), (374673600,1594334656636,1), (377055000,1424490231886,0), (378642600,2389119464761,1), (378845555,2413564788023,1), 
  (382360955,2582164931273,1), (382871255,2710948066523,1), (385389900,830034745261,1), (386977500,1794663978136,1), (387974255,765202870898,0), (389335055,2186483414273,0), 
  (393077255,2053034223398,0), (394438055,240738218648,1), (394915500,150657046261,1), (398407055,3038816241773,1), (400075200,860519642011,0), (406401755,2900700995273,1), 
  (409203900,2365167045886,1), (410791500,96219730636,0), (411504755,954955799648,0), (412776000,2110400408761,0), (414363600,3075029641636,0), (417538800,1770711559261,1), 
  (419126400,2735340792136,1), (419329355,1851771690773,1), (421710755,297041956523,1), (422164355,2926519836398,0), (428255100,1006411647886,1), (436986900,1461507606511,1), 
  (441555755,1353125879648,1), (448019555,828661227398,0), (453259800,2456621736136,1), (456831900,2201855099011,1), (456864755,1983043389023,1), (457091555,1680994054898,0), 
  (465086255,1542878808398,0), (467807855,1151863347023,0), (469678955,2701927025648,0), (470642855,2226611492648,0), (472707900,2147417783386,1), (473501700,1012944125761,1), 
  (474692400,928021913386,1), (475745855,280866297023,0), (480645900,503410851511,1), (481359155,1697480784773,0), (484218000,248644214386,0), (485271455,529100456273,1), 
  (485408700,163722002011,1), (494140500,618817960636,0), (495477455,3104763161273,0), (500094000,194206898761,0), (501601055,1416584236148,1), (509222700,1698854302636,0), 
  (510446255,2570966397773,1), (512001000,2578561323136,1), (517954500,2153950261261,1), (519939000,934554391261,0), (521526600,1899183624136,0), (523260455,56273486273,0), 
  (524224355,2814534501398,1), (525074855,873455361398,0), (528873755,1472887974023,0), (529327355,868789305773,0), (530177855,2161286713898,0), (534227400,3149064390886,1), 
  (534430355,2156620658273,0), (534487055,2889502461773,0), (537799500,2894297753761,0), (538852955,1117023465023,1), (539387100,625350438511,0), (544149900,285661589011,0), 
  (544636355,1498706815148,0), (547722000,30894951886,0), (553675500,2839860438136,0), (557247600,2585093801011,0), (560422800,1280775718636,0), (562010400,2245404951511,0), 
  (563994900,1026009081511,0), (565582500,1990638314386,0), (571682255,1857059887148,0), (573520500,346631382511,0), (576841955,644196495023,0), (578146055,1332595234898,0), 
  (582908855,1456712314523,1), (587808900,2561141382136,0), (588011855,2744543667023,1), (588999600,2476219169761,1), (589396500,292194066886,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1989020941714, [
  (396900,2855663006464,0), (3775055,2433113421152,1), (5362655,834833834402,1), (5499900,2911655673964,0), (8505000,2082342054214,1), (10125455,2507148170402,0), 
  (10919255,1708008377027,1), (16078955,1363964542277,0), (21319200,498371704714,0), (21635555,2237139084902,0), (25515000,2268984279214,0), (27985955,2311173834152,0), 
  (31558055,331833038027,0), (31638600,396029551339,1), (33906600,2576632880089,0), (36741600,452022218839,1), (39496055,2041164748652,1), (41083655,442885161902,0), 
  (42071400,79359909589,0), (45449555,897981120527,0), (47174400,135352577089,0), (48227855,2951356665902,0), (49418555,135858701777,0), (51880500,2558279727964,0), 
  (58944155,246910825652,1), (62516255,1501146577652,1), (63310055,702006784277,1), (64524600,2912588885089,1), (65828700,2064611042839,1), (68890500,2744921952964,1), 
  (73823400,1505617578964,1), (75014100,871967225089,1), (77995355,469015073402,0), (83948855,2559407993402,0), (88508700,1235608493464,0), (91343700,2344574380339,1), 
  (94405500,3024885290464,0), (94665155,3088538701277,0), (98374500,1990576293589,1), (109544400,1897566251464,1), (115668000,24611523589,1), (116097755,913223568902,1), 
  (118082255,532162359527,0), (119126700,1571564498464,1), (121338000,2242543297339,1), (127607855,643214483402,1), (128798555,1061293067402,1), (135626400,1105892147089,1), 
  (138721055,2389563568652,0), (141750000,2466513967339,1), (142884000,323239083589,1), (143086955,2844659527277,1), (146853000,2522506634839,1), (148213800,3184153322464,1), 
  (151275600,630887684464,0), (152612555,2955711651152,1), (152919900,2373503925214,0), (154110600,1739853571339,0), (154337400,1311198594589,0), (155390855,1775510648402,1), 
  (156378600,686880351964,0), (156581555,2193589232402,0), (159440400,1367191262089,0), (160947455,2648685191027,0), (164519555,669344394902,0), (166107155,2304641356277,1), 
  (166244400,1441848152089,0), (169679255,325300560152,1), (170473055,2759737314902,1), (173251355,1579536312152,1), (179001900,1581829820839,0), (182007000,752516201089,1), 
  (185125500,2942451641089,1), (186259500,799176757339,1), (191589300,426514448089,1), (192302555,1801640559902,0), (194651100,1106825358214,0), (196295400,2849441598964,0), 
  (197486100,2215791245089,0), (199049855,3092893686527,0), (202815900,1843128935839,1), (206194055,2367788642402,1), (207384755,2785867226402,1), (210163055,1605666223652,0), 
  (212681700,2598096735964,0), (216367200,482818185964,1), (217104300,706477785589,0), (218101055,81421386152,1), (223260755,2970954099527,0), (224054555,2171814306152,1), 
  (225245255,2589892890152,1), (226832855,991613303402,0), (233433900,2179084940839,0), (233604000,240805434214,0), (234567900,35810057089,1), (235961555,3119023598027,1), 
  (241121255,2774979763277,1), (242311955,3193058347277,1), (246191400,2319066609589,1), (247892400,2337730832089,1), (249253200,2999377519714,1), (250047000,1499085101089,1), 
  (252088200,874766858464,0), (254356200,3055370187214,0), (255150000,1555077768589,0), (255409655,1324769675027,1), (256057200,3074034409714,1), (259775555,1779865633652,0), 
  (260479800,1182415459339,0), (261273600,2915699588839,0), (263541600,1862726369464,0), (263744555,1017743214902,1), (265185900,371766062089,1), (268110455,1472839173527,0), 
  (268644600,1918719036964,0), (270288900,427758729589,1), (270491855,2308996341527,0), (273010500,1751052104839,0), (273270155,1128795338777,0), (274460855,1546873922777,0), 
  (276412500,1788380549839,0), (276842255,2383031090777,1), (277636055,1583891297402,1), (278032955,2801109674777,0), (279134100,3111673925089,1), (283986455,1657926046652,0), 
  (292321355,1350899586527,0), (293422500,1975022774839,1), (294159600,2198682374464,1), (296370900,2869661173339,0), (306212855,1917047669027,1), (307403555,2335126253027,1), 
  (307597500,1052699112964,1), (314547755,1610021208902,0), (315081900,3074967620839,1), (316135355,11741622152,0), (319707455,1265977374152,1), (319788000,2264318223589,1), 
  (320184900,3130960288339,1), (330423755,1795108082027,1), (333995855,3049343834027,1), (335186555,233845869902,1), (340596900,121354410214,1), (342808200,792333209089,1), 
  (343124555,1943177580527,0), (345870000,1472644119214,0), (345902855,762976577777,1), (348284255,1599133745777,0), (351856355,2853369497777,1), (353127600,689991055714,1), 
  (353354400,261336078964,1), (357039900,1379634077089,0), (359251200,2050612875964,0), (359794355,1329124660277,0), (360985055,1747203244277,1), (363560400,373321413964,0), 
  (368129255,1022098200152,0), (368266500,2796248564839,0), (370907555,3075473745527,0), (373426200,1128289214089,0), (375273455,296993156027,0), (377111700,2246587212214,0), 
  (377654855,1133150324027,0), (377848800,2470246811839,0), (384005255,1207185073277,0), (385989755,826123863902,1), (389075400,653284751464,1), (389245500,1948581792964,1), 
  (391149455,482080029152,0), (393133955,101018819777,1), (395312400,1799579083339,0), (395515355,937175987777,0), (396503100,1165928729464,0), (399484355,175053569027,1), 
  (400415400,1855571750839,1), (403533900,811930642714,1), (409997700,1529569997839,1), (413375855,741201651527,1), (414760500,2228545130464,1), (416121300,2890191818089,1), 
  (416801700,1604226887839,0), (417344855,3212655780902,1), (421224300,2946184485589,1), (421710755,434175191402,0), (422018100,1445892066964,1), (423298355,2069472152777,0), 
  (424286100,392918847589,0), (424489055,2487550736777,1), (429389100,448911515089,0), (437157000,318573027964,1), (439571255,238200855152,0), (439878600,1641866403214,0), 
  (441158855,1873497816527,0), (442349555,2291576400527,1), (444730955,3127733568527,1), (449096855,349252979027,1), (449914500,458554696714,1), (450287555,767331563027,0), 
  (453065855,2820707108402,1), (454167000,505215252964,1), (456637955,841366312277,1), (457431755,42226518902,0), (459019355,1677523480277,1), (459496800,132552943714,0), 
  (460210055,2095602064277,1), (465393600,1921829740714,1), (466957355,153278642777,1), (469735655,2206654188152,0), (473307755,227313392027,0), (475429500,738518034214,1), 
  (475826400,1605160098964,0), (478070555,1899627728027,0), (480532500,794510701714,0), (482436455,2354723686652,0), (487596155,2010679851902,1), (488786855,2428758435902,0), 
  (492358955,449417639777,1), (494740355,1285574807777,0), (498312455,2539810559777,0), (500296955,2158749350402,1), (502678355,2994906518402,1), (503552700,2556102235339,1), 
  (506614500,2836597339,1), (507578400,3031417768339,1), (510219455,253443303527,1), (513791555,1507679055527,1), (513872100,2453760081964,0), (516140100,1400786862589,0), 
  (519995700,580805354089,0), (520538855,2798932182152,0), (523964700,2780072905339,0), (530461355,893626135277,0), (531652055,1311704719277,1), (535815000,1401097932964,1), 
  (537232500,338792602339,1), (544749755,2676992595152,1), (545543555,1877852801777,0), (549990000,478774271089,1), (557450555,2825062093652,1), (563800955,2899096842902,0), 
  (564594755,2099957049527,1), (570742200,59762475964,1), (574120355,2211009173402,1), (575505000,758737608589,1), (576865800,1420384296214,1), (576898655,1030808170652,0), 
  (579927600,2100695206339,1), (580470755,2285043922652,1), (580608000,814730276089,1), (581264555,1485904129277,0), (581571900,609734898964,1), (581968800,1476376963714,0), 
  (582455255,1903982713277,0), (584042855,305703126527,0), (585030600,2156687873839,1), (586674900,665727566464,1), (589396500,1989020941714,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 3403793655659, [
  (89555,11857103517412,0), (1852200,1412839565534,1), (2192400,5622554950409,1), (3019055,5744052198037,1), (3288600,6731935597784,0), (3723300,3548026619534,1), 
  (3775055,4618495891162,0), (4436555,1882113492412,1), (4743900,2165007732284,0), (5192555,756557185537,0), (5476055,5589035461162,0), (5570555,7199861553037,0), 
  (5783400,4908129989159,0), (6520500,11693819149409,1), (6893555,1727096755537,0), (6955200,8509910171159,0), (8391600,13829006203409,1), (8486100,6435381840284,1), 
  (8594555,2697636325537,1), (8599500,3167898621284,0), (10673555,10111480263037,0), (10886400,12005200594784,0), (12417300,9930672263909,1), (13248900,9322737061034,0), 
  (13494600,6913911767159,1), (13589100,13532452445909,1), (13702500,10264969226909,1), (15398555,6579794605537,1), (17104500,10325627950034,0), (18328055,466743286162,1), 
  (20596055,11102239407412,1), (20785055,311726549287,0), (21867300,13212983170784,1), (22297055,12072778977412,1), (23114700,5294997845534,1), (23147555,12558048762412,1), 
  (23814000,3828404717534,0), (26346600,10256881397159,0), (26630100,2088173349659,1), (27045900,8790288269159,1), (27589055,4193884829287,1), (28250555,1457502430537,0), 
  (28439555,4679154614287,0), (29521800,2840341516409,0), (31449600,3341786960909,0), (32148900,1875193832909,0), (34284600,5727696737159,1), (34487555,9686869201162,0), 
  (35243555,8561312894287,0), (36188555,10657408771162,0), (36944555,9531852464287,0), (37403100,13957063507784,0), (38456555,7280739850537,1), (38839500,5263994498159,1), 
  (39727800,3022317685784,1), (40063055,6640453328662,0), (41674500,7649904274409,0), (44490600,5909672906534,1), (45076500,7710562997534,1), (45260555,11162898130537,0), 
  (45449555,372385272412,0), (46111055,11648167915537,1), (46867055,10522611608662,1), (50784300,6722499796409,1), (52064555,1032891368662,1), (52371900,3014229856034,1), 
  (53198555,6350639429287,1), (53562600,10742151182159,1), (53765555,2003430938662,1), (55372055,1363144416787,0), (55773900,3074888579159,0), (56600555,8291718569287,1), 
  (56700000,9085494055034,0), (57834000,4434991948784,0), (58301555,9262258139287,0), (58571100,11220681109034,1), (59005800,8036772130784,1), (59057555,8136701832412,1), 
  (59364900,2360463617909,1), (60045300,10779894387659,0), (60102000,9146152778159,0), (60569555,5885589218662,0), (60650100,2694760580909,0), (61420055,6370859003662,0), 
  (62176055,5245302696787,1), (62181000,620232250034,1), (62937000,11532062554409,0), (63768600,10924127351534,1), (64255055,12659146634287,1), (64467900,9457534223534,1), 
  (65672555,8797207928662,0), (66523055,9282477713662,1), (67279055,8156921406787,1), (67284000,7717302855659,1), (68531400,13811482572284,0), (69074555,10738287068662,1), 
  (70308000,9328128947534,1), (71423100,551485697159,1), (71531555,10583270331787,0), (73294200,2686672751159,1), (73634400,6896388136034,1), (74177555,13649905778662,0), 
  (75217055,3344662705537,0), (75878555,608280306787,0), (77225400,6181963174784,0), (78397200,9783743356784,0), (79928100,7709215025909,1), (80041500,4441731806909,1), 
  (80627400,6242621897909,0), (81265055,8352377292412,1), (82115555,8837647077412,1), (83533055,4975708371787,1), (83859300,11204505449534,0), (84383555,5460978156787,1), 
  (84690900,10596570246659,0), (84936600,8187744952784,0), (85730400,13339692503534,1), (87601500,1462714515659,0), (88069055,12234535572412,0), (88546500,11599461135659,1), 
  (89302500,8499126398159,0), (89567100,10216442248409,0), (89770055,13205075142412,0), (90526055,12079518835537,0), (90620555,13690344927412,1), (90890100,4790856457784,0), 
  (92227055,13050058405537,0), (92364300,4350069736409,1), (92888555,10313676006787,1), (93309300,474651314534,0), (93644555,9188119699912,1), (94556700,6568831031159,0), 
  (96087600,4494302700284,0), (96574055,3075068380537,1), (98072100,3362006535284,0), (98842055,13710564501787,1), (99659700,13665901636784,0), (99692555,183669244912,0), 
  (99881555,3405321428662,1), (100543055,668939029912,0), (105079055,7927766230537,0), (106496555,4065827524912,1), (106992900,3209685741659,1), (107347055,4551097309912,0), 
  (108386555,8258019278662,0), (110281500,6537827683784,0), (110938055,9713828633662,1), (111505055,5366620143037,1), (111788555,10199098418662,0), (111883055,11809924510537,0), 
  (112587300,5489105759534,0), (113584055,12780464080537,0), (114151055,8433255589912,1), (115190555,12140177558662,0), (116518500,8984396183159,1), (116702555,9889064944912,0), 
  (117350100,8376460980284,1), (118403555,10859604514912,0), (119334600,7244164815284,0), (121994555,2010170796787,0), (122112900,11263816201034,0), (123506555,13771223224912,1), 
  (123889500,6780462576284,0), (124357055,244327968037,1), (125113055,13130936703037,0), (125207555,729597753037,1), (126814055,89311231162,1), (128042555,7017885383662,0), 
  (128520000,8809159871909,0), (128798555,5892329076787,0), (129460055,3155946678037,1), (129743555,7988424953662,1), (130447800,9310605316409,1), (130499555,6862868646787,1), 
  (130594055,8473694738662,1), (131487300,12053727573284,0), (131544000,10419985963784,0), (131917055,3000929941162,1), (131978700,7236076985534,1), (133415100,12555173017784,0), 
  (133623000,1894065435659,1), (134870400,7988245152284,0), (136547555,11870583233662,1), (137440800,8656839078284,1), (137781000,12866554463159,0), (137965055,8008644528037,0), 
  (138721055,6883088221162,0), (138726000,8991136041284,0), (139973400,1073150716034,0), (140422055,7853627791162,0), (144202055,2225846256787,0), (146172600,9279601969034,1), 
  (147320555,13346612163037,0), (148076555,12221055856162,1), (148138200,4021164659909,1), (148360055,3041369089912,0), (149777555,13191595426162,1), (149782500,12691318151909,1), 
  (151370100,8983048211534,0), (152069400,7516455083534,0), (153241200,11118235265534,0), (153463055,5952987799912,0), (154408055,8049083676787,1), (154545300,1566508330784,0), 
  (154677600,2425166255909,0), (155301300,12478338635159,0), (156378600,9461578138409,0), (159308100,4453863551534,1), (159511055,10960702386787,0), (159988500,12873294321284,1), 
  (160267055,9835146079912,0), (161212055,11931241956787,1), (161968055,10805685649912,0), (162062555,12416511741787,1), (162332100,6064689643409,1), (163480055,8554573036162,1), 
  (164330555,9039842821162,0), (165086555,7914286514287,0), (167529600,5768135885909,1), (167643000,2500652666909,0), (168772055,675678888037,1), (168966000,11087231918159,0), 
  (169622555,1160948673037,0), (170284055,12436731316162,1), (171134555,12922001101162,1), (171323555,2131488243037,1), (171890555,11796444794287,0), (172538100,6246665812784,1), 
  (175807800,5448666610784,0), (176148000,9658381995659,1), (177395400,1740396670409,0), (177938555,2791994339287,1), (178222055,7624472614912,0), (178434900,4483518927284,0), 
  (178789055,3277264124287,1), (181723500,7811660869409,1), (182857500,3161158763159,1), (183230555,8925265233037,0), (183594600,9946847923409,0), (184029300,6762938945159,1), 
  (184081055,9410535018037,0), (185498555,5548596312412,0), (185593055,7159422404287,1), (186632555,10866344373037,1), (186826500,896566433159,1), (187960500,10258229368784,1), 
  (188792100,9650294165909,1), (188905500,6382810946909,0), (189491400,8183701037909,1), (191683800,10402462332659,0), (192302555,9430754592412,0), (193554900,12537649386659,1), 
  (193668300,9270166167659,1), (194381555,2832433488037,0), (194948555,12497390039287,0), (196465500,3403793655659,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 11703571988503, [
  (661500,10524096816628,0), (3496500,11474416812253,1), (3775055,3021961979279,0), (4209755,13850218042904,1), (5116955,1722517332779,1), (5670000,13604211979753,0), 
  (5953500,1088295441628,0), (6048000,10928488304128,1), (8008655,2474685499529,1), (9922500,8023609452253,1), (10125455,2201047259654,0), (10295555,11311987473029,0), 
  (11151000,9836631287878,1), (12001500,313211757253,0), (12374555,2786066944904,0), (14755955,4229744555279,1), (15266255,3538235111654,1), (16078955,12816323806529,0), 
  (17477555,9883137550529,0), (17860500,7882072431628,1), (20766155,13211279492654,0), (20879555,9943796273654,0), (21276455,12519770049029,1), (21357000,7652917255378,1), 
  (21924000,10645414262878,1), (23260955,11387473884029,0), (23487755,4852507446029,1), (23530500,9782712422878,0), (24475500,10099485754753,0), (24527255,7595629702904,0), 
  (25869155,6296185056404,0), (27027000,9553557246628,1), (27589055,3446573041154,1), (27783000,4202109895378,0), (31185000,8144926898503,1), (37965155,12739489423904,1), 
  (39217500,3831417698503,0), (39784500,6823914706003,0), (42336000,6277986197878,0), (42538955,2389763287154,1), (42614555,4882162821779,1), (44523455,1257467122154,1), 
  (44920355,3833440897529,1), (45171000,7228306193503,0), (45449555,7268072598029,1), (45643500,380610338503,1), (48341255,8020240764779,1), (48851555,7328731321154,0), 
  (49045500,4323427341628,0), (49990500,4640200673503,0), (50023355,10930511503154,0), (52447500,8266244344753,1), (52731000,9762492848503,1), (56846255,1165805051654,0), 
  (56983500,4181890321003,0), (57645000,3002415149128,1), (57791255,11302551671654,1), (58603955,6568475324654,0), (59535000,3635961812878,1), (60196500,2456486641003,0), 
  (60475055,8703662378654,1), (61609055,4053160272404,1), (62748000,1910558132878,1), (63031500,3406806636628,1), (63291155,6963431010779,1), (63877055,8764321101779,0), 
  (64330655,9706553267654,0), (64638000,2544104796628,0), (65299500,1364629624753,1), (65956055,238400573654,1), (66182855,7715599177529,1), (66433500,7349623639753,0), 
  (66712055,11150230878029,0), (67851000,818701116628,1), (68040000,6486921799753,1), (68701500,5307446627878,1), (70308000,4444744787878,0), (71059055,7335471179279,0), 
  (71253000,4761518119753,0), (71361455,3292904275904,0), (71442000,10429738802878,1), (71536500,6257766623503,1), (74083055,8946297271154,0), (75387155,13406735378279,0), 
  (75505500,13193080634128,1), (76558955,2996350518404,0), (77069255,2304841074779,1), (78057000,12647152126003,1), (78246000,4303207767253,1), (78340500,131235587878,1), 
  (78907500,3123732595378,0), (79450655,3748518685154,1), (79866455,10450633604654,0), (80514000,2261030755378,0), (80608500,12101223617878,0), (80797500,3757279259128,1), 
  (81567455,3474880445279,1), (82498500,12734770281628,1), (83816555,4059900130529,1), (84010500,2031875579128,0), (84496955,12479330900279,1), (84553655,10845589290779,1), 
  (84766500,10692593269753,0), (85711500,11009366601628,1), (85900500,2665422242878,1), (87105155,7388042072654,0), (87520955,77991950279,0), (88144655,10131164329529,0), 
  (88168500,623245231003,0), (88452000,2119493734753,0), (88546500,11959686597253,1), (89113500,940018562878,1), (89397000,2436267066628,0), (91376555,1080882839279,1), 
  (91948500,1890338558503,1), (92321555,11217629459279,1), (92718455,13793603234654,1), (93077555,8117294721779,0), (93247655,3216069893279,0), (94216500,13860326588503,1), 
  (94929755,6126340631654,0), (95610155,533606359529,1), (95917500,8825652569128,1), (95969255,8869462888529,1), (96106500,481708210378,1), (96768000,13314398080378,0), 
  (97726955,259968119654,1), (97807500,9459199232878,1), (98374500,12451696240378,0), (98658000,13947944744128,1), (98752500,9775972564753,1), (99319500,12768469572253,1), 
  (101871000,12222541064128,1), (101922755,5472574393529,1), (103477500,11359839224128,1), (103761000,12856087727878,1), (106312500,12310159219753,0), (106974000,11130684047878,0), 
  (108783455,3960150230279,1), (109407155,1157567654,0), (109525500,10584755539753,0), (109809000,12081004043503,1), (110376000,1061336009128,0), (113980955,3663596472779,1), 
  (114056555,6155996007404,1), (114510155,7098228173279,1), (115668000,5637699676003,1), (116362355,5107274083154,0), (118881000,3912295996003,0), (119027255,12394408687904,1), 
  (119637000,12573013686628,1), (119731500,8401041507253,1), (119783255,9294073950404,0), (120293555,8602564506779,0), (121465355,12204344688779,1), (121621500,9034588171003,1), 
  (122566500,9351361502878,1), (124173000,8488659662878,1), (124834500,7309184491003,1), (124942955,745237904654,0), (127664555,6398630899904,1), (127669500,8259504486628,1), 
  (130045955,7842308510279,1), (130140455,448684147154,0), (131827500,6850874138503,0), (132295055,8427328195529,0), (132489000,5671398966628,0), (134733155,8237264196404,1), 
  (135148955,927214074029,0), (135229500,10793691141628,1), (135243455,7545754752779,1), (135319055,10038154287404,0), (135324000,6621718962253,1), (137398055,1512233759279,1), 
  (137592000,4579541950378,0), (137624855,8989432363154,1), (137875500,6075790454128,1), (138135155,8297922919529,0), (139198500,3716840110378,0), (140289755,2264401926029,0), 
  (140427000,5529861946003,1), (140994000,8522358953503,1), (141556055,12484722786779,1), (141726155,7583497958279,1), (142033500,4667160106003,1), (142501055,8609304364904,0), 
  (142727855,2074337926904,0), (145152000,7113728605378,0), (145246500,2941756426003,0), (145530000,4438004929753,1), (146829155,668403522029,0), (148000955,4270183704029,0), 
  (148284455,10113640698404,0), (148511255,3578674260404,0), (148932000,8380821932878,1), (150892655,5022351870779,0), (153090000,6972191584753,0), (153103955,11367254309654,0), 
  (153184500,2800219405378,0), (153557555,12309486475529,1), (154035000,7288964916628,1), (155358000,4930014572878,0), (155938955,13753164085904,1), (155995655,12119422476404,0), 
  (156165755,7218197647904,1), (158150255,6085901482904,0), (158854500,4700859396628,0), (159057455,7970365814654,1), (159586655,11404997515154,0), (161406000,4154930888503,0), 
  (162988655,11465656238279,1), (163012500,3292229048503,1), (163107000,13132421911003,0), (163763555,12491462644904,1), (163957500,3609002380378,1), (164670755,363761934779,0), 
  (166144955,13935140255279,1), (166414500,7235046051628,0), (167052155,1807439545154,1), (168091655,4550561802029,0), (168210000,12040564894753,1), (170950500,3150692027878,0), 
  (171045000,12990884890378,1), (171418055,2118820990529,0), (171895500,3467465359753,1), (172741055,10705400241779,1), (173364755,6746407579154,1), (175046855,9656678317529,1), 
  (175216955,4755453489029,1), (176053500,2058835011628,1), (176148000,11899027874128,0), (176620500,5051332019128,0), (178605000,1512906503503,1), (179266500,333431331628,1), 
  (179923055,9276550319279,0), (180225455,5233983415904,0), (182304455,10720227929654,1), (182814755,10028718486029,1), (184275000,3413546494753,1), (185422955,4937429658404,0), 
  (185498555,7429829193029,0), (186632555,2779327086779,0), (187204500,191894311003,1), (188811000,13341357512878,1), (189354155,8432720082029,1), (190469255,13668241873529,1), 
  (190601555,514734756779,0), (190606500,4134711314128,1), (191206355,6441765991904,1), (191735555,9876397692404,1), (191929500,1775760970378,0), (192680555,6000979270529,1), 
  (193077455,8576953045904,0), (194481000,1229832462253,0), (196309355,13538836597529,1), (196465500,11703571988503,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 4750127392333, [
  (510300,3185132335708,0), (3775055,503573059469,1), (5409180,13383076867483,1), (6632735,7586085571544,1), (8470980,3993106527733,1), (9694535,9769799604044,1), 
  (10001880,24520018433233,1), (15409895,23934824628194,0), (17384220,1879756614058,0), (18064620,25014993613933,0), (18573755,11058190883219,0), (19901700,19381011410083,0), 
  (21976920,13016698179808,1), (23948915,8165982964619,1), (27010715,10349696997119,0), (28065335,22872083799044,1), (28474740,18310991534158,1), (29494175,13802391517394,0), 
  (29970455,2371861731719,1), (30276635,7634612550044,0), (31536540,8921021194408,1), (35923955,23432570400719,0), (42150780,1591021091983,0), (42490980,547691054233,0), 
  (44021880,21074602959733,1), (45279455,13290431894219,0), (47389860,10745635586008,1), (47660855,6581577116594,0), (47798100,9493639540708,1), (50213520,2085996272683,1), 
  (51028835,14028041967419,0), (52390800,20630581106458,1), (52457675,4958349685769,1), (53275320,17917923008308,1), (53581500,16978925974333,0), (53819640,16248594947908,0), 
  (53852495,9316072355069,0), (54227880,14996598902608,0), (54806220,13222937838433,0), (55179275,15306727850894,1), (55519475,7142063718269,0), (55758780,10301613732733,0), 
  (56403995,11135834048819,1), (56643300,7588955634583,1), (57902040,3728634494908,1), (59363735,3157998783419,1), (61915235,4977760477169,0), (64977035,7161474509669,1), 
  (70488275,1003400938019,1), (71304755,6630104095094,0), (73550075,3187114970519,0), (73686155,25143146392844,1), (73993500,4822917860083,1), (77054135,7367714168294,1), 
  (82294380,4587562014358,0), (82600560,3648564980383,0), (83008800,2396568935083,0), (84131460,24175476885883,0), (84437640,23236479851908,0), (84539700,22923480840583,1), 
  (84912755,7928200769969,0), (85118040,21149819776408,0), (85424220,20210822742433,0), (85968540,18541494682033,1), (86955120,15515837572558,1), (87907680,12594513466858,1), 
  (88792200,9881855368708,0), (90016920,6125867232808,1), (90423995,1770127198319,0), (93895200,19453801877833,1), (94268255,23007959338844,1), (97432115,10131325593869,1), 
  (100698035,7416241146794,1), (103079435,707386369169,0), (105732995,12688697360819,1), (105903095,21217313832194,1), (106142400,7115817594208,0), (108352535,12875526228044,1), 
  (109238220,22843411326058,1), (112912380,11575446918358,1), (113014440,11262447907033,1), (114443280,6880461748483,1), (114884375,7445357333894,1), (115974180,2185476578608,0), 
  (116076240,1872477567283,0), (117266940,23442719510533,1), (118150295,4730272886819,0), (119035980,18017403314233,1), (119817275,2556264250019,0), (120395615,1287283762244,0), 
  (121281300,11131425065083,0), (122165820,8418766966933,0), (123118380,5497442861233,1), (123457415,3470997794744,0), (124512035,15993384596669,1), (126044100,21746701611958,1), 
  (126723335,755913347669,0), (127881180,16112719408108,0), (130329455,15098061843344,0), (130942980,6722749068358,1), (137847875,23823212577644,0), (138664355,4228018659344,1), 
  (140909675,785029534769,0), (141080940,853411018783,0), (144550980,15433341709108,0), (145979820,11051355550558,1), (146420915,19848853038494,1), (148123080,4478376312733,1), 
  (148225140,4165377301408,0), (148904375,23301547558769,0), (149788895,2073420813944,0), (152850695,4257134846444,0), (154961100,8729339629333,1), (156492000,4034354459458,0), 
  (157376520,1321696361308,1), (158361935,23320958350169,1), (159213600,20909611232833,1), (161254800,14649631006333,1), (164213375,8998220645894,0), (167751455,24973301968094,1), 
  (170132855,18264447190469,0), (170200895,16631514363944,0), (170439035,23527198008794,0), (171086580,9719289990733,0), (173500835,489014965919,1), (174929675,16641219759644,0), 
  (175168980,22421226613108,1), (176597820,18039240454558,1), (178128720,13344255284683,1), (178809120,11257595209183,1), (179659620,8649270114808,1), (180646200,5623613005333,0), 
  (181359455,1049501567594,0), (182177100,928627835458,0), (186497640,12900233431408,1), (186870695,20113325071319,0), (188640900,6327254193583,1), (190238675,2337892846769,0), 
  (190714955,16129260136469,1), (192281040,20385519865033,1), (192960275,12686271011894,1), (193606655,9784357697594,0), (193776755,18312974168969,1), (194934600,12247545570583,1), 
  (196226195,9971186564819,1), (198302580,1918578196858,0), (202895280,13055519762608,0), (204322955,17427356811344,1), (204799235,5996827025669,1), (206023955,1825933223594,0), 
  (207384755,19611070843844,0), (207861035,8180541058169,0), (208134360,22210134256633,0), (208405355,20338975521344,0), (210412535,10000302751919,1), (211331075,566658131519,1), 
  (211604400,11568167871583,1), (214596995,23073470759819,1), (214870320,1552199509183,0), (216263975,20899462123019,0), (216842315,19630481635244,1), (217387800,19053454305208,0), 
  (217896935,6930971361794,0), (218646540,15193133165533,0), (219802055,11652646369844,1), (225721535,20918872914419,1), (230926595,9498048524444,1), (231845135,64403904044,1), 
  (233241120,20878068696808,0), (233513280,20043404666608,0), (234294575,16944513375269,1), (234430655,13678647722219,0), (237356375,19128227407769,1), (239499635,5523688985294,1), 
  (242867615,12970153836119,1), (243345060,15113063651008,0), (244875960,10418078481133,0), (245284200,9166082435833,0), (245657255,21685599174719,0), (245862540,7392421371658,0), 
  (246168720,6453424337683,0), (246713040,4784096277283,0), (246815100,4471097265958,1), (247019220,3845099243308,1), (249297395,22600332719444,1), (249536700,21346354039333,0), 
  (251746835,14258545115294,1), (254808635,16442259147794,0), (258176615,23888723998619,1), (260660075,2119521443519,0), (266647595,9752815161569,0), (271376375,9762520557269,1), 
  (271682555,15025271375594,1), (272601095,5591626755194,1), (273656880,23039945588983,1), (275187780,18344960419108,0), (275493960,17405963385133,1), (275628875,21202755738644,0), 
  (277024860,12710978215258,0), (277433100,11458982169958,1), (278011440,9685321105783,1), (278861940,7076996011408,0), (279848520,4051338901933,1), (280086660,3321007875508,0), 
  (280801080,1130014796233,1), (282025800,22595923735708,0), (282194735,2345171893544,1), (283317395,13234625868944,0), (284099855,7066846901594,1), (284201915,17228396199494,1), 
  (284747400,14249283433708,0), (285256535,4528885926044,1), (286788600,7989303207208,0), (287161655,9250560934094,0), (288625680,2355321003358,0), (289340100,164327924083,1), 
  (290156580,22882232908858,0), (292672895,3092487362444,1), (296142935,20700501511169,1), (300769655,10548657608969,1), (302470655,20169131096594,0), (303797435,937889517044,1), 
  (304852055,13460276318969,1), (305907840,25019846311783,1), (307336680,20637860153233,1), (307913855,15643990351469,0), (308220035,20906741169794,1), (308867580,15942874983358,1), 
  (309648875,11837048888144,0), (310125155,406519102469,0), (312235560,5613907609633,1), (313595195,18014533251194,1), (314174700,24888823469833,1), (316078655,21467227771469,1), 
  (318121020,12786195031933,1), (318937500,10282202941333,0), (319616735,12220412018294,1), (321999300,892232601583,1), (322168235,14040173712044,1), (322305480,25175132642983,0), 
  (323222855,1340663438594,1), (323530200,21419144507083,1), (323836380,20480147473108,0), (327679475,7882100140394,1), (328495955,13508803297469,1), (330741275,10065814172894,1), 
  (330877355,6799948519844,1), (335674175,5176721089019,1), (335913480,8663828208358,0), (337342320,4281842049808,0), (338873220,24808753955308,0), (340404120,20113768785433,0), 
  (341118540,17922775706158,1), (342103955,14806899972344,1), (344078280,8845804377733,0), (347615195,8648826400694,1), (348193535,7379845912919,1), (349385400,17791752864208,0), 
  (351255335,9563559945419,1), (353637900,4750127392333,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 4481193518453, [
  (170100,19670137788953,1), (1223555,24328230115879,1), (1530900,15072206576078,0), (2211300,33791488532453,1), (3775055,671328097129,1), (10206000,33051452110328,0), 
  (10886400,9734238941078,1), (15479100,41507278113953,0), (18540900,20652809103578,1), (19084055,26875896487129,0), (20582100,34774159847078,1), (24187055,21598587575254,0), 
  (26195400,31571379266078,0), (26738555,39978180682129,1), (32148900,16709992100453,0), (34393055,11043969751504,0), (36911700,21635480418203,1), (39496055,5766660839629,0), 
  (39803400,27628562262953,0), (40824000,34689237634703,0), (49702055,37248538141504,0), (55112400,7429207462328,0), (63447300,37067059581203,1), (63787500,25408452996578,1), 
  (65011055,21416611405879,1), (67529700,23273265942578,0), (70114055,16139302494004,0), (72665555,34518895600879,1), (74163600,27131160733328,1), (80320055,5584684670254,0), 
  (82838700,3073911141953,1), (85423055,307375758379,0), (85730400,9066992986703,0), (93077555,13409659953379,0), (94405500,27046238520953,1), (100732055,26511944148379,0), 
  (103283555,2855042129629,0), (104781600,28768946257703,1), (107163000,31231690416578,1), (108386555,39614228343379,0), (109714500,6846883720328,1), (110938055,15957326324629,1), 
  (116348400,10704778511078,1), (118592555,29059610519629,0), (121111200,15630266828828,0), (123695555,23782301607754,0), (126247055,125399589004,0), (127234800,15957823933703,0), 
  (132678000,39602594207828,1), (133901555,13227683784004,1), (137781000,32869475940953,0), (137951100,6021925085828,1), (145435500,1751550977828,0), (146659055,21052659067129,0), 
  (149210555,39432252174004,0), (154313555,34154943262129,1), (161765100,30649366674578,0), (161968055,5220732331504,1), (164519555,23600325438379,0), (169622555,18323016526504,1), 
  (177074100,10450011873953,1), (179828555,7768398702754,0), (184931555,2491089790879,0), (186259500,31959595094078,0), (186769800,35489932779953,1), (190512000,33354745725953,1), 
  (191362500,25226476827203,0), (198166500,2236820762828,1), (200037600,1169227235828,1), (200240555,28695658180879,0), (202248900,30479522249828,1), (202792055,5038756162129,0), 
  (206841600,20216066297078,1), (207895055,41797942375879,0), (210446555,18141040357129,1), (214496100,31134636459578,1), (215346600,23006367560828,1), (215549555,12863731445254,1), 
  (216537300,3219492077453,0), (219088800,20871180506828,0), (221980500,26864262351578,0), (223204055,25966015640254,0), (228784500,3874606287203,0), (230858555,39068299835254,1), 
  (236439000,14793176449703,0), (238513055,10134088904629,0), (239500800,35975202564953,1), (240351300,27846933666203,0), (241064555,28513682011504,1), (244093500,25711746612203,1), 
  (248175900,11917952973578,1), (252768600,1654497020828,1), (253619100,35562723247703,1), (253822055,36338657294629,0), (256373555,12681755275879,0), (257361300,33427536193703,1), 
  (261273600,4444798284578,1), (261476555,7404446364004,1), (264028055,25784039470879,1), (267057000,16430961974078,1), (268077600,23491637345828,1), (270118800,37612988089328,0), 
  (271682555,38886323665879,0), (272670300,13228181393078,0), (276785555,33609014754004,1), (277092900,29812276295453,0), (277773300,6495063126203,0), (278113500,36872951667203,0), 
  (283386600,3292282545203,1), (284440055,4674803823379,1), (286991555,23054396930254,0), (291891600,6082583808953,1), (293932800,20203934552453,0), (294102900,35392878822953,0), 
  (302300555,7222470194629,0), (303798600,18396304603328,1), (307403555,1945161282754,0), (307710900,31450061819828,0), (309411900,15193524022328,1), (314004600,4930068069578,1), 
  (316896300,10923149914328,1), (317609555,33427038584629,1), (320638500,8787962860328,0), (322712555,28149729672754,1), (324040500,18311382390953,1), (325264055,4492827654004,1), 
  (326762100,9115519965203,0), (330674400,22169277181703,0), (331354800,40888559138078,0), (331695000,29229952553453,0), (332375400,5912739384203,0), (332918555,17595111849004,1), 
  (338021555,12317802937129,1), (340029900,16831309546703,0), (340573055,30697396044004,0), (347684400,27749879709203,1), (350746200,6895410698828,0), (355882055,14865469308379,1), 
  (358400700,17813980861328,0), (360985055,9588160396504,0), (361292400,23807062706078,1), (362313000,30867738077828,1), (371191055,41070037698379,1), (376601400,3607707905453,0), 
  (378845555,12135826767754,0), (381364200,8533196223203,1), (383948555,6858517855879,1), (384255900,14526278067953,0), (386500055,25238110962754,1), (389018700,19451766385703,1), 
  (391603055,19960802050879,0), (393611400,9188310432953,0), (394154555,38340395157754,1), (395652600,23309661176453,1), (401809055,9406184227129,1), (404327700,41288906710703,0), 
  (413343000,5573050534703,0), (414566555,17231159510254,1), (417118055,35610752617129,1), (422221055,30333443705254,0), (429875555,1399232774629,1), (432427055,19778825881504,1), 
  (434945700,890197109453,1), (443110500,15339104957828,0), (445184555,27603801164629,1), (447736055,3946899145879,1), (452839055,40706085359629,0), (454677300,39311432336828,0), 
  (455390555,17049183340879,1), (458419500,37176245282828,1), (459270000,29047976384078,0), (460493555,11771874429004,1), (467945100,4990726792703,0), (468148055,24874158624004,1), 
  (470699555,1217256605254,0), (473728500,16976890482203,1), (475802555,37976442819004,0), (482233500,19767191745953,0), (483457055,9042231888379,0), (486008555,27421824995254,0), 
  (486996300,24692680063703,1), (491111555,22144516083379,0), (498563100,6628512317078,0), (498766055,35246800278379,1), (504346500,18614676006578,0), (506217600,17547082479578,1), 
  (506420555,6312589347754,0), (508258800,31668433223078,1), (512001000,29533246169078,0), (512851500,21404977270328,0), (513021600,36593921540828,1), (521526600,39384222804578,0), 
  (521729555,32517157737754,1), (524281055,8860255719004,1), (528330600,16394566740203,1), (529181100,8266297841453,0), (529384055,3582946807129,0), (533433600,9661448473328,0), 
  (535985100,27313136902703,0), (537038555,16685231002129,1), (540577800,17049680949953,1), (544693055,29787515197129,1), (545000400,33633775852328,1), (551294100,7113782102078,1), 
  (552347555,853304266504,1), (557928000,10971676892828,0), (560002055,13955588461504,0), (560989800,32153703008078,0), (561840300,24025434109328,1), (562010400,39214378379828,1), 
  (562553555,32335181568379,0), (567656555,27057872656504,0), (570208055,3400970637754,0), (571706100,22217804160203,0), (573237000,32808817217828,1), (574087500,24680548319078,1), 
  (574257600,39869492589578,1), (575311055,40160156851504,1), (577319400,19015023579203,1), (582965555,11225945920879,1), (585517055,29605539027754,0), (588546000,12609462417203,1), 
  (589396500,4481193518453,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 52262310547456, [
  (3775055,39866581490408,1), (4536000,28729836678706,0), (5476055,32330901656033,1), (6610055,8983514660408,0), (8278200,39549486461956,1), (8311055,1447834826033,1), 
  (11713055,41347276475408,0), (20525400,19988448070831,1), (23620055,43568318952908,1), (24187055,4409224796033,0), (30731400,49496583843331,0), (39803400,2431636105831,0), 
  (42331055,15646642092908,1), (43885800,14234890414831,0), (44032055,8110962258533,1), (45019800,35837172606706,1), (52731000,39808608084331,0), (59341055,50231446385408,1), 
  (66339000,24181987796206,1), (66712055,35900434209158,1), (70114055,20829074540408,1), (71815055,13293394706033,0), (72949055,44916809028533,1), (75217055,53192836355408,1), 
  (78052055,22309769525408,0), (79753055,14774089691033,1), (88905600,52780553792206,0), (95062055,1923772499783,1), (97410600,22399865617831,0), (99451800,28301492772331,0), 
  (101493000,34203119926831,1), (110371055,44044256626658,1), (111699000,8740454381206,1), (145038600,50162896586581,1), (151762055,43912051717283,1), (156298055,5493305052908,1), 
  (156865055,21305012214158,0), (158566055,13769332379783,1), (164803055,22785707199158,0), (164997000,34573293673081,1), (167071055,31061734526033,0), (173875055,919015188533,1), 
  (175009055,32542429511033,0), (192019055,12156432485408,1), (192893400,5287262148331,0), (207328055,54276916612283,0), (211377600,22082573835331,0), (213759000,28967805515581,1), 
  (218101055,24874544767283,0), (222637055,41426599421033,1), (223204055,2267505264158,0), (226039055,26355239752283,1), (227707200,14324789753206,0), (237946055,28576282229783,0), 
  (238513055,44387989391033,0), (251748000,10538441148706,0), (252201600,30173514289081,0), (272160000,14583911375581,1), (273667055,35239409662283,0), (278770055,12632370159158,1), 
  (292378055,7317732802283,0), (296087400,47116895474581,1), (305159400,51947737081,1), (307687055,49438216929158,1), (308334600,27555857083456,0), (309388055,41902537094783,0), 
  (310375800,33457484237956,1), (310716000,34441088763706,1), (312790055,26831177426033,0), (318540600,2093191537831,1), (318880800,3076796063581,0), (329653800,15900672272956,0), 
  (340006055,16201902712283,0), (344622600,4208470087831,1), (360418055,35715347336033,0), (370624055,45472069647908,0), (371191055,6312975491033,1), (372892055,53748096974783,1), 
  (377055000,6360766012456,1), (381397055,16069697802908,0), (383098055,8534017968533,1), (387828000,19184642221831,0), (390549600,27053478427831,0), (391003200,46688551568206,0), 
  (402116400,5525230985206,0), (406345055,52135197080408,0), (412322400,35033366757706,0), (420940800,23304147197956,0), (422982000,29205774352456,1), (432847800,2759504281081,1), 
  (437530055,42246269859158,0), (440365055,11363203029158,1), (446682600,24435821222206,1), (452839055,29395952667908,0), (454540055,21860272833533,0), (456888600,53943956994706,0), 
  (459383400,24509855971456,1), (468455400,32415709552081,1), (470983055,40633369964783,1), (481383000,14821880212456,1), (484785000,24657925469956,1), (493096055,52611134754158,1), 
  (503269200,41453237156956,0), (514382400,289916573956,0), (515776055,25429805386658,0), (517557600,27793825920331,0), (517897800,28777430446081,0), (519178055,10358445717908,0), 
  (520879055,2822765883533,1), (523714055,26910500371658,0), (526062600,52383939064081,0), (528103800,3314764900456,0), (541291055,22336210507283,1), (553845600,4446438924706,1), 
  (559435055,33573627804158,0), (561443400,44737207105831,0), (562837055,18502268135408,1), (571649400,19274541560206,1), (573690600,25176168714706,1), (574744055,20723310612908,0), 
  (579847055,53087072427908,0), (580721400,27180395140831,1), (583896600,54684304487206,0), (585517055,46291740086033,0), (593649000,9586565801206,1), (602527055,25905743060408,0), 
  (605929055,10834383391658,1), (610465055,27386438045408,1), (619617600,48021177054706,1), (620184600,31336917491581,0), (620671055,37143160357283,0), (631864800,28460138663581,0), 
  (642978000,42267619398706,1), (651142800,10903326698581,0), (651856055,27254233136033,1), (656359200,44308863199456,0), (663390000,46313089625581,0), (668866055,6868236110408,0), 
  (676317600,28719260285956,0), (687884400,7191012843331,0), (689278055,26381680734158,1), (691966800,18994267152331,0), (698544000,1363420438081,0), (707422055,37619098031033,1), 
  (710824055,22547738362283,1), (712038600,22056132853456,0), (712492200,41691205993831,0), (718195055,8216726186033,1), (721030055,32304460674158,0), (724739400,22130167602706,1), 
  (725079600,23113772128456,1), (726780600,28031794757206,0), (730102055,10437768663533,0), (735205055,42801530478533,0), (736986600,2569129211581,0), (738040055,11918463648533,1), 
  (739027800,8470756366081,1), (739368000,9454360891831,0), (755617055,7344173784158,1), (756751055,38967588106658,0), (758305800,45884745719206,1), (758452055,31431908272283,0), 
  (768658055,41188630584158,0), (769225055,2029536427283,0), (770666400,44975175942706,1), (773761055,18581591081033,1), (777163055,3510231412283,0), (781212600,20496114922831,0), 
  (789070055,5731273889783,1), (794026800,39221618286706,0), (795501000,6836703686206,0), (802872000,9824534638081,0), (804946055,8692663859783,1), (805707000,36344839458706,0), 
  (812884055,10173358844783,0), (816480000,49168715668081,0), (816853055,10913706337283,1), (820255055,50813147986658,0), (821956055,43277468152283,1), (823090055,19930081156658,1), 
  (824791055,12394401322283,1), (839386800,23780084871706,1), (847211400,46402988963956,0), (850306055,9300806442908,1), (851634000,4219046480581,1), (861079055,34869235916033,0), 
  (865582200,44546832036331,1), (866182055,12262196412908,0), (875821055,6207211563533,0), (877829400,24985793645206,1), (885540600,28957229122831,1), (891130055,48327695690408,0), 
  (897107400,7428981680206,0), (903604055,11389644011033,0), (906439055,35477378499158,1), (921748055,22627061307908,1), (925150055,7555701639158,0), (928746000,43933401256831,0), 
  (931921200,16466509285081,1), (934302600,23351740965331,1), (940459055,49676185766033,0), (941673600,26339571917206,0), (944428055,50416533258533,1), (946209600,2807098048456,1), 
  (946549800,3790702574206,0), (955768055,36825868574783,1), (968242055,54858618213533,0), (969943055,47322938379158,1), (971077055,23975551383533,0), (973345055,32251578710408,1), 
  (976180055,1368511880408,0), (977848200,39311517625081,0), (988087055,3589554357908,1), (988654055,19401261519158,1), (990095400,19750479233956,0), (1002342600,189440842831,0), 
  (1003396055,45710038484783,1), (1006798055,30638678816033,0), (1009373400,2193667268956,1), (1019272055,48671428454783,1), (1022107055,17788361624783,1), (1022301000,39570639247456,0), 
  (1023808055,10252681790408,0), (1025703000,49406684504956,0), (1027210055,50152123439783,1), (1035909000,23944018959331,0), (1037416055,4938044433533,1), (1046228400,17132822028331,0), 
  (1046568600,18116426554081,0), (1060516800,3473410791706,1), (1060857000,4457015317456,0), (1068228000,7444846269331,0), (1069021800,28063523935456,1), (1079794800,40887400144831,1), 
  (1081269000,8502485544331,0), (1090147055,46185976158533,1), (1092042000,21326361753706,1), (1094763600,29195197959706,0), (1103755055,40871338801658,0), (1104969600,3732532414081,0), 
  (1109052000,15535786723081,1), (1112907600,45006905120956,1), (1116229055,3933287122283,1), (1117930055,51368408606033,1), (1121332055,36297048937283,0), (1127196000,31347493884331,1), 
  (1133239055,38518091414783,1), (1137969000,44171370093706,1), (1140690600,52040206299706,1), (1141144200,16704478121956,0), (1152257400,30511958857081,1), (1153391400,52114241048956,0), 
  (1153731600,53097845574706,1), (1162463400,5049293311456,1), (1175391000,42426265289956,0), (1178793000,52262310547456,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 70803599214064, [
  (340200,68947442286439,0), (373055,52039353550952,1), (1020600,65235128431189,1), (1360800,63378971503564,1), (3775055,13885016705327,0), (5103000,42961245299689,1), 
  (5476055,34508982567827,0), (6123600,37392774516814,0), (6463800,35536617589189,0), (7144200,31824303733939,1), (7177055,55132948430327,0), (7824600,28111989878689,0), 
  (8505000,24399676023439,0), (8878055,75756914292827,1), (9525600,18831205240564,0), (10206000,15118891385314,0), (10579055,16978611584702,1), (12280055,37602577447202,0), 
  (12927600,269635964314,0), (13981055,58226543309702,1), (14968800,68534962969189,1), (15309000,66678806041564,0), (15682055,78850509172202,1), (17010000,57398021403439,0), 
  (17383055,20072206464077,0), (17690400,53685707548189,0), (18030600,51829550620564,0), (18370800,49973393692939,0), (19084055,40696172326577,1), (20412000,38836452127189,0), 
  (20785055,61320138189077,0), (22113000,29555667489064,1), (22486055,2541835480952,0), (22793400,25843353633814,1), (24494400,16562568995689,0), (25888055,43789767205952,0), 
  (26195400,7281784357564,1), (26875800,3569470502314,1), (27589055,64413733068452,0), (27896400,77403268290064,1), (28236600,75547111362439,1), (28576800,73690954434814,1), 
  (28917000,71834797507189,0), (29290055,5635430360327,0), (29597400,68122483651939,0), (29937600,66266326724314,0), (30277800,64410169796689,0), (30618000,62554012869064,0), 
  (30991055,26259396222827,1), (31638600,56985542086189,1), (32692055,46883362085327,1), (32999400,49560914375689,1), (33339600,47704757448064,0), (34020000,43992443592814,1), 
  (34393055,67507327947827,0), (34700400,40280129737564,1), (35040600,38423972809939,1), (35721000,34711658954689,0), (36094055,8729025239702,0), (36741600,29143188171814,0), 
  (37795055,29352991102202,0), (39496055,49976956964702,1), (41504400,3156991185064,1), (42184800,78846945900439,0), (42898055,11822620119077,1), (44226000,67710004334689,1), 
  (44599055,32446585981577,0), (45246600,62141533551814,1), (45927000,58429219696564,1), (46267200,56573062768939,1), (46300055,53070551844077,1), (47968200,47292278130814,0), 
  (48001055,73694517706577,1), (49702055,14916214998452,1), (51403055,35540180860952,0), (52731000,21306081144064,1), (53104055,56164146723452,0), (53751600,15737610361189,0), 
  (54091800,13881453433564,1), (54432000,12025296505939,1), (54805055,76788112585952,1), (55452600,6456825723064,1), (56506055,18009809877827,1), (58207055,38633775740327,1), 
  (58854600,67297525017439,1), (59535000,63585211162189,0), (60555600,58016740379314,0), (61609055,479438894702,1), (62937000,45023641885939,1), (63310055,21103404757202,0), 
  (65011055,41727370619702,0), (65318400,32030543392564,1), (65658600,30174386464939,1), (66712055,62351336482202,0), (67019400,22749758754439,1), (67359600,20893601826814,1), 
  (68040000,17181287971564,1), (68413055,3573033774077,1), (68720400,13468974116314,0), (69741000,7900503333439,1), (70421400,4188189478189,0), (70761600,2332032550564,0), 
  (71442000,78021987265939,1), (71815055,44820965499077,1), (72122400,74309673410689,0), (73516055,65444931361577,1), (73823400,65028888772564,0), (75217055,6666628653452,0), 
  (75524400,55748104134439,1), (75864600,53891947206814,1), (76204800,52035790279189,0), (76545000,50179633351564,0), (76918055,27290594515952,1), (77905800,42755005641064,1), 
  (79266600,35330377930564,0), (80320055,68538526240952,1), (80627400,27905750220064,1), (80967600,26049593292439,0), (81988200,20481122509564,0), (82021055,9760223532827,1), 
  (83349000,13056494799064,1), (83689200,11200337871439,1), (83722055,30384189395327,0), (84369600,7488024016189,1), (84709800,5631867088564,0), (85050000,3775710160939,1), 
  (85423055,51008155257827,1), (87091200,72041037165814,1), (87124055,71632121120327,1), (87431400,70184880238189,1), (88825055,12853818412202,0), (89812800,57191781744814,1), 
  (90493200,53479467889564,1), (91173600,49767154034314,1), (91854000,46054840179064,1), (92227055,54101750137202,1), (92874600,40486369396189,0), (93928055,74725715999702,1), 
  (95629055,15947413291577,0), (96616800,20068643192314,0), (97330055,36571379154077,1), (98317800,10787858554189,1), (98658000,8931701626564,1), (99031055,57195345016577,0), 
  (100359000,79053185559064,1), (100732055,77819310879077,1), (102433055,19041008170952,0), (102740400,66060087065689,1), (103080600,64203930138064,0), (104134055,39664974033452,1), 
  (104781600,54923145499939,1), (105835055,60288939895952,0), (107536055,1510637187827,1), (109237055,22134603050327,0), (109544400,28936948513189,0), (110224800,25224634657939,0), 
  (110565000,23368477730314,1), (110938055,42758568912827,0), (111925800,15943850019814,0), (112639055,63382534775327,0), (113626800,6663065381689,0), (113967000,4806908454064,0), 
  (114647400,1094594598814,1), (115668000,74928392386564,0), (116041055,25228197929702,0), (116348400,71216078531314,0), (116688600,69359921603689,0), (117742055,45852163792202,0), 
  (119070000,56366823110314,1), (119443055,66476129654702,1), (121144055,7697826946577,0), (121451400,43373724616939,1), (122812200,35949096906439,1), (122845055,28321792809077,0), 
  (123832800,30380626123564,0), (124173000,28524469195939,0), (124546055,48945758671577,1), (124853400,24812155340689,1), (125533800,21099841485439,1), (125874000,19243684557814,0), 
  (126247055,69569724534077,0), (127948055,10791421825952,1), (128595600,4394429136814,0), (129276000,682115281564,0), (129616200,78228226924564,0), (129649055,31415387688452,1), 
  (130296600,74515913069314,0), (130977000,70803599214064,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 8186472745141, [
  (403200,9546126790891,0), (2419200,16344397019641,1), (3119855,21201278525363,1), (3460055,10270576618238,0), (3775055,44261927761988,0), (3855600,70814582414266,1), 
  (4001855,36974793157238,0), (4195800,27298014444391,1), (4606655,70477279924988,0), (5879255,64878255118613,1), (6610055,32575013773238,1), (7126655,24799014792488,1), 
  (7353455,17511880187738,1), (7547400,48525422271016,1), (8260655,67765610339363,1), (8689055,18711125610113,0), (8991455,35462368993988,0), (9298800,9767643461266,1), 
  (9734855,20399235408488,1), (10911600,15206259644266,1), (11793600,8255219298016,0), (11965055,54612103222613,1), (12045600,28955570219266,0), (13099055,18176430198863,0), 
  (15460200,15656931490891,1), (15946655,23729623969988,0), (16443000,48746938941391,0), (17236800,26610548915641,1), (17577000,62496249516391,1), (17602200,32805377180266,0), 
  (18126455,68384329315238,0), (18239855,64740762012863,0), (18396000,10668987154516,0), (18433800,5833812935641,1), (18887400,27213990879766,0), (19227600,63099691480516,0), 
  (19462055,69583574737613,1), (19487255,24661521686738,1), (19600655,21017954384363,1), (19877855,3288982248488,1), (21697200,11875871082766,0), (21772800,2205522645016,0), 
  (22932000,65666229454516,0), (25459655,18038937093113,0), (25893000,30987412782016,0), (26707055,57361965337613,1), (26933855,50074830732863,0), (27669600,41941030206766,1), 
  (28420655,19948563561863,1), (28576800,5299117524391,0), (28917000,41184818125141,1), (29320200,42544472170891,0), (29736000,68759824333891,1), (30076200,25243256364016,1), 
  (30688655,26479486084988,0), (30827255,57316134302363,1), (31104455,39587162166488,1), (31734455,28167595883363,1), (31822655,69446081631863,1), (35721000,44278413004516,0), 
  (36010800,60143589706891,0), (36464400,2121499080391,0), (36572855,57980684313488,0), (36804600,38007199681141,1), (37233000,9675981390766,1), (37258200,59387377625266,1), 
  (37573200,45561681991516,0), (37933655,14257876684988,0), (38047055,10614309382613,1), (39715200,62710127680891,1), (40257000,19873386733891,0), (40509000,40573737655141,1), 
  (40856855,43849448444738,1), (41050800,77139265278766,0), (41713655,25142747556863,0), (41940455,17855612952113,1), (42210000,61197703517641,1), (42247800,56362529298766,1), 
  (42331055,75885342084488,1), (42361200,41857006642141,0), (42701400,77742707242891,1), (42847655,68109343103738,0), (43074455,60822208498988,1), (43162655,22698425676863,0), 
  (43578455,35806101758363,0), (43691855,32162534455988,0), (43810200,41780621583391,0), (44208455,24386535475238,0), (44410055,62021453921363,1), (47350800,38832158315641,0), 
  (47686055,18520162963238,1), (48598200,38075946234016,0), (49051800,59456124178141,0), (49707000,2113860574516,0), (51408000,22737826437016,0), (51483600,13067477999266,1), 
  (51597000,77964223913266,1), (51781055,63396384978863,1), (51970055,4388927094488,1), (52675655,17007738799988,1), (53550000,39886272126391,1), (53960855,28648821753488,1), 
  (55208255,67971849997988,0), (55321655,64328282695613,0), (55548455,57041148090863,0), (55939055,35668608652613,0), (55944000,77735068737016,0), (56926800,31422807616891,0), 
  (58539600,36861423799891,1), (58993200,58241601744016,1), (59787000,36105211718266,1), (59824800,31270037499391,0), (60046655,18382669857488,1), (60278400,52650215443516,1), 
  (61047000,60204697753891,1), (61180655,61349265404363,0), (61387200,16688129784016,1), (62428055,21270025078238,1), (63529200,33836575473391,1), (63730800,34516402496266,1), 
  (63788855,56949486020363,0), (64015655,49662351415613,1), (64071000,70402103097016,0), (64557455,76366567954613,0), (64890000,18574840735141,1), (65230200,54460541335891,1), 
  (65275655,26823218849363,1), (65414255,57659867066738,1), (65527655,54016299764363,1), (65691455,39930894930863,1), (66024000,32324151310141,1), (66175200,12983454434641,0), 
  (66548255,21224194042988,0), (66825455,3495221907113,1), (70063655,67078144810613,1), (70711200,67980696734641,1), (71580600,36173958271141,1), (71618400,31338784052266,1), 
  (72293855,21888744054113,1), (72412200,9202394026516,0), (72634055,10958042146988,0), (72865800,30582571970641,0), (73521000,52642576937641,0), (75481655,16511235918113,1), 
  (75663000,69791022627016,0), (76036055,60455560216988,0), (76204800,26954281680016,1), (77061600,49694113669891,0), (77364000,11012719918891,0), (77661455,61165941263363,1), 
  (77774855,57522373960988,1), (78052055,39793401825113,0), (78762600,70318079532391,1), (78997055,62365186685738,1), (79186055,3357728801363,1), (79299455,79116430069613,1), 
  (79412855,75472862767238,1), (79929455,67696863786488,0), (80131055,25929513661988,1), (80156255,60409729181738,0), (80433455,42680757045863,1), (82353600,7987871592391,1), 
  (82467000,72884617506391,1), (83407055,61830491274488,1), (84092400,23776663236016,1), (84205800,9271140579391,1), (84861000,31331145546391,1), (84994655,10820549041238,0), 
  (86242055,50143577285738,0), (86902200,8438543439016,0), (87885000,41528550889516,0), (88396655,60318067111238,0), (89044200,25586989128391,0), (89989200,63512170797766,0), 
  (90639455,32368774114613,1), (90896400,26870258115391,0), (91042655,28236342436238,1), (91269455,20949207831488,0), (91660055,78978936963863,0), (92988000,23998179906391,0), 
  (93693600,66078708771766,1), (93877655,16549428447488,0), (94575600,59127668425516,1), (95432400,2465231844766,1), (95881055,58049430866363,1), (96107855,50762296261613,1), 
  (96226200,59731110389641,1), (96793200,66605765677141,0), (98242200,66529380618391,0), (98375855,57293218784738,0), (99036000,44392990592641,0), (99257855,73066733416613,0), 
  (99509855,20857545760988,0), (100044000,47792125707016,0), (100081800,42956951488141,0), (100278455,40274627695238,1), (100996655,70133547160613,0), (101782800,63580917350641,0), 
  (102155855,68178089656613,1), (102244055,30054306834488,1), (102269255,64534522354238,0), (102382655,60890955051863,0), (102576600,41444527324891,1), (103000055,32231281008863,0), 
  (103516655,24455282028113,0), (104247455,71554309253363,0), (104877455,60134742970238,0), (105046200,69622975497766,1), (105121800,59952627060016,1), (105487200,66147455324641,1), 
  (106281000,44011065298891,0), (107566200,38419678998391,1), (108019800,59799856942516,1), (108355055,54268370458238,0), (108675000,2457593338891,0), (109582200,45217949227141,1), 
  (110623055,60799292981363,0), (111018600,20285866051141,1), (111202655,59821564229363,1), (111358800,56171566651891,1), (112639055,40137134589488,1), (113495855,21430433701613,0), 
  (113773055,3701461565738,1), (113803200,34638618590266,0), (114604655,29916813728738,1), (114718055,26273246426363,0), (114743255,60753461946113,1), (114856655,57109894643738,1), 
  (115020455,43024489810238,1), (115133855,39380922507863,0), (115479000,5551188218266,1), (115852055,69239841973238,0), (115877255,24317788922363,0), (116461800,38641195668766,1), 
  (116802000,74526896269516,0), (117124655,63640817166863,0), (117507600,37205156564266,1), (118485455,19918009538363,0), (118956600,37128771505516,0), (119208600,57829122426766,0), 
  (120493800,52237736126266,0), (121963055,14051637026363,1), (122056200,37655828410891,1), (122845055,29825151658238,0), (123039000,70745835861391,0), (123223055,70614773030738,0), 
  (125226455,32712506878988,0), (125596800,34707365143141,1), (125944655,62571426344363,0), (126050400,56087543087266,1), (126058055,58927859041988,1), (126390600,12570975117391,0), 
  (126990455,64259536142738,0), (127078655,26135753320613,1), (127159200,20125457427766,1), (128860200,40749423290266,1), (128935800,31079074852516,1), (130095000,15137513091391,0), 
  (130246200,75199084786516,1), (130977000,8186472745141,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 20724672594562, [
  (3775055,35053712457641,0), (8878055,70903017824516,0), (21125255,5609968252766,0), (34360200,5936075896687,0), (35923955,21296314052891,1), (45619655,1133354486141,0), 
  (48988800,94534206893062,1), (50689800,72575749121812,1), (53071200,16612011166687,1), (58854600,42840843045937,0), (58887455,119563445515391,0), (67359600,59158039566562,1), 
  (68583155,99400485948641,1), (73175855,43388221015016,1), (76237655,90119701310516,1), (90493200,37963881706687,1), (117061655,124695173491766,1), (130296600,3352014291562,1), 
  (132678000,73497761713312,1), (137473655,15873424205516,1), (140025155,96852819577391,0), (140535455,62604904501016,1), (141556055,120218559725141,1), (145128155,6592639567391,0), 
  (148667400,94085332341937,1), (167888700,47729936129812,0), (171630900,49865123183812,1), (186462455,6920196672266,0), (186769800,81431922698062,0), (191055155,77017417115516,0), 
  (195647855,21005152181891,1), (213475500,39346900593937,0), (213815700,85399003190437,1), (215549555,72540803348891,0), (228104100,1835546213437,0), (229805100,105986573819062,0), 
  (232389455,77344974220391,0), (241064555,125677844806391,1), (243413100,56428397025937,0), (264028055,97835490892016,0), (267907500,93333164175187,0), (275254655,101038271473016,1), 
  (278316455,21660266391641,0), (294102900,108279473553187,1), (296687255,49830177410891,0), (297707855,107443832635016,1), (302810855,17183652625016,0), (309411900,36762838988812,1), 
  (309955055,42150783063266,0), (311485955,65516523211016,0), (318597300,19074755325562,0), (319650755,21987823496516,0), (320671355,79601478720641,0), (328633200,116516928153562,1), 
  (330367055,59438519153891,1), (332918555,14308429148891,1), (333906300,73667606138062,0), (334416600,16636274655937,1), (334449455,37674169296641,0), (342614255,120254954959016,0), 
  (351596700,72296718995437,0), (358911000,53541041805187,1), (373709700,39055738722937,1), (380376455,108098946844766,0), (390549600,48664080465937,0), (394664855,31923722344391,0), 
  (415587155,14963543358641,1), (417085200,109662492440437,1), (417118055,38329283506391,0), (425282855,120910069168766,1), (431883900,95177189358187,1), (435999155,32251279449266,0), 
  (456378300,5972471130562,1), (458419500,30066115955812,0), (458452355,38656840611266,0), (461514155,85388320906766,1), (463045055,108754061054516,1), (466617155,121237626273641,0), 
  (473218200,15580812873562,1), (473728500,84658966768312,1), (474068700,4601583987937,0), (486008555,80911707140141,0), (489580655,93395272359266,0), (512544155,65552918444891,0), 
  (515403000,51114692880187,0), (543469500,67128595785187,0), (553878455,65880475549766,0), (560002055,33233950763891,1), (562520700,123856633651687,1), (562553555,114213346135766,0), 
  (569494800,59048853864937,1), (577862555,95651776859516,1), (584803800,113641704677437,1), (594159300,118979672312437,0), (595212755,66208032654641,1), (596200500,16963831760812,1), 
  (601336355,33561507868766,1), (619164000,98853107979562,1), (632974955,54052024540391,0), (633962700,84367804897312,0), (634473000,27336473415187,0), (637875000,109529043249562,1), 
  (650632500,70950095342062,1), (651856055,47974020483266,1), (654917855,94705500778766,1), (665941500,125542946154562,1), (668185655,87026106431141,0), (676147500,119901684903937,0), 
  (677338200,28865073237937,0), (678901955,124476802088516,0), (691966800,117463204234312,0), (730239300,1726360511812,0), (731940300,105877388117437,0), (738607055,26864784835766,1), 
  (740105100,76142482041562,0), (742179155,39348350054891,0), (746771855,109445570498141,1), (754903800,61657178959312,0), (756945000,85750823784562,1), (757285200,5693441004187,0), 
  (763919100,20943043997812,0), (771743700,71265520702312,1), (775656000,96426759054562,1), (779398200,98561946108562,1), (779941355,27192341940641,1), (784534055,97289562383891,0), 
  (788413500,57847811147062,0), (789637055,7029382373891,0), (790965000,24910124490187,0), (798619500,52206549896437,1), (811069655,81930773688641,0), (829747800,104360920039312,0), 
  (835564055,77454159922016,1), (838082700,97652065261687,1), (854412300,38182253109937,0), (862577100,8447347034062,0), (875367455,54415976879141,0), (884042555,102748847465141,1), 
  (892684800,48554894764312,0), (894215700,3570385694812,1), (904454555,120036583555766,1), (910885500,116262161516437,1), (916701755,54743533984016,1), (918710100,40475152844062,0), 
  (921294455,124840754427266,1), (922825355,22097009198141,0), (941196155,50266920217391,0), (949158000,525317793937,1), (951709500,93697116513937,0), (954463955,42587525869766,1), 
  (962628755,125168311532141,0), (966711155,103403961674891,0), (975353400,15471627171937,1), (975896555,117488917184516,0), (977394600,39565271997187,0), (977427455,14745171955391,1), 
  (989674655,75561607760516,1), (990492300,47038426686187,1), (1001889000,76470039146437,0), (1031826600,93551535578437,1), (1032847200,105598357991062,1), (1039651200,17764526906062,1), 
  (1040704655,55726205298641,1), (1054960200,72357377718562,1), (1063668155,27883851384266,1), (1067750555,6119501527016,0), (1068260855,97981071827516,0), (1081528655,90301677479891,1), 
  (1101430355,15727843270016,1), (1105002455,28211408489141,0), (1106023055,85825063713266,0), (1111126055,121674369080141,1), (1113677555,76544279075141,1), (1127965955,369054574766,1), 
  (1132355700,82123432141687,1), (1132558655,70466275018016,1), (1136097900,84258619195687,1), (1138139100,108352264020937,0), (1138171955,72067665308516,1), (1155319200,37903222983562,0), 
  (1157053055,65989661251391,0), (1177432200,4662242711062,1), (1184098955,16382957479766,1), (1192571100,36229042225312,1), (1194272100,14270584454062,1), (1198387355,66317218356266,1), 
  (1235606400,60783693346312,1), (1238190755,43279035313391,1), (1258569900,16563484188187,0), (1277791200,96317573352937,1), (1288200155,91939463004266,1), (1289731055,115305203152016,0), 
  (1298373300,108061102149937,0), (1298916455,3280673284766,0), (1311163655,64097109089891,0), (1355016600,83057576477812,1), (1363724555,67627446775766,0), (1383083100,99071479382812,0), 
  (1385157155,16419352713641,0), (1388526300,79248208665562,0), (1389239555,120764488233266,0), (1389749855,86516573156891,1), (1396350900,3461199993187,1), (1397881800,84586176300562,1), 
  (1404548555,102202918957016,1), (1414721700,94194518043562,0), (1422376200,121490943449812,0), (1422886500,64459611967687,1), (1422919355,4263344599391,0), (1426491455,16746909818516,0), 
  (1431084155,86844130261766,0), (1432615055,110209870409516,1), (1437685200,49974308885437,1), (1438195500,119052462780187,0), (1445850000,20239402809562,1), (1446700500,9260173923937,0), 
  (1449454955,115014041281016,0), (1459660955,60603166637891,1), (1467825755,17074466923391,0), (1478542055,54525162580766,0), (1479870000,85508188892062,0), (1492320155,12597853156766,1), 
  (1510998300,11553073658062,0), (1519333200,4844218880437,1), (1526987700,32140644286687,0), (1533961800,93442349876812,1), (1535662800,71483892105562,1), (1540798655,37892540699891,0), 
  (1543827600,41748986029687,1), (1558626300,27263682947437,0), (1560667500,51357327772687,0), (1561007700,97409430369187,0), (1567641600,112659033362812,0), (1583631000,7137118614562,0), 
  (1584174155,27337922876141,0), (1592136000,23454315135187,0), (1598429700,118761300909187,1), (1602342000,17813053884562,0), (1615099500,105343591353937,0), (1626496200,8665718437312,1), 
  (1632652655,52632610419266,1), (1656433800,25747214869312,1), (1671742800,80340065681812,1), (1675825200,2417869955437,0), (1679089955,88809472891016,1), (1683139500,109771678142062,1), 
  (1706646155,4954854043016,0), (1708177055,28320594190766,1), (1710728555,109299989562641,0), (1725016955,33124765062266,0), (1726547855,56490505210016,1), (1743387755,61294676081516,0), 
  (1744408355,118908331305641,0), (1749511355,28648151295641,0), (1752880500,92241307158937,1), (1754104055,98745371738891,0), (1763086500,86600045908312,1), (1768189500,20724672594562,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 45884345028454, [
  (713255,44913230276972,1), (3775055,105074551872347,0), (14288400,76201574846329,0), (14831555,105135210595472,0), (16362455,72161128704722,1), (20412000,53163391803454,1), 
  (30140555,27613362441722,1), (30618000,56802915190954,1), (37795055,114961923741722,1), (45927000,62262200272204,1), (46437300,112887970592329,0), (50519700,13456191645829,0), 
  (52560900,89849787549454,0), (54805055,56850866987972,1), (57356555,85967054087972,0), (60215400,92579430090079,0), (62766900,93489310936954,0), (65011055,47206130011097,1), 
  (66541955,14232048120347,1), (72665555,8445205934222,1), (80320055,95793767234222,0), (85730400,101678238558829,1), (99031055,57093501880472,0), (99541355,88138636375847,0), 
  (103793855,10556129498972,0), (106142400,108957285333829,0), (113319455,43590870112847,0), (131657400,118056093802579,1), (154620900,135536047579,1), (181156500,110485885156579,1), 
  (184931555,28462584565472,1), (191362500,114125408544079,1), (192586055,115811145865472,0), (213305400,21062795525704,0), (220959900,23792438066329,1), (225755555,115993122034847,1), 
  (229635000,1664135870329,1), (243923400,31981365688204,0), (246474900,32891246535079,1), (250047000,8943182645329,1), (259775555,125880493904222,1), (260253000,12582706032829,0), 
  (264538355,79343121522722,0), (273010500,17132110267204,0), (274063955,112377862136597,1), (294646055,19363776096722,1), (295974000,25321037889079,1), (306180000,28960561276579,0), 
  (321489000,34419846357829,1), (322542455,35037990152222,0), (328122900,62007433635079,0), (337851455,83625627375347,1), (341083355,70062336884597,0), (345676055,97249576589222,1), 
  (353330555,58488652512347,0), (358230600,22300233477454,0), (386500055,58670628681722,1), (387828000,58076748376579,1), (390379500,58986629223454,1), (398034000,61716271764079,1), 
  (400075200,12000382290829,1), (410791500,66265675998454,1), (420520055,68558000551097,1), (425282855,22020628169597,1), (432224100,48686778036829,1), (434808455,55055368783472,1), 
  (437530055,10446943797347,1), (438347700,25648594993954,0), (441612455,6589049006597,1), (442940400,102952071744454,0), (446002200,28378237534579,0), (450084600,55055943964954,1), 
  (450594900,105681714285079,1), (455187600,56875705658704,1), (455390555,88150768120472,1), (463862700,34747403462704,1), (466924500,86283054629704,0), (477163355,109611824362097,1), 
  (478151100,65064633280579,0), (489920855,2973789108347,0), (497065055,59277215912972,0), (498595955,26303134022222,0), (506420555,39927083236097,0), (511353455,45774584145347,1), 
  (514075055,1166159159222,0), (528160500,108120194954704,0), (532753200,59314186328329,0), (539590055,40109059405472,1), (541120955,7134977514722,0), (541938600,87811654452454,1), 
  (547041600,89631416146204,0), (558778500,119038765117204,0), (560819700,69322875643954,0), (572589455,114015647660972,1), (574120355,81041565770222,1), (581774855,42280641693347,1), 
  (587865600,104189509696204,1), (592968600,106009271389954,1), (602356955,75376041030347,1), (610829100,112378437318079,0), (620524800,65392190385454,0), (622055700,91160015968954,1), 
  (644031455,46502488822847,1), (644541755,77547623318222,1), (645562355,13528406932097,1), (650155055,40715646636722,0), (650665355,71760781132097,0), (667165055,108714075259847,1), 
  (693497700,116636679681454,0), (702683100,19024662428704,1), (712378800,98147900872954,1), (713909700,123915726456454,1), (714452855,43008546370847,1), (734864855,23719072417097,1), 
  (758305800,114525756116704,1), (763101455,18053547677222,1), (774635400,95127096461329,1), (781269300,122714683738579,0), (797121455,27940919546597,0), (797631755,58986054041972,0), 
  (798652355,121076323032722,0), (804775955,115289480846597,0), (805286255,20225129965097,1), (808007855,101726190355847,0), (811409855,14438287778972,0), (815662355,62965266278972,0), 
  (818010900,110595070858204,0), (823316855,24204342202097,0), (836381700,41480521729579,0), (840464100,68158228159954,0), (850159800,21171981227329,1), (854242200,47849687657704,0), 
  (856283400,124243283561329,1), (859888355,63207901171472,0), (863937900,863440725079,1), (866489400,1773321571954,1), (872645855,82679351294597,1), (873123300,29360908849204,1), 
  (874176755,49705269403847,1), (884552855,92445405717722,1), (887954855,5157503140847,1), (889452900,9962249193829,0), (895609355,92506064440847,0), (903944255,11065662773222,0), 
  (909864900,17241295968829,1), (911598755,98414224073222,1), (923845955,86840539700972,0), (952252655,7450402874972,1), (957865955,96727911570347,0), (958376255,1663560688847,0), 
  (959396855,63753829679597,1), (968752355,44403697002722,1), (972154355,83225279802722,1), (976406855,5642772925847,1), (978755400,41808078834454,1), (984879000,18769895791579,0), 
  (1004270400,50906887303204,1), (1024682400,58185934078204,1), (1030806000,35147751035329,1), (1034921255,118492261427597,0), (1047645900,66374861700079,0), (1048699355,73944495164597,0), 
  (1050197400,67284742546954,0), (1057034255,118613578873847,0), (1062954900,71834146781329,0), (1072343255,41091730720097,0), (1076733000,51525606279079,0), (1093572900,82752716943829,0), 
  (1098165600,33946708317454,1), (1102248000,60624414747829,1), (1105342655,114998318975597,1), (1117589855,103424634603347,0), (1119087900,91851525412579,0), (1121842355,25842127726472,0), 
  (1126775255,31689628635722,1), (1128986555,82145554531097,0), (1131845400,96400929646954,0), (1165014900,108229380656329,0), (1194102000,93380125235329,0), (1195665755,61169768074472,1), 
  (1206041855,103909904388347,0), (1214514000,100659172010329,1), (1225433255,22530161443847,0), (1235946600,83080274048704,0), (1237477500,108848099632204,1), (1257922355,65391615203972,0), 
  (1258910100,91269201670579,1), (1264556255,90649907513222,1), (1266087155,57675825622472,1), (1270647000,120676550641579,0), (1272210755,51888983436347,0), (1273741655,18914901545597,1), 
  (1281873600,99458129292454,1), (1282586855,94629119750222,1), (1286669255,90771224959472,1), (1294323755,52010300882597,0), (1322697600,114016222842454,1), (1329331500,15494324742829,0), 
  (1331883000,16404205589704,0), (1342632155,48395040984347,0), (1345661100,122205150464329,1), (1350764100,124024912158079,1), (1354846500,24593133211579,1), (1354879355,36821356612097,1), 
  (1356410255,3847274721347,0), (1362501000,27322775752204,1), (1364542200,103716371655829,1), (1375258500,31872179986579,0), (1378523255,3968592167597,1), (1385464500,35511703374079,1), 
  (1391588100,12473520331204,0), (1396691100,14293282024954,0), (1402814700,117364584358954,0), (1418666855,8069121850847,0), (1421185500,48250035230329,1), (1426831655,353332269347,0), 
  (1432955255,120675975460097,1), (1446700500,57348843699079,1), (1447413755,33448731606347,0), (1455068255,120797292906347,0), (1476841055,16148863771097,1), (1483442100,45229230818704,0), 
  (1484495555,103497425071097,1), (1494191255,62807553598847,0), (1495722155,29833471708097,1), (1497220200,24920690316454,0), (1501505555,45386368317347,0), (1503376655,117182033008097,0), 
  (1523245500,84645269105329,1), (1525286700,34929379632079,1), (1534472100,63426847756204,0), (1539267755,72755584191347,1), (1552332600,69796013684329,1), (1562028300,22809766751704,1), 
  (1563559200,48577592335204,0), (1586522700,56766519957079,0), (1615812755,63474799553222,0), (1629931055,123696779871722,1), (1637585555,84935855794847,0), (1644186600,102551724171829,0), 
  (1645240055,46174931717972,1), (1656466655,98620463731847,1), (1657964700,82243183669579,0), (1664121155,59859539654972,0), (1672253100,112560413487454,1), (1672456055,104528623364222,0), 
  (1673986955,71554541473472,0), (1676845800,63754404861079,1), (1678376700,89522230444579,0), (1690623900,43445864358829,1), (1706476055,114415995233597,1), (1720764455,100913363465972,1), 
  (1721785055,36894147079847,1), (1722772800,80132260104829,0), (1723486055,56304938479847,0), (1728896400,57094077061954,1), (1747267200,114089013310204,1), (1768189500,45884345028454,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 94416905082392, [
  (3775055,125440353764581,1), (7347155,109899588899956,1), (10206000,36730459390517,1), (15309000,70941979233017,0), (24664500,49590108693017,0), (34393055,10249438550206,1), 
  (34903355,44060610820081,0), (36434255,19384642252831,0), (45927000,23992127534267,0), (49702055,15708723631456,0), (54294755,67790303306581,0), (55282500,2640256994267,0), 
  (60385500,36851776836767,1), (66541955,122601525522331,1), (76545000,103151761212392,0), (86751000,45465315520517,0), (89505455,4680967767331,0), (91003500,116011410514892,0), 
  (101209500,58324964823017,0), (102060000,21990389671142,0), (107163000,56201909513642,1), (113967000,17744279052392,1), (126757355,76816321307581,0), (128288255,52140352740331,0), 
  (132678000,101150023349267,0), (135432455,21058823011081,0), (136930500,45586632966767,0), (154791000,39217467038642,1), (158395955,29247750632956,1), (167548500,124746266644892,1), 
  (170100000,15742541189267,1), (172684355,93194176551331,0), (175203000,49954061031767,1), (185409000,118377100716767,1), (195137555,67571931903331,0), (195647855,101383104173206,1), 
  (205821000,3004209333017,0), (232186500,11617748016767,0), (232389455,13597800066706,0), (233410055,81220144606456,0), (246645000,24477397319267,1), (250249955,62003461120456,0), 
  (250760255,95814633390331,0), (259402500,110006196925517,0), (264028055,92138714768956,0), (264538355,125949887038831,1), (270661955,27246012769831,1), (278316455,29975655310456,1), 
  (287501855,8029329283831,0), (309955055,108516570012706,1), (321489000,105881403753017,0), (324243455,46353510554206,1), (325264055,113975855093956,1), (352107000,58931552054267,0), 
  (362005655,26190550987456,1), (367416000,35456626204892,0), (390379500,63298980119267,1), (393133955,70920293419831,1), (394154555,12433152582706,1), (398034000,114616259883017,0), 
  (399257555,98325904527706,1), (401809055,15162795123331,1), (412492500,1366423808642,1), (422698500,69789463493642,0), (423549000,33454888341767,1), (439060955,87298148663581,1), 
  (443110500,80526057486767,1), (443961000,44191482334892,1), (445184555,114703759771456,1), (445662000,97631817408017,1), (453859655,58946261474956,1), (454167000,112614522019892,0), 
  (458419500,57051131637392,1), (462024455,95487076285456,1), (466924500,72033836249267,0), (467637755,89081515123456,1), (470699555,39729577988956,0), (473728500,33576205788017,0), 
  (476280000,50681965709267,1), (477333455,100946361366706,0), (483934500,101999245473017,0), (489037500,10101279938642,1), (491111555,4972129638331,1), (491589000,27207039859892,0), 
  (506898000,3732114010517,1), (507951455,111864931529206,0), (512544155,37837025827456,0), (514552500,55049393774267,0), (529861500,31574467924892,1), (531935555,61566718313956,1), 
  (536528255,113648297989081,0), (545170500,8099542075517,1), (545713655,91701971962456,0), (546223955,125513144232331,1), (552825000,59416821839267,1), (562553555,72485288476456,0), 
  (580891500,121470695596142,1), (591640655,108079827206206,0), (614604155,116268754828081,0), (628892555,54105695369581,0), (650325155,86970591558706,0), (651856055,62294622991456,0), 
  (653184000,59659456731767,1), (673288655,95159519180581,1), (696252155,103348446802456,1), (697272755,44861305965331,0), (706458155,22914979938706,0), (719523000,126080758553642,0), 
  (729729000,68394312861767,0), (743710055,95050333478956,0), (744187500,81253962164267,0), (745038000,44919387012392,0), (756945000,40673276393642,0), (760347000,21444461163017,1), 
  (765142655,1805744291206,0), (765450000,55655981005517,1), (775656000,124079020690517,1), (778410455,124239311046706,1), (778920755,31940997939706,1), (788413500,83498334919892,1), 
  (789637055,111428188722706,1), (797769000,62146464379892,0), (806274000,77129168991767,1), (811069655,18183599534956,1), (813078000,38671538530517,0), (817193255,45589210642831,1), 
  (818181000,72883058373017,0), (821583000,53654243142392,1), (825835500,124200338136767,1), (835564055,1696558589581,1), (844239155,72048545669956,1), (851350500,43038966595517,0), 
  (858017255,102183799318456,1), (866659500,19564040746142,1), (870264455,30885536157331,1), (874314000,70881320509892,0), (893227955,39074463779206,0), (939665255,89263491292831,1), 
  (948850655,67317165266206,1), (976406855,1478187186331,0), (977937755,102911703995956,1), (1000901255,111100631617831,0), (1002739500,7068343782392,1), (1008045455,80019101888581,1), 
  (1041012000,11435771847392,0), (1051218000,79858811532392,1), (1053972455,96396957132331,1), (1071630000,90595405525517,0), (1081836000,32908959833642,0), (1086631655,116450730997456,0), 
  (1091224355,42422825295706,1), (1092755255,17746856728456,1), (1097145000,9434033984267,1), (1105002455,72558078944206,1), (1106023055,14070938107081,0), (1109902500,94962833590517,1), 
  (1112454000,112068593511767,1), (1122862955,120963739997956,0), (1126912500,124928242814267,1), (1132015500,33030277279892,1), (1134567000,50136037201142,0), (1137151355,58800680539456,0), 
  (1143072000,65118741813017,1), (1143274955,86206291647331,0), (1149876000,26661111351767,1), (1155829500,24538056042392,0), (1157530500,77978391115517,0), (1161645755,42313639594081,0), 
  (1168789955,11232109864831,1), (1171138500,1063130193017,1), (1172839500,54503465266142,0), (1180494000,105820745029892,0), (1185597000,13922779495517,0), (1195803000,82345819180517,0), 
  (1196856455,105313789431706,1), (1197877055,46826648594581,1), (1201756500,80222763871142,1), (1202980055,6609915162706,1), (1208560500,41765133409892,1), (1211112000,58870893331142,1), 
  (1218766500,110188173094892,0), (1226421000,35395967481767,0), (1229005355,91556391026956,1), (1235128955,118962002134831,1), (1242783455,121691644675456,1), (1262142000,22657635625517,1), 
  (1264693500,39763395546767,0), (1274422055,74123074000831,0), (1277451000,125292195153017,0), (1285956000,14165414388017,0), (1288710455,11960014542331,0), (1308069000,78342343454267,0), 
  (1324228500,18532842453017,1), (1326472655,117906540352456,0), (1335658055,95960214325831,0), (1349436155,126095467974331,0), (1357398000,114798236052392,0), (1358621555,104149141947706,0), 
  (1363724555,63932408515831,0), (1366276055,106878784488331,1), (1389239555,115067712110206,1), (1395363155,16363837841206,1), (1395873455,50175010111081,1), (1403527955,52904652651706,1), 
  (1410129000,5915828043017,1), (1416082500,3792772733642,1), (1426491455,61093580273581,0), (1431391500,106427332261142,0), (1432615055,88499191381456,0), (1433943000,123533092182392,0), 
  (1446700500,82952406411767,1), (1448401500,10283256108017,1), (1449252000,100058166333017,1), (1450475555,10795367058331,1), (1455578555,96688119003331,1), (1477318500,36002554713017,1), 
  (1478542055,104877046625206,0), (1479019500,89442889786142,0), (1487217155,49119548328706,0), (1492627500,12527628863642,0), (1494328500,65967963936767,0), (1500995255,79254801977206,1), 
  (1501983000,117285243700517,0), (1507086000,25387278166142,1), (1510690955,91119648220456,1), (1517292000,93810317851142,1), (1522395000,1912352316767,1), (1527020555,38091792464581,0), 
  (1537704000,104546911844267,0), (1547910000,46860466152392,1), (1556107655,73686331194331,1), (1560667500,6279780381767,1), (1563219000,23385540303017,0), (1570396055,11523271735831,0), 
  (1582643255,66334493951581,0), (1583631000,34122134296142,0), (1593359555,19712199357706,0), (1614792155,52577095546831,1), (1620915755,79982706654706,0), (1621903500,38489562361142,0), 
  (1625508455,5954800952956,1), (1628570255,82712349195331,1), (1633162955,8684443493581,0), (1637755655,60766023168706,1), (1647961655,106442041681831,1), (1652521500,117649196039267,0), 
  (1660719155,68954950790581,0), (1661739755,10467809953456,1), (1678887000,153249346142,1), (1694196000,102787808873642,1), (1729609655,93521733656206,1), (1737571500,15257271404267,0), 
  (1743387755,123656987304706,1), (1768189500,94416905082392,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 605634523418726, [
  (3775055,491605489071643,0), (7484400,1202285855820851,0), (10919255,1019991494468893,1), (19731600,1399038490149101,0), (30618000,1097516109239351,1), (47320655,1772560008791518,1), 
  (65011055,1957969461895393,0), (71134655,2104605859177768,0), (85082855,890266749193768,0), (88792200,960160496595101,0), (121824455,1770085132888018,1), (123865655,389723097710893,0), 
  (127575000,153969671029976,1), (153090000,921181201114976,1), (162275400,2140676302564601,1), (169792655,417565451625268,0), (214326000,1904944372756226,0), (259605455,1853612194631143,0), 
  (268790855,1001636164851268,1), (309955055,1391841598969768,0), (311283000,961397934546851,1), (317099255,1920227604367018,0), (344315255,1380910897062643,0), (368809655,1967456486192143,0), 
  (372519000,1945161106188101,1), (378335255,1242730325783893,1), (382077455,498617637464893,1), (384085800,1892776232897351,0), (385106400,122621242918976,0), (394291800,1342116344368601,1), 
  (406539000,1538868978696851,0), (423922055,1143322810326643,1), (432427055,36847041803518,0), (466754400,5064637502726,1), (466787255,25916339896393,0), (507578400,2090147586201476,0), 
  (519178055,327644960464768,1), (522920255,1727393523552643,1), (559629000,1854415656393101,0), (568814400,930049506435851,0), (570855600,1677462029292851,0), (584156255,1049896244969518,1), 
  (588578855,560283295393768,1), (590247000,202435990806851,0), (590927400,451573498425851,0), (631444055,1586738076370393,1), (632091600,517363949527226,0), (641650055,1116511654705393,1), 
  (651483000,1186199162448101,0), (653524200,1933611685305101,1), (662709600,1009245535347851,1), (682133855,1252217350080643,1), (723945600,1993008706989101,1), (730102055,2043558920224768,0), 
  (734832000,1691486326079351,1), (745378200,1265395191360101,1), (753916055,231743519204143,0), (775996200,1757276777180726,1), (791338055,1366061641641643,1), (796068000,531388246313726,0), 
  (805253400,1750883347763351,0), (834203255,248655171211393,1), (865841855,1363586765738143,0), (867883055,2127085981967893,0), (887922000,2007033003775601,0), (894758855,1460519405291893,0), 
  (913810055,11067084475393,1), (923643000,79723393924976,1), (927077855,686089487155018,0), (987940800,40744098444851,1), (990355055,772091424801643,0), (1003622855,1447113827481268,1), 
  (1006651800,460441803746726,0), (1015497000,1555368151386851,0), (1017230855,105524848125643,0), (1035601655,545434039972768,1), (1036622255,927183648087643,1), (1049176800,1024507270086101,0), 
  (1049517000,1149076023895601,1), (1051591055,94594146218518,0), (1080135000,1640957609716226,0), (1088332655,974412529912768,1), (1110753000,2132839195536851,1), (1112827055,1560958119042268,1), 
  (1126094855,92119270315018,1), (1141030800,356290776141101,0), (1144465655,532028462162143,1), (1159094255,1716050342328268,1), (1159741800,775988481442976,0), (1171648800,848172361961726,1), 
  (1187330855,1558483243138768,1), (1202607000,1464622701591851,1), (1224072455,294440375426143,1), (1233905400,61780543624601,1), (1275069600,127570994725976,0), (1296875255,1799577404071393,0), 
  (1305687600,619452580546601,1), (1333276655,408284666987143,1), (1342802255,1827419757985768,1), (1346544455,1083307069666768,1), (1358111255,1122080125488268,0), (1366923600,1603215752187851,1), 
  (1388356200,875602236558851,0), (1404038255,1149922479402643,0), (1407780455,405809791083643,1), (1409788800,147988720929851,1), (1418974200,1367483822379476,1), (1437718055,884492038752268,0), 
  (1439046000,141595291512476,0), (1440406800,639870306750476,1), (1448231400,1361090392962101,0), (1455748655,1197151361227768,0), (1471024800,1131751892571101,0), (1473439055,1382560814331643,1), 
  (1487387255,168221704347643,1), (1511881655,754767293477143,0), (1530252455,1194676485324268,0), (1530900000,1617240048974351,1), (1548623255,1634585677171393,1), (1593496800,955416984446726,0), 
  (1595911055,27566257165393,1), (1604383200,653894603536976,0), (1609859255,957088398588268,0), (1611220055,1466087876074768,0), (1635001200,1145776189357601,0), (1671062400,1486896584723351,0), 
  (1692154800,634714315284851,1), (1692495000,759283069094351,1), (1696237200,2129539360998851,1), (1709878055,1922908719929143,1), (1753390800,1618477486926101,1), (1753731000,1743046240735601,1), 
  (1771114055,1245411441346018,0), (1779619055,138935672822893,0), (1793534400,1310561676598976,1), (1797989855,578844864670018,1), (1805134055,1107230870067268,1), (1813979255,128004970915768,0), 
  (1814626800,458379407160476,0), (1832350055,567914162762893,1), (1845585000,1074829746790601,0), (1854803255,390960535662643,0), (1856811600,897876119690351,1), (1859225855,2045208837493768,1), 
  (1870112255,1829482154572018,1), (1892905655,1779778396843393,0), (1918047600,1881639291331601,1), (1927606055,1896097564307893,0), (1939480200,1154025775702601,1), (1981697855,690214280327518,0), 
  (1991530800,918293845894226,1), (1997006855,2128735899236893,1), (2000716200,2137788947343851,1), (2016058055,679283578420393,0), (2031334200,485809281757601,0), (2052766800,1902057017535476,1), 
  (2074199400,1174443501906476,1), (2082024000,1895663588118101,0), (2083384800,250077351949226,0), (2104817400,1666325087727101,0), (2108932655,1116717894364018,1), (2114002800,741958937769851,1), 
  (2119478855,773741342070643,0), (2123188200,1961454039219476,1), (2124889200,440436556860101,0), (2143260000,735565508352476,1), (2151797855,2143172675340643,0), (2170168655,439220615780893,1), 
  (2176292255,585857013063268,0), (2186125200,1424199728501351,1), (2205856800,73742443824851,1), (2213033855,1465675396757518,1), (2215042200,1293237545274476,0), (2243278800,913137854428601,1), 
  (2247361200,264101648735726,1), (2277979200,755983234556351,1), (2303186855,885110757728143,1), (2321557655,1325019949575268,1), (2377998000,933555580632476,0), (2396368800,1228684532124851,1), 
  (2396709000,1353253285934351,1), (2402185055,1469181470954143,0), (2426986800,1720566117945476,0), (2430421655,1311614371764643,1), (2445050255,351775000523893,1), (2457945000,193155206168726,1), 
  (2488563000,685036791989351,1), (2519181000,1176918377809976,1), (2531088000,1249102258328726,0), (2561706000,1740983844149351,0), (2567522255,1140641694764518,1), (2571912000,1190323955620601,1), 
  (2582458200,764232820901351,1), (2582831255,435302062267018,0), (2614096800,1629820668150476,1), (2622942000,580885764383726,0), (2632500455,1862892979269268,0), (2643694200,1747995992542601,1), 
  (2650871255,158940919709518,0), (2674312200,96016326956351,1), (2689994255,1929508389005143,0), (2693736455,1185395700686143,0), (2695744800,1512264062734226,0), (2708365055,225556329445393,1), 
  (2717177400,784650547105226,0), (2717210255,1390191681700768,0), (2726362800,2004145648554851,1), (2767867200,50643602058851,1), (2769601055,1691920302269143,1), (2773343255,947807613950143,0), 
  (2797804800,293387680260476,0), (2816208455,1974262394926768,1), (2834579255,270310335367018,0), (2839001855,1924558637198143,1), (2881867055,807152166767893,1), (2886256800,523344899627351,1), 
  (2892073055,336925745102893,0), (2895815255,1736674308190768,1), (2902586400,71061328262726,0), (2916874800,1015226485447976,0), (2920957200,366190279755101,0), (2961473855,569564080031893,1), 
  (2972360255,353837397110143,0), (2979844655,1009473271879018,0), (2982193200,1349953451396351,1), (2995834055,558633378124768,1), (3029854055,420452806846018,1), (3038699255,1585088159101393,0), 
  (3055676400,386608005958976,0), (3065575055,918521582425393,1), (3079523255,1848043723848268,0), (3083945855,1358430774272518,0), (3084626255,1612930513015768,1), (3118306055,1347500072365393,0), 
  (3145181855,680933495689393,0), (3178861655,415503055039018,0), (3195838800,256264541707976,1), (3204684000,1351190889348101,1), (3213562055,531822222503518,0), (3254045855,667527917878768,0), 
  (3257074800,1240027713349226,0), (3265920000,191092809582476,1), (3278507400,512414197720226,1), (3286024655,1909709381777143,0), (3302014055,1458869488022893,0), (3338755655,194826620310268,1), 
  (3344879255,341463017592643,1), (3360155400,394857592303976,1), (3369340800,1614352693753601,1), (3376517855,1456394612119393,0), (3394888655,1896303803966518,1), (3400979400,336079289595851,1), 
  (3437753855,778897333536268,1), (3440782800,2047455976866101,1), (3462215400,1319842461237101,0), (3472081200,644613818898851,1), (3522430800,1929899371449851,0), (3529234800,133551944826101,1), 
  (3533317200,1628376990540101,1), (3536379000,605634523418726,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (3775055,1554694778274593,1), (17383055,344067982145843,1), (24187055,1882615835488343,1), (28609655,2025127439598218,1), (34393055,2046576364095218,0), (34733255,408414755636843,0), 
  (48681455,1847348853863468,0), (60248255,1890246702857468,0), (65351255,900296341457468,1), (77258255,1448893833399968,0), (77598455,1954593476348468,1), (102092855,1919326494723593,1), 
  (103113455,1292564172162218,1), (108216455,302613810762218,0), (109917455,687250774097843,0), (120463655,1356910945653218,0), (138834455,794495396582843,1), (151081655,1848792531473843,1), 
  (156865055,1870241455970843,0), (170473055,659614659842093,0), (177277055,54301261777718,1), (182720255,1713911794733093,1), (193606655,745410357830093,1), (201091055,1151496245662718,0), 
  (201771455,19034280152843,1), (207895055,546182847598343,1), (218101055,710143376205218,0), (224224655,1237291943650718,0), (230348255,1764440511096218,0), (232389455,510915865973468,1), 
  (243956255,553813714967468,1), (261306455,618160488458468,1), (262327055,2135259417303968,1), (269131055,1529946019239593,0), (285460655,77193863885093,1), (286821455,2099992435679093,1), 
  (653216855,53888782460468,0), (659340455,581037349905968,0), (660361055,2098136278751468,1), (677711255,18621800835593,1), (684855455,2062869297126593,0), (690979055,446156613165218,1), 
  (703226255,1500453748056218,1), (714112655,531952311153218,0), (714452855,1037651954101718,1), (720576455,1564800521547218,0), (721597055,938038198985843,0), (738607055,496685329528343,1), 
  (745070855,1529533539922343,0), (746091455,902771217360968,0), (751194455,2056682107367843,0), (752895455,297457819296593,0), (763441655,967117990851968,0), (775348655,1515715482794468,1), 
  (781812455,404702441781593,1), (794059655,1458999576672593,1), (799843055,1480448501169593,0), (806306855,369435460156718,1), (813451055,269821705040843,1), (814131455,1281220990937843,0), 
  (825698255,1324118839931843,0), (836584655,355617403028843,1), (850873055,156389892797093,0), (867202655,847498988849468,1), (873326255,1374647556294968,0), (873666455,1880347199243468,1), 
  (875367455,121122911172218,1), (886934255,164020760166218,1), (891697055,812232007224593,1), (912109055,1140153064438343,0), (929799455,1710199480877843,1), (1301978255,1829406003563093,1), 
  (1303339055,1708343323950218,0), (1304019455,575881358440343,0), (1310143055,1103029925885843,0), (1314565655,1245541529995718,1), (1320689255,1772690097441218,1), (1357090655,142159356351968,0), 
  (1357430855,647858999300468,1), (1363554455,1175007566745968,0), (1364575055,548245244184593,0), (1375801655,85443450230093,0), (1388048855,1139740585121093,1), (1394172455,1666889152566593,1), 
  (1406419655,577325036050718,0), (1419687455,1004859848380343,1), (1442821055,1090655546368343,0), (1449284855,2123503756762343,0), (1456429055,2023890001646468,1), (1457109455,891428036136593,0), 
  (1487727455,1383309621957218,0), (1493851055,1910458189402718,1), (1498273655,2052969793512593,1), (1504397255,436257109551218,1), (1510180655,457706034048218,0), (1516304255,984854601493718,0), 
  (1534675055,422439052423343,1), (1555087055,750360109637093,0), (1571416655,1441469205689468,1), (1590127655,1384753299567593,0), (1939172855,1418164124264843,1), (1944956255,1439613048761843,1), 
  (1946997455,186088403639093,0), (1957543655,855748575194468,1), (1963667255,1382897142639968,0), (1977615455,677969989459718,0), (1989182255,720867838453718,1), (2000408855,258066044499218,0), 
  (2007553055,158452289383343,1), (2018779655,1839511746835718,1), (2032047455,123185307758468,0), (2037150455,1277096197765343,0), (2049397655,187532081249468,0), (2061304655,736129573191968,0), 
  (2068789055,1142215461024593,0), (2085799055,700862591567093,1), (2099407055,1634097046845218,0), (2106211055,1028783648780843,1), (2111654255,544532930329343,1), (2122540655,1719892744833218,1), 
  (2130025055,2125978632665843,0), (2147035055,1684625763208343,1), (2159282255,595061646692468,1), (2185137455,438731985454718,0), (2190240455,1592642875461593,1), (2198065055,360567154835843,0), 
  (2214394655,1051676250888218,0), (2575687055,2139384210476468,0), (2588274455,1555519736909093,1), (2589975455,1940156700244718,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [1165, 5365, 7465, 8830, 10615, 10720, 15025, 18595, 20170, 23845, 23950, 31510, 31825, 33400, 33925, 37180, 42850, 46630, 48415, 52615, 54715, 56395, 59755, 62065, 62275, 64165, 67315, 69205, 71095, 71725, 75295, 80650, 80965, 83065, 88105, 88525, 201610, 203500, 203815, 209170]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,9),(3,0,12),(14,0,5),(4,0,6),(12,0,5),(16,0,1),(11,0,2),(5,0,10),(6,0,4),(7,0,4),(8,0,2),(17,0,2),(18,0,1),(9,0,7),(10,0,3),(13,0,1),(15,0,5),(19,0,1),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,17),(3,38,34),(14,30,61),(4,9,28),(12,123,133),(16,101,104),(11,137,150),(5,247,16),(6,171,189),(7,215,221),(8,45,49),(17,6,9),(18,173,178),(9,29,48),(10,2,22),(13,158,160),(15,131,164),(19,31,32),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,21),(3,17,5),(14,48,81),(4,13,38),(12,64,75),(16,149,154),(11,77,99),(5,119,151),(6,259,27),(7,58,71),(8,72,82),(17,8,14),(18,3,6),(9,163,194),(10,135,161),(13,241,247),(15,191,246),(19,179,182),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,17),(3,3,34),(14,148,2),(4,108,135),(12,152,160),(16,139,145),(11,184,198),(5,136,174),(6,203,246),(7,256,12),(8,228,236),(17,169,175),(18,81,87),(9,71,114),(10,141,178),(13,190,195),(15,241,31),(19,50,52),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,67,42),(14,69,116),(4,17,53),(12,216,10),(16,86,92),(11,117,142),(5,178,218),(6,125,172),(7,220,236),(8,118,132),(17,10,21),(18,4,10),(9,118,160),(10,55,114),(13,101,108),(15,29,99),(19,5,7),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,66,56),(14,159,23),(4,189,14),(12,104,117),(16,196,202),(11,202,232),(5,115,167),(6,180,224),(7,95,109),(8,242,8),(17,61,66),(18,230,235),(9,151,193),(10,39,87),(13,157,166),(15,36,102),(19,157,161),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,9),(3,23,12),(14,96,165),(4,155,206),(12,112,135),(16,161,168),(11,170,207),(5,45,104),(6,153,209),(7,193,206),(8,175,196),(17,117,128),(18,109,118),(9,205,15),(10,35,93),(13,114,126),(15,170,9),(19,70,77),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,7),(3,68,27),(14,125,20),(4,200,52),(12,23,46),(16,58,66),(11,45,87),(5,125,202),(6,245,65),(7,104,139),(8,222,240),(17,68,82),(18,232,239),(9,33,111),(10,157,238),(13,205,218),(15,23,139),(19,243,246),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,21),(3,53,5),(14,38,136),(4,204,65),(12,96,124),(16,18,31),(11,59,111),(5,25,107),(6,51,139),(7,50,86),(8,104,137),(17,71,84),(18,233,242),(9,6,96),(10,132,216),(13,16,32),(15,64,199),(19,160,168),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,17),(3,15,34),(14,156,83),(4,211,90),(12,121,153),(16,39,53),(11,17,75),(5,46,149),(6,197,41),(7,112,151),(8,29,52),(17,76,89),(18,57,76),(9,128,223),(10,230,54),(13,142,164),(15,183,73),(19,219,224),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,14,50),(14,68,174),(4,170,42),(12,8,34),(16,164,176),(11,108,166),(5,241,89),(6,257,97),(7,247,22),(8,156,193),(17,127,143),(18,28,39),(9,157,255),(10,210,40),(13,204,223),(15,187,82),(19,106,115),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,19,56),(14,119,77),(4,103,209),(12,45,82),(16,177,188),(11,197,14),(5,176,48),(6,152,22),(7,110,162),(8,252,38),(17,234,244),(18,136,140),(9,195,69),(10,112,249),(13,84,102),(15,165,103),(19,4,11),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,16,20),(14,27,171),(4,183,89),(12,154,184),(16,4,20),(11,205,20),(5,248,135),(6,59,193),(7,254,40),(8,130,174),(17,133,151),(18,30,47),(9,39,172),(10,44,193),(13,253,25),(15,173,116),(19,195,206),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,1,79),(14,134,98),(4,185,97),(12,1,40),(16,237,247),(11,225,47),(5,154,36),(6,122,8),(7,211,253),(8,21,60),(17,135,153),(18,31,48),(9,18,156),(10,25,164),(13,57,75),(15,224,177),(19,110,119),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,76,71),(14,41,11),(4,187,100),(12,97,143),(16,61,76),(11,146,227),(5,121,259),(6,148,30),(7,103,159),(8,152,207),(17,136,154),(18,114,135),(9,180,63),(10,188,58),(13,74,95),(15,243,197),(19,78,88),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,44,42),(14,155,144),(4,153,70),(12,136,174),(16,118,137),(11,9,101),(5,117,15),(6,73,225),(7,147,199),(8,61,122),(17,184,205),(18,89,101),(9,161,62),(10,100,9),(13,252,28),(15,78,58),(19,56,63),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,7),(3,68,27),(14,8,20),(4,200,145),(12,217,46),(16,63,84),(11,80,187),(5,62,238),(6,250,177),(7,177,229),(8,139,203),(17,145,162),(18,34,52),(9,133,53),(10,91,23),(13,155,189),(15,1,15),(19,113,123),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,30,71),(14,35,67),(4,165,120),(12,131,179),(16,193,217),(11,128,244),(5,26,224),(6,194,141),(7,99,176),(8,189,248),(17,193,217),(18,92,105),(9,24,217),(10,182,122),(13,97,128),(15,112,158),(19,58,69),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,11,79),(14,143,177),(4,93,44),(12,190,30),(16,148,171),(11,67,179),(5,67,11),(6,112,62),(7,61,138),(8,74,145),(17,37,57),(18,15,40),(9,59,11),(10,110,48),(13,19,51),(15,171,223),(19,14,20),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,52,20),(14,169,39),(4,98,66),(12,90,158),(16,234,256),(11,200,71),(5,53,18),(6,26,252),(7,15,91),(8,133,212),(17,40,63),(18,186,209),(9,86,50),(10,115,70),(13,174,211),(15,43,118),(19,39,54),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,30,71),(14,184,67),(4,102,80),(12,41,111),(16,19,49),(11,144,11),(5,179,152),(6,110,88),(7,120,204),(8,158,237),(17,42,67),(18,16,45),(9,222,197),(10,251,226),(13,255,42),(15,107,200),(19,189,204),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,13),(3,13,64),(14,9,84),(4,54,43),(12,4,63),(16,115,146),(11,253,122),(5,13,251),(6,228,212),(7,210,27),(8,181,6),(17,102,122),(18,240,8),(9,229,214),(10,201,180),(13,112,145),(15,162,3),(19,252,6),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,60,50),(14,34,127),(4,191,186),(12,144,213),(16,29,64),(11,203,89),(5,212,207),(6,210,205),(7,117,205),(8,227,43),(17,201,232),(18,166,196),(9,249,244),(10,89,84),(13,87,127),(15,8,134),(19,122,136),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,37,50),(14,54,150),(4,113,117),(12,83,161),(16,62,88),(11,57,209),(5,220,227),(6,157,162),(7,237,63),(8,249,76),(17,47,81),(18,189,217),(9,198,203),(10,195,200),(13,33,69),(15,72,217),(19,44,59),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,35,79),(14,57,152),(4,24,31),(12,77,159),(16,33,67),(11,240,123),(5,97,108),(6,7,13),(7,246,75),(8,256,80),(17,157,181),(18,123,144),(9,5,19),(10,151,160),(13,130,179),(15,87,225),(19,86,99),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,16,20),(14,66,171),(4,116,128),(12,35,115),(16,108,138),(11,1,154),(5,84,94),(6,238,256),(7,84,184),(8,24,108),(17,48,85),(18,20,50),(9,81,99),(10,52,66),(13,100,141),(15,143,37),(19,190,209),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,66,56),(14,86,23),(4,121,147),(12,178,42),(16,41,82),(11,35,193),(5,143,172),(6,106,142),(7,243,79),(8,51,155),(17,49,88),(18,21,53),(9,37,61),(10,7,33),(13,226,24),(15,245,155),(19,17,33),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,47,79),(14,99,49),(4,205,23),(12,141,221),(16,112,150),(11,63,229),(5,122,164),(6,83,117),(7,78,186),(8,79,184),(17,211,237),(18,170,202),(9,109,145),(10,170,211),(13,193,245),(15,42,229),(19,125,144),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,28,20),(14,114,71),(4,88,123),(12,88,175),(16,184,209),(11,86,256),(5,98,150),(6,57,100),(7,185,16),(8,103,214),(17,109,147),(18,75,106),(9,184,226),(10,75,134),(13,161,214),(15,96,40),(19,229,244),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,7),(3,22,27),(14,118,75),(4,41,85),(12,69,162),(16,120,157),(11,98,4),(5,7,59),(6,134,179),(7,209,45),(8,116,221),(17,163,194),(18,128,147),(9,126,167),(10,232,18),(13,240,38),(15,117,59),(19,90,104),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,67,42),(14,142,116),(4,96,146),(12,208,78),(16,10,47),(11,224,145),(5,90,155),(6,223,31),(7,133,238),(8,160,12),(17,112,149),(18,246,24),(9,204,12),(10,82,150),(13,71,117),(15,237,193),(19,255,16),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,13),(3,13,64),(14,85,84),(4,54,131),(12,191,63),(16,124,163),(11,24,222),(5,210,37),(6,236,66),(7,11,127),(8,93,218),(17,168,204),(18,41,86),(9,68,158),(10,143,229),(13,70,121),(15,136,135),(19,120,142),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,7),(3,10,27),(14,180,181),(4,148,212),(12,68,172),(16,215,248),(11,29,230),(5,35,123),(6,149,230),(7,163,13),(8,235,84),(17,58,106),(18,192,234),(9,169,254),(10,72,166),(13,235,39),(15,145,146),(19,49,67),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,69,79),(14,6,18),(4,151,11),(12,24,132),(16,257,40),(11,236,172),(5,165,249),(6,229,74),(7,6,122),(8,5,123),(17,60,108),(18,25,62),(9,54,148),(10,218,41),(13,58,113),(15,215,232),(19,196,217),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,19,56),(14,45,77),(4,27,127),(12,128,14),(16,7,59),(11,30,248),(5,198,57),(6,81,191),(7,3,126),(8,58,191),(17,222,1),(18,177,219),(9,79,196),(10,53,184),(13,140,210),(15,108,161),(19,129,150),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,17),(3,15,34),(14,50,83),(4,74,167),(12,116,2),(16,225,6),(11,127,78),(5,223,81),(6,40,164),(7,21,152),(8,67,199),(17,177,214),(18,44,94),(9,208,67),(10,248,101),(13,111,175),(15,119,172),(19,211,233),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,16,20),(14,173,171),(4,183,40),(12,163,184),(16,48,151),(11,231,189),(5,75,157),(6,98,182),(7,192,214),(8,75,106),(17,101,192),(18,165,7),(9,201,31),(10,167,255),(13,187,73),(15,14,10),(19,41,93),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,78,42),(14,3,7),(4,59,138),(12,120,147),(16,122,211),(11,255,219),(5,52,146),(6,77,167),(7,18,46),(8,99,136),(17,250,96),(18,70,154),(9,26,112),(10,69,171),(13,152,46),(15,66,75),(19,151,199),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,21),(3,75,5),(14,97,106),(4,150,8),(12,222,27),(16,214,55),(11,258,221),(5,139,230),(6,241,79),(7,172,200),(8,238,13),(17,156,241),(18,224,61),(9,120,209),(10,24,116),(13,68,209),(15,77,91),(19,79,130),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,7),(3,22,27),(14,42,75),(4,115,207),(12,201,18),(16,65,167),(11,64,43),(5,250,111),(6,254,107),(7,43,89),(8,177,219),(17,207,45),(18,19,119),(9,240,104),(10,60,194),(13,67,213),(15,252,32),(19,205,251),(20,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [211375, 213265, 217045, 220405, 220510, 222400, 222715, 227965, 229960, 230275, 231850, 232375, 235630, 239305, 241300, 245080, 246865, 248860, 251065, 251275, 254845, 258205, 262615, 267655, 269545, 269650, 270175, 273745, 275215, 281515, 286975, 401845, 402265, 402475, 404365, 405730, 407620, 418855, 418960, 420850]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,9),(3,0,12),(14,151,5),(4,77,178),(12,38,70),(16,224,72),(11,93,73),(5,63,194),(6,138,3),(7,29,73),(8,71,120),(17,256,105),(18,73,164),(9,159,30),(10,190,42),(13,200,92),(15,54,113),(19,237,23),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,17),(3,61,34),(14,162,29),(4,161,58),(12,215,32),(16,32,141),(11,113,102),(5,43,183),(6,105,244),(7,125,180),(8,94,142),(17,159,253),(18,227,69),(9,230,110),(10,90,235),(13,171,64),(15,111,185),(19,81,133),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,24,79),(14,4,74),(4,129,36),(12,129,165),(16,178,14),(11,164,158),(5,3,162),(6,56,201),(7,56,106),(8,144,201),(17,213,52),(18,22,126),(9,130,21),(10,181,57),(13,107,13),(15,240,63),(19,29,82),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,13),(3,70,64),(14,26,113),(4,47,181),(12,43,89),(16,93,194),(11,115,119),(5,203,109),(6,36,198),(7,227,25),(8,192,241),(17,56,166),(18,206,55),(9,143,49),(10,68,245),(13,85,243),(15,74,196),(19,165,214),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,69,79),(14,122,18),(4,3,143),(12,156,197),(16,203,60),(11,199,210),(5,148,50),(6,92,1),(7,102,165),(8,54,119),(17,111,216),(18,172,23),(9,179,82),(10,50,228),(13,136,44),(15,81,201),(19,47,100),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,52,20),(14,137,39),(4,98,19),(12,109,158),(16,16,131),(11,228,239),(5,130,39),(6,69,239),(7,202,255),(8,81,141),(17,3,114),(18,79,175),(9,247,162),(10,234,144),(13,106,18),(15,140,12),(19,156,210),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,13),(3,48,64),(14,43,139),(4,179,112),(12,206,36),(16,119,220),(11,233,245),(5,209,127),(6,233,154),(7,88,149),(8,223,23),(17,167,7),(18,229,83),(9,94,4),(10,173,78),(13,31,180),(15,149,24),(19,83,140),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,76,71),(14,80,11),(4,187,139),(12,81,143),(16,106,205),(11,211,234),(5,134,73),(6,187,129),(7,93,164),(8,30,88),(17,170,20),(18,56,155),(9,185,124),(10,244,183),(13,224,124),(15,51,221),(19,55,114),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,7),(3,55,27),(14,185,131),(4,18,190),(12,150,202),(16,27,143),(11,56,90),(5,56,253),(6,219,168),(7,64,141),(8,183,246),(17,115,228),(18,174,32),(9,35,235),(10,138,71),(13,250,144),(15,114,38),(19,51,105),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,54,71),(14,93,36),(4,111,64),(12,29,84),(16,134,235),(11,66,97),(5,141,86),(6,131,82),(7,213,20),(8,48,127),(17,13,121),(18,82,184),(9,135,75),(10,64,26),(13,151,61),(15,126,44),(19,241,35),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,37,50),(14,12,150),(4,113,76),(12,101,161),(16,100,199),(11,82,116),(5,34,242),(6,190,151),(7,169,232),(8,211,22),(17,16,125),(18,84,185),(9,107,60),(10,38,5),(13,216,120),(15,174,104),(19,159,213),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,32,42),(14,110,65),(4,114,79),(12,196,37),(16,180,21),(11,3,31),(5,254,215),(6,213,174),(7,55,136),(8,78,154),(17,17,126),(18,149,14),(9,17,227),(10,212,163),(13,238,138),(15,189,127),(19,127,185),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,9),(3,0,12),(14,37,5),(4,77,48),(12,13,70),(16,230,87),(11,129,171),(5,252,229),(6,146,108),(7,92,179),(8,255,68),(17,65,180),(18,132,238),(9,252,225),(10,133,92),(13,150,66),(15,34,253),(19,103,167),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,44,42),(14,155,144),(4,84,70),(12,33,103),(16,243,110),(11,92,138),(5,21,2),(6,32,15),(7,154,231),(8,173,253),(17,72,183),(18,211,71),(9,117,103),(10,233,220),(13,45,207),(15,147,130),(19,170,222),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,24,79),(14,78,74),(4,129,125),(12,92,165),(16,182,30),(11,195,257),(5,201,199),(6,60,58),(7,119,208),(8,63,149),(17,26,141),(18,85,191),(9,219,216),(10,126,117),(13,65,236),(15,212,205),(19,162,218),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,67,42),(14,105,116),(4,96,104),(12,7,78),(16,57,174),(11,250,49),(5,171,180),(6,9,17),(7,48,148),(8,115,209),(17,79,191),(18,134,247),(9,115,129),(10,207,219),(13,11,181),(15,61,88),(19,107,172),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,49,50),(14,22,44),(4,7,21),(12,67,155),(16,255,126),(11,186,254),(5,204,225),(6,183,199),(7,14,105),(8,11,96),(17,179,36),(18,60,176),(9,155,174),(10,137,154),(13,176,91),(15,123,152),(19,60,121),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,21),(3,29,5),(14,133,158),(4,51,81),(12,139,218),(16,189,45),(11,27,107),(5,131,160),(6,211,242),(7,245,83),(8,164,3),(17,131,242),(18,182,46),(9,2,34),(10,29,43),(13,199,115),(15,184,233),(19,53,117),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,7,71),(14,58,90),(4,15,45),(12,189,54),(16,98,212),(11,60,139),(5,196,232),(6,96,135),(7,226,67),(8,53,159),(17,182,41),(18,236,100),(9,181,212),(10,142,174),(13,79,7),(15,258,46),(19,92,154),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,4,20),(14,60,91),(4,149,175),(12,183,50),(16,81,191),(11,243,54),(5,78,113),(6,204,247),(7,240,76),(8,57,163),(17,29,152),(18,157,29),(9,239,28),(10,94,139),(13,191,109),(15,2,55),(19,131,191),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,17),(3,51,34),(14,79,138),(4,192,20),(12,102,187),(16,229,97),(11,109,191),(5,163,208),(6,44,95),(7,168,7),(8,107,217),(17,236,103),(18,33,142),(9,64,125),(10,225,17),(13,30,197),(15,109,190),(19,36,98),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,16,20),(14,101,171),(4,116,166),(12,22,115),(16,158,11),(11,65,160),(5,93,170),(6,24,91),(7,72,189),(8,150,7),(17,90,209),(18,216,93),(9,90,154),(10,125,191),(13,254,178),(15,220,57),(19,175,232),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,54,71),(14,135,36),(4,35,110),(12,142,16),(16,221,90),(11,118,223),(5,226,51),(6,52,140),(7,34,156),(8,213,56),(17,190,55),(18,65,188),(9,177,1),(10,77,172),(13,17,194),(15,94,226),(19,238,37),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,2,50),(14,166,94),(4,133,4),(12,19,122),(16,226,99),(11,181,33),(5,256,110),(6,156,2),(7,31,160),(8,16,134),(17,97,220),(18,220,98),(9,200,51),(10,197,36),(13,98,37),(15,257,156),(19,176,235),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,65,71),(14,179,120),(4,5,107),(12,188,72),(16,35,169),(11,201,69),(5,239,95),(6,127,243),(7,130,251),(8,36,161),(17,243,116),(18,120,248),(9,23,139),(10,105,227),(13,72,10),(15,48,230),(19,15,76),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,21),(3,63,5),(14,87,25),(4,176,57),(12,73,182),(16,162,24),(11,25,155),(5,191,42),(6,181,38),(7,5,132),(8,167,34),(17,38,172),(18,95,207),(9,52,166),(10,79,208),(13,123,60),(15,52,236),(19,171,231),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,58,79),(14,183,129),(4,177,60),(12,173,59),(16,232,107),(11,215,74),(5,153,8),(6,200,63),(7,166,26),(8,40,172),(17,39,174),(18,163,42),(9,215,70),(10,254,107),(13,139,78),(15,67,254),(19,139,201),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,9),(3,23,12),(14,21,165),(4,12,126),(12,87,200),(16,136,254),(11,81,218),(5,235,102),(6,37,175),(7,82,216),(8,85,225),(17,249,119),(18,37,152),(9,44,175),(10,113,246),(13,233,167),(15,181,121),(19,40,112),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,8,56),(14,32,182),(4,56,173),(12,53,166),(16,239,114),(11,12,148),(5,195,74),(6,48,186),(7,161,30),(8,105,239),(17,199,75),(18,68,195),(9,237,127),(10,96,242),(13,237,173),(15,235,179),(19,65,134),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,25,50),(14,76,73),(4,71,203),(12,130,25),(16,130,249),(11,96,247),(5,40,205),(6,45,207),(7,218,98),(8,190,69),(17,206,83),(18,72,200),(9,146,56),(10,239,145),(13,222,159),(15,167,159),(19,242,48),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,21),(3,53,5),(14,115,136),(4,204,152),(12,214,124),(16,89,222),(11,249,149),(5,99,33),(6,111,43),(7,234,124),(8,4,147),(17,51,186),(18,97,225),(9,47,233),(10,14,203),(13,29,225),(15,70,100),(19,254,62),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,35,79),(14,161,152),(4,24,158),(12,113,159),(16,121,46),(11,21,194),(5,245,158),(6,89,249),(7,96,155),(8,162,220),(17,87,19),(18,143,91),(9,80,238),(10,128,30),(13,14,41),(15,21,7),(19,45,146),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,31,56),(14,164,154),(4,69,199),(12,100,151),(16,80,2),(11,114,26),(5,17,186),(6,55,214),(7,116,182),(8,168,226),(17,30,223),(18,13,199),(9,210,119),(10,37,214),(13,231,4),(15,33,22),(19,128,226),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,21),(3,29,5),(14,167,158),(4,195,122),(12,93,145),(16,54,241),(11,23,212),(5,166,69),(6,166,76),(7,131,194),(8,171,230),(17,142,64),(18,197,137),(9,25,187),(10,10,169),(13,83,105),(15,41,26),(19,174,3),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,7),(3,10,27),(14,180,181),(4,75,212),(12,49,99),(16,129,56),(11,53,241),(5,145,58),(6,144,54),(7,224,23),(8,197,250),(17,32,227),(18,103,35),(9,97,10),(10,179,83),(13,56,81),(15,95,98),(19,13,108),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,77,56),(14,95,104),(4,159,99),(12,134,177),(16,113,43),(11,159,83),(5,161,79),(6,90,11),(7,171,223),(8,77,140),(17,187,123),(18,159,104),(9,3,186),(10,189,102),(13,8,36),(15,142,150),(19,149,240),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,58,79),(14,111,129),(4,34,188),(12,80,140),(16,185,117),(11,182,112),(5,142,70),(6,64,251),(7,1,62),(8,101,169),(17,93,27),(18,64,253),(9,77,8),(10,88,27),(13,230,9),(15,203,222),(19,248,87),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,17),(3,26,34),(14,92,160),(4,182,162),(12,148,211),(16,200,156),(11,235,190),(5,87,64),(6,104,84),(7,191,2),(8,125,202),(17,197,146),(18,252,194),(9,234,211),(10,98,67),(13,251,35),(15,28,124),(19,208,43),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,25,50),(14,1,73),(4,142,124),(12,31,98),(16,71,3),(11,58,15),(5,29,257),(6,165,145),(7,54,144),(8,245,66),(17,248,189),(18,223,151),(9,16,243),(10,74,51),(13,53,86),(15,35,133),(19,95,197),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,7,71),(14,15,90),(4,15,1),(12,204,54),(16,140,83),(11,84,48),(5,6,246),(6,143,121),(7,158,235),(8,19,92),(17,155,95),(18,122,58),(9,88,65),(10,1,240),(13,27,59),(15,92,202),(19,203,38),(20,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [421165, 424630, 428410, 430300, 434080, 438175, 445315, 447310, 449515, 449725, 459175, 461065, 462430, 464320, 466105, 467995, 473665, 479965, 485005, 490780, 598510, 600295, 600925, 604180, 606070, 610375, 613945, 617410, 619615, 623080, 627175, 628750, 632530, 636205, 638515, 643765, 647965, 650065, 651745, 655105]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,8,4),(2,16,17),(3,3,34),(14,112,2),(4,108,95),(12,85,160),(16,231,181),(11,91,50),(5,91,80),(6,46,34),(7,36,118),(8,146,233),(17,44,239),(18,18,215),(9,188,168),(10,199,186),(13,185,227),(15,101,214),(19,132,234),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,17),(3,51,34),(14,40,138),(4,192,193),(12,119,187),(16,8,210),(11,131,103),(5,234,236),(6,85,86),(7,87,181),(8,55,148),(17,202,150),(18,167,115),(9,231,232),(10,63,65),(13,215,6),(15,213,83),(19,153,250),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,11,79),(14,70,177),(4,157,171),(12,26,105),(16,153,95),(11,176,161),(5,197,211),(6,33,50),(7,17,108),(8,109,208),(17,254,200),(18,226,162),(9,132,144),(10,159,176),(13,147,196),(15,62,227),(19,97,202),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,74,20),(14,82,14),(4,32,50),(12,199,58),(16,213,165),(11,196,188),(5,181,200),(6,5,29),(7,113,212),(8,135,232),(17,158,107),(18,125,66),(9,199,224),(10,56,86),(13,119,169),(15,132,39),(19,207,42),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,13),(3,36,64),(14,107,62),(4,208,30),(12,114,193),(16,94,37),(11,251,246),(5,144,185),(6,206,255),(7,42,150),(8,187,26),(17,212,160),(18,171,124),(9,95,138),(10,152,196),(13,62,110),(15,248,178),(19,155,253),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,76,71),(14,41,11),(4,46,100),(12,127,212),(16,68,13),(11,38,46),(5,192,240),(6,71,126),(7,123,230),(8,100,216),(17,165,113),(18,129,80),(9,83,141),(10,177,237),(13,168,221),(15,110,68),(19,30,138),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,4,20),(14,89,91),(4,149,2),(12,171,50),(16,127,77),(11,44,61),(5,88,182),(6,258,87),(7,225,85),(8,200,47),(17,59,18),(18,108,59),(9,246,78),(10,158,250),(13,82,135),(15,71,79),(19,109,215),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,66,56),(14,10,23),(4,189,55),(12,17,117),(16,44,252),(11,153,175),(5,9,106),(6,25,123),(7,201,57),(8,87,215),(17,11,225),(18,230,183),(9,100,193),(10,39,148),(13,103,166),(15,138,160),(19,102,212),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,44,42),(14,121,144),(4,153,26),(12,66,174),(16,208,172),(11,178,214),(5,77,188),(6,170,14),(7,190,39),(8,244,112),(17,62,23),(18,27,237),(9,20,123),(10,162,15),(13,246,52),(15,211,242),(19,141,245),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,41,71),(14,124,146),(4,68,156),(12,61,169),(16,190,152),(11,100,125),(5,217,71),(6,18,130),(7,198,49),(8,251,117),(17,173,124),(18,210,158),(9,76,190),(10,129,236),(13,96,154),(15,216,249),(19,180,22),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,28,20),(14,187,71),(4,88,202),(12,57,175),(16,9,228),(11,217,6),(5,128,12),(6,150,35),(7,157,28),(8,113,243),(17,178,140),(18,213,169),(9,192,85),(10,202,80),(13,202,22),(15,255,84),(19,183,26),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,9,42),(14,13,88),(4,172,94),(12,20,138),(16,85,38),(11,238,28),(5,103,258),(6,120,16),(7,248,129),(8,138,20),(17,77,33),(18,112,77),(9,14,165),(10,109,12),(13,172,244),(15,45,154),(19,21,137),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,76,71),(14,117,11),(4,46,180),(12,91,212),(16,73,28),(11,79,141),(5,124,27),(6,78,235),(7,197,68),(8,28,165),(17,231,188),(18,181,139),(9,182,84),(10,120,21),(13,118,192),(15,90,207),(19,164,9),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,9),(3,57,12),(14,132,33),(4,136,61),(12,48,167),(16,144,105),(11,104,167),(5,100,14),(6,49,215),(7,24,175),(8,44,195),(17,129,94),(18,88,43),(9,250,164),(10,32,205),(13,90,162),(15,148,19),(19,2,116),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,39,20),(14,52,147),(4,49,198),(12,118,21),(16,91,50),(11,34,110),(5,147,66),(6,220,147),(7,244,137),(8,206,83),(17,233,196),(18,9,231),(9,40,213),(10,222,140),(13,12,77),(15,209,85),(19,221,66),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,21,42),(14,64,168),(4,144,86),(12,65,194),(16,160,125),(11,62,136),(5,129,55),(6,196,124),(7,80,228),(8,229,114),(17,132,99),(18,156,133),(9,113,43),(10,136,47),(13,234,55),(15,6,157),(19,61,178),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,7),(3,45,27),(14,100,51),(4,194,154),(12,157,62),(16,103,69),(11,132,220),(5,76,24),(6,116,72),(7,107,8),(8,37,198),(17,86,46),(18,116,90),(9,74,32),(10,130,62),(13,137,220),(15,180,106),(19,118,230),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,62,20),(14,145,123),(4,201,184),(12,6,149),(16,238,201),(11,213,52),(5,187,169),(6,113,93),(7,178,74),(8,121,27),(17,92,54),(18,117,96),(9,236,218),(10,6,241),(13,125,208),(15,115,89),(19,25,148),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,11,79),(14,178,177),(4,93,92),(12,106,30),(16,242,218),(11,10,126),(5,222,221),(6,217,216),(7,173,77),(8,185,91),(17,240,219),(18,15,245),(9,13,11),(10,110,108),(13,219,51),(15,18,17),(19,225,75),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,35,79),(14,130,152),(4,101,119),(12,71,12),(16,51,22),(11,169,40),(5,101,133),(6,192,218),(7,69,249),(8,129,42),(17,245,224),(18,187,150),(9,9,36),(10,76,106),(13,183,26),(15,195,238),(19,173,19),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,9,42),(14,128,88),(4,29,213),(12,146,205),(16,25,52),(11,204,72),(5,92,61),(6,240,202),(7,90,170),(8,204,18),(17,118,148),(18,5,36),(9,137,102),(10,221,187),(13,5,163),(15,176,128),(19,143,18),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,72,50),(14,47,17),(4,160,141),(12,209,55),(16,233,253),(11,140,8),(5,138,105),(6,160,132),(7,44,128),(8,86,170),(17,226,247),(18,193,222),(9,176,149),(10,147,124),(13,170,80),(15,239,192),(19,94,236),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,66,56),(14,53,23),(4,121,106),(12,192,42),(16,175,195),(11,147,16),(5,41,19),(6,234,208),(7,81,167),(8,95,178),(17,22,43),(18,249,17),(9,116,93),(10,34,11),(13,249,153),(15,256,219),(19,216,96),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,7),(3,33,27),(14,163,153),(4,87,78),(12,9,74),(16,227,250),(11,13,156),(5,38,30),(6,163,155),(7,115,203),(8,15,89),(17,74,104),(18,212,244),(9,101,92),(10,213,204),(13,165,76),(15,93,76),(19,193,72),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,14,50),(14,175,174),(4,170,168),(12,181,34),(16,36,70),(11,36,185),(5,22,20),(6,136,133),(7,217,37),(8,35,126),(17,230,252),(18,111,138),(9,173,171),(10,123,121),(13,132,54),(15,153,151),(19,34,184),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,21),(3,53,5),(14,115,136),(4,137,152),(12,186,47),(16,244,17),(11,5,163),(5,206,228),(6,102,118),(7,38,143),(8,224,46),(17,28,53),(18,250,26),(9,228,242),(10,103,127),(13,93,20),(15,25,49),(19,220,101),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,16,20),(14,140,171),(4,183,210),(12,107,184),(16,155,186),(11,135,37),(5,31,65),(6,195,226),(7,222,60),(8,9,98),(17,235,5),(18,113,141),(9,55,89),(10,231,4),(13,182,99),(15,137,186),(19,126,12),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,19),(3,62,20),(14,72,123),(4,62,109),(12,137,220),(16,187,219),(11,177,94),(5,173,213),(6,231,20),(7,10,111),(8,180,25),(17,138,171),(18,12,49),(9,106,153),(10,104,155),(13,212,131),(15,250,56),(19,147,27),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,21),(3,40,5),(14,176,59),(4,22,73),(12,185,56),(16,96,133),(11,206,120),(5,237,32),(6,115,178),(7,250,97),(8,73,188),(17,185,221),(18,63,102),(9,27,72),(10,223,19),(13,89,23),(15,53,141),(19,181,64),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,21),(3,6,5),(14,109,186),(4,118,174),(12,219,86),(16,135,170),(11,252,173),(5,114,190),(6,158,221),(7,35,153),(8,247,97),(17,91,120),(18,218,251),(9,66,142),(10,95,168),(13,116,50),(15,166,13),(19,198,85),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,9),(3,46,12),(14,46,141),(4,163,25),(12,11,110),(16,109,147),(11,42,237),(5,168,243),(6,12,101),(7,114,233),(8,176,33),(17,34,78),(18,160,203),(9,58,150),(10,131,217),(13,229,149),(15,30,168),(19,73,228),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,30,71),(14,149,67),(4,165,33),(12,76,179),(16,79,116),(11,55,259),(5,60,156),(6,80,173),(7,66,196),(8,59,186),(17,35,80),(18,161,204),(9,38,136),(10,85,192),(13,34,217),(15,80,228),(19,249,145),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,17),(3,73,34),(14,172,108),(4,134,10),(12,210,94),(16,204,245),(11,106,51),(5,23,137),(6,21,137),(7,256,121),(8,111,236),(17,98,139),(18,221,2),(9,189,42),(10,175,31),(13,228,156),(15,198,105),(19,200,91),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,13),(3,36,64),(14,107,62),(4,140,30),(12,15,126),(16,223,5),(11,68,18),(5,44,175),(6,176,39),(7,52,195),(8,32,157),(17,100,144),(18,51,99),(9,46,170),(10,20,146),(13,104,49),(15,50,247),(19,256,152),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,13),(3,13,64),(14,126,84),(4,54,169),(12,176,63),(16,246,34),(11,183,143),(5,49,193),(6,109,248),(7,183,41),(8,50,194),(17,198,238),(18,67,110),(9,248,134),(10,111,252),(13,48,239),(15,125,69),(19,186,71),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,41,71),(14,157,146),(4,68,197),(12,51,169),(16,236,23),(11,162,133),(5,231,132),(6,70,222),(7,188,59),(8,128,10),(17,203,246),(18,145,198),(9,87,241),(10,185,73),(13,248,188),(15,27,11),(19,158,46),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,9),(3,0,12),(14,0,5),(4,77,6),(12,170,70),(16,74,128),(11,32,19),(5,216,140),(6,237,159),(7,142,19),(8,179,62),(17,208,251),(18,73,121),(9,108,30),(10,190,99),(13,143,92),(15,163,169),(19,187,80),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,13),(3,59,64),(14,16,31),(4,82,16),(12,125,28),(16,123,173),(11,242,226),(5,82,5),(6,68,253),(7,242,135),(8,210,90),(17,210,255),(18,146,201),(9,245,178),(10,49,247),(13,232,177),(15,231,251),(19,68,227),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,43,56),(14,28,55),(4,37,196),(12,79,207),(16,198,251),(11,85,76),(5,184,116),(6,184,119),(7,65,219),(8,231,124),(17,257,50),(18,127,168),(9,253,191),(10,13,206),(13,88,43),(15,20,47),(19,135,24),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,9,42),(14,56,88),(4,172,132),(12,3,138),(16,132,183),(11,39,41),(5,120,72),(6,169,114),(7,239,140),(8,14,166),(17,110,164),(18,54,107),(9,22,221),(10,165,119),(13,63,21),(15,120,175),(19,259,163),(20,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [657415, 662665, 666445, 674425, 676000, 678415, 683455, 794965, 798850, 799375]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,2,4),(2,14,5),(3,67,42),(14,69,116),(4,96,53),(12,164,78),(16,159,197),(11,157,165),(5,126,85),(6,103,67),(7,94,252),(8,39,205),(17,215,4),(18,78,130),(9,220,183),(10,8,224),(13,2,206),(15,194,4),(19,188,84),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,14,50),(14,103,174),(4,105,91),(12,39,180),(16,142,192),(11,134,151),(5,47,28),(6,61,42),(7,100,9),(8,102,17),(17,218,15),(18,148,214),(9,57,41),(10,59,45),(13,198,148),(15,97,204),(19,166,57),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,9),(3,57,12),(14,132,33),(4,63,61),(12,168,95),(16,12,75),(11,180,208),(5,4,1),(6,10,6),(7,32,207),(8,153,64),(17,12,69),(18,208,11),(9,206,202),(10,156,153),(13,134,94),(15,218,86),(19,111,8),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,11),(3,58,79),(14,183,129),(4,34,60),(12,198,140),(16,240,42),(11,105,152),(5,219,244),(6,128,161),(7,187,101),(8,1,182),(17,70,134),(18,179,241),(9,122,152),(10,243,16),(13,242,201),(15,210,122),(19,89,247),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,43,56),(14,102,55),(4,37,72),(12,52,207),(16,207,15),(11,124,174),(5,118,159),(6,188,227),(7,134,53),(8,143,70),(17,73,137),(18,180,243),(9,98,140),(10,215,253),(13,47,15),(15,259,182),(19,257,169),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,1),(3,18,71),(14,24,170),(4,130,164),(12,108,44),(16,102,166),(11,70,121),(5,68,112),(6,185,232),(7,120,47),(8,41,237),(17,229,31),(18,153,228),(9,73,131),(10,28,61),(13,40,3),(15,65,16),(19,74,239),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,15),(3,49,50),(14,63,44),(4,7,67),(12,203,155),(16,111,179),(11,130,192),(5,96,177),(6,28,99),(7,117,51),(8,110,43),(17,130,195),(18,60,131),(9,105,174),(10,137,209),(13,122,91),(15,234,206),(19,10,177),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,3),(3,66,56),(14,86,23),(4,121,147),(12,178,42),(16,216,82),(11,216,22),(5,54,83),(6,19,53),(7,70,174),(8,234,65),(17,49,176),(18,190,53),(9,121,147),(10,81,118),(13,133,186),(15,60,244),(19,192,124),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,17),(3,26,34),(14,19,160),(4,39,83),(12,195,60),(16,206,78),(11,88,168),(5,214,255),(6,23,75),(7,146,241),(8,151,254),(17,161,24),(18,205,74),(9,45,91),(10,149,198),(13,129,184),(15,188,129),(19,28,223),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,7),(3,22,27),(14,118,75),(4,41,85),(12,69,162),(16,26,157),(11,7,95),(5,189,233),(6,47,94),(7,33,145),(8,31,131),(17,163,25),(18,38,147),(9,207,251),(10,46,97),(13,146,203),(15,208,144),(19,258,194),(20,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [801265, 802630, 806725, 808615, 808825, 813970, 817645, 817750, 821530, 821845, 825310, 825625, 827200, 827725, 835075, 836650, 842215, 844210, 846415, 846625, 848515, 850195, 861220, 863005, 872875, 874765, 876865, 881905, 882325, 995410, 997615, 997825, 999715, 1002865, 1005175, 1007065, 1014205, 1014310, 1016095, 1019980, 1021765, 1024075, 1029430, 1033105, 1042660, 1044865, 1045075, 1048645, 1054315, 1054525, 1057780, 1059565, 1067545, 1069015, 1071325, 1073215, 1075315, 1080355, 1086130, 1086445, 1191865, 1196065, 1196275, 1201315, 1205725, 1209295, 1212760, 1214965, 1218430, 1218745, 1222210, 1231975, 1237330, 1239115, 1243315, 1247095, 1252765, 1252975, 1254865, 1258120, 1262425, 1267465, 1269775, 1273765, 1279225, 1284895, 1392310, 1394095, 1394725, 1396615, 1397980, 1398295, 1402075, 1403965, 1404175, 1409320, 1411105, 1411210, 1413415, 1417195, 1418665, 1420975, 1422550]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1423075, 1432315, 1435780, 1437565, 1441765, 1441975, 1443865, 1448905, 1451215, 1451425, 1454680, 1456465, 1456570, 1460245, 1460350, 1460875, 1464445, 1470115, 1483030, 1483345, 1592545, 1595065, 1596430, 1600525, 1609555, 1609660, 1611445, 1611865, 1615330, 1617115, 1619110, 1621000, 1621525, 1628875, 1634230, 1636015, 1638010, 1640215, 1642315, 1643995, 1649665, 1649875, 1653130, 1654915, 1655020, 1658800, 1662895, 1668250, 1670665, 1681795, 1789210, 1791415, 1791625, 1793515, 1800550, 1801075, 1806220, 1808110, 1815565, 1819975, 1826905, 1827325, 1834465, 1836460, 1838665, 1845805, 1851580, 1855255, 1857145, 1857775, 1865125, 1866700, 1869115, 1874155, 1874575, 1985665, 1987660, 1989550, 1989865, 1991965, 1995115, 2003095, 2006455, 2006560, 2012545, 2016010, 2021680, 2032915, 2034910, 2039215, 2040895, 2046775, 2050030, 2051920, 2053705, 2055595, 2056225, 2059795, 2061265, 2063575, 2065150, 2065465, 2072605]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [3160, 5050, 14500, 14815, 21955, 27730, 29515, 41275, 43165, 50410, 65530, 67420, 71200, 76765, 79075, 203395, 204025, 207595, 212950, 218620, 253165, 260515, 263980, 286555, 398065, 406045, 411715, 411925, 428725, 430825, 439750, 440065, 443530, 451615, 468625, 477550, 477865, 485425, 491095, 600400, 602815, 605965, 609850, 610165, 617305, 619195, 624865, 626860, 662770, 664555, 670645, 672115, 689230, 798745, 802945, 804520, 808300, 815755, 818065, 823315, 830980, 840430, 856075, 857965, 861115, 864895, 865525, 870565, 874450, 887995, 993415, 997195, 997300, 1001080, 1002970, 1006750, 1010845, 1020295, 1025650, 1026175, 1033525, 1040665, 1046965, 1059670, 1063975, 1080775, 1193860, 1195645, 1199530, 1201420, 1203625, 1205515, 1212655, 1214650, 1220215, 1222525, 1227880, 1241110, 1245415, 1265995, 1271665, 1278805, 1399765, 1403650, 1412995, 1416880, 1426330, 1430005, 1468225, 1469800, 1588765, 1592650, 1592965, 1593175, 1596745, 1598215, 1602415, 1602625, 1606195, 1607770, 1619425, 1628455, 1630765, 1640425, 1651765, 1656805, 1658695, 1664365, 1675705, 1681480, 1787215, 1790995, 1794880, 1796665, 1796770, 1798975, 1809895, 1810000, 1810315, 1813780, 1814095, 1817875, 1819450, 1823230, 1828900, 1848325, 1853365, 1853470, 1857250, 1861345, 1879930, 1880245, 1989445, 1993645, 1995220, 1999000, 2012230, 2014015, 2016325, 2018425, 2025775, 2027350, 2037325, 2044255, 2048665]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [4945, 5575, 9145, 12925, 22060, 24265, 28045, 40855, 52825, 93880, 94195, 199615, 205915, 207280, 209065, 213475, 222295, 226180, 226495, 239725, 241615, 260725, 265765, 265870, 277525, 279100, 279415, 292330, 292645, 400060, 401950, 407515, 409825, 411400, 415495, 417070, 420745, 424945, 426415, 437755, 453295, 456655, 458965, 464215, 468100, 472195, 475975, 596515, 600715, 604495, 608275, 615520, 619300, 623395, 629275, 636625, 638200, 641980, 645760, 648175, 657625, 659515, 660880, 666550, 667075, 676315, 683875, 689545, 796960, 799165, 804415, 812395, 815860, 834655, 836965, 853555, 855865, 859330, 865000, 869095, 887680, 1001395, 1007275, 1012420, 1016200, 1016515, 1023760, 1035100, 1035415, 1038880, 1052005, 1056415, 1061455, 1063345, 1063450, 1072900, 1195750, 1198165, 1199845, 1205200, 1210870, 1214545, 1224100, 1224625, 1231555, 1233550, 1233865, 1243525, 1250455, 1256230, 1258015, 1259905, 1261795, 1261900, 1271350, 1284580, 1390315, 1394200, 1394515, 1399870, 1407745, 1413100, 1420660, 1430425, 1432000, 1439560, 1445545, 1453315, 1458355, 1465915, 1472215, 1477255, 1477675, 1590760, 1598320, 1602100, 1611550, 1615645, 1624780, 1630450, 1647355, 1659325, 1666675, 1668565, 1676125, 1791100, 1795195, 1800865, 1804645, 1808005, 1817560, 1829215, 1832680, 1838875, 1840765, 1842445, 1848115, 1850215, 1862815, 1867015, 1990075, 1993330, 1997425, 1999315, 1999525, 2004670, 2008345, 2008450, 2008765, 2017900, 2025355, 2027665, 2031130, 2037115, 2046565, 2051815, 2055700, 2067565, 2073025, 2078380, 2078695]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([1165, 3160, 4945, 5050, 5365, 5575, 7465, 8830, 9145, 10615, 10720, 12925, 14500, 14815, 15025, 18595, 20170, 21955, 22060, 23845, 23950, 24265, 27730, 28045, 29515, 31510, 31825, 33400, 33925, 37180, 40855, 41275, 42850, 43165, 46630, 48415, 50410, 52615, 52825, 54715, 56395, 59755, 62065, 62275, 64165, 65530, 67315, 67420, 69205, 71095, 71200, 71725, 75295, 76765, 79075, 80650, 80965, 83065, 88105, 88525, 93880, 94195] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([1165, 3160, 4945, 5050, 5365, 5575, 7465, 8830, 9145, 10615, 10720, 12925, 14500, 14815, 15025, 18595, 20170, 21955, 22060, 23845, 23950, 24265, 27730, 28045, 29515, 31510, 31825, 33400, 33925, 37180, 40855, 41275, 42850, 43165, 46630, 48415, 50410, 52615, 52825, 54715, 56395, 59755, 62065, 62275, 64165, 65530, 67315, 67420, 69205, 71095, 71200, 71725, 75295, 76765, 79075, 80650, 80965, 83065, 88105, 88525, 93880, 94195] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([801265, 802630, 806725, 808615, 808825, 813970, 817645, 817750, 821530, 821845, 825310, 825625, 827200, 827725, 835075, 836650, 842215, 844210, 846415, 846625, 848515, 850195, 861220, 863005, 872875, 874765, 876865, 881905, 882325, 995410, 997615, 997825, 999715, 1002865, 1005175, 1007065, 1014205, 1014310, 1016095, 1019980, 1021765, 1024075, 1029430, 1033105, 1042660, 1044865, 1045075, 1048645, 1054315, 1054525, 1057780, 1059565, 1067545, 1069015, 1071325, 1073215, 1075315, 1080355, 1086130, 1086445, 1191865, 1196065, 1196275, 1201315, 1205725, 1209295, 1212760, 1214965, 1218430, 1218745, 1222210, 1231975, 1237330, 1239115, 1243315, 1247095, 1252765, 1252975, 1254865, 1258120, 1262425, 1267465, 1269775, 1273765, 1279225, 1284895, 1392310, 1394095, 1394725, 1396615, 1397980, 1398295, 1402075, 1403965, 1404175, 1409320, 1411105, 1411210, 1413415, 1417195, 1418665, 1420975, 1422550] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1423075, 1432315, 1435780, 1437565, 1441765, 1441975, 1443865, 1448905, 1451215, 1451425, 1454680, 1456465, 1456570, 1460245, 1460350, 1460875, 1464445, 1470115, 1483030, 1483345, 1592545, 1595065, 1596430, 1600525, 1609555, 1609660, 1611445, 1611865, 1615330, 1617115, 1619110, 1621000, 1621525, 1628875, 1634230, 1636015, 1638010, 1640215, 1642315, 1643995, 1649665, 1649875, 1653130, 1654915, 1655020, 1658800, 1662895, 1668250, 1670665, 1681795, 1789210, 1791415, 1791625, 1793515, 1800550, 1801075, 1806220, 1808110, 1815565, 1819975, 1826905, 1827325, 1834465, 1836460, 1838665, 1845805, 1851580, 1855255, 1857145, 1857775, 1865125, 1866700, 1869115, 1874155, 1874575, 1985665, 1987660, 1989550, 1989865, 1991965, 1995115, 2003095, 2006455, 2006560, 2012545, 2016010, 2021680, 2032915, 2034910, 2039215, 2040895, 2046775, 2050030, 2051920, 2053705, 2055595, 2056225, 2059795, 2061265, 2063575, 2065150, 2065465, 2072605] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([3160, 5050, 14500, 14815, 21955, 27730, 29515, 41275, 43165, 50410, 65530, 67420, 71200, 76765, 79075, 203395, 204025, 207595, 212950, 218620, 253165, 260515, 263980, 286555, 398065, 406045, 411715, 411925, 428725, 430825, 439750, 440065, 443530, 451615, 468625, 477550, 477865, 485425, 491095, 600400, 602815, 605965, 609850, 610165, 617305, 619195, 624865, 626860, 662770, 664555, 670645, 672115, 689230, 798745, 802945, 804520, 808300, 815755, 818065, 823315, 830980, 840430, 856075, 857965, 861115, 864895, 865525, 870565, 874450, 887995, 993415, 997195, 997300, 1001080, 1002970, 1006750, 1010845, 1020295, 1025650, 1026175, 1033525, 1040665, 1046965, 1059670, 1063975, 1080775, 1193860, 1195645, 1199530, 1201420, 1203625, 1205515, 1212655, 1214650, 1220215, 1222525, 1227880, 1241110, 1245415, 1265995, 1271665, 1278805, 1399765, 1403650, 1412995, 1416880, 1426330, 1430005, 1468225, 1469800, 1588765, 1592650, 1592965, 1593175, 1596745, 1598215, 1602415, 1602625, 1606195, 1607770, 1619425, 1628455, 1630765, 1640425, 1651765, 1656805, 1658695, 1664365, 1675705, 1681480, 1787215, 1790995, 1794880, 1796665, 1796770, 1798975, 1809895, 1810000, 1810315, 1813780, 1814095, 1817875, 1819450, 1823230, 1828900, 1848325, 1853365, 1853470, 1857250, 1861345, 1879930, 1880245, 1989445, 1993645, 1995220, 1999000, 2012230, 2014015, 2016325, 2018425, 2025775, 2027350, 2037325, 2044255, 2048665] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([4945, 5575, 9145, 12925, 22060, 24265, 28045, 40855, 52825, 93880, 94195, 199615, 205915, 207280, 209065, 213475, 222295, 226180, 226495, 239725, 241615, 260725, 265765, 265870, 277525, 279100, 279415, 292330, 292645, 400060, 401950, 407515, 409825, 411400, 415495, 417070, 420745, 424945, 426415, 437755, 453295, 456655, 458965, 464215, 468100, 472195, 475975, 596515, 600715, 604495, 608275, 615520, 619300, 623395, 629275, 636625, 638200, 641980, 645760, 648175, 657625, 659515, 660880, 666550, 667075, 676315, 683875, 689545, 796960, 799165, 804415, 812395, 815860, 834655, 836965, 853555, 855865, 859330, 865000, 869095, 887680, 1001395, 1007275, 1012420, 1016200, 1016515, 1023760, 1035100, 1035415, 1038880, 1052005, 1056415, 1061455, 1063345, 1063450, 1072900, 1195750, 1198165, 1199845, 1205200, 1210870, 1214545, 1224100, 1224625, 1231555, 1233550, 1233865, 1243525, 1250455, 1256230, 1258015, 1259905, 1261795, 1261900, 1271350, 1284580, 1390315, 1394200, 1394515, 1399870, 1407745, 1413100, 1420660, 1430425, 1432000, 1439560, 1445545, 1453315, 1458355, 1465915, 1472215, 1477255, 1477675, 1590760, 1598320, 1602100, 1611550, 1615645, 1624780, 1630450, 1647355, 1659325, 1666675, 1668565, 1676125, 1791100, 1795195, 1800865, 1804645, 1808005, 1817560, 1829215, 1832680, 1838875, 1840765, 1842445, 1848115, 1850215, 1862815, 1867015, 1990075, 1993330, 1997425, 1999315, 1999525, 2004670, 2008345, 2008450, 2008765, 2017900, 2025355, 2027665, 2031130, 2037115, 2046565, 2051815, 2055700, 2067565, 2073025, 2078380, 2078695] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([1165, 3160, 4945, 5050, 5365, 5575, 7465, 8830, 9145, 10615, 10720, 12925, 14500, 14815, 15025, 18595, 20170, 21955, 22060, 23845, 23950, 24265, 27730, 28045, 29515, 31510, 31825, 33400, 33925, 37180, 40855, 41275, 42850, 43165, 46630, 48415, 50410, 52615, 52825, 54715, 56395, 59755, 62065, 62275, 64165, 65530, 67315, 67420, 69205, 71095, 71200, 71725, 75295, 76765, 79075, 80650, 80965, 83065, 88105, 88525, 93880, 94195] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 545) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
