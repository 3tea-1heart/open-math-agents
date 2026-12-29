import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 59 classes mod 198450.
   Unconditionally proves 130/649 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (202 col-22 checks), H2 (159 col-23 checks), and H3 (158 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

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
private def orb3 : Orbit := (359286283125, 23551531081, [
  (176400,119845093831,1), (574319,136453144328,1), (613919,83714371703,0), (743400,275380281331,0), (875459,311889923153,1), (1424700,284337133081,0), 
  (1680480,172462400881,0), (2176319,321959715578,0), (2292959,147022624403,0), (2835000,82654902331,1), (3329219,264515386328,0), (3692700,187905316831,1), 
  (4463219,60764290703,1), (5103000,345509369206,1), (5110319,40021328078,1), (5960700,91473500581,0), (6129900,315819430081,1), (6216480,338885051506,0), 
  (6696900,112068334456,0), (6828959,50590808153,0), (7371000,249077552956,0), (8228819,108456810578,0), (8268419,55718037953,0), (8964900,15636518206,1), 
  (8999219,323618757578,1), (9051480,38702139631,1), (9639000,152645736706,0), (9685919,250137022328,1), (10357200,134085204331,1), (10416719,158751458828,1), 
  (10819919,46385926703,0), (11232900,278490985081,1), (13535219,227186941328,1), (13799819,119763971828,0), (14182200,191016020581,0), (14182319,206443978703,0), 
  (14952719,62319642578,1), (15217319,314182956203,0), (15316319,2692883078,1), (15355919,309240393578,0), (15592500,348620072956,0), (16450200,94584204331,0), 
  (18071219,130755125078,0), (18427500,48437161081,1), (18718200,357438671206,1), (19285200,153687575581,1), (19454400,18747221956,0), (19488719,325174109453,1), 
  (19540980,41812843381,1), (19753319,217751139953,1), (20695500,311291627956,1), (20846700,137195908081,1), (21309419,47941278578,1), (21722400,281601688831,0), 
  (22289400,77850593206,1), (22607219,34323308828,0), (22871819,286186622453,0), (22988459,111249531278,1), (23114700,40764091831,0), (23681700,196299279331,1), 
  (24024719,228742293203,1), (24076980,208235494006,1), (25238700,349661911831,0), (25805819,4248234953,0), (25845419,310795745453,1), (25949700,99867463081,1), 
  (27407819,189754806203,0), (28825319,24887507453,1), (28917000,51547864831,1), (29774700,156798279331,1), (30030480,44923547131,0), (30341819,267102701828,0), 
  (30642959,83253197528,0), (31759319,102235403078,0), (31943819,93322989953,0), (32042700,60366463081,0), (33453000,217970515456,1), (33499919,282799411703,1), 
  (34171200,199409983081,1), (34230719,191413848203,1), (34877819,170670885578,1), (34917419,117932112953,1), (35133480,7595102131,0), (35178959,346107664403,1), 
  (38035919,186367595453,0), (38707200,6546350581,1), (39031319,346845345578,0), (39413819,74239069328,0), (39453419,21500296703,0), (39582900,150952131331,0), 
  (39714959,249675848153,1), (39973500,210193756081,0), (40149900,306487318831,1), (40184219,289401016328,1), (40264200,159908983081,0), (40587419,177035484203,1), 
  (40975200,269400817456,0), (41086980,203569438381,0), (41601719,124533717578,0), (41850900,54520315081,0), (43099200,219012354331,0), (43949819,337093536203,0), 
  (43989419,284354763578,0), (44509500,17330123581,1), (44984819,85546230578,1), (45367319,172226237453,1), (46777500,280184590456,0), (46802459,143911920653,0), 
  (46928700,106088870581,1), (48371400,46743555706,0), (48457980,69809177131,0), (49256219,96537383828,0), (49520819,348400697453,0), (49903319,75794421203,0), 
  (50639400,309598022581,1), (51037319,231329608703,1), (51076919,178590836078,1), (51320700,318554874331,1), (52031700,68760425581,0), (52494419,13723537328,0), 
  (52731000,116872643581,0), (52755959,241899088778,1), (53588700,222123058081,1), (53792219,105567578,1), (54999000,20440827331,1), (55209719,194524551953,0), 
  (55856700,125691241831,1), (57267000,283295294206,1), (58328219,262960034453,0), (58592819,155537064953,1), (58860900,49854259456,0), (58947480,72919880881,1), 
  (59535000,186863477956,0), (60102000,342398665456,1), (60109319,38465976203,0), (60148919,345013486703,0), (60392700,292113892456,1), (61128900,312708726331,0), 
  (61526819,232884960578,1), (61566419,180146187953,1), (61827959,49035456278,1), (62521200,71871129331,1), (63396900,216276910081,1), (63963900,12525814456,0), 
  (64078200,225233761831,0), (64645319,301320443078,0), (64684919,248581670453,0), (65356200,130974500581,0), (65415719,157196106953,1), (65488500,23551531081,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 66784264318, [
  (72119,222866197709,0), (1023419,334782405959,0), (1417500,245649729943,1), (1477800,83310495193,0), (2551500,29455819318,0), (2611800,226402867693,1), 
  (2847420,353540786293,1), (3685500,172548191818,0), (3745800,10208957068,1), (3817800,213194720818,1), (4029300,45982050193,0), (4819500,315640564318,0), 
  (5030219,180387809834,0), (5115420,280439248168,1), (5313719,18631214834,0), (5446919,320167035959,0), (5730419,158410440959,1), (6369300,175866275818,0), 
  (7543919,207243552209,0), (8562899,52881544409,1), (9980399,321957418784,0), (11412119,219755493959,1), (11550719,52848956084,0), (11967419,192628182209,0), 
  (12250919,30871587209,0), (12363419,331671702209,0), (12546119,291301680209,1), (12829619,129545085209,0), (13113119,327074773334,0), (13242600,268703501068,1), 
  (13526100,304476594193,1), (13620420,275773192543,1), (13780919,241461293459,1), (14376600,52509590443,0), (14458500,94780598068,1), (14518800,291727646443,1), 
  (15936300,111306828943,0), (16086719,339033701084,1), (16370219,177277106084,1), (16726500,21679059943,1), (16786919,317056332209,1), (17305920,22250836918,1), 
  (18276300,241191054568,0), (22607219,211494847334,0), (22881600,47843534818,0), (22890719,49738252334,1), (23307419,189517478459,1), (23886119,288190976459,1), 
  (24015600,190935907318,1), (24837419,40820901584,1), (25149600,334028279818,0), (25433100,10515089818,1), (26283600,117834369193,0), (26365500,160105376818,1), 
  (26425800,357052425193,1), (26567100,153607462318,0), (26661420,124904060668,0), (27273899,155534768159,1), (27499500,303197749318,0), (27840899,191307861284,1), 
  (27843300,176631607693,1), (28633500,87003838693,1), (28844219,245712588584,1), (28929420,51802522543,1), (28977300,319723980193,0), (29411219,281485681709,1), 
  (29544419,223735219709,1), (29767500,230096211193,0), (30051000,265869304318,0), (30111300,103530069568,1), (30123119,322408717709,1), (30183300,306515833318,0), 
  (30346920,230667988168,1), (31357919,272568330959,0), (31641419,110811735959,1), (32451300,233414295193,0), (33585300,17220384568,0), (33794399,27995914409,0), 
  (35226119,285080272709,1), (35364719,118173734834,1), (35648219,315703422959,1), (35781419,257952960959,1), (35922600,256260686068,0), (36064919,96196365959,0), 
  (36177419,37710197834,0), (36643619,194869863959,0), (36927119,33113268959,0), (37056600,40066775443,1), (37340100,75839868568,0), (37594919,306786072209,0), 
  (38897399,349953752534,0), (39750300,241956386443,0), (40467719,80845289834,0), (40540500,152328617443,0), (40600919,23094827834,1), (40836420,117127301293,0), 
  (41463119,319298013959,0), (41601719,152391476084,0), (41958000,331194083068,0), (42018300,168854848318,0), (42697919,269457627209,0), (42880619,229087605209,1), 
  (43092000,115000172443,0), (43152300,311947220818,1), (43387920,79798856293,1), (44358300,298739073943,1), (44850899,186641805659,0), (45134399,24885210659,1), 
  (45775800,118318256443,0), (46704719,115063031084,0), (46837919,57312569084,0), (47121419,254842257209,0), (47983619,191759160209,0), (50381100,284257019818,0), 
  (51515100,68063109193,1), (52731000,253426489318,1), (52791300,91087254568,0), (52941719,149280772334,0), (53225219,346810460459,1), (53358419,289059998459,1), 
  (53925300,234179627068,1), (54220619,225976901459,0), (54504119,64220306459,1), (54999000,180324951193,1), (55059300,17985716443,0), (55171919,337893109709,0), 
  (55294920,145123635043,0), (56133000,323417323693,1), (56265300,4777569568,1), (56474399,21774506909,1), (57327300,304170461443,1), (57399300,147869942068,1), 
  (57682800,183643035193,1), (58044719,111952327334,0), (58461419,251731553459,1), (58816800,326735407693,1), (59040119,350405051459,1), (59323619,188648456459,1), 
  (59595419,323277739709,1), (60274919,300564664709,0), (62004600,313808705443,0), (62288100,349581798568,0), (62711399,55992248159,1), (63422100,133387887943,0), 
  (64281719,146170068584,0), (64414919,88419606584,0), (64556100,276480260443,0), (64698419,285949294709,0), (65277119,25336509584,0), (65488500,66784264318,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 311351537806, [
  (74639,104945500853,0), (81900,261960474931,0), (567000,107600442181,0), (1757700,218652566056,0), (2349900,165528658681,0), (3873539,51130325978,0), 
  (3898739,6681825728,0), (4617900,69096842431,1), (5032739,162217013228,1), (5165039,108505528478,0), (5184900,224632029931,1), (5443200,151772435431,1), 
  (6028139,202932668978,0), (7245000,143027901556,0), (8278200,210875806681,0), (8567039,215824807853,0), (9513000,46596085306,0), (10546200,114443990431,1), 
  (10564139,106500852728,1), (10571400,265071178681,1), (10961039,304652681603,1), (13682639,174936335228,0), (13765500,135251142181,0), (15100139,10069036478,1), 
  (15466500,242570421556,1), (15497039,208220865353,0), (15522239,163772365103,0), (15592500,277133796556,1), (15654539,110060880353,0), (15674400,227742733681,1), 
  (16939739,358191349478,1), (17860500,180701980306,0), (17942400,131310917431,1), (18427500,336237167806,0), (20058239,67340548853,1), (20695500,239805351556,0), 
  (21035700,117554694181,1), (21475739,261759533228,1), (23151539,180224531603,1), (23895900,327285253681,1), (24172139,176491687103,1), (24569039,15357232853,0), 
  (24594239,330195015728,1), (25306139,332026874603,1), (26011739,165327716978,1), (26163900,230853437431,0), (26523000,41930029681,1), (28791000,304784496556,0), 
  (28917000,339347871556,1), (30547739,68895900728,1), (30680039,15184415978,0), (31059000,208352680306,1), (31185000,242916055306,0), (31525200,120665397931,0), 
  (32092200,276200585431,0), (32223539,346647182228,0), (33798539,83619898478,1), (33894000,267456051556,1), (34020000,302019426556,0), (34775039,337315070978,1), 
  (35083739,331750367603,0), (35721000,50052422806,0), (36628200,83336952931,0), (37213139,168714927728,1), (37220400,30213045556,1), (39752039,181607066603,1), 
  (39847500,104144104681,1), (40331639,237150410228,0), (40728539,76015955978,1), (40753739,31567455728,1), (41674500,246026759056,0), (41749139,72283111478,0), 
  (41756400,196635696181,0), (44024400,100203879931,1), (44288039,85175250353,0), (44867639,140718593978,0), (45264539,338870422853,1), (45289739,294421922603,1), 
  (45422039,240710437853,0), (46292400,3772063681,1), (46682039,174003124103,1), (46839539,75843139103,0), (47117700,86447656681,0), (49403639,44286777728,0), 
  (49800539,242438606603,0), (49825739,197990106353,1), (49952700,145551027931,0), (49977900,296178216181,1), (51243239,33122807603,0), (52220700,49119211681,0), 
  (52812900,355281587431,0), (53939639,307141244603,0), (55357139,142273945853,1), (55440000,69926363431,0), (55779239,295977274478,1), (55911539,242265789728,0), 
  (57267000,211809017806,0), (57708000,332780830306,0), (58174200,245093547931,0), (59030039,310701272228,0), (59893139,45842129603,1), (59976000,236349014056,1), 
  (60442200,148661731681,0), (62710200,52229915431,0), (63302400,358392291181,0), (63408539,312429440978,1), (63433739,267980940728,0), (63566039,214269455978,1), 
  (64978200,315084382306,0), (65488500,311351537806,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 42847975018, [
  (283500,78621068143,0), (1146600,155593704268,1), (2676539,16727924984,0), (2960039,214257613109,0), (3414600,82492166143,1), (3590039,54402003734,0), 
  (3912300,320944890268,0), (4548600,225584538643,0), (4780739,237311384234,0), (5329800,140524072768,1), (5530439,352476549734,1), (5682600,9390628018,0), 
  (5813939,190719954734,0), (6463800,283616445268,0), (8913539,50945666234,1), (9009000,261461321893,1), (9316739,164209846109,1), (10110539,286149433109,0), 
  (10633439,315148104734,1), (11767439,27408007859,1), (14187600,4724572393,0), (14458500,70844308768,1), (15213539,248820988109,1), (15321600,147816944893,0), 
  (15592500,213936681268,1), (15819300,26983385893,0), (16455600,290909317393,0), (16631039,158610579359,1), (16914539,356140267484,1), (17010000,33515863768,0), 
  (17236800,205848851518,0), (17589600,74715406768,1), (17860500,140835143143,0), (17873100,110488499893,0), (18370800,348941224018,1), (21450539,283038729359,1), 
  (21954539,155154241859,0), (22074239,70888733609,0), (22238039,352683929984,0), (22868039,192828320609,0), (23390939,221826992234,1), (25452000,180583024393,0), 
  (26490539,82052703734,1), (26586000,323675396893,1), (26774039,279582391859,0), (27228600,213141723643,1), (28191539,189371983109,1), (28311239,105106474859,1), 
  (28362600,356234096143,1), (28633500,63067549393,0), (28860300,235400537143,0), (29143800,271173630268,1), (29344439,58515045359,1), (29627939,256044733484,1), 
  (29911439,94288138484,1), (31411800,198072092143,1), (33130739,229534624859,1), (33414239,67778029859,1), (34208039,189717616859,0), (34548239,139324216109,0), 
  (35091000,319009341268,1), (36225000,102815430643,1), (37359000,245907803143,0), (38776500,65486985643,1), (39248039,348017874359,0), (39367739,263752366109,1), 
  (39651239,101995771109,1), (40269600,62272591768,1), (40445039,223935358109,0), (40540500,128392328143,0), (41674500,271484700643,0), (41687100,241138057393,1), 
  (41958000,307257793768,1), (42184800,120304498393,1), (43092000,91063883143,1), (43318800,263396870893,0), (44452800,47202960268,1), (45548039,186606913109,0), 
  (45586800,190295332768,1), (45888239,136213512359,0), (46171739,333743200484,1), (46682039,258153099359,0), (46720800,333387705268,0), (46921439,89622082859,1), 
  (47204939,287151770984,0), (49549500,347005675018,0), (50683500,130811764393,1), (50871539,183150575609,1), (51817500,273904136893,1), (52125239,170431253609,1), 
  (53310600,270689743018,0), (53441939,321369512234,0), (53581500,336809479393,1), (53725439,159612917234,0), (55862100,233361298018,1), (56359800,112527739018,0), 
  (56944739,294859403609,1), (56996100,17167387393,1), (57228239,133102808609,0), (58261439,86511379109,0), (59678939,355587253484,0), (61456500,53044170643,0), 
  (62307000,160363450018,1), (63345539,251586058109,1), (63465239,167320549859,0), (63629039,89829463109,1), (64498439,120729120359,1), (64542539,127503541859,1), 
  (64781939,318258808484,1), (65488500,42847975018,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 217109948399, [
  (6599,623794211212,0), (22680,560842712774,1), (29160,810294490349,0), (45360,904575477149,1), (68040,189611327249,1), (74520,439063104824,1), 
  (90720,533344091624,1), (97319,252562825687,0), (113400,877076855999,0), (142560,411564483674,0), (158760,505845470474,1), (165240,755297248049,0), 
  (165359,238813515112,1), (181440,849578234849,0), (187920,40333098149,0), (204120,134614084949,0), (226800,478346849324,0), (233280,727798626899,0), 
  (249480,822079613699,0), (256079,926279043862,0), (272160,107115463799,0), (278640,356567241374,1), (294840,450848228174,0), (317520,794580992549,0), 
  (324119,912529733287,1), (340200,79616842649,0), (385560,767082371399,0), (392040,1016534148974,0), (408240,52118221499,1), (414839,541298347762,0), 
  (430920,395850985874,1), (437400,645302763449,1), (453600,739583750249,1), (476280,24619600349,0), (482760,274071377924,1), (482879,527549037187,0), 
  (498960,368352364724,1), (521640,712085129099,1), (528120,961536906674,0), (544320,1055817893474,0), (573599,156317651662,1), (589680,684586507949,0), 
  (596160,934038285524,1), (635040,313355122424,0), (641639,142568341087,1), (680400,1000820651174,1), (686880,191575514474,1), (703080,285856501274,1), 
  (709560,535308278849,0), (732359,830033869837,0), (748440,973322030024,1), (754920,164076893324,0), (777600,507809657699,1), (793800,602090644499,0), 
  (800399,816284559262,0), (816480,945823408874,1), (839160,230859258974,0), (861840,574592023349,1), (868320,824043800924,1), (884520,918324787724,0), 
  (891000,109079651024,0), (891119,445053173737,0), (907200,203360637824,1), (929880,547093402199,0), (959159,431303863162,0), (975240,175862016674,0), 
  (981720,425313794249,0), (997920,519594781049,0), (1020600,863327545424,1), (1043280,148363395524,0), (1049760,397815173099,1), (1049879,60072477637,0), 
  (1088640,835828924274,0), (1111320,120864774374,0), (1117800,370316551949,1), (1117919,46323167062,0), (1134000,464597538749,1), (1156680,808330303124,1), 
  (1179360,93366153224,0), (1185840,342817930799,0), (1202040,437098917599,1), (1208639,733788695812,1), (1224720,780831681974,1), (1247400,65867532074,1), 
  (1270080,409600296449,0), (1276679,720039385237,0), (1292760,753333060824,1), (1315440,38368910924,0), (1360800,725834439674,1), (1367399,348807999712,1), 
  (1383480,10870289774,0), (1389960,260322067349,0), (1406160,354603054149,0), (1428840,698335818524,1), (1435439,335058689137,1), (1451520,1042068582899,1), 
  (1474200,327104432999,0), (1480680,576556210574,0), (1496880,670837197374,0), (1526159,1022524217887,0), (1542240,299605811849,0), (1548720,549057589424,0), 
  (1564920,643338576224,0), (1587600,987071340599,0), (1594199,1008774907312,0), (1610280,272107190699,0), (1632960,615839955074,1), (1655640,959572719449,1), 
  (1678320,244608569549,1), (1684919,637543521787,1), (1701000,588341333924,1), (1723680,932074098299,1), (1730160,122828961599,1), (1746360,217109948399,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 276512901274, [
  (850500,313841346274,1), (2673119,39416407412,0), (3193139,81624213437,1), (3703439,92822746937,1), (4989600,854792728399,1), (5840100,892121173399,0), 
  (6075000,235184980024,0), (7275539,171212481437,0), (7541100,966778063399,1), (10943100,38232994024,1), (10983719,683732031287,0), (11357939,260800749437,0), 
  (12757500,836439576274,1), (13494600,150218329024,0), (14001779,72452081237,0), (15950639,361587550937,1), (16086719,795717366287,0), (16460939,372786084437,1), 
  (16597019,806915899787,1), (20533619,431365079912,1), (21053639,473572885937,1), (21149100,486174334024,1), (21189719,907702701287,0), (21384000,907096990024,1), 
  (21656279,240430083737,0), (22963500,206522066899,1), (23700600,598159669024,0), (23814000,243850511899,1), (24115439,540764086937,0), (25136039,563161153937,0), 
  (25401600,672816559024,0), (27953100,784801894024,0), (28066500,430492736899,0), (28803600,822130339024,0), (29038500,165194145649,0), (29354519,9020387912,0), 
  (30239039,675146488937,1), (30504600,896787229024,1), (30618000,542478071899,1), (31468500,579806516899,0), (31862279,464400753737,1), (33947219,109807189412,0), 
  (34321439,764734756937,1), (34457519,121005722912,1), (35342039,787131823937,1), (35607600,42899049649,0), (36458100,80227494649,1), (38394119,823313752412,0), 
  (39050219,221792524412,0), (39123000,915762521899,0), (39424439,876720091937,1), (39560519,232991057912,0), (40710600,266869719649,1), (41601719,277785191912,1), 
  (41674500,1027747856899,1), (43375500,24545897524,0), (43497119,935299087412,0), (45813600,490840389649,1), (45927000,136531232524,1), (46777500,173859677524,0), 
  (48478500,248516567524,0), (51767100,752139504649,0), (51807719,501755861912,0), (52002000,95203311274,1), (52181939,78824580062,1), (53202539,101221647062,0), 
  (53338619,535351462412,1), (53581500,472487237524,1), (54318600,864124839649,1), (54825779,968334761237,1), (57421019,624939730412,1), (58684500,696457907524,0), 
  (59421600,10236660274,1), (59656500,431159316274,1), (59928779,2461246862,1), (61357619,249388910537,1), (62086500,845771687524,0), (62208000,543144651274,0), 
  (62387939,302795250062,0), (63787500,920428577524,1), (66460619,361374245537,0), (66980639,403582051562,1), (67583279,170439249362,0), (67627019,848910400412,1), 
  (68890500,66540398149,0), (69668219,893704534412,0), (70042439,470773252562,1), (71199119,927300134912,1), (71328600,532834890274,1), (72083639,515567386562,0), 
  (72292500,215854178149,1), (73880100,644820225274,1), (74965500,25212476899,1), (77186639,627552721562,1), (79738139,683545389062,0), (79874219,39816355037,0), 
  (80248439,694743922562,0), (80384519,51014888537,0), (83980800,420893993899,1), (86532300,532879328899,0), (87601500,887766188149,1), (88039019,218992891037,1), 
  (88923539,885118992062,0), (89059619,241389958037,0), (90546779,674373256862,1), (91740600,350858720899,1), (91854000,1074408413149,1), (92591100,388187165899,1), 
  (94026539,997104327062,1), (94162619,353375293037,0), (94405500,108534898774,0), (94527119,977293588037,1), (96843600,574829390899,0), (98108939,8833745687,0), 
  (98245019,442963561037,1), (99129539,31230812687,1), (99265619,465360628037,1), (99289800,14947154524,0), (99508500,332505568774,0), (100359000,369834013774,1), 
  (101681039,87223480187,1), (101841300,126932489524,0), (102181619,67412741162,0), (103348019,554948896037,0), (105583500,291177647524,1), (105855779,1010329261862,0), 
  (107049600,1022770730899,0), (107804639,221605882187,1), (107900100,1060099175899,1), (108135000,403162982524,0), (108407279,1066321929362,1), (109495800,462888494524,1), 
  (110565000,817775353774,1), (112387619,291383411162,1), (113554019,778919566037,1), (114598800,686859164524,1), (114704100,280867886524,1), (114817500,1004417578774,1), 
  (115554600,318196331524,1), (115595219,823713700037,0), (115668000,1041746023774,0), (115789500,739118987524,1), (115969439,400782418187,1), (116105519,834912233537,0), 
  (116990039,423179485187,0), (117369000,38544064399,1), (118010639,445576552187,1), (118219500,75872509399,0), (120562139,501569219687,0), (120698219,935699035037,1), 
  (121208519,946897568537,1), (122472000,262514734399,1), (123444000,1075074992524,1), (125145119,571346748662,0), (125665139,613554554687,0), (125801219,1047684370037,0), 
  (126175439,624753088187,1), (129747539,703142822687,1), (129883619,59413788662,1), (130013100,952779896524,0), (130126500,598470739399,1), (130248119,683332083662,1), 
  (130768139,725539889687,0), (130863600,990108341524,0), (131098500,333172148149,0), (131414519,93009389162,0), (134850539,815128157687,1), (135871139,837525224687,1), 
  (137667600,210877052149,0), (138518100,248205497149,0), (140113800,728853665149,1), (140219100,322862387149,0), (140332500,1046412079399,1), (140974139,949510559687,0), 
  (141069600,360190832149,1), (141183000,5881675024,1), (143005619,963295421162,1), (143525639,1005503227187,0), (143661719,361774193162,0), (145192619,395369793662,0), 
  (145322100,546833057149,1), (146172600,584161502149,0), (146407500,1005084158149,1), (147608039,17232645812,1), (147744119,451362461162,1), (147987000,304509235024,1), 
  (148108619,1075280756162,1), (148628639,39629712812,1), (148724100,696146837149,0), (148837500,341837680024,1), (149138939,50828246312,0), (149275019,484958061662,1), 
  (150425100,770803727149,1), (153211619,109407241787,1), (153731639,151615047812,1), (153827100,920117507149,1), (154062000,263181313774,0), (155422800,322906825774,0), 
  (155641500,640465240024,1), (156492000,677793685024,0), (157814039,241203315812,0), (157950119,675333131162,1), (160631100,140886217774,0), (160866119,277385244287,1), 
  (161481600,178214662774,0), (161522219,753722865662,0), (161716500,599137318774,1), (161896439,330791583812,1), (162032519,764921399162,0), (163053119,787318466162,0), 
  (163077300,658862830774,1), (163296000,976421245024,0), (164033100,290199997774,1), (165734100,364856887774,0), (166999439,442776918812,1), (169040639,487571052812,1), 
  (170837100,588827557774,1), (170950500,234518400649,1), (171072119,501355914287,0), (171592139,543563720312,1), (171687600,626156002774,0), (171728219,977693535662,0), 
  (173388600,700812892774,0), (173502000,346503735649,1), (175674539,633151988312,0), (175810619,1067281803662,1), (176695139,655549055312,1), (177025500,193190479399,0), 
  (178605000,570474405649,0), (179342100,962112007774,1), (179382719,67812688787,0), (179893019,79011222287,1), (180937800,364901326399,0), (181043100,1036768897774,1), 
  (182007000,719788185649,1), (182400779,534391588112,1), (184485719,179798023787,1), (186146100,182880718399,1), (186259500,906430410649,0), (186996600,220209163399,0), 
  (187110000,943758855649,0), (187231500,641131819399,1), (188811000,1018415745649,0), (188932619,893304586787,0), (189588719,291783358787,0), (190099019,302981892287,1), 
  (193671119,381371626787,1), (193914000,164527566274,0), (194651100,556165168399,0), (196465500,276512901274,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1197844069276, [
  (6535620,2484597044476,0), (7076160,889137829126,1), (16193639,344759797463,1), (17860500,511933892401,0), (18824400,2076306808276,0), (24396120,1798686867601,0), 
  (25102019,6084148613,0), (28762020,1846591705351,1), (30431819,1351152450113,0), (32334120,415979050726,0), (33947219,2238325159613,0), (36684900,1390396631401,1), 
  (38102400,1027999644526,1), (39050219,292579963988,0), (41065920,511788726226,1), (45846659,1792208765813,1), (46622520,1160681528476,1), (50194620,2963645421976,0), 
  (50406300,2926773213526,0), (50949659,3080040118313,1), (53581500,2373690086776,0), (58926420,3059455097476,1), (61155659,2422126275188,1), (61892759,2608146359438,0), 
  (62573159,2779857206438,1), (66995759,662401163813,1), (67676159,834112010813,0), (71442000,1687779909901,0), (74878139,2220514158713,0), (76786920,2373544920601,1), 
  (78683519,594007157363,0), (82425719,1538416815863,1), (83786519,1881838509863,0), (84013319,1939075458863,1), (89116319,3226906811363,1), (89302500,1001869733026,0), 
  (92631719,880502972738,0), (97734719,2168334325238,0), (103987800,869042682901,1), (105948659,792117510188,1), (107163000,315959556151,1), (108126900,1880332472026,1), 
  (109634159,1722217931438,1), (110371259,1908238015688,1), (111051659,2079948862688,1), (112507920,1001724566851,0), (114239160,7253316001,1), (114931019,40968469238,1), 
  (116154659,134203667063,0), (118064520,1650617369101,0), (120577259,1250324172563,1), (121636620,220004714476,0), (121848300,183132506026,1), (125023500,2863625927401,1), 
  (125680259,2538155525063,0), (125987400,1194422295151,1), (127404900,832025308276,1), (130783259,592410329438,0), (131559120,916802354476,0), (133562639,862691971838,0), 
  (135925020,964707192226,0), (137368019,2469761518613,0), (137594819,2526998467613,0), (139708800,2730798877276,0), (143847900,508512118276,0), (145265400,146115131401,0), 
  (146213219,1468425981488,0), (148228920,2863480761226,0), (149419620,230892177601,1), (151316219,2756257333988,1), (153785520,278797015351,0), (156419219,810512138363,0), 
  (157357620,2081760908851,0), (161522219,2098343490863,0), (163125900,2693781502651,1), (163215659,2310140940188,0), (166089420,2177570584351,0), (167280120,2778558548851,0), 
  (167820660,1183099333501,0), (168318659,364395744563,1), (168512519,628891477988,0), (169055759,550415828813,0), (174158759,1838247181313,0), (178605000,805895396776,1), 
  (179261759,3126078533813,0), (181586459,479180712938,1), (183949920,1491660407476,0), (184364759,1180333338188,0), (186689459,1767012065438,0), (187144139,1450614980588,1), 
  (196279319,1169176280738,1), (197429400,1684358135776,0), (201382319,2457007633238,1), (201810420,805750230601,1), (203541660,3044855527876,1), (204897719,110603794613,1), 
  (210939120,24030378226,1), (211150800,3220734717901,0), (214326000,2667651591151,0), (215103719,2686266499613,0), (215289900,998447958901,0), (221900159,952318753313,1), 
  (222094019,1216814486738,1), (225227520,768732855976,0), (227197019,2504645839238,0), (227740259,2426170190063,1), (228420659,2597881037063,0), (228799620,2571696749476,0), 
  (229011300,2534824541026,0), (232300019,558900643613,0), (232843259,480424994438,0), (234567900,3183717343276,1), (235167959,1067103721688,1), (240270959,2354935074188,1), 
  (245828639,92792793713,1), (246871800,1848914364151,0), (249860819,1757099289488,1), (251010900,2860204153276,0), (252428400,2497807166401,1), (254963819,3044930641988,0), 
  (256034639,2668455498713,1), (256582620,2582584212601,1), (258479219,698526803363,0), (260066819,1099185446363,0), (260948520,2630489050351,1), (263582219,1986358155863,0), 
  (264732300,1163004187276,1), (267907500,609921060526,1), (268685219,40612960238,0), (268871400,2174293976401,1), (270288900,1811896989526,0), (273252420,1295686071226,0), 
  (273788219,1328444312738,1), (275481659,1540241762063,0), (275675519,1804737495488,0), (278809020,1944578873476,0), (282592800,477094010401,0), (285768000,3157587431776,0), 
  (285881519,1146823652363,1), (286424759,1068348003188,1), (288749459,1655026730438,1), (290984519,2434655004863,1), (291112920,609775894351,1), (294307139,2626460998088,1), 
  (296669520,1258668696601,1), (298955459,997112887313,0), (303628500,2471677254901,1), (304592400,802473622651,1), (314530020,572758519726,0), (318102120,2375722413226,1), 
  (321489000,1785767078026,0), (322266719,628535968988,1), (322452900,116563445776,0), (323854319,1029194611988,0), (326179019,1615873339238,0), (328024620,3072520053226,1), 
  (328565160,1477060837876,0), (328957319,2317025964488,1), (332390520,3120424890976,1), (334360019,446915308613,0), (335962620,1689812236351,0), (339463019,1734746661113,1), 
  (340313400,2664229817026,0), (341730900,2301832830151,0), (344566019,3022578013613,1), (345109259,2944102364438,0), (345885120,2386609876351,0), (347433959,297204543563,0), 
  (350251020,2434514714101,1), (352026659,1456252760813,1), (352536959,1585035896063,0), (352991639,1268638811213,1), (353823120,1003902059476,0), (354772019,2364664170488,1), 
  (357639959,2872867248563,0), (362742959,927122052938,0), (363197639,610724968088,0), (363745620,1700699699476,0), (367229819,2275031463863,1), (367845959,2214953405438,0), 
  (371895300,281119674151,1), (372332819,329286268238,1), (376034400,1292409463276,1), (377435819,1617117620738,1), (379760519,2203796347988,0), (380415420,413801558101,0), 
  (381606120,1014789522601,0), (382146660,2652906855376,0), (382538819,2904948973238,0), (384863519,258051152363,0), (389755800,2828786045401,0), (392931000,2275702918651,0), 
  (393894900,606499286401,1), (398147519,376924474238,0), (403250519,1664755826738,0), (407616300,2142875868526,0), (408353519,2952587179238,0), (410791500,1589792741776,0), 
  (411221459,227213709188,1), (411755400,3154165657651,1), (416779139,1198647976838,1), (417231659,1743992857688,1), (417867660,1281086501626,1), (421693020,2924450554726,1), 
  (425265120,1493837900101,0), (425476800,1456965691651,0), (425914319,917209276988,1), (431017319,2205040629488,0), (434532719,3092213338988,0), (443548019,2133805513613,0), 
  (448893900,1419948317026,0), (456832019,2252678835488,0), (464292659,686353582688,1), (465710159,1044084513938,1), (469395659,1974184935188,1), (469717920,217827221851,0), 
  (469905959,2102968070438,0), (470813159,2331915866438,0), (475916159,386170670813,0), (480338759,1502291176313,1), (488769120,132905009476,1), (489309660,1771022342251,0), 
  (496918800,1946901532276,0), (497129519,2721728522363,0), (500094000,1393818405526,1), (501057900,2958191321401,0), (502475400,2595794334526,0), (505438920,2079583416226,1), 
  (507170160,1085112165376,1), (510413519,2840601844238,1), (510995520,2728476218476,0), (514779300,1260991355401,0), (517954500,707908228651,1), (518918400,2272281144526,1), 
  (519291659,1632007522688,1), (520335900,1909884157651,1), (523487459,2690891079188,0), (532639800,575081178526,1), (543283319,1435141451363,1), (550711019,76074982988,1), 
  (556056900,538063803901,0), (559020420,21852885601,1), (560917019,2651737687988,1), (566020019,705992492363,0), (568149120,2473709581351,1), (569762219,1650402150863,1), 
  (571455659,1862199600188,0), (576880920,2569519256851,1), (577976159,274185335813,0), (578071620,3170507221351,1), (582171959,1333068892313,1), (586009620,1787799404476,1), 
  (587501759,2678137193813,1), (589396500,1197844069276,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 3004932186349, [
  (2264220,2892158806399,0), (2494800,1164017707099,1), (5256900,1204590171724,0), (7367220,2654189969524,1), (7838759,3172025554937,1), (10359900,966621334849,0), 
  (12470220,2416221132649,1), (17481539,2771138793662,1), (20412000,2053056838849,1), (20539559,3091458327812,0), (22920959,2065859301437,0), (23344319,2817674921762,0), 
  (23643900,1578985587349,0), (32843459,487177148312,0), (33222420,2095196505649,1), (35024519,1790831613887,0), (38400059,249830452187,1), (39742920,1252195789399,1), 
  (41601719,2499760998512,1), (44845920,1014226952524,0), (48632400,798643332349,0), (55845720,2010274293274,0), (58641959,2849756646437,1), (58737420,905352321274,0), 
  (59065319,367995718637,1), (59462219,2891709671012,1), (63787500,1647109999474,1), (63840420,667383484399,1), (64225019,840511618262,0), (68564459,1271074493312,0), 
  (68890500,1409141162599,0), (70360920,3057959316274,0), (72122400,935069911099,0), (81360720,820430108899,0), (82085519,1232460290762,1), (84142800,590092865224,0), 
  (88606019,2966677631387,0), (89245800,352124028349,0), (90012060,3158858695624,0), (91981559,1425676469687,0), (93324420,370311276274,1), (94362959,400077443312,1), 
  (94786319,1151893063637,0), (97110900,154727656099,1), (97141259,1898192369312,0), (97637400,2978802274849,0), (99946019,1624408963262,0), (102509820,1235397989149,0), 
  (104285459,2054971838312,0), (106466519,125049755762,1), (107163000,1241163160099,0), (107612820,997429152274,1), (112266000,1003194323224,1), (113043719,833979140387,0), 
  (113736420,2652012476899,1), (114760800,2395856392099,1), (117522900,2436428856724,1), (119633220,652452106399,1), (124644539,1889254280537,0), (127702559,2209573814687,0), 
  (130083959,1183974788312,1), (130904219,1225927812887,0), (140006459,2838869183312,0), (140385420,331427479399,0), (141012900,2572855435474,1), (142505039,2281202953037,0), 
  (145488420,93458642524,0), (148367819,2327739081137,0), (148764719,1617876485387,0), (157866959,3230817855812,0), (158136300,1989909552724,0), (158902560,1563067671874,0), 
  (160898400,2030482017349,0), (162214920,2008096800649,0), (163008720,246505267024,1), (163239300,1751940715849,1), (163423559,2993471159687,0), (165804959,1967872133312,0), 
  (166228319,2719687753637,1), (166625219,2009825157887,1), (168111720,8536430149,0), (168583259,232410511187,0), (171388019,3192203653262,1), (176503320,2635214676649,0), 
  (179285400,2404877432974,0), (181156500,2640979847599,1), (184388400,2166908596099,0), (186443759,624359183687,1), (189248519,350575777637,1), (195769019,2084793118262,1), 
  (197175060,1395089669374,1), (199144559,543791956562,1), (201525959,2751769478312,0), (205590420,1602149961274,0), (206614800,1345993876474,1), (207109019,742524450137,0), 
  (207381060,919151995624,1), (209376900,1386566341099,0), (214378920,1731244166899,1), (217005059,935740629062,0), (219429000,2473001845099,1), (219878820,2229267837274,1), 
  (222164759,1408256528687,1), (224981820,1991299000399,0), (229635000,1997064171349,1), (231807539,1007369767412,1), (234865559,1327689301562,0), (237670319,1053905895512,1), 
  (242830019,1526421795137,1), (247169459,1956984670187,0), (252726059,1719637974062,1), (253278900,571117572349,1), (255530819,1445854568012,0), (255927719,735991972262,0), 
  (258151320,2061289834774,0), (265029959,2348933342687,1), (270402300,3221748237724,0), (271168560,2794906356874,0), (275505300,2983779400849,0), (278267400,3024351865474,0), 
  (278551019,2310319140137,1), (279583920,3001966648774,1), (280377720,1240375115149,1), (282890459,2740882015187,1), (285071519,810959932637,1), (285389039,2183215784912,1), 
  (285480720,1002406278274,1), (293422500,639241984474,0), (293606759,2976051218687,0), (296411519,2702267812637,1), (301757400,3160778444224,1), (302932019,1202908605137,0), 
  (309509219,1911837989762,0), (311467259,134423343062,0), (311732820,1179405321649,1), (317856420,2833988646274,0), (318611459,291202812062,0), (318880800,2577832561474,1), 
  (320792519,1594857277637,0), (321642900,2618405026099,1), (324168059,53856115937,1), (326745900,2380436189224,0), (326972819,3013649258012,1), (328856220,596459438899,1), 
  (332144820,227529974149,0), (336471959,683151484562,0), (336798000,233295145099,1), (337247820,3223137685399,0), (341901000,3228902856349,1), (344409959,2653782310187,1), 
  (344833319,172021382387,1), (345132900,2754831604849,0), (345230219,2695735334762,0), (347188259,918320688062,1), (349268220,2878160639524,1), (357153300,2409854558974,1), 
  (359915400,2450427023599,0), (361231920,2428041806899,1), (362256300,2171885722099,1), (362270459,3045730982687,0), (362693819,563970054887,0), (363090719,3087684007262,1), 
  (365018400,2212458186724,1), (374374019,2770703295137,0), (380130959,204103107062,1), (380173500,3060924853849,0), (380226420,2081198338774,1), (380623320,2817190846024,1), 
  (382909259,1702218033062,1), (385276500,2822956016974,1), (385714019,1428434627012,0), (392234519,3162651967637,1), (398414819,1347867399887,0), (400769759,2094166705562,0), 
  (410095019,321024092012,0), (416275319,1739816072387,0), (416672219,1029953476637,0), (418630259,2486115378062,0), (423601920,1675251499399,1), (423998820,2411244006649,0), 
  (425774459,2642894847062,0), (428273039,2085228616787,1), (431331059,2405548150937,0), (434135819,2131764744887,0), (434532719,1421902149137,1), (436019220,2066266960774,1), 
  (439011900,378698326099,1), (441122220,1828298123899,0), (445816019,1104921437012,0), (446133539,2477177289287,1), (452393219,1813850821637,1), (454167000,1227164993224,0), 
  (457156019,2996229317012,0), (459270000,989196156349,0), (474522300,170147858974,1), (475288560,2976882526249,1), (477284400,210720323599,0), (480391560,2738913689374,1), 
  (481537019,1888818782012,1), (482387400,3206328034849,1), (487389420,317429312524,0), (488114219,2597748166637,0), (490072259,820333519937,0), (492492420,79460475649,0), 
  (492889320,815452982899,0), (497542500,821218153849,0), (497992320,577484146024,0), (499397519,2280767454512,1), (499715039,419446758662,1), (500774400,347146902349,0), 
  (502773059,739766292812,1), (505577819,465982886762,1), (512794800,2169856474,0), (517258019,2672716127012,0), (517575539,811395431162,0), (517897800,2997777567724,1), 
  (518664060,2570935686874,1), (520633559,1131714965312,1), (520659900,3038350032349,0), (521976420,3015964815649,1), (523000800,2759808730849,1), (523014959,106115938937,0), 
  (523438319,857931559262,0), (523835219,148068963512,0), (525762900,2800381195474,1), (525793259,1604230864937,1), (526289400,2390879266099,0), (532937459,1761010333937,0), 
  (536264820,409506143524,0), (538494059,1523663637812,1), (540875459,498064611437,1), (540918000,415271314474,0), (541695719,540017636012,1), (543412800,1807933383349,1), 
  (544179060,1381091502499,0), (547491420,1826120631274,0), (552979019,223036923887,0), (553388220,3060136808899,0), (556354559,1915612310312,0), (558491220,2822167972024,0), 
  (559556219,931966308512,0), (564319019,2114344803887,1), (566376300,2353861891474,0), (569664900,1984932426724,0), (570839519,614985596387,0), (574140420,2739112181899,0), 
  (576596459,1281961956437,0), (577019819,2033777576762,1), (579243420,2501143345024,0), (579374759,2780076882437,1), (584743320,2999167015399,1), (587554560,975144663124,1), 
  (588700019,1006934268887,1), (589396500,3004932186349,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 10697180846749, [
  (274680,10013579503324,1), (2069219,13671988969337,0), (3329219,1919923018712,0), (3423719,4191255206837,0), (5030219,767407279337,1), (5537700,12534466171624,0), 
  (5597219,383235366212,1), (5736780,7282588991074,0), (6825719,1886223728087,1), (7676219,8316048379337,0), (8143740,10070605121974,1), (8526719,733707988712,0), 
  (8756219,2246324719337,0), (9630180,11348071412074,0), (10839780,367494554824,0), (12757500,7421609797999,0), (13221180,11152615526449,0), (13246740,3155510685724,1), 
  (14733180,4432976975824,0), (14893200,13868958080374,1), (15465719,9377094615587,1), (15677219,4451863054337,0), (16316219,1794754224962,1), (17473680,5390036829574,0), 
  (17860500,506515361749,0), (18606719,4802335676837,0), (19996200,6953863644124,0), (20195280,1701986463574,0), (20591219,10463816501837,0), (21441719,2881476111212,1), 
  (22890719,9684239578712,0), (23741219,2101899188087,0), (24145380,5690634501949,0), (24182219,12701449399337,0), (25671600,10606289045749,1), (26004240,13892104678849,1), 
  (27467219,3580816628087,0), (28803600,13701809598874,1), (30231180,2114465780824,1), (31107240,6977010242599,0), (32593680,8254476532699,1), (32952780,12438580456699,0), 
  (34483680,10364052125824,1), (34870500,5480530657999,1), (35027219,3129246133712,0), (35049719,7673515238087,1), (35877719,9559070784962,1), (35900219,91174847462,1), 
  (36467219,13719167976212,0), (37006200,11927878940374,0), (37317719,6136827585587,0), (37790219,3481323484337,1), (38168219,12566652236837,1), (38199719,13323762966212,0), 
  (39973500,12577601263624,0), (40845719,6860239024337,1), (41155380,10664649798199,1), (41601719,11018731487462,1), (42308280,13773072365449,0), (42681600,1568139300124,1), 
  (43019219,3052219183712,1), (46258380,3749555361949,1), (47784600,8665209905749,1), (48117240,11951025538849,0), (49485719,338944869962,1), (49603680,13228491828949,0), 
  (51464700,6347276412874,1), (53760719,9008007146837,1), (53856180,7465913132074,0), (53949719,13550671523087,1), (55065780,10497501316699,0), (55613880,5084047270699,0), 
  (56019600,4845636022624,1), (56910719,646089833087,0), (56983500,3539451517999,0), (57351719,11245640044337,1), (58328219,6691742571212,0), (58959180,550818695824,0), 
  (59119200,9986799800374,1), (59556719,8194730933087,0), (60168780,3582406880449,0), (61487219,8554831924337,1), (61699680,1507878549574,0), (62086500,10636522123624,1), 
  (64222200,3071705364124,0), (65739719,12679625096837,0), (66339000,4873943426749,1), (66802680,8604949155199,0), (68371380,1808476221949,0), (69047219,8103261429962,0), 
  (69325200,10168775969749,0), (69897600,6724130765749,1), (70230240,10009946398849,0), (71716680,11287412688949,0), (72660719,872998389962,1), (73029600,9819651318874,0), 
  (73474380,8905546827574,1), (74457180,12244472542699,0), (74865719,11834254320587,1), (75000600,13821201371374,0), (75621719,1980581741837,0), (75969180,5524833992074,1), 
  (76472219,8410406393087,1), (76913219,4997791562462,1), (77039219,8026234479962,0), (77178780,8556422176699,0), (77726880,3142968130699,0), (77763719,11427616213712,1), 
  (79118219,1946882451212,0), (79253100,8058622674499,1), (79968719,8376707102462,1), (84199500,8695442983624,1), (84688740,4429343871349,0), (86335200,1130626224124,1), 
  (87119219,12094862168087,0), (87488100,4239048791374,1), (87758219,9437753338712,0), (87969719,4512521777462,1), (88915680,6663870015199,1), (89198219,6015510139337,0), 
  (90048719,12445334790587,1), (90930719,5620105129337,0), (91371719,2207490298712,1), (91438200,8227696829749,0), (92010600,4783051625749,0), (92883719,10524475224962,1), 
  (93555000,10029934892374,0), (93576719,13168746229337,1), (93734219,2942134834337,0), (95587380,6964467687574,1), (95624219,6332283471212,1), (95690700,2465118132874,0), 
  (96600719,1778385998087,0), (97829219,3281374359962,1), (99839880,1201888990699,1), (100245600,963477742624,1), (105348600,8060548348249,0), (105830219,13429354076837,1), 
  (106312500,6754363843624,1), (106469219,10772245247462,1), (106491719,1304349309962,1), (106680719,5847013686212,1), (107319719,3189904856837,0), (107342219,7734173961212,0), 
  (108288180,3765731021449,0), (108647280,7949834945449,0), (108759719,13779826699337,1), (109497780,6797319206074,1), (109601100,2297969651374,1), (109610219,6197486308712,0), 
  (109641719,6954597038087,0), (111028680,4722790875199,1), (111059219,13000249776212,1), (111415500,13851434449249,1), (111594719,11858967133712,1), (113138219,6920897747462,1), 
  (113750280,1034740509199,0), (114123600,2841972485749,1), (115311719,3112877906837,1), (115668000,8088855752374,0), (117620219,12558307650587,1), (117700380,5023388547574,1), 
  (117803700,524038992874,0), (119226600,9939043091374,1), (119321219,11405791911212,1), (120384180,6057282783949,1), (120927719,7981943983712,1), (121952880,13272974892574,1), 
  (122358600,13034563644499,0), (123218219,10989525435587,0), (125391719,7181505594962,0), (126242219,13611330246212,1), (126507780,11771334502324,0), (127470719,1102153566212,0), 
  (128352719,8289088946837,0), (128425500,4813284703624,1), (128914740,547185591349,1), (129203219,706748556212,1), (129644219,11306298767462,1), (130561200,11260632985999,1), 
  (130760280,6008755805449,1), (131849219,8255389656212,0), (132678000,13062871048624,1), (132699719,673049265587,0), (135863280,13105826411074,1), (137181719,6310459168712,1), 
  (137781000,6147776612374,1), (139638719,9316435892462,1), (140489219,1734095501837,0), (140767200,11442609155374,1), (141339600,7997963951374,0), (141929219,12324017344337,0), 
  (142779719,4741676953712,1), (144065880,11331895752574,0), (144102719,8515997503712,1), (144471600,11093484504499,0), (144764219,10403157778712,0), (144916380,10179380013199,1), 
  (145019700,5680030458499,0), (145592100,2235385254499,1), (146307719,5465088392462,1), (146442600,1082869515124,1), (147158219,11894913043712,1), (147411180,6798667177699,1), 
  (147914219,2041240464962,1), (148355219,12640790676212,1), (148481219,1657068551837,1), (149168880,4416801316324,1), (150695100,9332455860124,0), (151027740,12618271493224,1), 
  (152490719,9949982556212,1), (153827100,12427976413249,0), (157976280,11164747271074,0), (158561219,5725696239962,0), (158930100,5512881976999,1), (159200219,3068587410587,0), 
  (159411719,12155520891212,0), (159894000,4206697472374,1), (161490719,6076168862462,1), (161522219,6833279591837,0), (162029700,10654045754749,1), (162341219,12505993513712,0), 
  (162372719,13263104243087,1), (163664219,2268149021837,0), (164997000,11303768077999,0), (165018719,6799580301212,1), (165869219,13229404952462,0), (167066219,13975282584962,1), 
  (167132700,3738951318499,0), (167705100,294306114499,0), (168042719,9421385111837,1), (168893219,1839044721212,0), (170351219,4854649813712,1), (171201719,11284474464962,1), 
  (171281880,2475722176324,1), (172808100,7391376720124,1), (174509219,6708110798087,0), (176799719,9715692249962,0), (177367680,12911718497074,0), (177911219,4403079319337,1), 
  (178122719,13490012799962,0), (179634719,7794832684337,0), (179730180,5039564207074,0), (179890200,463380269749,0), (180201719,7410660771212,1), (181043100,3571802836999,0), 
  (181083719,585431109962,0), (181934219,7015255761212,0), (182496240,12011684261974,0), (182501219,6631083848087,1), (184039380,13212316169449,0), (185565600,4115805671374,1), 
  (186753719,10755877020587,1), (191826180,7331115969574,0), (192369719,1612778055587,1), (193220219,8042602706837,1), (194921100,5450297580124,1), (196465500,10697180846749,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 7413653539778, [
  (850500,5108622061028,1), (1139339,8220403562614,0), (1701000,2803590582278,0), (1981379,1785867429589,1), (2233019,2379013458064,0), (2746800,9310698940028,1), 
  (2878139,1193427481489,0), (4819500,8363973535403,1), (5030219,3259238929189,1), (5487300,1883375286278,0), (5697000,5985766454153,0), (5697119,7026241918939,0), 
  (6242339,1305309126364,1), (6337800,13590508849403,0), (7188300,11285477370653,1), (7566300,10261018935653,1), (8038800,8980445891903,0), (9355500,10082637357278,1), 
  (10133219,10356309534814,1), (10206000,7777605878528,0), (10401300,2577580673153,0), (10800119,111147482689,0), (11056500,5472574399778,1), (11156339,3987772660114,0), 
  (13141800,9162422061278,0), (13275900,13469704916153,1), (13896839,4944832513864,0), (14990519,13115607451189,0), (15408839,12237359005114,1), (15693300,2247327625028,1), 
  (16071300,1222869190028,0), (16543800,13954461188153,0), (18829739,12272406267364,0), (18991379,6759882725839,0), (19035119,12305476504564,1), (19561500,10446589696028,0), 
  (19888139,6167442777739,1), (21780900,4431555170528,1), (22497300,11831405878778,1), (23557500,13628765567903,1), (24991139,13264513383364,0), (25048800,4916311442528,0), 
  (25196519,13297583620564,0), (25899300,2611279963778,0), (27216000,3713471429153,0), (28066500,1408439950403,1), (28355339,13376395028239,1), (29112300,7915548308153,0), 
  (29449019,7535004923689,0), (31002300,2793256133153,1), (31852800,488224654403,0), (32703300,12195358217528,0), (32913119,12182233384564,1), (33931800,8865868303778,0), 
  (34346639,586840250239,1), (36045119,3267326758939,1), (36571500,6382455246653,0), (36766800,1182430041278,1), (38016119,5267138948314,1), (40357800,5462239950653,0), 
  (41104379,4818803585839,0), (41601719,9749722303564,1), (42268619,13516725293314,1), (43470000,1698253849778,1), (45076500,11356470542903,0), (46459019,12509020219939,0), 
  (46972800,1546382380028,0), (47104139,11323434243364,1), (47727839,10478256034489,1), (48862800,10436255246903,1), (48996900,731373059903,0), (49847400,12438506623028,0), 
  (50468339,11435315888239,1), (50503619,11698889273314,1), (51414300,3521160810653,0), (51562019,5593925783689,0), (52207139,4408339807114,0), (52825500,4367237667278,0), 
  (53581500,2318320797278,0), (53776800,11130460633778,0), (54359219,6474151254814,1), (55026119,10241154244564,1), (55477800,6520397676278,1), (55562879,13250366100214,0), 
  (56459639,12657926152114,1), (56651400,8010419834903,0), (57501900,5705388356153,1), (58352400,3400356877403,1), (59462219,13571221860439,1), (59823839,12769807796989,0), 
  (60480000,11646284442278,0), (61330500,9341252963528,0), (62937000,4987304614778,1), (63055739,8390247987364,1), (63132300,13799444451278,0), (63261119,8423318224564,0), 
  (64319519,2318354734939,1), (66857400,8374372173653,0), (68158739,1475153551114,1), (68364119,1508223788314,1), (68985000,2608134696653,0), (69835500,303103217903,1), 
  (70686000,12010236781028,1), (72616619,9757810133314,0), (74320139,2467260667114,0), (74511900,1641253906778,1), (76472219,4533072114814,1), (77139119,8300075104564,0), 
  (77514239,2809645459864,0), (77779800,2126010178778,1), (78572639,10716847012114,1), (80992800,7430278523153,1), (81575219,11630142720439,1), (82242119,1384980668314,1), 
  (84583800,11710088432528,0), (85374119,6482239084564,0), (85995000,12556165289153,0), (86432519,377275594939,1), (86845500,10251133810403,1), (86850839,13511192190739,0), 
  (87696000,7946102331653,0), (88546500,5641070852903,1), (90271739,13546239452989,1), (95350500,1212984064778,0), (95788019,1711767503689,0), (96201000,12920117627903,1), 
  (96433139,526181527114,0), (97051500,10615086149153,0), (98585219,2591992974814,0), (99627239,868566319864,0), (99788879,9368207820214,0), (100685639,8775767872114,0), 
  (100891019,8808838109314,1), (103688219,9689063580439,1), (104355119,13456066570189,1), (106056000,223187757278,0), (107358300,6035127891278,1), (107487119,4541159944564,0), 
  (107940719,3926484883564,0), (108607619,7693487873314,1), (109458119,6540972133939,0), (110232900,2915087092403,0), (112384739,11605160312989,1), (113211000,8855983178528,0), 
  (113710619,778393437064,1), (114561000,5197203053528,1), (116807339,5612078468239,0), (116842619,5875651853314,0), (117487739,4690065876739,0), (117901019,13782853405564,0), 
  (119169839,11752089220114,0), (121901879,7427128680214,1), (121945619,12972722458939,0), (122188500,12549425431028,0), (122798639,6834688732114,0), (123039000,10244393952278,1), 
  (123649139,5682172992739,1), (123916500,7866186871028,1), (124935300,434305789403,0), (125801219,7747984440439,0), (127901639,13931759337739,1), (130720619,5752408733314,1), 
  (131071500,2486817250403,0), (131265839,31475940739,1), (132359519,8202250878064,1), (133440300,5408321085653,0), (134290800,3103289606903,1), (134497739,9664081172989,0), 
  (135156719,9082476349189,0), (135823619,12849479338939,0), (136179839,2713939474489,1), (139198500,8485290981653,1), (139576500,7460832546653,0), (140014019,11841774265564,1), 
  (140049000,6180259502903,1), (140076000,6107083900403,1), (140899500,3875228024153,0), (140926500,3802052421653,1), (141777000,1497020942903,1), (141945300,10382336381903,1), 
  (144058619,11031643318939,0), (145117019,4926679829314,0), (145435500,5593891846028,1), (145535339,4048431383239,1), (147703500,13459306277903,1), (147914219,5806905300439,0), 
  (148581119,9573908290189,0), (149126339,3852975497614,1), (149404500,8849243320403,1), (149431500,8776067717903,0), (150014639,11990680197739,0), (150220019,12023750434939,1), 
  (150282000,6471036239153,0), (150450300,1344186636278,1), (150638339,11145501988864,1), (153017219,12903975906064,1), (153370379,6820541448964,1), (153378839,12102561842614,1), 
  (157059000,2116125053528,0), (157269719,7141397209189,0), (157437000,1091666618528,1), (157909500,13823258616653,1), (157936500,13750083014153,1), (157936619,10908400198939,1), 
  (158787000,11445051535403,1), (158955300,6318201932528,1), (159637500,9140020056653,1), (159805800,4013170453778,1), (160278300,2732597410028,0), (162772139,8715109148989,0), 
  (165564000,7090140349778,0), (165966239,9057493941739,0), (166136339,8826990793864,1), (166816739,7904978202364,0), (167082300,12316675663778,0), (167230019,2985600689314,1), 
  (167292000,2406901789778,1), (168310800,8987185750028,0), (168498839,954836503864,1), (168783300,7706612706278,1), (169161300,6682154271278,1), (170011800,4377122792528,1), 
  (170027219,3865826160439,1), (170388839,3064412096989,1), (170950500,6503772692903,1), (171069239,2142399505489,0), (172333019,10082671294939,0), (174279719,12115412505439,0), 
  (174919500,9759124167278,0), (175483379,4879462308964,1), (175797000,7380917086028,0), (176585519,4320092598064,1), (176647500,5075885607278,1), (177666300,11656169567528,0), 
  (178138800,10375596523778,0), (179382719,5200318069189,1), (180306000,9172756510403,1), (180586379,11976532914589,1), (181351800,1667699826278,1), (183826739,12878993498614,0), 
  (185152500,10049900903528,0), (185152619,2052226622689,1), (185508839,5928851800114,1), (186171300,2618019821903,0), (188079239,7116414801739,0), (188284619,7149485038939,0), 
  (188811000,134606764778,0), (189661500,11841740327903,1), (189761339,166273103239,1), (189856800,6641715122528,0), (193182239,201320365489,1), (193343879,8700961865839,0), 
  (194298300,8616493553153,0), (194864339,7263343708864,0), (195148800,6311462074403,1), (195526800,5287003639403,1), (195999300,4006430595653,0), (196465500,7413653539778,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 24060212456512, [
  (578340,18312191853187,1), (617220,8388078128662,1), (3679020,15048405927787,1), (3849239,8499957506156,0), (5209920,5767621289662,1), (6838020,9509397953287,0), 
  (13535219,17133253602581,0), (16597019,7852468964456,0), (19862939,19811942815781,0), (32727240,25190891055562,0), (37358820,12646320492037,1), (38889720,3365535853912,1), 
  (39560519,1301326866956,0), (40420620,19306648291162,0), (40517820,7107312517537,0), (42622319,17242439304206,0), (45888239,3980016080156,0), (47963459,9740168428106,0), 
  (48245339,12649014167906,1), (51307139,3368229529781,0), (56643300,8555842825762,1), (58174200,24496955263012,1), (61197239,8019887040281,0), (63272459,13780039388231,1), 
  (66407040,22788805619812,1), (67937940,13508020981687,0), (68647619,1410512568581,1), (69468840,4227236343562,0), (71038620,10244235056287,1), (71208839,6097872070406,1), 
  (74270639,22038984507656,1), (77050559,9849354129731,1), (80894819,14731168166831,0), (89297759,23170009727981,1), (90284339,8129072741906,0), (90323100,6153757390012,0), 
  (91854000,22094869827262,0), (92359559,13889225089856,1), (93384900,12814085189137,1), (94915800,3533300551012,0), (95421359,4608440451731,0), (97161120,16824839962162,0), 
  (100295939,6207057772031,0), (101617740,11105935545937,1), (103148640,1825150907812,0), (104679540,17766263345062,0), (106210440,8485478706937,0), (109981919,14840353868456,1), 
  (116309639,17519043081656,0), (118384859,23279195429606,0), (124002900,3751671954262,0), (125533800,19692784391512,1), (127064700,10411999753387,0), (128595600,1131215115262,1), 
  (129212820,10680977862787,0), (132371820,5141969888287,0), (136007219,24230324208206,1), (141630239,19636899071906,1), (142334939,1687116346031,1), (157643939,5726987306156,0), 
  (158970719,17679182110706,0), (161361720,17559677065162,0), (162032519,8398397472581,1), (162892620,8278892427037,1), (164423520,24220004864287,0), (164520720,12020669090662,1), 
  (167582520,18680996889787,0), (169113420,9400212251662,0), (170717339,19746084773531,1), (185744459,20877109993856,1), (188806259,11596325355731,0), (193471740,9140592916687,0), 
  (195002640,25081705353937,0), (195041520,15157591629412,0), (196572420,5876806991287,1), (196742639,3914158037906,0), (198103320,21817919428537,0), (199731420,337799016787,0), 
  (201165120,3256350152287,1), (201262320,16278911454037,0), (203366819,21828238772456,1), (206428619,12547454134331,1), (208989839,17234813636156,0), (211769759,5045183258231,0), 
  (217387800,17727441762262,0), (227151540,6738507480937,0), (228682440,22679619918187,1), (229392119,5996312036831,1), (231783120,19415833992787,1), (232453919,21937424474081,1), 
  (237795059,14435153597981,0), (238076939,17343999337781,1), (240856859,5154368959856,1), (248005800,8665028527387,0), (251028839,12714872210156,0), (251067600,15325356326512,1), 
  (252598500,6044571688387,0), (258479219,6105497738456,1), (261040439,10792857240281,0), (264102239,1512072602156,0), (265424040,1715965206187,0), (266954940,17657077643437,0), 
  (277054139,22104842549906,1), (279129359,2643097822481,1), (284747400,12923270890762,1), (287809200,19583598689887,0), (290054520,7653241025662,1), (291585420,23594353462912,1), 
  (296042040,17875449046687,1), (296751719,3594226601081,0), (297572940,8594664408562,0), (302875319,10254554400206,0), (305154659,12033068162231,0), (305436539,14941913902031,1), 
  (306141239,22214028251531,0), (308216459,2752283524106,1), (308498339,5661129263906,1), (319958100,1240400816887,0), (322106220,1509378926287,1), (325265220,21192268027162,1), 
  (325838819,3703412302706,0), (331252740,6192578972812,1), (331461839,24331884241781,1), (334241759,12142253863856,1), (334523639,15051099603656,0), (347475539,10421972476031,0), 
  (349550759,16182124823981,0), (350537339,1141187837906,0), (352612559,6901340185856,0), (353637900,24060212456512,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 11727242627332, [
  (13335840,12712340290882,0), (16397640,19372668090007,0), (17928540,10091883451882,0), (18615539,21163095653816,0), (18853679,12314201124341,0), (19459440,811098813757,1), 
  (22963500,23846855507707,0), (25079339,4372761092816,1), (25174800,4836411680332,0), (28141139,20313873530066,0), (29025659,19874704374641,1), (31100879,412959647216,1), 
  (42559020,16029159271357,0), (43450139,24353744490191,0), (44089920,6748374633232,0), (44640839,5331168918191,1), (48546540,1029470217007,0), (50077440,16970582654257,0), 
  (55050959,4042777639016,0), (56643300,21444770071957,0), (57126179,9802929986966,1), (58174200,12163985433832,0), (60187979,522145348841,1), (69475439,8521817754566,1), 
  (72537239,24462930191816,0), (73727939,5440354619816,0), (74707920,22907858473732,0), (77769720,4346289197482,0), (81076259,13432747978766,1), (81818100,14553939124957,1), 
  (83757240,14568497218507,1), (84138059,4151963340641,1), (85975139,18761010218066,1), (88792200,3101572198957,1), (96385259,17472618938891,0), (99753239,14830324959566,1), 
  (111449520,1944203761732,0), (112436100,5491525890082,1), (115062239,18870195919691,0), (118124039,9589411281566,1), (121526039,2079861358691,0), (124587839,18020973795941,0), 
  (127064700,23300926999582,0), (127547579,23341956988466,0), (128534159,8301020002391,1), (130609379,14061172350341,1), (145129320,24764015401357,0), (148435859,11030662543016,0), 
  (151497659,1749877904891,1), (152239500,16410096052582,0), (153770400,7129311414457,0), (156634679,23451142690091,1), (160744500,20898841563832,1), (162860339,15509702658566,1), 
  (167112839,12428239523816,1), (175611240,12603154589257,0), (177142140,3322369951132,0), (177522959,11139848244641,0), (179598179,16900000592591,1), (182421839,16468110483941,0), 
  (188885639,24899672998316,1), (194907179,20939871552716,1), (207760140,19481853791632,1), (209291040,10201069153507,1), (210821940,920284515382,1), (212352840,16861396952632,1), 
  (218857259,24569689544516,1), (220932479,5107944817091,0), (221919059,15288904906391,1), (223994279,21049057254341,1), (227056079,11768272616216,1), (235452420,6857560334857,1), 
  (236983320,22798672772107,0), (242970840,7798983717757,0), (246957779,14497915156841,0), (250019579,5217130518716,1), (269132220,4455474899107,0), (270663120,20396587336357,0), 
  (272194020,11115802698232,1), (273180600,14663124826582,1), (273724920,1835018060107,1), (274711500,5382340188457,0), (275255820,17776130497357,0), (276242400,21323452625707,1), 
  (278868539,14175210749816,0), (284747400,590301061582,0), (286216859,22167604108766,0), (286278300,16531413498832,1), (288394139,13325988626066,1), (289340100,23191741297957,1), 
  (301145040,8235726524257,0), (304893839,23565181089566,0), (305873820,8713717262482,0), (306860400,12261039390832,0), (315303959,22276789810391,0), (317379179,2815045082966,0), 
  (319958100,14129328063082,1), (320440979,18756157520216,1), (321489000,4848543424957,1), (327857339,17014038992066,0), (329728439,1533932850566,1), (332790239,17475045287816,1), 
  (333293940,15114425726632,0), (338267459,15725647712891,0), (339553620,6311631826732,0), (341329259,6444863074766,0), (342071100,578169316957,1), (343602000,16519281754207,1), 
  (345132900,7238497116082,0), (353637900,11727242627332,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 11370546227272, [
  (3061800,18030874026397,1), (7076279,23280304617686,0), (10138079,13999519979561,1), (93384900,124418959897,0), (127064700,22944230599522,0), (132610079,21096590585186,1), 
  (159213600,4601032726522,0), (170882579,18585319447811,0), (177006179,23750171561,0), (195955200,8859275089897,1), (199969679,18694505149436,1), (241303979,6902449373936,1), 
  (252598500,18576802534522,1), (287809200,6893932460647,0), (296416379,16401605415311,1), (321489000,4491847024897,1), (322441679,569678679686,0), (324550800,11152174824022,1), 
  (337750679,4609549639811,1), (353637900,11370546227272,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 19222083810308, [
  (1213380,9612933284333,0), (8602319,13289490478954,0), (8697780,5342559176333,1), (10398780,15836518276958,0), (18393480,18917981411708,1), (21311100,35996820413933,1), 
  (26047980,3086054676083,1), (28406700,22121570775683,1), (29014319,34216749957079,1), (33702480,29290623066083,1), (36620100,4332966942683,0), (38321219,15183775746829,0), 
  (39485880,14526289857458,1), (43715700,32494212430058,1), (44274600,30537535332683,0), (46874819,36764416328329,0), (46970280,10255915749458,1), (47140380,40730858247458,1), 
  (49011480,39663264720458,1), (51929100,14705608597058,0), (57153600,1897952485808,1), (59632319,2552896485829,0), (62183819,20932489592704,0), (67238100,25078250251433,0), 
  (69838319,34034773787704,0), (70103880,35271573166208,0), (71974980,34203979639208,0), (72462600,12270594140183,1), (74892600,9246323515808,0), (74941319,28757464875829,1), 
  (77588280,31001199058208,1), (81988200,37407569003183,1), (82547100,35450891905808,0), (84248219,9724490665579,0), (85147319,18202847052079,0), (85412880,3607719694958,1), 
  (87283980,2540126167958,1), (87771600,22643235794558,1), (90080219,39724562016829,1), (90201600,19618965170183,0), (90250319,12925538140204,1), (91902719,22826774860579,0), 
  (92631719,16067659998079,0), (92801819,31305131247079,1), (97297200,5743715531933,0), (99557219,35929059055579,1), (100456319,2370920316454,1), (100721880,13980361349333,1), 
  (104951700,31948283921933,0), (105389219,23892635281204,1), (107211719,6994848124954,1), (107940719,235733262454,0), (108110819,15473204511454,1), (112606200,16116357186308,1), 
  (113213819,10195895599579,1), (115765319,28575488706454,1), (116465040,8455333766258,1), (118389600,1352023977683,0), (120260700,284430450683,0), (120868319,23298179794579,0), 
  (122520719,33199416514954,1), (124119540,34659902156258,0), (128134019,31598026224454,0), (130175219,4265205584329,1), (130904219,39542585847454,1), (136007219,34265276935579,1), 
  (136128600,8700395007683,0), (137781000,28502868448433,0), (137829719,17367489779329,1), (138558719,10608374916829,1), (139428540,2996048685008,0), (141353100,37929234022058,0), 
  (143224200,36861640495058,0), (143443019,15766099488829,0), (146213219,23710659111829,1), (151097519,28868383683829,1), (153090000,38875510102808,1), (153138719,1535563043704,0), 
  (153867719,36812943306829,1), (158533200,5197787023808,1), (158970719,31535634394954,0), (159140819,4736610518329,1), (161692319,23116203625204,1), (168399000,7211656631558,1), 
  (169176719,20981016571204,0), (170046540,23741331993758,1), (171971100,16638022205183,0), (177701040,7909405258133,0), (181715519,39241025338204,1), (181934219,28805991854329,0), 
  (182104319,2006967977704,1), (183708000,17584298285933,0), (187280100,27010663859558,1), (189588719,41908276049329,1), (193010040,18282046912508,1), (197024519,23409098602579,0), 
  (197243219,12974065118704,1), (199017000,27956939940308,0), (201761280,40403301142583,1), (204679019,36511382797579,1), (204897719,26076349313704,0), (206671500,12125013204683,0), 
  (207449219,2419447294954,0), (212552219,39178633508704,1), (214326000,38329581594683,1), (220206719,10244422578079,0), (221980500,22497654859058,1), (222758219,28624015684954,0), 
  (224724780,34944016061333,1), (227861219,23346706773079,1), (235515719,36448990968079,1), (235685819,9649967091454,0), (237289500,32870296513433,0), (247688280,29484730980083,1), 
  (250824719,20617064232454,1), (250994819,35854535481454,0), (252598500,1206443042183,0), (255342780,13652804244458,1), (258649319,6920324550829,1), (262997280,39857372634458,0), 
  (266133719,4785137496829,0), (266303819,20022608745829,1), (268950780,13531486798208,0), (278306280,8193519163208,1), (281442719,30989705886829,0), (289218600,28353821300183,1), 
  (289267319,17292966205204,1), (291818819,35672559312079,0), (291914280,8072201716958,0), (296751719,15157779151204,1), (299473319,6738348381454,0), (307223280,18444843371333,0), 
  (307393380,6883290743708,1), (312230819,14563323664579,0), (314782319,32942916771454,1), (316918980,32020265606708,1), (319836600,7062609483308,1), (322436819,4008705840829,1), 
  (322532280,28817485025708,0), (322702380,17255932398083,0), (324573480,16188338871083,1), (327539819,40767892054579,0), (330091319,17110990035829,0), (330186780,12985558290083,0), 
  (330356880,1424005662458,0), (331887780,23479517390708,0), (335145600,17435251137683,1), (337745819,30213274230829,0), (338011380,27628574052458,0), (339882480,26560980525458,1), 
  (342800100,1603324402058,0), (345230219,28078087176829,1), (345400319,1279063300204,0), (349895700,29764569889433,0), (353054819,14381347495204,0), (353150280,7526273208833,0), 
  (353320380,38001215706833,1), (355191480,36933622179833,1), (359810219,19005275303704,1), (360709319,27483631690204,1), (360974880,22169288971208,1), (361409040,6271619733758,1), 
  (362845980,21101695444208,1), (365763600,38180534446433,0), (368363819,40585915885204,1), (373418100,22348607710808,1), (373466819,35308606973329,0), (375119219,3173348568079,0), 
  (375848219,38450728831204,1), (376018319,11651704954579,0), (376283880,32541930625583,1), (376718040,16644261388133,1), (378154980,31474337098583,0), (378642600,9540951599558,1), 
  (380513700,8473358072558,1), (383672819,24753989149579,0), (388168200,34677926462558,1), (388727100,32721249365183,0), (388775819,19476680237704,0), (390428219,29377916958079,1), 
  (391157219,22618802095579,0), (392027040,27016903042508,0), (393463980,41846978752958,0), (395822700,18845999726933,0), (396430319,32578964432704,1), (398082719,443706027454,1), 
  (398981819,8922062413954,1), (401606100,4081666518308,0), (404036100,1057395893933,0), (406636319,22024346608954,1), (408772980,10183125281708,0), (409260600,30286234908308,1), 
  (411569219,1509566448079,1), (411739319,16747037697079,1), (414120719,19889159554954,0), (418786200,13386714645683,0), (419005019,25046884126954,0), (419393819,29849321892079,1), 
  (421046219,39750558612454,0), (421775219,32991443749954,1), (422210880,21623360463083,0), (424081980,20555766936083,1), (426440700,39591283035683,0), (426878219,27714134838079,0), 
  (427048319,915110961454,0), (428700719,10816347681829,1), (434532719,40816419033079,0), (437519880,31996002117458,1), (439878600,8995023091433,1), (442357319,27119679351454,1), 
  (444009719,37020916071829,1), (444738719,30261801209329,1), (449404200,34131997954433,1), (452393219,1327590278704,1), (454359780,22387660374458,1), (455187600,19367664745808,0), 
  (457496219,38086776492454,1), (459270000,36145867562183,0), (460047719,14429874473704,1), (464713200,2468144483183,0), (465150719,9152565561829,0), (466924500,20313940826558,1), 
  (474579000,4482014090933,1), (474627719,5357062600579,1), (480459719,35357133951829,0), (484977780,1096448557583,0), (488114219,6422923021204,0), (489888000,14854655745308,0), 
  (490665719,24802516128079,0), (491535540,31384331107508,1), (495331200,23213427791933,1), (497542500,41059224135308,1), (503423219,32627491411204,0), (503593319,5828467534579,0), 
  (518513519,27230598159454,1), (518902319,32033035924579,1), (520506000,35599939054058,0), (526386719,29897848870579,1), (533822519,11398671423829,0), (534041219,963637939954,0), 
  (536858280,5888487684458,0), (543469500,30140653972808,0), (549131519,37603239813829,0), (549350219,27168206329954,0), (549520319,369182453329,0), (552167280,16261129338833,1), 
  (553868280,26755088439458,0), (557004719,40270490524954,0), (561862980,29836551574208,0), (564659219,11336279594329,1), (567380819,2916848824579,0), (575130780,10801844257583,1), 
  (584486280,5463876622583,0), (589396500,19222083810308,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 5002012974016, [
  (2403119,47668615044233,0), (2668680,35446512051316,1), (6447719,52034902517858,1), (11113200,1596414508516,0), (19225080,49444367855941,0), (19980119,41983803941108,0), 
  (26859719,36566928120983,0), (29771280,31628434268566,1), (38604719,35301538274108,1), (46315919,8691334115108,0), (51807719,5445892454108,1), (53433119,36484079711108,0), 
  (56133000,2384355768391,0), (58801680,32828854845691,1), (66727919,48194161036358,0), (85904280,29010777062941,0), (104943719,26258722472858,0), (118146719,51373877970983,0), 
  (119017080,2035687354066,0), (121285080,4706226523441,0), (127963919,1790237845733,1), (131491080,44209053444691,0), (131831280,41861094254191,0), (140184119,11973289512983,0), 
  (141960719,24166107621608,1), (147306600,32780908531891,0), (159462119,418580433608,0), (168399000,52119842675266,1), (174409200,28962830749141,0), (174846719,20623016050358,0), 
  (184615200,13494856352266,0), (185356080,38920857069691,1), (199794719,44472781701608,0), (200199600,10642252136266,0), (205597440,46682368071166,1), (208299719,15123291820358,1), 
  (221832119,5072193243608,1), (234306119,16997076069233,0), (237141119,7213912775483,1), (240748200,10877199146641,1), (241185719,11580200249108,0), (241489080,36303199864066,1), 
  (246213119,30878591553608,1), (249200280,1406391985441,1), (259572600,27545594120641,1), (266133719,35429965900358,0), (268024680,18074786959441,1), (275562000,27133114803391,1), 
  (284581080,32072642764066,0), (288171119,51000178760483,0), (289947719,8222195550983,1), (294787080,16604668367191,1), (295127280,14256709176691,1), (297156600,1123498661266,0), 
  (305333280,53759536097941,1), (321057119,47457087189233,1), (324157680,15457129753816,0), (331695000,24515457597766,0), (337705200,1358445671641,1), (339681719,40774821522233,1), 
  (351260280,11639051971066,0), (352884719,10919175702233,1), (353289600,53476642773766,1), (354510119,41957362959233,1), (356286719,54150181067858,1), (356529600,18026840645641,0), 
  (373996440,38829396454291,1), (377622000,37365774789016,0), (386641080,42305302749691,0), (387396119,38414271387983,1), (387828000,21897800392141,1), (394200119,14934679482983,1), 
  (396847080,26837328352816,1), (399303119,52295786872358,1), (406020719,31732005720983,0), (409422600,50858985568141,1), (414120719,19486053829733,1), (417522719,7746257877233,1), 
  (421114680,5938376278816,0), (422625719,45107365266608,0), (434532719,4018079432858,0), (436158119,35056266689858,0), (439765200,11591105657266,1), (440506080,37017106374691,0), 
  (448632119,46981149515483,1), (449971200,51093932578516,1), (450408719,4203166305983,1), (450712080,21549131977816,1), (451467119,37197986221733,0), (455349600,8738501441266,0), 
  (456570119,19588292292983,0), (458423280,41623125417316,1), (468795600,12791526234391,1), (469044119,31513175118608,1), (477247680,3320719073191,0), (487453680,42823545994441,1), 
  (492771719,7221215522858,1), (493804080,17318574877816,1), (495379919,53191506610733,1), (500871719,49946064949733,1), (502497119,26013450888608,0), (504273719,38206268997233,0), 
  (506104200,48476275372891,0), (517806119,28155170420483,1), (526878119,51819849198608,0), (527086440,26692985773666,0), (533380680,703061867566,0), (537159719,34663177425983,1), 
  (540918000,9761389711516,1), (546928200,41575179103516,0), (547290119,36351874801733,0), (547669080,12030378502816,1), (549937080,14700917672191,0), (551124000,49264216632766,1), 
  (554007719,15788093650358,1), (556615919,6787583420108,1), (560483280,51855785402941,1), (561718919,44148690809483,0), (563733119,34580329016108,1), (567210719,40903249148483,1), 
  (570612719,29163453195983,0), (572718600,23254600490641,0), (583219440,24075328568041,1), (584145119,19112354619233,1), (589248119,1502660690483,0), (596619119,31037237444858,1), 
  (597051000,7143732505891,0), (603061200,38957521897891,1), (603498719,25620361624733,1), (603802080,9412721297191,1), (613267200,23489547501016,0), (618645600,36104917681891,0), 
  (621885600,655115553766,0), (626822280,33770153800441,1), (628446719,49470127275983,1), (628851600,20636943285016,0), (653184000,4526075300266,1), (664734719,34187239752233,1), 
  (665793119,12211258349858,0), (667646280,26869057531066,0), (669400200,20871890295391,1), (669837719,16577545823483,1), (674778600,33487260476266,0), (678018600,53008259666266,1), 
  (683370119,6526447246733,0), (688224600,37540285269391,0), (690382440,54059402014291,0), (707097719,37205288969108,0), (709705919,28204778738858,1), (718599719,13219541125358,1), 
  (723779280,24251400325441,1), (730117919,12736804341983,1), (736309440,11938917887416,1), (749709119,52454432763608,1), (751485719,9676449554108,0), (756588719,47037556943483,1), 
  (768333719,45772167096608,1), (779912280,21633743119816,1), (781536719,15916521276608,1), (788745719,30304192699733,1), (798736680,38302138093816,0), (801948719,448546879733,0), 
  (806274000,47360465937766,0), (808942680,22834163696941,1), (810945119,6050509572983,0), (816048119,43411616962358,1), (818883119,33628453668608,0), (822490200,8735479614766,0), 
  (823231080,34161480332191,0), (827955119,2322331128608,0), (836460119,27943642565483,1), (838074600,5882875398766,0), (838236719,40136460674108,1), (855084719,21261376898483,1), 
  (862407000,44742808732141,1), (864810119,40053612264233,1), (878623200,6117822409141,0), (881632080,34214362295941,1), (884001600,18733192590016,0), (885222119,24585637867358,0), 
  (894207600,3265218193141,0), (897447600,22786217383141,1), (897696119,36510520692983,0), (904575719,31093644872858,0), (905899680,13315410221941,0), (914706119,32782342248608,0), 
  (916320719,29828255025983,0), (921423719,12218561097233,1), (924550200,18968139600391,0), (929523719,54943410524108,1), (943208280,49000159360441,0), (943374600,35636534574391,0), 
  (950340600,647560987516,1), (951561119,15542822066108,1), (953337719,27735640174733,1), (953580600,20168560177516,0), (962032680,10697753016316,0), (965811719,39660523000358,1), 
  (966870119,17684541597983,0), (970914719,22050829071608,0), (976321080,22025069651566,1), (984447119,11999730494858,0), (986223719,24192548603483,0), (988795080,9227634424066,0), 
  (990889200,882507997891,0), (1003071719,5317464827858,1), (1011871440,34070019716791,1), (1016274719,30432620325983,1), (1017900119,6500006264858,1), (1018165680,8080095810691,0), 
  (1025703000,17138423654641,0), (1032454080,19407412445941,0), (1037178119,49916098503608,1), (1042281119,32306404574858,0), (1042660080,3939438049066,0), (1044928080,6609977218441,0), 
  (1045268280,4262018027941,0), (1047297600,46099608830641,0), (1050537600,10649806702516,1), (1052562719,15149732802233,0), (1057503600,30631634433766,0), (1057798440,46920336908041,1), 
  (1064092680,20930413001941,1), (1068004440,31452362511166,0), (1069410719,51245450344733,0), (1071630000,29988740845891,0), (1074298680,5462438605066,1), (1077510719,38999498453483,0), 
  (1081836000,14520766449016,1), (1082613719,21389804524733,0), (1086015719,9650008572233,1), (1087846200,46334555841016,0), (1088587080,16789755240316,0), (1092430919,26776965717608,1), 
  (1094445119,17208603924233,0), (1103430600,43481951625016,1), (1104651119,36960017384858,0), (1106670600,8032149496891,1), (1112022119,11523792821108,0), (1118901719,6106917000983,1), 
  (1123929119,25405308305483,0), (1127763000,27371083640266,1), (1129032119,7795614376733,1), (1130646719,4841527154108,1), (1132434119,51026619742358,0), (1135749719,42202634543483,0), 
  (1137969000,11903109243391,1), (1143979200,43716898635391,0), (1152431280,34246091474191,0), (1156161719,26734660146608,1), (1158769919,17734149916358,1), (1159563600,40864294419391,0), 
  (1164261719,14488708255358,0), (1164961440,21933609036166,0), (1165887119,45526895512358,0), (1167663719,2748912302858,1), (1169364719,51849815644733,0), (1178793000,5002012974016,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 61727670357979, [
  (534600,13438127431354,1), (777719,67264644836702,1), (1043280,49298293598179,0), (2063880,50948210867179,1), (2235600,69122835260104,0), (2478719,15704730180452,1), 
  (2744280,25580732856304,1), (3936719,50912786188577,0), (4179719,43547084094827,0), (4445280,1863172114429,0), (5125680,55897962674179,0), (5465880,3513089383429,0), 
  (5637600,21687713776354,0), (5637719,78755140102952,1), (6146280,57547879943179,0), (6804000,46259695961104,0), (6826680,32180401932304,1), (7144200,73277091240979,1), 
  (7166880,59197797212179,0), (7581719,19829523352952,1), (7847280,33830319201304,0), (8505000,22542135219229,0), (8867880,35480236470304,1), (9039600,53654860863229,1), 
  (9282719,47671877267327,0), (10206000,78226843047979,1), (10228680,64147549019179,1), (10983719,75514231181702,1), (11249280,65797466288179,1), (11907000,54509282306104,1), 
  (12441719,31320018619202,0), (12950280,42079905546304,1), (13608000,30791721564229,0), (13948200,57809116844104,0), (14142719,59162372533577,1), (15231240,21316482390829,0), 
  (15649200,34091556102229,0), (15843719,7602457877327,1), (16086719,236755783577,0), (16329600,8724078091354,1), (17010000,62758868651104,1), (17032680,48679574622304,1), 
  (17350200,10373995360354,0), (17544719,35444811791702,0), (17787719,28079109697952,0), (18633240,53283629477704,0), (18711000,39041307909229,0), (19051200,66058703189104,0), 
  (19488719,55921463612327,0), (21189719,4361548956077,1), (22453200,18623581705354,0), (22890719,32203902870452,1), (24154200,74308289534104,1), (24591719,60046256784827,0), 
  (24834600,48940811523229,0), (25437240,37815655080829,0), (26049719,15852044222327,0), (26292719,8486342128577,1), (29451719,71536752051077,1), (29694719,64171049957327,1), 
  (31152719,19976837394827,0), (31395719,12611135301077,1), (32659200,35122754395354,0), (32853719,47819191309202,0), (33096719,40453489215452,1), (33942240,78032388512704,0), 
  (34797719,68295843129827,0), (38199719,44578282387952,1), (39657600,23750110362604,0), (39657719,384069825452,1), (39900719,72420636302327,1), (41186880,61260193798429,1), 
  (41601719,20860721646077,1), (41867280,35892715787554,0), (42547680,10525237776679,0), (42887880,37542633056554,1), (43302719,48703075560452,0), (44248680,66209945605429,0), 
  (44760600,31999696707604,0), (45003719,76545429474827,1), (45949680,42492384863554,0), (46704719,24985514818577,1), (46970280,44142302132554,1), (47650680,18774824121679,1), 
  (48162600,63966843794479,1), (48405719,52827868732952,0), (49863600,40249283052604,0), (50372280,76109449219429,0), (51052680,50741971208554,1), (51392880,77759366488429,0), 
  (51807719,29110307991077,0), (52753680,27024410466679,1), (53093880,54041805746554,1), (53265719,64318363999202,0), (53508719,56952661905452,1), (53751600,42753621764479,0), 
  (54432000,17386143753604,0), (55209719,5392747249202,1), (56667600,24781308655729,1), (57834000,49353290840479,0), (58368719,68443157171702,0), (58611719,61077455077952,1), 
  (59897880,38573831349679,1), (60312719,9517540421702,0), (60555600,27285647367604,1), (61158240,16160490925204,0), (62013719,37359894336077,1), (62937000,57602877185479,0), 
  (63714719,65202248250452,1), (63957600,59252794454479,1), (64638000,33885316443604,1), (64978200,60902711723479,0), (65172719,21008035687952,0), (65415719,13642333594202,1), 
  (65658600,35535233712604,1), (66679200,37185150981604,1), (68062680,51773169501679,1), (68380200,13467590239729,1), (68574719,76692743516702,0), (68817719,69327041422952,1), 
  (69060600,67502380799479,0), (70518719,17767126766702,1), (70761600,43784820057604,1), (71976719,52975182774827,0), (72219719,45609480681077,0), (73065240,8942102873329,0), 
  (73920719,73451834595452,0), (75378719,29257622032952,0), (75621719,21891919939202,0), (77322719,49734273853577,1), (79023719,77576627767952,0), (79289280,69922259460679,0), 
  (80309880,71572176729679,1), (80724719,26016713111702,1), (85072680,52804367794804,0), (85584600,18594118896979,1), (87113880,56104202332804,0), (87285600,74278826725729,0), 
  (87285719,65349562292327,0), (87528719,57983860198577,0), (87794280,30736724321929,1), (88814880,32386641590929,1), (88986600,50561265983854,1), (88986719,13789647636077,1), 
  (89229719,6423945542327,1), (90175680,61053954139804,1), (90515880,8669080849054,1), (90687719,41632001550452,1), (90930719,34266299456702,0), (92216880,64353788677804,0), 
  (92388600,3126144500104,0), (92388719,69474355464827,0), (92631719,62108653371077,1), (93555000,27698126684854,0), (94089600,58810852328854,0), (94332719,10548738714827,1), 
  (94598280,15268749925054,1), (95278680,69303540484804,0), (95618880,16918667194054,0), (95790600,35093291586979,1), (96033719,38391092629202,0), (96299280,70953457753804,0), 
  (96979680,45585979742929,1), (97734719,66233446543577,0), (98680680,21868419001054,1), (98998200,62965108309729,1), (99435719,14673531887327,1), (99678600,37597630298854,0), 
  (100359000,12230152287979,1), (100381680,77553126829804,1), (100699200,39247547567854,1), (101136719,42515885801702,0), (101379600,13880069556979,1), (101982240,2754913114579,1), 
  (102060000,67914860116729,1), (102082680,53835566087929,1), (102837719,70358239716077,1), (103761000,44197299374854,0), (104538719,18798325059827,0), (105462000,20479738632979,1), 
  (105484680,6400444604179,0), (105802200,47497133912854,1), (106239719,46640678974202,0), (107185680,62085152432929,1), (107503200,23779573170979,1), (107697719,2446466411702,1), 
  (107940719,74483032888577,1), (108183600,77814363730729,1), (109204200,62012429104,0), (109641719,22923118232327,0), (110487240,42971646546454,0), (110565000,28729324977979,0), 
  (111099719,58131174240452,1), (111342719,50765472146702,1), (113043719,78607826061077,1), (113889240,74938793633329,0), (114744719,27047911404827,1), (116008200,63996306602854,1), 
  (116445719,54890265319202,0), (116688600,38628828591979,0), (117709200,40278745860979,1), (118146719,3330350662952,1), (118992240,3786111407704,1), (119847719,31172704577327,0), 
  (121305719,66380760585452,0), (121548719,59015058491702,0), (123006600,52623662570104,1), (123249719,7455143835452,1), (124950719,35297497749827,0), (125216280,64766267995054,1), 
  (126236880,66416185264054,1), (126408719,70505553757952,1), (126651719,63139851664202,0), (128352719,11579937007952,0), (129810600,37155688173229,1), (129810719,46787993016077,1), 
  (130053719,39422290922327,1), (130977000,61727670357979,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 93913559999377, [
  (27313319,56678339985326,0), (36049860,111680095611202,1), (43364160,89102918864077,0), (44153219,61482510856826,0), (49732499,22566300448751,0), (50276819,40300484741576,1), 
  (58673160,109302273664702,0), (67116719,45104655613076,0), (71271900,35220179503627,0), (81623819,100014664892201,0), (86474099,21583629134126,1), (87577200,20502640167127,1), 
  (95659499,115920075338126,1), (104587319,83636809648451,0), (109588259,112578299625851,0), (110540700,113856415056502,1), (121269960,68588138703202,1), (122472000,3289427650627,1), 
  (127550819,67258954404701,0), (132401099,114937404023501,0), (135496919,18754506287576,1), (150514319,50881099160951,0), (155364599,98559548779751,0), (170780400,103461243019252,1), 
  (178094700,80884066272127,1), (181145160,18678141315952,1), (193743900,70705532531752,1), (196441319,18125388673451,0), (197719499,99178267755626,0), (204387419,95730425933201,0), 
  (221980500,71530491166252,1), (224405759,30689023407101,1), (227350919,79352570689451,1), (244944000,38774780678752,0), (250314419,62974715445701,0), (296302860,76740671091202,1), 
  (303617160,54163494344077,1), (309475199,27880004594501,0), (315875700,10459288724002,1), (316215900,106190885559877,0), (319266360,43984960603702,1), (319715219,117167218685576,1), 
  (325838819,95985192570326,1), (331524900,280754983627,0), (332438699,11502149350751,1), (342678719,100789363441826,0), (344951460,20425112541952,0), (348257999,61873153033751,1), 
  (360260460,40624467342577,1), (365642219,84411508198076,0), (378365699,104855924240126,0), (380149319,13212032100326,1), (381522960,33648714183202,0), (382725000,94459488507502,0), 
  (388605719,68033652954326,1), (403112819,122943662233451,0), (407963099,44512626475376,0), (417148499,12739587302501,1), (426076319,106565806989701,0), (427449960,94246778585077,1), 
  (431033400,68521818499252,1), (434532719,35277942466826,0), (449039819,90187951745951,0), (453996900,35766108011752,0), (456985919,41683503628826,1), (457047360,99669668432452,0), 
  (464361660,77092491685327,1), (473281499,28753490207501,0), (476620200,33388286065252,1), (499967759,86373731235851,1), (502912919,8927793141326,0), (505197000,3835356158752,0), 
  (508574700,8492212988377,1), (516146699,6588792777626,1), (522780599,88732835633501,1), (525876419,118659423274451,1), (526958460,36378356723827,1), (556555860,41801246571202,0), 
  (562073699,99942567667001,0), (565230960,23822001036952,0), (571803419,85903712786951,0), (572313719,63120296381201,0), (576128700,101629349580877,0), (576468900,71251461039877,1), 
  (587807280,121722638271352,1), (599092200,68873639093377,0), (602142660,6667714137202,0), (608083200,76733276504002,1), (614741400,58695105353002,0), (618240719,30364585893701,1), 
  (630964199,50809001935751,1), (631046700,43977566016502,0), (641204219,13986730649951,0), (642978000,59520063987502,1), (643476960,99038817711952,0), (647327819,118914189911576,1), 
  (665941500,26764353500002,1), (669746999,84802150375001,1), (683675759,81460374662726,1), (687131219,107340505539326,0), (693254819,86158479424076,0), (701638319,36141029441576,0), 
  (702916499,117193908523751,0), (721564200,104358992121502,0), (724601819,19763174197826,1), (724614660,42153067165327,1), (725879999,100816053280001,1), (736873200,124558346922127,0), 
  (737213400,94180458381127,1), (748843499,84438198036251,0), (752522400,114379813181752,1), (753518700,79462919044627,1), (765948960,8414685363202,0), (775379099,34685913329126,0), 
  (778474919,64612500970076,0), (781257960,28614040163827,1), (788413500,62249706528127,0), (801438419,48234645726326,1), (817733999,35304632305001,0), (825483960,114992061893827,0), 
  (839772360,100215596940577,0), (847086660,77638420193452,1), (860599199,13139934875126,1), (874994400,23755680833002,0), (876418499,63510938558126,1), (883562699,122871565008251,1), 
  (886332780,74226858064477,1), (891299700,9038141496502,1), (893802719,86049293722451,0), (899381999,47133083314376,0), (899926319,64867267607201,0), (903729960,64099393191952,0), 
  (906526199,106493709764501,0), (914263200,102391916385877,0), (922345499,30755228070626,1), (926693460,31343682704452,1), (945853319,32111557119701,1), (952453199,73737999277001,1), 
  (968816819,15733701875951,0), (982050599,13394701512251,1), (984867660,7213642645327,0), (997466400,59241033861127,0), (1000516860,123144594281827,1), (1005014099,123126331645376,0), 
  (1007831160,100567417534702,0), (1008804780,109712211092602,1), (1014743819,109087476765326,0), (1023127319,59070026782826,1), (1026201960,99584746220077,0), (1027977599,106748476401626,0), 
  (1028128259,88011516760226,1), (1047368999,123745050621251,0), (1048666500,27310282008127,1), (1050941099,90370621157876,1), (1051091759,71633661516476,1), (1052044200,31967138837752,1), 
  (1070332499,107367195377501,1), (1077000419,103919353555076,0), (1085736960,80052637373827,0), (1093295999,90989340133751,0), (1096868099,57614910670376,0), (1100025360,65276172420577,1), 
  (1107339660,42698995673452,1), (1119938400,94726386889252,1), (1122927419,71163643067576,0), (1129016999,9464016253751,1), (1131276780,19088078743852,1), (1135247400,114925741689877,1), 
  (1145890919,54785787823826,0), (1159124699,52446787460126,0), (1169549280,6531723056977,1), (1174516200,67452491865877,1), (1182088199,36068932216376,0), (1186447500,82994989836877,0), 
  (1191817919,22030077336326,1), (1192328219,125356146307451,0), (1205051699,19691076972626,0), (1209411000,50239279349377,1), (1231172460,82782279914452,0), (1238255219,92600435819951,0), 
  (1245120660,98383703502202,0), (1260769860,88205169761827,0), (1261218719,76222580576201,1), (1267342319,55040554460951,1), (1275725819,5023104478451,0), (1277003999,86075983560626,0), 
  (1280342700,21923787394627,0), (1280682900,117655384230502,1), (1303539599,36323698853501,1), (1303690259,17586739212101,0), (1312297200,123137199694627,0), (1321652819,98376879367826,1), 
  (1324727460,52088966013202,0), (1329598919,49872431250701,0), (1335260700,90381489207127,1), (1347192000,105923987178127,0), (1349466599,3567988366001,1), (1360278360,30336747900577,0), 
  (1383241860,123690522789952,1), (1395500400,79986317169877,0), (1398489419,738865519451,1), (1402814700,57409140422752,1), (1405865160,121312700843452,1), (1424235960,120330029528827,1), 
  (1434769200,32513067345877,1), (1444416419,94092640408826,1), (1457650199,91753640045126,1), (1469664000,15299854829377,0), (1473041700,19956711659002,1), (1474013819,33749342644076,1), 
  (1490853719,38553513515576,0), (1491425460,47842855394452,0), (1492627500,108653629718752,1), (1505373660,63444278982202,1), (1505713860,33066390441202,1), (1506734460,68042210195077,1), 
  (1513817219,22175658271826,1), (1519396499,109368933240626,1), (1526540699,42620074313876,0), (1528324319,77085667550951,0), (1528337160,30688568494702,0), (1529310780,39833362052602,0), 
  (1542359999,92991077996876,0), (1543986360,20510034754327,0), (1552274280,7077651565102,0), (1563559200,80338137764002,1), (1572550200,88197775174627,0), (1574251319,44329957063451,1), 
  (1584980460,17149541493202,0), (1588831319,77969551802201,0), (1592136000,50785207857502,1), (1595513700,55442064687127,1), (1598492999,109004980901876,1), (1602065099,75630551438501,0), 
  (1621456499,92627125658126,0), (1625028599,59252696194751,0), (1625179259,40515736553351,0), (1630408500,38228852170627,1), (1643141819,121305876709076,1), (1643494860,88751098269952,0), 
  (1652169960,70771852735702,1), (1666458360,55995387782452,1), (1671106259,7760026065851,0), (1674051419,56423573348201,1), (1674746280,42563004593227,1), (1681767360,76194742583077,1), 
  (1686031200,115823490792127,1), (1690055280,62762359393852,1), (1694069759,117491656198976,0), (1701340200,9913360215877,1), (1701680400,105644957051752,0), (1713018780,30006648906352,1), 
  (1717985700,90927417715252,1), (1729917000,106469915686252,0), (1745724960,40078538834452,1), (1749031499,71699866180001,0), (1751678460,12903430874452,0), (1756175699,4951007253251,1), 
  (1766415719,94238221344326,0), (1768189500,93913559999377,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 36412528038364, [
  (9049320,114846683387914,0), (13734360,18643334996764,0), (28844219,71083869700082,1), (32012820,31319621644789,1), (36766019,28385327939207,0), (39220319,52680013103957,0), 
  (45185159,3095955255632,0), (47457900,124416203548114,0), (52669559,122132633516132,1), (60324059,3120218744882,1), (77939820,116484468912289,0), (88646400,14632580223739,1), 
  (105389219,15945090379457,0), (111609900,57215003857489,1), (113311019,99356033995457,1), (116348400,126053989072489,0), (116967359,55638541226507,1), (120965519,106453104601082,1), 
  (121730159,74066661311882,1), (123866820,75539830802914,0), (134573400,99797427491239,1), (137781000,39688099087114,0), (146830320,118122254436664,1), (157536900,16270365748114,0), 
  (166636559,31629818613632,0), (181934219,86915796435707,0), (189588719,94012867041332,1), (190620659,11830811385632,0), (197510519,51314325280457,0), (198275159,18927881991257,0), 
  (199964819,75609010445207,0), (203463900,101435213015614,1), (205929659,26024952596882,0), (206671500,41325884611489,0), (208202400,44164712853739,0), (226427400,17908151272489,1), 
  (242902800,24438496093489,1), (247383839,44309455933982,1), (249390900,60490574906239,1), (254129400,3220074744364,0), (258479219,31777017115082,0), (266401019,115187960731082,0), 
  (273895020,101526027789664,0), (274055519,122285031336707,1), (275562000,42963670135864,1), (276509819,20470231124582,0), (281710019,3272616565457,0), (282474659,96995658653132,1), 
  (290129159,104092729258757,0), (295317900,19545936796864,0), (295837920,100179404136289,0), (298525500,85546093769614,1), (300056400,88384922011864,0), (327381059,54558815954882,1), 
  (334756800,68658705251614,1), (335024219,102747723171332,1), (341764920,59234766026914,1), (342678719,109844793776957,1), (342785520,103163813314039,0), (344452500,44601455660239,1), 
  (350333219,116941864382582,1), (350600519,67146252016082,0), (354256859,23428759247132,0), (358255019,74243322621707,1), (365749020,19636751570914,1), (366674159,48953949938132,0), 
  (367416000,87183879293989,0), (374158559,41881142821757,1), (380683800,27714067142239,0), (390379500,3656817550864,0), (396271559,118432451405507,1), (411580559,6517107239882,1), 
  (411676020,104801598838414,1), (419223719,54706014456332,1), (426878219,61803085061957,1), (427145519,12007472695457,1), (434532719,68900155667582,1), (434800019,19104543301082,0), 
  (437254319,43399228465832,1), (442454519,26201613906707,1), (443219159,119924655994382,0), (449574300,29351852666614,1), (457603020,63856960729039,1), (472537800,71934276300364,0), 
  (472816559,63293672084882,1), (479545920,62510337075664,0), (495768719,125676720512582,0), (503423219,6664305741332,0), (509036519,95941814436707,0), (512109659,57688806068132,0), 
  (516287520,4532729512789,1), (518931360,72690257301139,0), (519764159,64785876673757,0), (525472920,21565698966289,0), (526493520,65494746253414,1), (541428300,73572061824739,1), 
  (548436420,64148122600039,0), (562214520,89697576780289,0), (564391800,116154485458489,0), (564670559,22349033975507,0), (564858360,31745619191764,0), (568872839,90167450616482,0), 
  (579968219,77635011797582,1), (582689819,52134084595832,1), (583891859,110231392039007,1), (587355300,32627423715364,1), (587821860,74328042825514,0), (587890019,34936470036707,0), 
  (590344319,59231155201457,1), (591546359,117328462644632,0), (594363420,23203484490664,1), (596309159,9647097353132,1), (597998819,66328225807082,1), (617326920,65785908124414,1), 
  (633561059,86222669426132,1), (637763339,27931600690232,1), (640290420,108368331758164,1), (654068520,7808300561539,1), (659234819,123104790652082,1), (664167719,29593303082582,0), 
  (666889319,4092375880832,1), (668091359,62189683324007,1), (672089519,113004246698582,0), (674543819,11189446486457,0), (675745859,69286753929632,0), (679209300,76847632873489,0), 
  (679675860,118548251983639,1), (682198319,18286517092082,1), (686217420,67423693648789,0), (714308339,98902306746482,1), (721962839,105999377352107,0), (725602860,77603613874264,1), 
  (729617339,113096447957732,0), (744636359,7050904003382,0), (746326019,63732032457332,1), (748566360,120186037508014,0), (748634519,57865467377957,0), (752290859,14147974609007,1), 
  (759945359,21245045214632,1), (790853339,43763527425857,1), (798507839,50860598031482,0), (801960059,116248737373007,0), (819979319,19924302616457,1), (821181359,78021610059632,1), 
  (827633819,27021373222082,1), (828835859,85118680665257,1), (830525519,15690323742332,0), (835288319,34118443827707,1), (835735320,8390624303539,1), (836490359,92215751270882,0), 
  (860740020,12721657134664,1), (870850559,54012887446757,0), (874143900,17960144463739,0), (881662320,93555471571039,0), (893802719,116395935874457,1), (899416019,79563959192957,1), 
  (904178819,97992079278332,1), (907070519,86661029798582,0), (911833319,105089149883957,1), (915332400,34286006516239,1), (920070900,103124991731239,0), (950552820,95193257095414,0), 
  (952594020,56941866292789,1), (955050059,5971178731757,0), (961259400,119450853783739,1), (975961019,24425179872332,1), (980723819,42853299957707,1), (981925859,100950607400882,0), 
  (991270019,38619321083582,1), (996479820,54248618986039,0), (1007186400,78506215674364,1), (1010394000,18396887270239,0), (1011924900,21235715512489,1), (1019443320,96831042619789,0), 
  (1030149900,121088639308114,1), (1031595059,76941884788007,0), (1034888400,63818139146239,1), (1042406820,13303980876664,1), (1043451839,25747886657732,1), (1052506019,95395885928582,1), 
  (1056321000,103561734537739,1), (1060160519,102492956534207,0), (1064923319,120921076619582,1), (1066125359,52908898685882,1), (1067815019,109590027139832,0), (1099040400,122726424832489,0), 
  (1100581020,121179454082164,0), (1102248000,62617096428364,0), (1103778900,65455924670614,1), (1116645059,99749564683007,0), (1119996839,96718592713982,0), (1122003900,39199363089364,1), 
  (1125211500,105199520062114,0), (1142670359,123879604742132,1), (1148175000,21672458318989,0), (1167930900,124364210356864,0), (1171138500,64254881952739,1), (1180187820,16579551925414,1), 
  (1192435020,39290177863414,1), (1213250519,118324883269832,1), (1217065500,23310243843364,0), (1220905019,125421953875457,1), (1253296800,6422855325364,1), (1259784900,42474934138114,1), 
  (1262992500,108475091110864,1), (1299223800,91587702592864,1), (1306231920,82163763368164,1), (1307252520,126092810655289,1), (1308919500,67530453001489,1), (1320010020,107713217548414,1), 
  (1352158920,41219125258789,0), (1354846500,26585814892114,0), (1368114300,93225488117239,1), (1376143020,1621110802789,0), (1391077800,9698426374114,0), (1391544360,51399045484264,0), 
  (1398085920,274487149414,1), (1414041300,52280850007864,0), (1415340659,12376739893757,1), (1437004800,94863273641614,1), (1438134059,19498073988632,0), (1445033520,3258896327164,0), 
  (1466976420,1912272673789,0), (1480754520,27461726854039,0), (1482931800,53918635532239,1), (1489939920,44494696307539,1), (1490960520,88423743594664,1), (1491121019,115733889239207,0), 
  (1514679059,90468780044882,1), (1526681520,112626574121539,1), (1549645020,29099512378414,0), (1572608520,71681936012164,1), (1576085159,35305737235007,1), (1583569559,28232930118632,0), 
  (1591224059,35330000724257,1), (1593530820,26406265071664,0), (1597749300,14611782947239,1), (1598878559,42427071329882,1), (1604757420,5187843722539,1), (1636289219,48154872358832,1), 
  (1639457820,111571112339164,0), (1641499020,73319721536539,1), (1643676300,99776630214739,1), (1651865519,12553401203582,0), (1652630159,106276443291257,1), (1675423559,113397777386132,1), 
  (1677866400,121140632499364,1), (1685384820,70626474229789,1), (1690069860,100532611215514,1), (1697536559,63839600593007,1), (1710389520,74957507060914,1), (1719054900,11357009174989,1), 
  (1720488719,113163643832,1), (1723793400,80195994389989,1), (1729175159,51137663970632,0), (1731311820,29681836120414,0), (1735996860,59587973106139,1), (1736659559,44064856854257,0), 
  (1759623059,65356068671132,1), (1768189500,36412528038364,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 96056096276942, [
  (21189719,83879101701796,0), (23814000,72277876811942,0), (34587000,121573199138192,0), (37893539,105325599849871,0), (39123000,2944956280067,0), (40445039,68020485127996,1), 
  (45927000,14166820058192,1), (57550500,80628561028817,0), (69862500,118950431490692,0), (91570500,10628394542567,0), (91854000,58387029216317,1), (100359000,103941730283192,0), 
  (106879500,67404959387567,1), (109335539,69658270652371,1), (115668000,34608809751317,0), (122188500,124181524232567,0), (124740000,49571294788817,0), (129747539,23436323631121,0), 
  (132299039,112240694286121,1), (134095500,112292414500067,0), (168115500,42292248013817,0), (178226039,71296056176746,0), (185976000,24458583415067,0), (204853979,108823355135896,1), 
  (224153039,30351418067371,0), (227083500,13438915380692,0), (250780979,67878717026521,0), (255271619,113198062247671,1), (277384500,19834077904442,1), (292693500,76610642749442,1), 
  (293043539,31989203591746,0), (294840000,77898918488192,1), (296707979,26934078917146,0), (301198619,72253424138296,0), (336798000,84045669098192,1), (344209619,1880639781421,0), 
  (345303000,3490884788192,0), (347125619,31308786028921,1), (352107000,14712748566317,1), (367416000,71489313411317,1), (370089119,73891209662671,1), (379039500,11841569005067,0), 
  (382725000,2156392879442,0), (390136619,87045487048921,0), (394348500,68618133850067,0), (413059500,67950887895692,0), (424966500,56061778163192,0), (434532719,93705814848046,0), 
  (438979619,75528995187046,0), (446229000,106893788141942,1), (461943119,118111418820796,1), (481990619,5156210830171,1), (483385439,124323911932621,1), (492156000,25004511923192,0), 
  (497163539,74207674886746,0), (507465000,81781076768192,0), (507870119,77166780711421,0), (509036519,88938039210421,0), (529312439,83379273823246,1), (550881119,6793996354546,1), 
  (554963519,47993401101046,1), (567405000,72546508300067,1), (568255500,89712926944442,0), (572313719,96981385896796,1), (575239439,42434635713871,0), (599724119,121386989869546,0), 
  (602285339,106978717246,0), (613332000,116766717458192,1), (623854019,49631186625421,0), (628641000,47433796926317,1), (641204219,98619171421171,1), (642735119,51014205512671,0), 
  (644129939,44072421238246,1), (646817519,92213610259171,1), (648212339,85271825984746,1), (657908039,120065669569246,0), (658287000,15258677074442,1), (667093439,86654844871996,0), 
  (669781019,8686548516046,1), (688662119,10069567403296,1), (688905000,2702321387567,0), (692744519,51268972149796,0), (700528500,69164062358192,0), (703835039,79121031459871,0), 
  (704214000,59478886232567,1), (710094719,100256956945546,1), (715837500,125940627203192,0), (717102839,86909611509121,1), (719523000,116255451077567,1), (726798539,121703455093621,1), 
  (731146500,56607706671317,1), (733058219,16729895202421,1), (734589119,95234414670796,0), (738671519,10324334040421,1), (749762039,38176393350496,0), (752409000,107439716650067,1), 
  (763029839,45964973399746,1), (777073500,100827915829442,0), (778985219,101894742469921,0), (781910939,47347992286996,0), (785993339,88547397033496,0), (792382500,31494995297567,0), 
  (801904979,80981001221521,0), (801948719,18367680726796,0), (808956839,5020335290371,0), (818652539,39814178874871,1), (824912219,60950104360546,1), (827536500,26419882129442,0), 
  (838309500,75715204455692,0), (847831979,40036363112146,1), (853489019,97126966832296,0), (853618500,6382283923817,1), (858154500,13863526442567,1), (867131039,87673911420496,0), 
  (870795479,82618786745896,1), (873463500,70640091287567,0), (887543039,41451964399246,0), (888894000,3759516276317,1), (889744500,20925934920692,1), (895293000,90879885236942,1), 
  (899416019,56182328722921,1), (904081500,58083735600692,1), (904203000,60536081121317,1), (910602000,21546964705067,1), (919512000,117312645966317,1), (920362500,8369579233817,0), 
  (925911000,78323529550067,0), (935671500,65146144078817,0), (941220000,8990609018192,1), (946737839,8295906339121,0), (950130000,104756290279442,1), (956529000,65767173863192,0), 
  (958985039,5784635201746,0), (962649479,729510527146,0), (964467000,15804605582567,1), (979776000,72581170427567,0), (995085000,3248249895692,0), (1008576479,85894357794646,1), 
  (1010394000,60024814740692,0), (1025703000,116801379585692,0), (1030806000,93690406075067,0), (1031539979,2367296051521,0), (1041012000,47468459053817,1), (1046115000,24357485543192,0), 
  (1058994119,90269064906421,1), (1073802539,92587267993621,0), (1076733000,11801129856317,0), (1083253500,101373844337567,0), (1113871500,88817488650692,0), (1129180500,19484568118817,1), 
  (1142693039,94225053517996,0), (1144489500,76261132963817,1), (1164334500,14409454950692,0), (1175107500,63704777276942,0), (1179643500,71186019795692,1), (1196775119,93544635955171,0), 
  (1210261500,58629664108817,0), (1210383000,61082009629442,0), (1211583539,95862839042371,0), (1219738619,10017574212046,1), (1225570500,115406228953817,0), (1225692000,117858574474442,0), 
  (1232091000,78869458058192,0), (1240879500,46073308421942,0), (1241001000,48525653942567,1), (1241180939,16230067323871,0), (1242702119,52599997845796,1), (1247400000,9536537526317,1), 
  (1256310000,105302218787567,1), (1257160500,122468637431942,1), (1257510539,54918200932996,1), (1265665619,95182421479546,1), (1266832019,106953679978546,1), (1271619000,35969298255692,1), 
  (1272469500,53135716900067,1), (1280569500,48479437772567,1), (1287107939,101394914591371,0), (1287778500,109912281745067,0), (1293327000,53756746684442,1), (1301265000,3794178403817,1), 
  (1308676619,24809637122671,1), (1311187500,35923082085692,1), (1311592619,54237783370171,0), (1326496500,92699646930692,0), (1334556119,96820207003921,1), (1343506500,57699563687567,0), 
  (1352295000,24903414051317,0), (1354603619,109974484390171,0), (1357519619,13293145260796,1), (1358686019,25064403759796,0), (1360080839,18122619485371,0), (1367604000,81679978896317,1), 
  (1398222000,69123623209442,1), (1403446619,98457992528296,0), (1404613019,110229251027296,1), (1406007839,103287466752871,1), (1424888939,104670485640121,0), (1428840000,56567267522567,1), 
  (1444926719,75690174079921,0), (1446457619,28085208171421,0), (1450669500,76807061471942,0), (1451934839,62342828643496,1), (1461630539,97136672227996,0), (1465978500,7474140940067,1), 
  (1469421119,70667631805171,0), (1470815939,63725847530746,0), (1473503519,111867036551671,1), (1481287500,64250705785067,0), (1485823500,71731948303817,0), (1490853719,34745535970546,0), 
  (1493779439,106308271164496,0), (1496467019,28339974808546,0), (1496596500,121027270630067,0), (1497861839,21398190534121,1), (1507557539,56192034118621,0), (1516441500,59175592616942,1), 
  (1516563000,61627938137567,0), (1531750500,115952157461942,1), (1532722500,9461436250067,0), (1536780719,119910383238046,1), (1538311619,72305417329546,0), (1539706439,65363633055121,0), 
  (1543788839,106563037801621,0), (1547181000,49071582450692,1), (1553580000,10082466034442,0), (1556131500,61581721967567,1), (1559744219,36383321494921,0), (1562368500,103395801775067,1), 
  (1562490000,105848147295692,1), (1562669939,107946056688871,0), (1565357519,29977760332921,1), (1566752339,23035976058496,0), (1568889000,66859030879442,1), (1582707719,78965745128671,1), 
  (1584198000,123635595724442,1), (1585633439,24418994945746,0), (1586749500,49025366280692,0), (1588321019,72560183966671,1), (1593108000,93291791608817,1), (1599411539,100412243276746,1), 
  (1605671219,121548168762421,1), (1611284519,115142607600421,0), (1612679339,108200823325996,1), (1631560439,109583842213246,0), (1647985500,23912654906942,1), (1651598219,80603530653046,0), 
  (1658606339,67256185216621,0), (1674517979,59689789404646,1), (1681569839,109838608850371,1), (1689093000,12892986872567,1), (1697525219,39658892543671,0), (1703138519,33253331381671,0), 
  (1719711000,336631185692,1), (1735020000,57113196030692,1), (1743452219,124823739811171,1), (1750329000,113889760875692,1), (1756849500,77352989980067,0), (1768189500,96056096276942,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 15707479138058, [
  (70200,185269214981558,1), (2096280,157362697617833,0), (2665199,223032421912654,0), (5103000,28081858655558,1), (5991599,105315407873029,1), (7692599,107377804459279,0), 
  (9512759,112054970728054,1), (13608000,48705824518058,1), (15704280,190361042997833,0), (19580400,163764638513183,0), (20017919,65505042953704,1), (21376199,7511978649529,1), 
  (24702599,128001770321779,0), (30223919,77879422471204,0), (35174160,17717933884358,0), (36534960,116300490707108,1), (37027919,86129008816204,1), (38386199,28135944512029,1), 
  (39900719,190188374351329,0), (41601719,192250770937579,1), (41712599,148625736184279,0), (45233759,155365299039304,0), (46322280,26400514390958,1), (48177360,165706346706608,1), 
  (52261319,221055576592204,0), (53280360,178080726224108,0), (57287160,71340245126858,0), (58611719,212874736800079,0), (59402999,74791938396529,0), (60725999,182265716057779,1), 
  (61306319,46750328600329,0), (62243759,175989264901804,1), (63007200,99679756652183,1), (67152960,190546767812108,1), (70290360,219328657949108,1), (72748919,129439337127454,0), 
  (74107199,71446272823279,1), (74617200,180767952590933,0), (75621719,233498702662579,0), (75657960,211170733674608,1), (79253759,196613230764304,1), (80017200,140927688377183,1), 
  (82517400,78175180183808,0), (83122200,201391918453433,1), (85120200,153302067894683,0), (87982319,26159099191579,0), (89642999,217326458024029,1), (90153000,234321517280558,0), 
  (91022400,98799146046308,0), (91627200,222015884315933,1), (93625200,173926033757183,0), (95123999,118102266707779,0), (96125400,111173525563808,0), (96446999,225576044369029,1), 
  (98658000,16738677431183,0), (100794960,166256319129608,1), (103761000,29113056948683,0), (104630400,131797491426308,1), (107233319,102435036429079,1), (111342719,38602225261954,0), 
  (111719160,203333626646858,1), (112266000,49737022811183,1), (113154599,235246392806779,1), (113740200,37431389846558,1), (114362280,191392241290958,0), (115157999,10055601105904,1), 
  (117764280,199641827635958,0), (120771000,70360988673683,1), (121548719,50976604779454,1), (122002319,67407030916579,1), (122867280,212016207153458,1), (123360599,9413966612404,1), 
  (124243319,123059002291579,0), (126743400,185419802668808,1), (126838199,135380566997029,0), (128729160,6374752659983,0), (133227360,133739199619733,1), (133685759,24403115812429,0), 
  (133832160,18749132177483,1), (137044199,147754946514529,0), (137386919,207810407404954,1), (141732360,154363165482233,0), (142337160,39373098039983,0), (142954319,145745364740329,0), 
  (147854999,182036560881529,0), (152202960,158579620725233,0), (154396919,228434373267454,0), (155340360,187361510862233,0), (157269719,94286933090704,0), (157305960,170954000242733,1), 
  (158060999,194410940399029,0), (159964319,166369330602829,1), (160707960,179203586587733,0), (163731960,80666860800233,1), (164864999,202660526744029,0), (165810960,191577966105233,1), 
  (167888999,73989895279654,1), (170170200,121334920807808,1), (171406919,10851533418079,0), (172670400,58582412614433,0), (172765199,191065274825779,0), (176974319,186993296465329,1), 
  (178675200,141958886670308,0), (178675319,189055693051579,0), (181175400,79206378476933,0), (181780200,202423116746558,0), (183708000,222978336056183,1), (185182200,210672703091558,1), 
  (185844960,134289172042733,0), (187180200,162582852532808,1), (188416919,31475499280579,1), (189680400,99830344339433,0), (190117919,33537895866829,1), (190285200,223047082609058,0), 
  (192990719,137597261401954,1), (194309280,147050714686583,1), (194783400,112204723856933,1), (194802599,96034623234904,0), (195685319,209679658914079,0), (196805999,109050637245904,1), 
  (197316000,17769875724308,0), (198790200,5464242759683,0), (199794719,145846847746954,0), (200788200,195581197912808,1), (202854960,175537103767733,1), (205891319,222054038431579,0), 
  (207127919,54161861729329,1), (208486199,234375603137029,0), (209293200,216205163775308,0), (210000719,158221227264454,1), (211793400,153452655581933,1), (211812599,116658589097404,1), 
  (212695319,230303624776579,0), (216422280,200673025929083,1), (218882160,224988790802483,1), (224137919,74785827591829,1), (224927280,221296991791583,0), (224967960,229159415010233,0), 
  (225496199,16792763287654,1), (227387160,7405950953108,1), (227934000,92016152829308,0), (228711719,180907589713204,1), (229502999,42824791309654,0), (230523599,139344951546154,0), 
  (230825999,150298568970904,1), (231885360,134770397912858,0), (235892160,28029916815608,0), (236306999,51074377654654,0), (239371319,209712395367829,1), (240995160,40404296333108,0), 
  (241612319,27157561030954,1), (242506199,37416729150154,1), (244207199,39479125736404,1), (245721719,201531555575704,1), (247533599,159968917408654,1), (248416319,35407147375954,1), 
  (248895360,176018329637858,1), (249353759,164646083677429,1), (249536999,172984931419654,0), (250860960,159610819018358,0), (253054919,109846569558079,0), (254262960,167860405363358,1), 
  (257739599,172343296926154,0), (259858919,118096155903079,0), (262503360,209016675017858,0), (262731719,222155521438204,0), (263725200,109991739583433,0), (264543599,180592883271154,1), 
  (265223999,86135119620904,1), (266225400,47239231390058,1), (267870960,200858750743358,0), (270894960,102322024955858,1), (271008360,229640640880358,1), (271423199,72477471116404,1), 
  (274730400,67863197252558,1), (275092319,14815917967204,0), (277333200,142990084963433,1), (279833400,80237576770058,0), (281442719,6635078175079,0), (282233999,106759085483404,0), 
  (284137319,78717475687204,1), (285074759,207956411988679,0), (285838200,163614050825933,1), (287904960,143569956680858,1), (288338400,100861542632558,0), (288775919,153156897869329,1), 
  (289983960,16274256273983,1), (290871000,6426694499933,0), (292102319,35439883829704,1), (292345200,232327867247183,1), (293007960,155944336198358,1), (294343200,184238016688433,0), 
  (294343319,91091855204704,0), (296409960,164193922543358,1), (296938199,103413419910154,0), (298452719,27259044037579,1), (299243999,127383051345904,0), (299376000,27050660362433,0), 
  (300264599,223903211582404,1), (300944999,129445447932154,1), (302084759,228580377851179,0), (304479000,39425039879933,1), (307144199,115787799427654,0), (310017960,197192267923358,1), 
  (310813319,58126246278454,1), (312437160,213645609578108,0), (312984000,60049005742433,1), (313948199,124037385772654,1), (315080280,201704224222208,0), (316456200,237860327930933,1), 
  (317163719,49945406486329,0), (321489000,80672971604933,0), (324496919,196467226180579,1), (325440360,123427216688483,0), (326045160,8437149246233,1), (327369719,62319786003829,0), 
  (327823319,78750212140954,1), (329447160,16686735591233,1), (330064319,134402183515954,0), (331001759,25434314105554,1), (333945360,144051182550983,1), (334550160,29061115108733,1), 
  (335985599,29006734181779,0), (341506919,217091192043079,1), (342450360,164675148413483,0), (344833319,99374178003454,0), (347553360,177049527930983,0), (348194999,54397127710279,0), 
  (351974999,191317345519654,0), (354998999,62646714055279,1), (356058360,197673493793483,0), (356516759,56370262899304,1), (358516919,237715157905579,0), (359875199,179722093601404,1), 
  (361425960,189515569518983,1), (363544319,122060540452204,1), (364449960,90978843731483,0), (365168160,103307392213733,0), (365785319,177712511827204,0), (367416000,192042387262433,1), 
  (368890200,179736754297808,1), (372954960,111602809593983,1), (373388400,68894395545683,0), (373750319,134434919969704,1), (377395200,200360720160308,0), (378171360,13088999324108,1), 
  (379393200,152270869601558,0), (380100719,126254080177579,1), (380554319,142684506314704,1), (381912599,84691442010529,0), (382498200,212735099677808,0), (382795319,198336477689704,0), 
  (383915999,97707456021529,1), (384496200,164645249119058,0), (386996400,101892740925683,1), (387433919,34569094159954,0), (389529000,7457892793058,0), (390398400,110142327270683,1), 
  (390719999,105957042366529,1), (392931000,15707479138058,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 20324071952531, [
  (38880119,1500589199489053,1), (40399679,1947703030077478,0), (55708679,852570442778728,0), (63458640,1263564232765181,1), (91854000,1885761784215656,0), (161352119,1314973506726553,1), 
  (179881679,783480157139353,0), (183708000,1607338245071906,0), (186951240,1460935586069306,1), (222746879,2004831415516603,0), (239416679,574146903634978,1), (241117679,690672310758103,0), 
  (246547919,2128471108768678,1), (283982879,1912023569135353,0), (300652679,481339057253728,0), (307783919,2035663262387428,1), (318125999,343013136120328,0), (319107600,577583629557281,1), 
  (345218879,1819215722754103,0), (363589679,505056617995603,1), (369019919,1942855416006178,0), (375347520,630345626795231,0), (379361999,250205289739078,0), (380343600,391967936794781,1), 
  (406454879,1726407876372853,1), (410961600,299160090413531,0), (411301800,1917935170961156,1), (430255919,1850047569624928,0), (434532719,2020519378882678,1), (441919800,1825127324579906,0), 
  (472197600,113544397651031,1), (491491919,1757239723243678,0), (501370679,1368169589341228,0), (503155800,1639511631817406,1), (505718640,399420063126431,0), (553346640,1922499942072056,1), 
  (566954640,213804370363931,0), (589663919,213241250351803,1), (600634440,1826804740470056,0), (618240719,1742095839738928,0), (631252440,1733996894088806,1), (673596000,122412702971906,1), 
  (675818640,1551268556547056,1), (700850999,834894721940953,1), (704214000,29604856590656,0), (712135919,27625557589303,1), (712975079,1714445976172603,0), (719425800,1664555018936156,0), 
  (723106440,1455573354945056,1), (734832000,2080658261616281,1), (753724440,1362765508563806,1), (756021719,461347559677678,0), (758403119,1482027630212803,1), (762086999,742086875559703,0), 
  (765450000,1987850415235031,0), (773371919,2078678962614928,1), (774211079,1621638129791353,0), (801948719,1463672300595178,1), (811279800,1386131479792406,1), (817257719,368539713296428,1), 
  (823322999,649279029178453,1), (834607919,1985871116233678,0), (835447079,1528830283410103,0), (841897800,1293323633411156,0), (878493719,275731866915178,1), (880875119,1296411937450303,1), 
  (939729719,182924020533928,0), (942111119,1203604091069053,1), (958939679,555585334358728,1), (992703600,679672260576656,1), (1000965719,90116174152678,0), (1018325520,825242104195856,1), 
  (1023321600,586864414195406,1), (1026224640,965547926052056,0), (1054279800,2112831648361781,1), (1062201719,2141169579178303,0), (1064583119,1017988398306553,1), (1064741879,1800654153477853,0), 
  (1079561520,639626411433356,1), (1079892119,2066717062414678,1), (1081411679,369969641596228,1), (1084557600,401248721432906,1), (1084897800,2020023801980531,0), (1110179520,546818565052106,0), 
  (1115175600,308440875051656,0), (1125977879,1707846307096603,1), (1141128119,1973909216033428,0), (1145793600,215633028670406,1), (1146133800,1834408109218031,1), (1151418240,681349676466806,0), 
  (1182036240,588541830085556,1), (1196324640,2117396419472681,1), (1207369800,1648792416455531,0), (1211014919,1738678153967428,1), (1212654240,495733983704306,1), (1243272240,402926137323056,0), 
  (1273890240,310118290941806,1), (1274230440,1928893371489431,0), (1280428679,1140274766560603,0), (1288178640,1838972880328931,1), (1304848440,1836085525108181,1), (1309685879,1429422767952853,1), 
  (1316574000,317309180372531,0), (1318796640,1746165033947681,1), (1326355679,2142599507478103,1), (1335466440,1743277678726931,0), (1362403800,1859451496336781,1), (1370921879,1336614921571603,1), 
  (1377810000,131693487610031,0), (1386072119,1602677830508428,0), (1393021800,1766643649955531,0), (1394722919,1460254614823678,0), (1396702440,1557661985964431,1), (1408428000,38885641228781,0), 
  (1423639800,1673835803574281,1), (1439046000,2089939046254406,0), (1447308119,1509869984127178,0), (1447466879,148674487891603,0), (1455958919,1367446768442428,0), (1465837679,978376634539978,0), 
  (1471267919,272314181143678,0), (1481609999,723525306283453,0), (1484875800,1488220110811781,0), (1492894919,2060117393338678,0), (1527073679,885568788158728,1), (1554130919,1967309546957428,1), 
  (1588309679,792760941777478,1), (1593739919,86698488381178,0), (1616206079,1417460867752603,0), (1631174879,2014112200154728,1), (1635681600,874568737977281,1), (1654975919,2137751893406803,0), 
  (1676602919,1781693854194928,1), (1677442079,1324653021371353,1), (1696917600,688953045214781,1), (1727535600,596145198833531,1), (1727875800,71059027974281,1), (1738678079,1231845174990103,0), 
  (1753157520,741715042452731,0), (1772017679,514337402633728,0), (1777447919,1952136200644303,0), (1781724719,2122608009902053,0), (1783775520,648907196071481,1), (1788771600,410529506071031,1), 
  (1789111800,2029304586618656,1), (1799914079,1139037328608853,0), (1803098999,1308214738485328,1), (1808684640,261239491847681,0), (1814383919,500945574133678,0), (1814393520,556099349690231,1), 
  (1819729800,1936496740237406,0), (1825014240,783438307486181,0), (1842960719,2029800163520803,1), (1850347800,1843688893856156,1), (1855632240,690630461104931,0), (1861150079,1046229482227603,1), 
  (1904196719,1936992317139553,1), (1928934000,605013504154406,1), (1937695079,2002150299954478,1), (1947486240,412206921961181,0), (1947826440,2030982002508806,1), (1959552000,512205657773156,0), 
  (1965432719,1844184470758303,0), (1978444440,1938174156127556,0), (1990170000,419397811391906,1), (1990691640,185962016449556,1), (1998931079,1909342453573228,1), (2005381800,2054347973737406,0), 
  (2009062440,1845366309746306,0), (2020788000,326589965010656,1), (2035999800,1961540127356156,0), (2039680440,1752558463365056,0), (2051406000,233782118629406,1), (2060167079,1816534607191978,0), 
  (2066617800,1868732280974906,0), (2082024000,140974272248156,1), (2097235800,1775924434593656,0), (2103213719,563436190697053,0), (2105595119,1584116261232178,0), (2127853800,1683116588212406,0), 
  (2143781640,1865784035950181,0), (2166831119,1491308414850928,0), (2243875079,1538111068048228,0), (2248041600,1162273061759156,0), (2278659600,1069465215377906,1), (2289303119,1305692722088428,0), 
  (2304281520,1215035058997106,0), (2306131679,657673965378103,0), (2340235800,358763351756156,1), (2350539119,1212884875707178,0), (2365848119,117752288408428,1), (2401131600,698233829852906,0), 
  (2411775119,1120077029325928,0), (2411933879,1902742784497228,0), (2430304679,588583679738728,1), (2431749600,605425983471656,0), (2467992240,978334784886806,0), (2473169879,1809934938115978,0), 
  (2496970919,1933574631368053,0), (2498610240,885526938505556,1), (2529228240,792719092124306,1), (2534405879,1717127091734728,0), (2551075679,286442579853103,1), (2558206919,1840766784986803,0), 
  (2560186440,174825074883806,1), (2602530000,707102135173781,0), (2617741800,198191046112406,1), (2619442919,1747958938605553,0), (2633669640,380858493850181,1), (2652040440,2040262787146931,0), 
  (2656877879,1531511398972228,1), (2664287640,288050647468931,0), (2672186879,436378811673478,0), (2678977800,12575353349906,0), (2709595800,2063628758375531,1), (2725523640,102434954706431,1), 
  (2736484679,124544447832478,0), (2741914919,1562343245843053,0), (2757223919,467210658544303,1), (2767565999,918421783684078,0), (2770831800,1878013065613031,0), (2778850919,111152619332428,1), 
  (2840086919,18344772951178,0), (2865005640,1347091294508306,1), (2890037999,732806090921578,0), (2891019600,1357169539159781,0), (2926241640,1161475601745806,0), (2951273999,639998244540328,0), 
  (2956859640,1068667755364556,1), (2962558919,1976590331595553,1), (2963398079,1519549498771978,0), (2996737679,802041726415603,1), (3024634079,1426741652390728,1), (3067680719,173643235895803,0), 
  (3080352240,1266039108668681,1), (3085030919,1790974638833053,1), (3110970240,1173231262287431,0), (3119209679,616426033653103,0), (3141588240,1080423415906181,1), (3172546440,462529398665681,0), 
  (3190152719,2131888794540178,0), (3208342079,1148318113246978,1), (3223651079,53185525948228,1), (3233442240,801999876762431,0), (3251388719,2039080948158928,1), (3260719800,393087523513031,0), 
  (3276647640,575754971250806,1), (3307265640,482947124869556,1), (3312624719,1946273101777678,0), (3329984520,249833456632106,1), (3337883640,390139278488306,0), (3360602520,157025610250856,1), 
  (3391551119,1779012738632803,0), (3393070679,82265317814353,1), (3416129640,1820411311052681,0), (3429737640,111715739344556,0), (3477365640,1634795618290181,0), (3514023119,1593397045870303,0), 
  (3515542679,2040510876458728,1), (3536379000,20324071952531,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (434532719,958621366490288,0), (439295519,1087108673813663,1), (439613039,809826327447638,1), (464107439,1164352300624013,1), (464787839,876441737183513,1), (491589119,1622801455687913,1), 
  (494725439,1071544454242763,0), (495405839,783633890802263,1), (500531519,901492981051163,1), (524520479,122325443327588,0), (526023839,690826044421013,0), (526386719,680197827346538,1), 
  (528065039,1970955605506388,1), (531149519,808685134669913,0), (555138479,29517596946338,1), (556641839,598018198039763,1), (583443119,1344377916544163,0), (586579439,793120915099013,1), 
  (587259839,505210351658513,1), (589301039,1785339912743888,0), (592385519,623069441907413,1), (592703039,345787095541388,1), (614061119,1251570070162913,0), (617197439,700313068717763,1), 
  (618240719,401774288202788,0), (619919039,1692532066362638,0), (1079189039,300414370643888,0), (1081593119,1569915714654788,1), (1082591039,1004722804848263,0), (1106262479,502837613490713,0), 
  (1108128719,1060709997509663,1), (1112211119,1477107868273538,1), (1112891519,1189197304833038,0), (1113209039,911914958467013,1), (1134567119,1817697933088538,0), (1137703439,1266440931643388,1), 
  (1138383839,978530368202888,1), (1138746719,967902151128413,0), (1140425039,114798677881388,0), (1143509519,1096389458451788,0), (1165185119,1724890086707288,1), (1168321439,1173633085262138,1), 
  (1169001839,885722521821638,0), (1169364719,875094304747163,1), (1173447119,1291492175511038,1), (1174445039,726299265704513,0), (1195803119,1632082240326038,1), (1198939439,1080825238880888,0), 
  (1199982719,782286458365913,0), (1204745519,910773765689288,0), (1235363519,817965919308038,0), (1257039119,1446466547563538,0), (1260175439,895209546118388,1), (1260855839,607298982677888,0), 
  (1262897039,1887428543763263,1), (1265981519,725158072926788,0), (1724571119,1764812192055413,1), (1725569039,1199619282248888,0), (1749240479,697734090891338,1), (1751106719,1255606474910288,0), 
  (1752785039,402503001663263,1), (1755189119,1672004345674163,0), (1755869519,1384093782233663,0), (1756187039,1106811435867638,0), (1777545119,2012594410489163,0), (1781361839,1173426845603513,0), 
  (1786805039,1014003589486388,0), (1808163119,1919786564107913,1), (1810476479,512118398128838,0), (1811299439,1368529562662763,1), (1811979839,1080618999222263,1), (1812342719,1069990782147788,0), 
  (1816425119,1486388652911663,1), (1817105519,1198478089471163,1), (1838781119,1826978717726663,0), (1841094479,419310551747588,0), (1841917439,1275721716281513,0), (1842597839,987811152841013,0), 
  (1842960719,977182935766538,0), (1847723519,1105670243089913,0), (1869399119,1734170871345413,1), (1872535439,1182913869900263,0), (1873578719,884375089385288,1), (1875257039,31271616138263,1), 
  (1877661119,1300772960149163,1), (1878659039,735580050342638,1), (1900017119,1641363024964163,0), (1903153439,1090106023519013,1), (1908959519,920054550327413,1), (2363466719,1543310798692163,0), 
  (2368229519,1671798106015538,0), (2389905119,156437482864163,1), (2393721839,1461131169385388,0), (2394084719,1450502952310913,1), (2395763039,597399479063888,1), (2398167119,1866900823074788,1), 
  (2398847519,1578990259634288,0), (2423659439,1656233886444638,1), (2424339839,1368323323004138,0), (2424702719,1357695105929663,1), (2451141119,2114683041508538,0), (2454957839,1275515476622888,0), 
  (2455320719,1264887259548413,1), (2459403119,1681285130312288,1), (2481759119,2021875195127288,0), (2484072479,614207029148213,1), (2485938719,1172079413167163,1), (2487617039,318975939920138,0), 
  (2490021119,1588477283931038,1), (2491019039,1023284374124513,1), (2514690479,521399182766963,1), (2515513439,1377810347300888,1), (2516556719,1079271566785913,0), (2518235039,226168093538888,1), 
  (2520639119,1495669437549788,1), (2521319519,1207758874109288,1), (2542995119,1836259502364788,1), (2545308479,428591336385713,0), (2546811839,997091937479138,1), (2551937519,1114951027728038,1), 
  (2552255039,837668681362013,1), (3008123039,885103802845763,1), (3010527119,10743895449788,1), (3011207519,1866694583416163,1), (3011525039,1589412237050138,0), (3032883119,351333960264788,0), 
  (3035196479,1087527045692588,1), (3036019439,1943938210226513,0), (3036699839,1656027646786013,1), (3037062719,1645399429711538,1), (3536379000,1,1)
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

private def list22_0 : List ℕ := [134115, 135585, 135683, 143243, 143453, 151725, 152693, 152903, 154485, 161889, 162353, 162465, 162983, 163935, 171339, 171803, 180075, 181043, 181253, 181883, 182835, 182933, 189525, 190493, 190815, 191333, 333083, 333825, 334133, 341439, 342015, 343275, 343485, 343583, 350175, 351143, 351353, 351465, 351983, 352935]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,0,95),(18,0,73),(8,0,54),(16,0,207),(19,0,62),(13,0,33),(3,0,99),(4,0,98),(9,0,209),(10,0,185),(20,0,77),(21,0,48),(11,0,58),(12,0,62),(17,0,81),(22,0,20),(23,0,29),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,94,45),(18,18,95),(8,55,102),(16,231,152),(19,111,175),(13,122,24),(3,17,120),(4,141,102),(9,39,239),(10,243,176),(20,37,128),(21,108,173),(11,67,134),(12,117,165),(17,110,203),(22,49,81),(23,18,53),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,34,1),(18,75,145),(8,113,178),(16,146,91),(19,255,58),(14,0,33),(5,0,81),(6,0,82),(9,205,134),(10,41,228),(20,210,259),(21,8,55),(11,166,228),(12,25,90),(17,201,39),(22,162,200),(23,166,195),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,42,13),(18,132,49),(8,38,121),(16,208,134),(19,7,75),(14,105,35),(5,54,64),(6,51,60),(9,50,251),(10,135,88),(20,51,139),(21,98,166),(11,28,123),(12,14,109),(17,79,180),(22,218,6),(23,39,78),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,40,55),(18,133,50),(8,189,29),(16,202,131),(19,246,51),(14,31,62),(5,20,31),(6,91,101),(9,216,166),(10,22,218),(20,236,49),(21,120,191),(11,72,174),(12,206,55),(17,140,245),(22,225,12),(23,90,129),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,15,72),(18,207,148),(8,78,204),(16,67,12),(19,209,28),(13,29,83),(3,145,74),(4,55,139),(9,5,230),(10,44,253),(20,252,80),(21,62,145),(11,110,240),(12,176,63),(17,54,160),(22,42,104),(23,48,94),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,23,55),(18,210,161),(8,58,184),(16,201,142),(19,87,161),(14,47,87),(5,12,72),(6,26,90),(9,8,237),(10,251,203),(20,57,150),(21,102,177),(11,59,195),(12,253,130),(17,185,37),(22,76,144),(23,41,86),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,19,95),(18,211,164),(8,213,87),(16,191,135),(19,66,138),(14,74,12),(5,88,38),(6,68,20),(9,186,140),(10,144,107),(20,241,66),(21,124,196),(11,107,245),(12,194,85),(17,249,94),(22,82,153),(23,91,134),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,57,13),(18,166,129),(8,91,232),(16,220,169),(19,9,81),(13,109,34),(3,47,140),(4,83,27),(9,232,207),(10,221,184),(20,55,148),(21,113,190),(11,132,9),(12,101,232),(17,59,173),(22,43,113),(23,24,66),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,32,72),(18,36,38),(8,100,25),(16,95,63),(19,171,249),(15,0,8),(3,7,9),(4,57,58),(9,203,172),(10,97,66),(20,92,179),(21,29,103),(11,249,161),(12,38,197),(17,35,152),(22,2,78),(23,250,17),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,111,25),(18,72,77),(8,230,143),(16,183,143),(19,143,219),(14,17,68),(5,40,45),(6,46,53),(9,143,106),(10,7,230),(20,248,81),(21,127,202),(11,135,49),(12,180,111),(17,92,202),(22,221,37),(23,95,138),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,58,105),(18,16,25),(8,59,231),(16,242,225),(19,238,55),(13,51,110),(3,121,126),(4,54,63),(9,151,123),(10,105,80),(20,22,120),(21,7,64),(11,87,3),(12,225,139),(17,48,162),(22,107,211),(23,5,40),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,103,36),(18,78,86),(8,175,95),(16,156,128),(19,80,160),(14,107,54),(5,47,51),(6,61,65),(9,78,40),(10,179,160),(20,43,142),(21,176,6),(11,14,197),(12,21,184),(17,5,111),(22,242,66),(23,224,254),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,40,55),(18,34,50),(8,101,36),(16,213,181),(19,89,169),(13,44,104),(3,131,3),(4,45,71),(9,206,179),(10,95,68),(20,69,159),(21,116,195),(11,163,80),(12,91,5),(17,168,30),(22,175,11),(23,26,68),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,10,110),(18,106,152),(8,122,83),(16,88,74),(19,252,70),(15,7,2),(3,98,20),(4,32,107),(9,157,144),(10,198,190),(20,101,191),(21,30,110),(11,11,233),(12,26,230),(17,147,15),(22,116,232),(23,252,23),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,93,65),(18,137,204),(8,249,208),(16,173,153),(19,224,45),(14,63,21),(5,105,50),(6,21,84),(9,94,82),(10,127,111),(20,256,93),(21,129,214),(11,168,120),(12,166,132),(17,191,56),(22,77,195),(23,96,146),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,71,82),(18,215,101),(8,130,123),(16,40,34),(19,195,22),(13,74,30),(3,118,106),(4,117,111),(9,163,160),(10,142,139),(20,12,123),(21,68,156),(11,200,188),(12,146,140),(17,122,250),(22,167,31),(23,59,112),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,78,65),(18,3,109),(8,106,103),(16,171,167),(19,67,154),(14,77,48),(5,99,93),(6,74,66),(9,169,168),(10,104,103),(20,86,184),(21,109,197),(11,146,138),(12,220,212),(17,2,125),(22,206,63),(23,49,102),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,74,105),(18,4,114),(8,14,12),(16,163,160),(19,41,133),(14,1,75),(5,65,61),(6,2,107),(9,46,44),(10,240,239),(20,1,112),(21,132,223),(11,194,192),(12,159,155),(17,44,171),(22,214,75),(23,97,156),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,66,1),(18,11,122),(8,221,220),(16,139,138),(19,241,68),(14,94,61),(5,67,66),(6,16,15),(9,250,249),(10,167,165),(20,65,164),(21,182,19),(11,69,68),(12,250,249),(17,204,74),(22,237,97),(23,227,259),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,111,25),(18,182,77),(8,148,151),(16,196,200),(19,251,76),(13,25,113),(3,19,28),(4,142,149),(9,116,117),(10,76,79),(20,84,183),(21,122,212),(11,221,226),(12,64,66),(17,131,7),(22,170,36),(23,31,77),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,51,95),(18,27,131),(8,223,227),(16,118,119),(19,136,218),(14,34,100),(5,3,6),(6,1,6),(9,245,247),(10,122,124),(20,231,68),(21,20,90),(11,43,52),(12,215,224),(17,215,91),(22,16,148),(23,181,217),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,19,23),(7,52,8),(18,79,8),(8,153,187),(16,29,46),(19,16,105),(13,2,99),(3,63,114),(4,92,146),(9,118,135),(10,6,16),(20,21,137),(21,70,167),(11,230,255),(12,136,162),(17,221,97),(22,33,181),(23,64,119),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,58,105),(18,83,25),(8,127,167),(16,161,179),(19,145,236),(14,27,104),(5,55,101),(6,52,97),(9,125,141),(10,207,226),(20,94,194),(21,112,206),(11,181,214),(12,209,245),(17,96,237),(22,61,223),(23,51,108),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,112,1),(18,33,187),(8,107,150),(16,232,238),(19,213,46),(13,94,61),(3,92,11),(4,116,38),(9,21,32),(10,194,202),(20,45,155),(21,11,86),(11,183,220),(12,183,228),(17,114,257),(22,240,123),(23,8,58),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,46,45),(18,89,39),(8,240,21),(16,132,148),(19,60,152),(14,38,8),(5,23,75),(6,102,43),(9,221,235),(10,28,42),(20,73,176),(21,184,22),(11,102,141),(12,239,29),(17,52,186),(22,94,259),(23,229,2),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,99,95),(18,135,199),(8,27,149),(16,31,251),(19,216,119),(14,9,14),(5,25,82),(6,103,47),(9,156,107),(10,15,222),(20,187,72),(21,226,114),(11,19,155),(12,80,195),(17,98,72),(22,194,120),(23,255,69),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,38,76),(18,96,140),(8,61,185),(16,93,39),(19,250,147),(13,15,23),(3,109,38),(4,10,90),(9,112,62),(10,33,242),(20,247,169),(21,141,36),(11,116,253),(12,185,74),(17,219,195),(22,108,46),(23,27,124),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,85,76),(18,146,209),(8,31,155),(16,4,234),(19,116,13),(14,53,60),(5,71,21),(6,93,40),(9,150,102),(10,220,181),(20,91,238),(21,42,203),(11,254,131),(12,50,164),(17,112,89),(22,235,169),(23,209,7),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,4,32),(7,6,62),(18,174,59),(8,233,131),(16,230,197),(19,127,32),(15,10,12),(3,71,58),(4,96,78),(9,222,201),(10,39,8),(20,216,133),(21,63,248),(11,18,186),(12,86,238),(17,254,234),(22,67,22),(23,22,122),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,37,95),(18,154,52),(8,173,86),(16,117,90),(19,196,100),(13,118,7),(3,41,30),(4,94,80),(9,192,152),(10,53,19),(20,172,61),(21,35,199),(11,127,31),(12,18,169),(17,13,253),(22,198,142),(23,42,142),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,17,1),(18,168,65),(8,80,247),(16,87,50),(19,69,230),(13,78,95),(3,52,50),(4,129,126),(9,66,31),(10,152,121),(20,254,185),(21,144,44),(11,149,61),(12,172,104),(17,66,51),(22,245,205),(23,30,126),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,14,45),(18,171,67),(8,235,144),(16,80,43),(19,44,206),(13,111,127),(3,54,53),(4,88,86),(9,223,208),(10,38,12),(20,203,113),(21,153,58),(11,199,109),(12,124,49),(17,128,108),(22,258,213),(23,70,179),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,66,1),(18,11,122),(8,53,220),(16,253,236),(19,193,98),(14,97,4),(5,28,26),(6,70,69),(9,108,76),(10,94,63),(20,98,246),(21,45,215),(11,24,206),(12,39,198),(17,212,199),(22,93,52),(23,212,12),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,67,30),(18,69,212),(8,242,177),(16,189,159),(19,73,239),(13,89,114),(3,95,139),(4,36,82),(9,226,212),(10,225,199),(20,160,47),(21,118,28),(11,209,140),(12,203,145),(17,218,206),(22,110,84),(23,107,199),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,73,13),(18,74,2),(8,217,158),(16,48,22),(19,203,114),(14,93,11),(5,83,13),(6,7,48),(9,231,217),(10,180,169),(20,207,125),(21,149,53),(11,157,95),(12,30,226),(17,95,82),(22,147,118),(23,98,194),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,70,55),(18,76,6),(8,108,65),(16,37,16),(19,182,91),(14,18,44),(5,46,89),(6,49,92),(9,132,111),(10,81,60),(20,149,33),(21,163,67),(11,208,147),(12,218,161),(17,151,145),(22,157,128),(23,152,231),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,16,25),(18,22,167),(8,199,140),(16,113,97),(19,18,183),(13,52,81),(3,125,37),(4,59,118),(9,147,126),(10,170,153),(20,181,75),(21,39,210),(11,160,101),(12,1,200),(17,109,100),(22,55,28),(23,45,153),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,63,65),(18,81,20),(8,69,16),(16,17,2),(19,120,29),(14,108,24),(5,48,96),(6,62,104),(9,69,45),(10,249,231),(20,199,100),(21,237,133),(11,78,29),(12,58,254),(17,49,43),(22,184,159),(23,257,81),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,107,86),(18,37,194),(8,1,209),(16,73,52),(19,124,35),(13,45,70),(3,138,65),(4,49,122),(9,196,182),(10,159,143),(20,206,124),(21,155,61),(11,229,182),(12,119,76),(17,232,220),(22,112,87),(23,73,182),(24,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [359625, 360593, 360803, 360915, 362175, 362483, 369075, 370043, 370365, 371835, 381285, 387975, 388943, 389153, 389783, 390735, 532275, 532583, 539889, 540465, 540983, 541725, 541935, 542033, 548625, 549803, 551483, 558075, 558789, 559043, 559253, 559365, 560625, 560835, 567525, 568239, 568493, 568703, 568815, 570285]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,47,72),(18,136,124),(8,7,244),(16,178,168),(19,156,63),(13,11,58),(3,35,2),(4,4,120),(9,200,194),(10,98,90),(20,165,64),(21,123,34),(11,236,216),(12,190,170),(17,63,60),(22,247,239),(23,111,204),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,54,55),(18,141,130),(8,238,225),(16,36,30),(19,26,197),(14,37,67),(5,37,19),(6,96,80),(9,204,199),(10,52,45),(20,211,138),(21,150,59),(11,185,171),(12,15,251),(17,197,194),(22,15,13),(23,101,198),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,51,95),(18,142,131),(8,129,114),(16,27,23),(19,2,177),(14,64,96),(5,2,95),(6,24,11),(9,87,83),(10,188,183),(20,154,48),(21,168,75),(11,235,219),(12,208,191),(17,8,6),(22,24,18),(23,155,233),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,108,65),(18,97,80),(8,218,206),(16,107,104),(19,97,8),(13,105,13),(3,69,48),(4,35,13),(9,99,96),(10,31,26),(20,188,88),(21,40,220),(11,187,175),(12,247,236),(17,211,208),(22,188,179),(23,50,157),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,91,86),(18,105,98),(8,111,104),(16,72,66),(19,226,139),(13,66,103),(3,79,68),(4,72,50),(9,241,240),(10,131,130),(20,8,202),(21,147,52),(11,212,207),(12,154,148),(17,26,25),(22,241,236),(23,34,133),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,27,86),(18,163,153),(8,89,82),(16,247,245),(19,95,5),(14,86,16),(5,49,42),(6,22,18),(9,18,16),(10,74,70),(20,118,10),(21,47,240),(11,83,76),(12,10,2),(17,169,167),(22,86,85),(23,216,20),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,28,110),(18,1,44),(8,24,48),(16,166,180),(19,232,148),(13,75,123),(3,123,15),(4,121,16),(9,153,162),(10,200,208),(20,171,78),(21,125,38),(11,257,21),(12,178,204),(17,172,174),(22,103,119),(23,115,208),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,37,95),(18,7,52),(8,5,30),(16,26,41),(19,106,23),(14,78,19),(5,103,24),(6,76,105),(9,159,171),(10,168,174),(20,217,146),(21,152,65),(11,213,241),(12,255,33),(17,47,50),(22,140,155),(23,106,202),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,89,105),(18,169,206),(8,239,11),(16,102,110),(19,178,93),(13,36,88),(3,10,61),(4,3,44),(9,54,67),(10,149,162),(20,195,103),(21,43,234),(11,218,247),(12,237,9),(17,58,62),(22,48,60),(23,55,163),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,70,55),(18,185,6),(8,40,71),(16,54,70),(19,27,201),(13,26,84),(3,24,82),(4,144,48),(9,109,120),(10,138,151),(20,215,145),(21,157,74),(11,20,56),(12,102,125),(17,177,184),(22,105,127),(23,82,186),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,51,95),(18,51,131),(8,60,124),(16,45,79),(19,109,30),(13,86,18),(3,110,89),(4,114,97),(9,64,91),(10,2,25),(20,220,157),(21,161,82),(11,50,128),(12,92,150),(17,31,41),(22,243,17),(23,85,190),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,31,29),(7,102,82),(18,151,70),(8,64,162),(16,151,199),(19,134,56),(13,62,4),(3,6,36),(4,61,95),(9,65,103),(10,187,214),(20,186,108),(21,131,49),(11,60,167),(12,158,12),(17,136,148),(22,98,156),(23,123,218),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,108,65),(18,157,80),(8,46,145),(16,13,60),(19,3,189),(14,72,29),(5,15,41),(6,31,57),(9,71,113),(10,148,178),(20,226,168),(21,154,78),(11,8,115),(12,235,94),(17,14,24),(22,135,199),(23,113,211),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,106,105),(18,159,82),(8,196,51),(16,7,53),(19,242,170),(14,103,59),(5,91,7),(6,72,100),(9,228,253),(10,34,77),(20,174,90),(21,179,101),(11,57,170),(12,167,37),(17,55,70),(22,146,208),(23,160,242),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,97,1),(18,165,91),(8,139,3),(16,252,25),(19,179,107),(14,80,41),(5,94,16),(6,86,3),(9,187,214),(10,204,247),(20,214,152),(21,245,151),(11,204,46),(12,6,120),(17,216,243),(22,172,230),(23,4,105),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,33,25),(18,118,54),(8,77,192),(16,32,85),(19,188,115),(13,10,91),(3,55,103),(4,89,137),(9,19,63),(10,119,161),(20,225,167),(21,164,94),(11,79,201),(12,78,174),(17,141,156),(22,100,164),(23,88,193),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,88,36),(18,173,208),(8,224,159),(16,216,193),(19,108,101),(13,80,60),(3,59,105),(4,132,33),(9,57,33),(10,210,193),(20,153,147),(21,187,181),(11,215,159),(12,211,153),(17,133,256),(22,190,25),(23,75,222),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,24,36),(18,17,60),(8,193,128),(16,124,112),(19,229,223),(14,99,85),(5,32,69),(6,71,108),(9,97,80),(10,158,137),(20,224,221),(21,83,76),(11,88,34),(12,70,13),(17,19,139),(22,40,143),(23,247,120),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,59,20),(18,46,113),(8,132,105),(16,86,76),(19,248,243),(15,1,19),(3,18,122),(4,64,21),(9,188,177),(10,217,209),(20,107,102),(21,119,115),(11,113,86),(12,106,84),(17,153,21),(22,137,7),(23,72,220),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,87,55),(18,26,102),(8,85,63),(16,237,233),(19,54,50),(13,53,48),(3,128,94),(4,62,23),(9,138,129),(10,232,224),(20,34,27),(21,77,71),(11,225,205),(12,45,19),(17,163,33),(22,8,115),(23,103,234),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,19,95),(18,84,164),(8,213,188),(16,144,135),(19,159,157),(14,109,101),(5,52,29),(6,63,37),(9,59,49),(10,67,61),(20,59,54),(21,17,14),(11,145,126),(12,95,69),(17,113,241),(22,125,253),(23,36,188),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,69,76),(18,40,120),(8,243,226),(16,209,204),(19,187,184),(13,6,126),(3,142,113),(4,106,74),(9,13,7),(10,87,83),(20,161,158),(21,192,188),(11,246,231),(12,199,181),(17,238,102),(22,50,176),(23,83,223),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,66,1),(18,43,122),(8,133,115),(16,203,195),(19,168,165),(13,46,38),(3,143,117),(4,51,28),(9,191,184),(10,216,212),(20,82,79),(21,209,207),(11,27,10),(12,144,133),(17,29,155),(22,58,186),(23,131,253),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,2,76),(18,92,183),(8,214,195),(16,120,116),(19,49,48),(14,43,39),(5,97,77),(6,50,28),(9,52,43),(10,20,14),(20,230,229),(21,87,84),(11,119,104),(12,60,47),(17,130,1),(22,171,29),(23,248,125),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,3,100),(18,138,61),(8,142,154),(16,33,42),(19,191,192),(13,12,19),(3,42,64),(4,6,24),(9,193,195),(10,163,164),(20,14,18),(21,158,160),(11,35,45),(12,231,242),(17,132,9),(22,192,59),(23,168,13),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,7,13),(18,147,68),(8,22,43),(16,158,165),(19,36,38),(14,65,70),(5,5,27),(6,27,54),(9,77,85),(10,4,10),(20,4,7),(21,225,232),(11,33,51),(12,244,7),(17,53,183),(22,231,101),(23,197,47),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,97,1),(18,165,91),(8,234,3),(16,114,122),(19,132,135),(14,88,92),(5,53,85),(6,25,59),(9,10,20),(10,136,146),(20,232,235),(21,91,95),(11,152,179),(12,51,73),(17,233,104),(22,34,180),(23,251,127),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,98,30),(18,5,186),(8,165,219),(16,24,51),(19,12,19),(13,77,92),(3,127,72),(4,125,67),(9,148,165),(10,21,37),(20,24,29),(21,162,172),(11,63,117),(12,217,22),(17,236,115),(22,51,219),(23,171,16),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,22,100),(18,191,139),(8,171,236),(16,71,89),(19,146,155),(15,16,3),(3,49,141),(4,7,108),(9,95,115),(10,196,215),(20,127,131),(21,126,134),(11,177,234),(12,87,131),(17,106,251),(22,134,32),(23,79,225),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,104,13),(18,10,195),(8,137,201),(16,157,185),(19,141,150),(14,79,95),(5,104,68),(6,77,38),(9,149,175),(10,229,250),(20,97,110),(21,201,211),(11,15,70),(12,42,99),(17,107,255),(22,83,250),(23,161,10),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,101,55),(18,12,197),(8,47,97),(16,150,176),(19,121,126),(14,2,23),(5,73,35),(6,5,85),(9,30,51),(10,123,141),(20,11,19),(21,233,243),(11,62,121),(12,234,41),(17,158,38),(22,88,3),(23,200,57),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,48,25),(18,175,134),(8,119,179),(16,228,240),(19,208,217),(13,37,57),(3,14,112),(4,5,110),(9,41,70),(10,206,233),(20,52,58),(21,81,92),(11,16,74),(12,20,81),(17,127,11),(22,4,154),(23,109,241),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,31,45),(18,188,149),(8,26,88),(16,192,217),(19,86,96),(13,120,9),(3,29,130),(4,43,2),(9,211,224),(10,65,89),(20,173,182),(21,193,200),(11,38,105),(12,175,246),(17,182,65),(22,44,217),(23,89,230),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,27,86),(18,189,153),(8,176,246),(16,184,212),(19,64,71),(13,28,50),(3,32,136),(4,147,113),(9,98,124),(10,195,223),(20,96,109),(21,216,231),(11,85,156),(12,126,182),(17,248,129),(22,53,224),(23,135,258),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,80,72),(18,85,94),(8,183,20),(16,20,61),(19,92,102),(13,3,31),(3,70,81),(4,100,112),(9,101,139),(10,140,172),(20,32,44),(21,165,183),(11,92,189),(12,205,53),(17,76,225),(22,183,92),(23,175,21),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,113,30),(18,56,64),(8,198,41),(16,62,96),(19,225,237),(15,5,11),(3,132,5),(4,127,143),(9,47,90),(10,72,106),(20,132,141),(21,128,138),(11,210,37),(12,71,152),(17,207,99),(22,9,182),(23,84,228),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,87,55),(18,88,102),(8,160,8),(16,149,194),(19,221,234),(14,28,49),(5,63,76),(6,56,67),(9,104,146),(10,102,129),(20,111,122),(21,204,222),(11,42,142),(12,32,123),(17,210,101),(22,222,132),(23,164,14),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,84,95),(18,90,104),(8,62,157),(16,141,187),(19,199,207),(14,56,76),(5,30,43),(6,95,109),(9,248,24),(10,238,17),(20,20,30),(21,235,247),(11,89,193),(12,221,68),(17,16,154),(22,227,139),(23,201,63),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,29,65),(18,41,58),(8,138,245),(16,223,244),(19,34,42),(13,96,121),(3,104,124),(4,124,145),(9,4,37),(10,86,114),(20,60,74),(21,85,99),(11,44,151),(12,3,107),(17,229,120),(22,121,39),(23,114,245),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,7,13),(18,53,68),(8,200,52),(16,175,219),(19,142,158),(13,87,116),(3,115,147),(4,115,1),(9,53,93),(10,71,108),(20,106,121),(21,218,242),(11,114,227),(12,121,216),(17,86,240),(22,185,99),(23,136,1),(24,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [576975, 577943, 578265, 578783, 579525, 579833, 586425, 587393, 589185, 729465, 730935, 737625, 738803, 738915, 739433, 740175, 740385, 748043, 748253, 748365, 756525, 757703, 757815, 759075, 765975, 766689, 767265, 767783, 768525, 768833, 776139, 776393, 776715, 777233, 777975, 778185, 784875, 785589, 786053, 787635]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,61,110),(18,155,216),(8,207,81),(16,11,69),(19,172,185),(13,64,100),(3,12,88),(4,65,148),(9,56,105),(10,3,50),(20,39,62),(21,169,189),(11,125,256),(12,193,82),(17,181,75),(22,45,252),(23,177,28),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,68,95),(18,162,9),(8,181,66),(16,140,205),(19,37,57),(14,73,106),(5,18,84),(6,35,99),(9,61,114),(10,205,5),(20,117,134),(21,208,236),(11,71,217),(12,17,143),(17,57,209),(22,79,21),(23,169,19),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,9,105),(18,108,177),(8,161,49),(16,218,250),(19,117,129),(13,21,63),(3,44,129),(4,99,39),(9,233,11),(10,192,241),(20,70,87),(21,89,107),(11,75,223),(12,248,129),(17,71,230),(22,257,196),(23,116,249),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,56,36),(18,170,28),(8,34,168),(16,123,170),(19,212,233),(14,82,10),(5,98,57),(6,87,45),(9,178,218),(10,24,78),(20,95,115),(21,23,31),(11,1,144),(12,48,171),(17,22,170),(22,109,54),(23,43,203),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,104,13),(18,121,195),(8,68,210),(16,174,227),(19,247,1),(13,107,17),(3,60,8),(4,133,85),(9,131,185),(10,46,96),(20,189,200),(21,198,221),(11,96,250),(12,156,56),(17,146,36),(22,38,249),(23,93,236),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,42,13),(18,181,49),(8,38,174),(16,99,134),(19,113,125),(14,20,55),(5,34,106),(6,73,36),(9,173,213),(10,236,30),(20,251,9),(21,98,117),(11,239,123),(12,14,147),(17,32,180),(22,160,95),(23,256,140),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,10,2),(7,43,41),(18,24,128),(8,228,134),(16,6,78),(19,253,10),(13,119,43),(3,101,102),(4,37,41),(9,12,81),(10,120,175),(20,50,76),(21,174,194),(11,158,65),(12,179,108),(17,34,188),(22,177,133),(23,180,32),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,48,25),(18,29,134),(8,203,116),(16,133,210),(19,122,140),(14,13,58),(5,87,92),(6,10,17),(9,17,86),(10,84,134),(20,129,144),(21,213,244),(11,106,22),(12,257,168),(17,164,64),(22,215,168),(23,172,25),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,84,95),(18,198,104),(8,241,166),(16,154,229),(19,40,65),(13,72,124),(3,144,23),(4,52,79),(9,238,34),(10,56,113),(20,126,143),(21,228,252),(11,180,99),(12,103,28),(17,40,200),(22,178,136),(23,144,6),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,44,86),(18,30,45),(8,229,237),(16,105,106),(19,94,180),(13,54,8),(3,133,149),(4,68,81),(9,128,133),(10,51,54),(20,193,253),(21,135,227),(11,25,32),(12,79,89),(17,226,228),(22,212,216),(23,158,52),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,24,36),(18,48,60),(8,28,44),(16,59,65),(19,200,33),(13,47,129),(3,1,31),(4,53,87),(9,181,189),(10,36,43),(20,213,31),(21,2,69),(11,91,111),(12,173,192),(17,83,87),(22,10,14),(23,184,80),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,16,5),(7,75,20),(18,143,205),(8,35,76),(16,164,186),(19,227,59),(13,14,117),(3,45,116),(4,9,84),(9,183,197),(10,219,237),(20,175,244),(21,217,41),(11,100,143),(12,11,59),(17,179,187),(22,129,151),(23,207,121),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,79,45),(18,150,214),(8,164,215),(16,19,35),(19,78,173),(14,66,46),(5,8,70),(6,32,94),(9,68,88),(10,75,92),(20,162,233),(21,10,88),(11,97,150),(12,31,77),(17,117,126),(22,173,203),(23,235,159),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,26,13),(18,100,156),(8,248,42),(16,98,111),(19,174,4),(13,106,82),(3,77,13),(4,40,119),(9,84,100),(10,166,177),(20,197,3),(21,136,241),(11,55,103),(12,65,113),(17,68,77),(22,68,89),(23,162,60),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,70,55),(18,158,6),(8,108,163),(16,3,16),(19,17,110),(14,50,25),(5,14,79),(6,42,106),(9,6,25),(10,246,11),(20,208,25),(21,50,146),(11,243,30),(12,112,151),(17,20,27),(22,204,228),(23,92,3),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,18,17),(7,5,36),(18,110,179),(8,146,202),(16,58,81),(19,39,137),(13,67,35),(3,86,34),(4,76,19),(9,236,243),(10,13,29),(20,16,135),(21,250,60),(11,73,133),(12,229,35),(17,144,150),(22,122,149),(23,137,38),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,2,76),(18,112,183),(8,50,98),(16,49,75),(19,24,118),(13,101,71),(3,90,40),(4,30,123),(9,137,154),(10,156,173),(20,218,46),(21,5,79),(11,124,184),(12,163,227),(17,189,198),(22,131,161),(23,185,87),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,64,45),(18,15,125),(8,32,109),(16,18,55),(19,181,20),(14,81,69),(5,109,1),(6,79,81),(9,145,176),(10,48,82),(20,223,63),(21,257,73),(11,81,172),(12,75,149),(17,161,176),(22,27,72),(23,205,118),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,60,86),(18,19,127),(8,182,18),(16,10,47),(19,162,258),(14,3,98),(5,74,78),(6,8,13),(9,22,55),(10,186,211),(20,170,245),(21,13,97),(11,130,222),(12,16,105),(17,217,239),(22,35,80),(23,237,167),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,4,55),(18,178,71),(8,13,96),(16,92,115),(19,254,90),(13,39,16),(3,21,25),(4,8,15),(9,36,72),(10,27,62),(20,201,13),(21,137,246),(11,84,178),(12,57,134),(17,175,190),(22,207,248),(23,165,65),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,39,100),(18,87,31),(8,74,194),(16,147,206),(19,128,228),(13,5,125),(3,76,135),(4,104,17),(9,92,142),(10,197,245),(20,192,5),(21,224,51),(11,164,23),(12,241,114),(17,143,157),(22,124,193),(23,214,128),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,42,13),(18,93,49),(8,205,79),(16,5,56),(19,240,79),(14,57,52),(5,33,86),(6,98,41),(9,242,26),(10,58,100),(20,178,255),(21,16,105),(11,162,26),(12,256,127),(17,61,85),(22,165,234),(23,239,174),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,0,8),(7,99,95),(18,47,199),(8,33,156),(16,84,121),(19,72,176),(13,97,90),(3,107,33),(4,128,46),(9,0,38),(10,147,185),(20,205,26),(21,139,251),(11,112,248),(12,46,160),(17,28,46),(22,62,130),(23,170,67),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,83,1),(18,55,213),(8,186,67),(16,38,94),(19,202,43),(13,56,49),(3,119,57),(4,18,101),(9,164,210),(10,244,35),(20,35,156),(21,253,72),(11,136,7),(12,202,96),(17,93,121),(22,114,189),(23,145,46),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,18,30),(18,160,144),(8,93,2),(16,137,211),(19,205,52),(13,65,69),(3,16,146),(4,70,47),(9,42,110),(10,73,125),(20,196,15),(21,229,57),(11,191,90),(12,233,135),(17,252,17),(22,1,73),(23,215,132),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,25,26),(7,53,100),(18,126,119),(8,99,15),(16,182,235),(19,85,190),(15,14,15),(3,83,73),(4,105,91),(9,2,60),(10,252,59),(20,249,116),(21,170,24),(11,36,211),(12,98,252),(17,123,149),(22,71,158),(23,139,44),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,81,25),(18,111,107),(8,56,222),(16,77,125),(19,153,259),(13,22,27),(3,51,43),(4,103,93),(9,225,14),(10,9,69),(20,209,41),(21,140,255),(11,139,54),(12,36,186),(17,137,159),(22,202,19),(23,173,71),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,11,65),(18,176,172),(8,170,90),(16,246,44),(19,257,103),(14,84,89),(5,102,100),(6,89,88),(9,167,219),(10,99,150),(20,222,71),(21,54,159),(11,66,242),(12,83,243),(17,73,105),(22,56,145),(23,100,11),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,64,45),(18,123,125),(8,212,117),(16,28,101),(19,25,131),(13,108,115),(3,66,67),(4,136,140),(9,119,190),(10,112,171),(20,40,166),(21,254,80),(11,169,77),(12,189,116),(17,196,231),(22,251,70),(23,151,56),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,6),(2,15,32),(7,109,45),(18,184,190),(8,172,94),(16,226,9),(19,149,256),(14,22,26),(5,36,39),(6,75,78),(9,161,215),(10,55,110),(20,151,234),(21,148,4),(11,39,224),(12,52,213),(17,88,124),(22,96,197),(23,35,232),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,13,20),(7,35,30),(18,203,35),(8,118,75),(16,172,239),(19,167,15),(15,4,6),(3,26,84),(4,73,130),(9,229,29),(10,118,182),(20,257,130),(21,175,27),(11,64,13),(12,88,34),(17,224,10),(22,209,41),(23,143,54),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,4,55),(18,32,71),(8,92,45),(16,1,82),(19,163,11),(14,15,32),(5,90,22),(6,14,58),(9,8,89),(10,145,203),(20,239,105),(21,3,100),(11,173,118),(12,44,240),(17,227,12),(22,150,5),(23,210,130),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,63,65),(18,192,20),(8,72,23),(16,68,130),(19,231,82),(13,85,98),(3,134,56),(4,69,134),(9,198,246),(10,128,191),(20,212,56),(21,143,1),(11,176,122),(12,23,223),(17,247,18),(22,57,166),(23,176,76),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,106,105),(18,42,82),(8,196,147),(16,241,53),(19,77,186),(14,30,42),(5,58,108),(6,64,4),(9,122,202),(10,201,23),(20,227,85),(21,56,171),(11,94,48),(12,67,24),(17,178,214),(22,191,30),(23,104,15),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,44,86),(18,200,45),(8,229,180),(16,21,106),(19,104,210),(13,42,59),(3,148,75),(4,109,26),(9,75,155),(10,227,47),(20,53,180),(21,256,93),(11,196,153),(12,177,138),(17,45,80),(22,106,226),(23,154,62),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,42,13),(18,201,49),(8,120,84),(16,14,103),(19,84,194),(13,73,93),(3,4,78),(4,56,138),(9,232,35),(10,117,184),(20,237,104),(21,12,111),(11,244,203),(12,128,97),(17,103,142),(22,117,233),(23,192,110),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,6),(2,22,8),(7,92,110),(18,99,193),(8,125,112),(16,126,224),(19,112,220),(13,55,76),(3,46,22),(4,11,135),(9,234,48),(10,57,132),(20,204,42),(21,239,66),(11,252,237),(12,207,187),(17,193,246),(22,254,102),(23,221,141),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,1,14),(7,15,72),(18,66,148),(8,136,126),(16,162,243),(19,245,99),(15,13,17),(3,111,91),(4,42,20),(9,203,3),(10,235,66),(20,2,140),(21,178,33),(11,93,82),(12,72,61),(17,67,118),(22,65,201),(23,150,61),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,6),(2,21,2),(7,96,25),(18,103,202),(8,10,4),(16,249,83),(19,215,74),(14,91,5),(5,11,107),(6,34,19),(9,143,220),(10,155,230),(20,198,28),(21,21,130),(11,251,238),(12,222,210),(17,134,166),(22,26,152),(23,244,183),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,6),(2,12,14),(7,23,55),(18,63,161),(8,141,135),(16,8,108),(19,164,21),(13,1,32),(3,93,85),(4,31,22),(9,206,9),(10,234,68),(20,243,119),(21,15,121),(11,6,4),(12,122,118),(17,205,3),(22,255,111),(23,196,117),(24,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [787733, 928433, 929175, 929385, 929483, 936075, 936789, 937043, 937253, 937365]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,8,6),(2,24,20),(7,73,13),(18,117,2),(8,217,216),(16,215,22),(19,47,166),(14,7,36),(5,59,56),(6,30,23),(9,73,170),(10,32,116),(20,163,258),(21,149,18),(11,98,95),(12,30,27),(17,42,82),(22,90,229),(23,37,238),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,27,86),(18,163,153),(8,6,82),(16,129,155),(19,53,235),(14,51,102),(5,17,10),(6,44,39),(9,1,27),(10,64,93),(20,83,250),(21,96,25),(11,41,129),(12,137,219),(17,69,213),(22,138,47),(23,148,99),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,78,65),(18,115,109),(8,39,110),(16,188,221),(19,83,6),(13,68,128),(3,97,87),(4,77,75),(9,227,244),(10,85,109),(20,177,89),(21,26,205),(11,137,232),(12,8,100),(17,192,78),(22,64,244),(23,189,149),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,6),(2,30,23),(7,74,105),(18,116,114),(8,190,19),(16,177,214),(19,61,244),(13,102,41),(3,100,96),(4,34,29),(9,127,158),(10,213,248),(20,99,6),(21,37,238),(11,190,12),(12,201,43),(17,4,138),(22,74,256),(23,226,191),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,6),(2,9,29),(7,11,65),(18,176,172),(8,9,90),(16,109,127),(19,204,130),(14,90,40),(5,62,60),(6,33,29),(9,252,23),(10,18,49),(20,242,190),(21,186,106),(11,17,108),(12,115,188),(17,84,235),(22,187,91),(23,74,33),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,28,11),(7,12,90),(18,13,57),(8,197,57),(16,15,64),(19,88,14),(13,79,20),(3,137,39),(4,131,25),(9,130,174),(10,157,189),(20,36,228),(21,9,185),(11,202,47),(12,40,141),(17,90,244),(22,210,126),(23,246,219),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,6),(2,7,17),(7,49,50),(18,196,14),(8,211,70),(16,57,100),(19,222,151),(15,18,9),(3,62,108),(4,14,60),(9,79,121),(10,91,126),(20,136,38),(21,219,142),(11,40,165),(12,142,4),(17,222,116),(22,23,220),(23,187,147),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,6),(2,6,11),(7,21,76),(18,21,62),(8,169,37),(16,145,198),(19,214,144),(14,83,45),(5,4,44),(6,83,9),(9,136,180),(10,115,154),(20,114,17),(21,32,230),(11,148,2),(12,110,214),(17,223,119),(22,238,163),(23,240,213),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,6),(2,27,5),(7,17,1),(18,23,65),(8,73,191),(16,136,190),(19,198,123),(14,6,71),(5,80,9),(6,12,55),(9,15,58),(10,1,40),(20,23,219),(21,46,249),(11,198,53),(12,54,157),(17,23,165),(22,246,174),(23,9,243),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,6),(2,3,26),(7,77,86),(18,180,217),(8,152,17),(16,222,248),(19,31,211),(13,40,112),(3,27,80),(4,12,66),(9,28,74),(10,101,133),(20,67,240),(21,180,104),(11,154,5),(12,93,196),(17,242,135),(22,141,69),(23,206,178),(24,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [938835, 946239, 946703, 947333, 948075, 948285, 954975, 955943, 956265, 956783, 957525, 957735, 965139, 965393, 965603, 967185, 967283, 973875, 974843, 975683, 976635, 984039, 984615, 986085, 1126365, 1126883, 1127835, 1134525, 1135239, 1135493, 1135703, 1137075, 1137285, 1137383, 1144943, 1145783, 1146525, 1146735, 1146833, 1153425, 1154603, 1155233, 1155975, 1162875, 1163589, 1165635, 1173039, 1173293, 1173615, 1174875, 1175085, 1175183, 1181775, 1182489, 1182743, 1183583, 1184325, 1184535, 1325333, 1326075, 1326285, 1326383, 1333943, 1334153, 1334265, 1334783, 1335525, 1335833, 1343603, 1344975, 1345185, 1345283, 1352589, 1352843, 1353053, 1353683, 1354635, 1361325, 1362039, 1362293, 1362503, 1363875, 1364085, 1364183, 1370775, 1371489, 1371953, 1380225, 1381403, 1382033, 1383083, 1523265, 1524735, 1524833, 1532715, 1542053, 1543733, 1551039, 1551293, 1551503, 1551615]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1552875, 1559775, 1562325, 1562633, 1569939, 1570193, 1571775, 1571985, 1578675, 1579389, 1579853, 1579965, 1581435, 1722233, 1723185, 1723283, 1731165, 1731683, 1732425, 1732635, 1739325, 1740039, 1740293, 1740503, 1741133, 1741875, 1748775, 1749743, 1751325, 1751633, 1759193, 1759403, 1761083, 1767675, 1768643, 1768853, 1768965, 1769483, 1770225, 1770533, 1777839, 1778415, 1778933, 1779983, 1920683, 1921635, 1921733, 1928325, 1929039, 1929293, 1929503, 1929615, 1930133, 1937775, 1938489, 1938953, 1939065, 1940325, 1940535, 1947225, 1948193, 1948403, 1949033, 1950083, 1957643, 1959225, 1959435, 1959533, 1967093, 1967415, 1967933, 1968983, 1976289, 1977383, 1978335, 2118615, 2120183, 2127743, 2127953, 2129633, 2136225, 2137193, 2139083, 2146965, 2147483, 2148435, 2148533, 2155125, 2155839, 2156303, 2156415, 2156933, 2157675, 2165289, 2165865, 2167125, 2174025, 2174993, 2175203, 2175315, 2175833]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [135375, 142989, 144825, 154583, 163725, 164033, 171593, 173385, 180789, 181365, 190239, 190703, 192285, 192383, 332565, 334035, 340725, 341903, 350889, 353033, 360339, 362385, 370253, 370883, 378525, 379239, 379815, 531015, 531533, 532485, 539175, 540143, 540353, 549339, 549593, 551385, 560933, 569333, 577689, 578153, 587603, 587715, 588233, 730725, 738339, 747789, 749835, 757239, 757493, 759285, 759383, 766943, 767153, 776603, 778283, 927915, 938625, 946493, 946815, 955689, 956153, 957833, 966975, 976425, 984293, 984503, 985133, 1127625, 1135815, 1145265, 1154139, 1154393, 1164165, 1164683, 1165733, 1172325, 1173503, 1182953, 1343393, 1343715, 1344233, 1351875, 1354733, 1362615, 1373325, 1373535, 1380939, 1381515, 1382775, 1523783, 1524525, 1532139, 1533233, 1534283, 1541843, 1542683, 1543425, 1543635, 1553085, 1560489, 1562535, 1570403, 1570515, 1572083, 1580483, 1581225, 1581533, 1721715, 1729875, 1730589, 1730843, 1731053, 1732733, 1740615, 1749953, 1750065, 1750583, 1758225, 1759515, 1760985, 1768389, 1777125, 1778303, 1921425, 1931183, 1938743, 1948515, 1949775, 1949985, 1956675, 1957853, 1958483, 1966839, 1967303, 1975575, 1976753, 1976865, 1978433, 2119133, 2120085, 2128065, 2129325, 2137403, 2137515, 2138033, 2138775, 2138985, 2145675, 2146389, 2146643, 2148225, 2156093, 2157885, 2165543, 2165753, 2167335, 2167433, 2176575, 2176785]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [134633, 142275, 143565, 144083, 145035, 145133, 152439, 153015, 153533, 154275, 161175, 162143, 170625, 171915, 172433, 173175, 173483, 182625, 192075, 341693, 342533, 352725, 361433, 369789, 371625, 371933, 379493, 379703, 380333, 381075, 381383, 388689, 389265, 390525, 390833, 549915, 550433, 551175, 559883, 570075, 570383, 579735, 587139, 588975, 589283, 729983, 731033, 738593, 740483, 747075, 748883, 749625, 749933, 758333, 768735, 775425, 785843, 786165, 786683, 787425, 937883, 938933, 945525, 948383, 964425, 965715, 966233, 974589, 975053, 975165, 976733, 983325, 985875, 986183, 1127933, 1136333, 1143975, 1144689, 1145153, 1154715, 1156185, 1156283, 1163843, 1164053, 1165425, 1174133, 1183065, 1184633, 1324815, 1332975, 1333689, 1335735, 1342425, 1343139, 1353165, 1354425, 1363133, 1371743, 1372065, 1372583, 1373633, 1381193, 1382985, 1531425, 1532393, 1532603, 1533975, 1534185, 1540875, 1541589, 1542165, 1550325, 1552133, 1553183, 1560743, 1560953, 1561065, 1561583, 1569225, 1571033, 1579643, 1722975, 1742085, 1742183, 1749489, 1751535, 1758939, 1760033, 1760775, 1770435, 1778093, 1779675, 1779885, 1920165, 1930875, 1931085, 1939583, 1940633, 1947939, 1957389, 1957965, 1966125, 1968675, 1968885, 1976543, 1978125, 2119875, 2126775, 2127489, 2128583, 2129535, 2136939, 2146853, 2157983, 2164575, 2166383, 2174739, 2176883]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([134115, 134633, 135375, 135585, 135683, 142275, 142989, 143243, 143453, 143565, 144083, 144825, 145035, 145133, 151725, 152439, 152693, 152903, 153015, 153533, 154275, 154485, 154583, 161175, 161889, 162143, 162353, 162465, 162983, 163725, 163935, 164033, 170625, 171339, 171593, 171803, 171915, 172433, 173175, 173385, 173483, 180075, 180789, 181043, 181253, 181365, 181883, 182625, 182835, 182933, 189525, 190239, 190493, 190703, 190815, 191333, 192075, 192285, 192383] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([134115, 134633, 135375, 135585, 135683, 142275, 142989, 143243, 143453, 143565, 144083, 144825, 145035, 145133, 151725, 152439, 152693, 152903, 153015, 153533, 154275, 154485, 154583, 161175, 161889, 162143, 162353, 162465, 162983, 163725, 163935, 164033, 170625, 171339, 171593, 171803, 171915, 172433, 173175, 173385, 173483, 180075, 180789, 181043, 181253, 181365, 181883, 182625, 182835, 182933, 189525, 190239, 190493, 190703, 190815, 191333, 192075, 192285, 192383] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([938835, 946239, 946703, 947333, 948075, 948285, 954975, 955943, 956265, 956783, 957525, 957735, 965139, 965393, 965603, 967185, 967283, 973875, 974843, 975683, 976635, 984039, 984615, 986085, 1126365, 1126883, 1127835, 1134525, 1135239, 1135493, 1135703, 1137075, 1137285, 1137383, 1144943, 1145783, 1146525, 1146735, 1146833, 1153425, 1154603, 1155233, 1155975, 1162875, 1163589, 1165635, 1173039, 1173293, 1173615, 1174875, 1175085, 1175183, 1181775, 1182489, 1182743, 1183583, 1184325, 1184535, 1325333, 1326075, 1326285, 1326383, 1333943, 1334153, 1334265, 1334783, 1335525, 1335833, 1343603, 1344975, 1345185, 1345283, 1352589, 1352843, 1353053, 1353683, 1354635, 1361325, 1362039, 1362293, 1362503, 1363875, 1364085, 1364183, 1370775, 1371489, 1371953, 1380225, 1381403, 1382033, 1383083, 1523265, 1524735, 1524833, 1532715, 1542053, 1543733, 1551039, 1551293, 1551503, 1551615] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1552875, 1559775, 1562325, 1562633, 1569939, 1570193, 1571775, 1571985, 1578675, 1579389, 1579853, 1579965, 1581435, 1722233, 1723185, 1723283, 1731165, 1731683, 1732425, 1732635, 1739325, 1740039, 1740293, 1740503, 1741133, 1741875, 1748775, 1749743, 1751325, 1751633, 1759193, 1759403, 1761083, 1767675, 1768643, 1768853, 1768965, 1769483, 1770225, 1770533, 1777839, 1778415, 1778933, 1779983, 1920683, 1921635, 1921733, 1928325, 1929039, 1929293, 1929503, 1929615, 1930133, 1937775, 1938489, 1938953, 1939065, 1940325, 1940535, 1947225, 1948193, 1948403, 1949033, 1950083, 1957643, 1959225, 1959435, 1959533, 1967093, 1967415, 1967933, 1968983, 1976289, 1977383, 1978335, 2118615, 2120183, 2127743, 2127953, 2129633, 2136225, 2137193, 2139083, 2146965, 2147483, 2148435, 2148533, 2155125, 2155839, 2156303, 2156415, 2156933, 2157675, 2165289, 2165865, 2167125, 2174025, 2174993, 2175203, 2175315, 2175833] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([135375, 142989, 144825, 154583, 163725, 164033, 171593, 173385, 180789, 181365, 190239, 190703, 192285, 192383, 332565, 334035, 340725, 341903, 350889, 353033, 360339, 362385, 370253, 370883, 378525, 379239, 379815, 531015, 531533, 532485, 539175, 540143, 540353, 549339, 549593, 551385, 560933, 569333, 577689, 578153, 587603, 587715, 588233, 730725, 738339, 747789, 749835, 757239, 757493, 759285, 759383, 766943, 767153, 776603, 778283, 927915, 938625, 946493, 946815, 955689, 956153, 957833, 966975, 976425, 984293, 984503, 985133, 1127625, 1135815, 1145265, 1154139, 1154393, 1164165, 1164683, 1165733, 1172325, 1173503, 1182953, 1343393, 1343715, 1344233, 1351875, 1354733, 1362615, 1373325, 1373535, 1380939, 1381515, 1382775, 1523783, 1524525, 1532139, 1533233, 1534283, 1541843, 1542683, 1543425, 1543635, 1553085, 1560489, 1562535, 1570403, 1570515, 1572083, 1580483, 1581225, 1581533, 1721715, 1729875, 1730589, 1730843, 1731053, 1732733, 1740615, 1749953, 1750065, 1750583, 1758225, 1759515, 1760985, 1768389, 1777125, 1778303, 1921425, 1931183, 1938743, 1948515, 1949775, 1949985, 1956675, 1957853, 1958483, 1966839, 1967303, 1975575, 1976753, 1976865, 1978433, 2119133, 2120085, 2128065, 2129325, 2137403, 2137515, 2138033, 2138775, 2138985, 2145675, 2146389, 2146643, 2148225, 2156093, 2157885, 2165543, 2165753, 2167335, 2167433, 2176575, 2176785] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([134633, 142275, 143565, 144083, 145035, 145133, 152439, 153015, 153533, 154275, 161175, 162143, 170625, 171915, 172433, 173175, 173483, 182625, 192075, 341693, 342533, 352725, 361433, 369789, 371625, 371933, 379493, 379703, 380333, 381075, 381383, 388689, 389265, 390525, 390833, 549915, 550433, 551175, 559883, 570075, 570383, 579735, 587139, 588975, 589283, 729983, 731033, 738593, 740483, 747075, 748883, 749625, 749933, 758333, 768735, 775425, 785843, 786165, 786683, 787425, 937883, 938933, 945525, 948383, 964425, 965715, 966233, 974589, 975053, 975165, 976733, 983325, 985875, 986183, 1127933, 1136333, 1143975, 1144689, 1145153, 1154715, 1156185, 1156283, 1163843, 1164053, 1165425, 1174133, 1183065, 1184633, 1324815, 1332975, 1333689, 1335735, 1342425, 1343139, 1353165, 1354425, 1363133, 1371743, 1372065, 1372583, 1373633, 1381193, 1382985, 1531425, 1532393, 1532603, 1533975, 1534185, 1540875, 1541589, 1542165, 1550325, 1552133, 1553183, 1560743, 1560953, 1561065, 1561583, 1569225, 1571033, 1579643, 1722975, 1742085, 1742183, 1749489, 1751535, 1758939, 1760033, 1760775, 1770435, 1778093, 1779675, 1779885, 1920165, 1930875, 1931085, 1939583, 1940633, 1947939, 1957389, 1957965, 1966125, 1968675, 1968885, 1976543, 1978125, 2119875, 2126775, 2127489, 2128583, 2129535, 2136939, 2146853, 2157983, 2164575, 2166383, 2174739, 2176883] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([134115, 134633, 135375, 135585, 135683, 142275, 142989, 143243, 143453, 143565, 144083, 144825, 145035, 145133, 151725, 152439, 152693, 152903, 153015, 153533, 154275, 154485, 154583, 161175, 161889, 162143, 162353, 162465, 162983, 163725, 163935, 164033, 170625, 171339, 171593, 171803, 171915, 172433, 173175, 173385, 173483, 180075, 180789, 181043, 181253, 181365, 181883, 182625, 182835, 182933, 189525, 190239, 190493, 190703, 190815, 191333, 192075, 192285, 192383] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
