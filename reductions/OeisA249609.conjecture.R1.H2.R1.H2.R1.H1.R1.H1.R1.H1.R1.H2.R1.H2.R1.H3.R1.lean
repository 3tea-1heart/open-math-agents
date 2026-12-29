import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 59 classes mod 198450.
   Unconditionally proves 130/649 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (174 col-22 checks), H2 (174 col-23 checks), and H3 (171 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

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
private def orb1 : Orbit := (3556553, 837105, [
  (360,190459,1), (720,3100366,1), (1080,2453720,0), (1440,1807074,1), (1800,1160428,0), (2160,513782,0), 
  (2520,3423689,1), (2639,2945577,1), (2880,2777043,1), (3240,2130397,1), (3600,1483751,1), (3960,837105,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 8748213356, [
  (119,6610140478,0), (1080,4950784721,1), (7560,2331868421,1), (7679,8443381888,1), (8640,8617267541,1), (15120,5998351241,1), 
  (15239,193795543,1), (16200,2200922606,0), (22680,9664834061,1), (22799,2027036953,0), (23760,5867405426,0), (30240,3248489126,0), 
  (30359,3860278363,0), (31320,9533888246,0), (37800,6914971946,1), (37919,5693519773,1), (38880,3117543311,1), (45360,498627011,0), 
  (45479,7526761183,0), (46440,6784026131,1), (52920,4165109831,0), (53039,9360002593,0), (54000,367681196,1), (60480,7831592651,0), 
  (60599,1110416248,1), (61560,4034164016,0), (68040,1415247716,1), (68159,2943657658,0), (69120,7700646836,1), (75600,5081730536,1), 
  (75719,4776899068,0), (76680,1284301901,1), (83160,8748213356,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 35895593581, [
  (189119,154806296453,1), (453719,47383326953,1), (959519,10681960328,0), (1353359,185146027028,0), (1757700,302482904956,1), (1826100,163844270206,0), 
  (2608319,199185669953,1), (2835000,94998964831,0), (2939580,157219952506,1), (3041759,320910964028,0), (3527100,271163549581,1), (3800819,89002568078,1), 
  (3972780,105305763256,1), (4384800,17127680956,1), (4459259,156043665278,1), (5443200,235602774331,1), (6142619,252793464578,1), (6407219,145370495078,1), 
  (6919319,157438050578,0), (7276619,49042368953,1), (7306859,283133195153,1), (7371000,261421615456,0), (7658280,38425632631,1), (7711200,139170958081,0), 
  (8070300,309533833456,1), (8278200,294706145581,1), (8561819,297172838078,1), (8724359,118265896403,0), (8995259,59611849028,1), (9480600,107851602706,1), 
  (9525719,213805977578,0), (9639000,164989799206,0), (9926280,301280099506,0), (10546200,198274329331,1), (11161080,256762472506,1), (12077219,204473866328,1), 
  (13097819,200741021828,0), (13173300,272205388456,0), (13324500,98109668581,1), (13429080,160330656256,0), (13531259,322466315903,1), (14948759,157599017153,1), 
  (15029280,263951654506,0), (15082200,5410696831,0), (15479219,311793145703,0), (15592500,1677852331,0), (15697080,63898840006,1), (15985019,275091779078,0), 
  (16613219,108042050078,0), (16851600,333377624581,0), (17766119,50597720828,1), (17796359,284688547028,1), (17860500,264532319206,0), (17965080,326753306881,0), 
  (18067259,226034499653,1), (18532080,123002211256,1), (18767700,297816849331,0), (19103519,343527261578,1), (19119600,236945808331,0), (20695500,323635690456,1), 
  (20914859,353124029528,1), (20982780,100639707631,0), (21053700,240540399331,0), (21149219,11610233828,1), (21394800,12461625331,1), (21655019,334195150328,1), 
  (21944819,62561586203,0), (22566719,206029218203,0), (22603259,129602683403,0), (23250780,4207891381,0), (24020759,324021667778,0), (24485580,318976547506,0), 
  (25073100,73633861456,0), (25288319,76312871828,0), (25420619,22601387078,1), (25571700,8521400581,1), (25640100,229169048956,1), (26138700,164056588081,1), 
  (26649000,160323743581,0), (26705819,270731856203,1), (26838119,217020371453,1), (26868359,91824914528,0), (27102719,109597401953,0), (27139259,33170867153,0), 
  (27341100,336488328331,0), (28198800,82452459706,0), (28424700,106780138081,0), (28765800,237987647206,0), (29021580,126112915006,1), (29956619,285455853953,0), 
  (30176100,36305416456,0), (30221219,178032884453,1), (30727019,141331517828,1), (31241819,174300039953,1), (31289580,29681098756,1), (31404359,354679381403,0), 
  (32144519,335750502203,1), (32375819,329835227453,0), (33092759,131158035278,0), (33453000,230314577956,1), (33557580,292535565631,0), (33568319,219652125578,0), 
  (34020000,26563482331,1), (34152300,278426795956,1), (34226759,286693222778,0), (34360200,263599108081,1), (34719300,74675700331,0), (34757219,81601068203,1), 
  (35721000,133882761706,0), (36129600,232279752706,0), (36174719,276020052578,0), (36628200,167167291831,1), (36646200,206322658081,0), (36686819,288087608078,1), 
  (36911819,233403411203,0), (37044119,179691926453,0), (38104319,123220309328,1), (38397600,135847936456,1), (38762759,190261406528,1), (38843280,329276433256,1), 
  (39255300,241098350956,0), (39293219,344455535078,0), (39406500,67002631081,0), (39511080,129223618756,0), (39799019,307754168453,0), (39973500,222537818581,1), 
  (40665600,39416120206,0), (40710719,179588236328,1), (41111280,232844617006,1), (41164200,333589942456,1), (41216519,142886869703,1), (41447819,136971594953,1), 
  (41749200,168994213081,1), (41779080,32791802506,0), (41844719,335123423828,0), (42241500,126106002331,1), (42346080,188326990006,1), (42997619,277679094578,0), 
  (43027859,152483637653,0), (43298759,93829590278,0), (44509500,29674186081,0), (44614080,91895173756,0), (44716259,288248574653,1), (45201600,205838770831,0), 
  (45758819,95223975578,1), (46146359,220919120153,0), (46380719,238691607578,1), (47117700,170277995581,0), (47401319,234958763078,1), (47476800,340640870956,0), 
  (47563859,56051821403,1), (47702700,5682266206,0), (47798219,73824308828,0), (48818819,70091464328,1), (48951119,16379979578,1), (49252259,191816758403,1), 
  (49332780,332387137006,1), (49744800,244209054706,1), (50288519,309309520328,1), (50682359,124487303903,0), (51422519,105558424703,1), (51600780,235955320756,0), 
  (51722100,198062011456,1), (51937319,138526946828,1), (52012800,147777238456,1), (52099859,318906288278,0), (52238700,172104916831,1), (52334219,336678775703,0), 
  (52370759,260252240903,1), (52579800,303312425956,0), (52835580,191437693756,0), (53487119,279234446453,1), (53751719,171811476953,0), (53788259,95384942153,0), 
  (54824519,212877704078,0), (54847800,206880609706,1), (54999000,32784889831,1), (55103580,95005877506,0), (55958519,9126608453,1), (56473319,42095130578,1), 
  (56605619,347669928953,0), (56635859,222474472028,1), (56774700,338527567456,1), (56906759,163820424653,0), (57267000,295639356706,0), (57371580,357860344381,0), 
  (57376019,203545592828,1), (57382319,252314514953,1), (57834000,91888261081,1), (57890819,236514114953,0), (57938580,154109248756,1), (58023119,182802630203,0), 
  (58174200,328923886831,1), (58287719,75379660703,0), (58526100,268052845831,1), (58799819,87447216203,0), (59535000,199207540456,0), (59822280,335497840756,0), 
  (60102000,354742727956,0), (60389280,131746745131,0), (60494519,271981075328,0), (61141619,251238112703,1), (61442759,67388608403,1), (62426819,140082298703,1), 
  (62559119,86370813953,0), (62657280,35314928881,0), (62710200,136060254331,0), (62728200,175215620581,1), (62823719,338234127578,1), (63069300,306423129706,1), 
  (63325080,194548397506,1), (63329519,301532760953,1), (64996200,78783804331,1), (65488500,35895593581,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 183682536193, [
  (103320,270173925793,0), (488999,321646348409,1), (676620,206784696043,1), (941400,89181331318,1), (1001700,286128379693,1), (1237320,53980015168,1), 
  (1285200,321901472818,1), (1417500,3261718693,1), (1622999,33906251534,1), (1775819,214294480709,0), (1906499,231435939659,1), (2075400,232273703818,0), 
  (2371320,197072387668,0), (2476019,192317111834,0), (3476819,321613760084,0), (3610019,263863298084,1), (3685500,289446463693,0), (3893519,102106703084,0), 
  (3912300,102493168318,1), (4010699,212495210159,1), (4706219,21643166084,0), (4819500,73252553068,1), (5840219,93189352334,1), (6123719,290719040459,1), 
  (6442499,158334401534,0), (6725999,355864089659,1), (8429519,29005164959,0), (8713019,226534853084,1), (9113699,175166765159,1), (9181620,202118640418,1), 
  (9591300,214577255818,0), (10247699,246712951409,0), (10315620,345211012918,0), (10580400,227607648193,0), (10640700,65268413443,1), (10943219,55860907334,0), 
  (11714400,11413737568,1), (11774700,208360785943,0), (11850419,41240599709,1), (12010320,335498704543,0), (12848400,154506110068,0), (12908700,351453158443,1), 
  (12962999,30795547784,0), (13144320,119304793918,0), (13192200,27939968443,0), (13246499,228325235909,1), (13276800,320341183318,1), (13324500,68586497443,0), 
  (14278320,262397166418,1), (14326200,171032340943,0), (14533319,120973368209,0), (14561820,298170259543,0), (14816819,318503056334,1), (14950019,260752594334,1), 
  (15067199,11854818284,1), (15116400,81404571943,1), (15819300,167817947068,1), (16726500,138577331818,0), (16953300,310910319568,0), (17010000,174350424943,1), 
  (17236800,346683412693,1), (17463719,287608336709,0), (17803919,237214935959,0), (17860500,281669704318,0), (18065999,352753385909,1), (18370800,130489502068,1), 
  (19483499,262542977159,1), (20638800,57387963943,1), (21187019,294970335584,0), (21337319,190964202584,1), (21538919,307477339709,1), (21587699,243602247659,0), 
  (21754019,330743428709,1), (22283219,52750203584,1), (22623419,2356802834,1), (22915800,99481217068,0), (23356620,194341881043,1), (23417219,124296389834,1), 
  (23681700,273685564693,0), (23700719,321826077959,1), (23917320,41537200168,1), (23984219,160069482959,0), (24302999,27684844034,0), (24490620,337434253543,0), 
  (25051320,184629572668,1), (25183800,26379678943,0), (26172900,39410071318,1), (26185320,327721945168,0), (26233200,236357119693,0), (26290019,257641890584,0), 
  (27023400,146729350693,1), (27319320,111528034543,1), (27451800,312564423943,0), (27499500,60809738068,0), (27602820,147301127668,0), (28059419,179938485959,0), 
  (28236719,248724539834,1), (28633500,203902110568,0), (28860419,36574544084,1), (28917000,239675203693,1), (29143919,234104232209,1), (29427419,72347637209,0), 
  (29767500,346994483068,1), (30051000,23481293068,0), (30277800,195814280818,1), (31411800,338906653318,1), (32644199,42961855784,1), (32927699,240491543909,0), 
  (33679800,265805115193,0), (34012919,16626539084,1), (34757219,121185686084,1), (35263620,259666659793,1), (35380919,268321973459,1), (35664419,106565378459,0), 
  (36397620,43472749168,1), (36722700,122816432818,0), (36776999,96120326534,0), (37006200,158589525943,1), (37060499,293650014659,0), (37343999,131893419659,0), 
  (37796400,68961756943,0), (38079900,104734850068,1), (38092320,33760440793,0), (38630819,24541551959,1), (38764019,326077373084,0), (38914319,222071240084,0), 
  (38930400,212054129443,1), (38949120,6144304168,1), (39164699,274709285159,1), (39226320,176852813293,0), (39274200,85487987818,1), (39406500,126134516818,1), 
  (39509820,212625906418,1), (40200419,33463840334,1), (40347900,31633311943,0), (40540500,269226889318,1), (40643820,355718278918,0), (41561219,191176520459,0), 
  (41674500,53032978693,0), (42184800,261139059568,1), (43092000,231898444318,1), (43297499,327867755909,1), (43450319,148969701959,1), (43580999,166111160909,1), 
  (44452800,188037521443,0), (44867819,58759293209,0), (45151319,256288981334,0), (45284519,198538519334,0), (45352919,13515835334,1), (45401699,308927026409,0), 
  (45568019,36781924334,1), (45685199,147170431409,1), (46097219,118074982334,0), (46437419,67681581584,0), (46720800,114935983318,0), (46720919,265211269709,1), 
  (47004419,103454674709,1), (47514719,27864573584,0), (47798219,225394261709,0), (48400499,290539310909,1), (49687319,183187443209,0), (49970819,21430848209,1), 
  (49999320,99085219543,1), (50131800,300121608943,1), (50387519,161210074334,0), (50856120,71469082918,0), (51104819,92977034459,0), (51120900,313152001318,0), 
  (51181200,150812766568,0), (51521519,232756260584,1), (51589919,47733576584,0), (51990120,214561455418,1), (52334219,152292723584,0), (52447500,334551668068,1), 
  (52550820,61756774543,0), (52617719,349822411709,1), (52683300,262793163943,0), (52731000,11038478068,1), (53751719,62082314834,0), (53865000,154130850568,0), 
  (54522900,23856552568,1), (54583200,220803600943,1), (54637499,324757052159,0), (54999000,297223223068,0), (55225800,110269927693,1), (55924319,217405184459,1), 
  (56491319,253178277584,1), (56624519,195427815584,0), (56692919,10405131584,0), (56741699,305816322659,1), (57025199,144059727659,1), (57826919,81951317834,1), 
  (58060919,262100565959,1), (58110419,279481005959,0), (58571219,186510464834,0), (58627800,180260762068,0), (58911300,216033855193,1), (59194919,333646752209,1), 
  (60874499,358974793409,1), (61157999,197218198409,1), (61345620,317214679168,0), (61629120,352987772293,0), (62646419,206379467834,1), (62744400,342703686943,1), 
  (62763120,136793861668,0), (63088200,216137545318,0), (63172800,149252477068,0), (63323820,343275463918,1), (63545699,16520873909,1), (64297919,296318307209,1), 
  (64306800,292344849568,0), (65091719,58971611084,0), (65375219,256501299209,0), (65488500,183682536193,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 158685110431, [
  (1410239,247726802978,0), (2835000,217788481681,0), (5103000,121356665431,1), (5946239,151294986728,0), (7289100,74315912056,1), (7371000,24924849181,0), 
  (10482239,54863170478,0), (10507439,10414670228,0), (11899739,249282154853,0), (13324500,220899185431,1), (15018239,317717637353,0), (15043439,273269137103,1), 
  (19579439,176837320853,0), (20128500,290890019806,0), (20613600,136529987056,1), (20695500,87138924181,1), (20996939,11970022103,0), (25532939,274824488978,0), 
  (28835100,236072507056,1), (28917000,186681444181,1), (31103100,139640690806,1), (31670100,295175878306,1), (32595239,213509061728,0), (32620439,169060561478,1), 
  (37131239,117077245478,1), (40249739,185512727978,0), (43109939,170615913353,0), (43942500,356214798556,1), (44427600,201854765806,0), (46203239,283499896103,1), 
  (46695600,105422949556,1), (46777500,56031886681,0), (50764439,142619579603,1), (52181939,337038563978,1), (52731000,252006222931,0), (55275239,90636263603,0), 
  (56717939,240606747728,1), (57185100,108533653306,0), (57752100,264068840806,1), (59811239,353490730478,1), (60020100,167637024556,0), (62288100,71205208306,1), 
  (62387939,299710118978,0), (64556100,334059675181,0), (65481239,53307818603,0), (65488500,158685110431,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 20589161518, [
  (62039,339653537609,0), (270900,86708897893,0), (554400,122481991018,1), (1417500,199454627143,0), (2551500,342546999643,1), (3685500,126353089018,1), 
  (6299039,14584995734,0), (6538439,205340262359,1), (6821939,43583667359,1), (11118539,139013145734,1), (12775439,239558003609,1), (13311900,295126049143,1), 
  (13595400,330899142268,0), (14458500,48585495268,0), (14729400,114705231643,1), (15863400,257797604143,0), (16997400,41603693518,0), (17639039,11474291984,0), 
  (17922539,209003980109,0), (19579439,309548837984,0), (24115439,236447299859,0), (24398939,74690704859,0), (26365500,113910274018,1), (27770400,323122382893,1), 
  (28695539,170120183234,1), (30352439,270665041109,1), (35216039,42581329484,0), (39406500,322327425268,0), (39677400,29160878518,1), (40811400,172253251018,1), 
  (41453039,76799070734,0), (41975939,105797742359,1), (42808500,33031976518,1), (43092000,68805069643,1), (43109939,177343928609,1), (43393439,15587333609,1), 
  (47690039,111016811984,1), (47973539,308546500109,0), (48212939,140015483609,1), (53852400,21384119143,1), (54210539,342764241359,0), (54715500,98356755268,0), 
  (56133000,277222220893,0), (59313539,305435796359,1), (64625400,302902808518,1), (65488500,20589161518,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 947787596099, [
  (119,335058689137,0), (45360,576556210574,1), (61560,670837197374,1), (68040,920288974949,0), (90720,205324825049,1), (90839,1022524217887,1), 
  (113400,549057589424,1), (129600,643338576224,1), (152280,987071340599,1), (158760,177826203899,0), (158879,1008774907312,1), (197640,615839955074,0), 
  (204120,865291732649,0), (249480,494060347124,0), (249599,637543521787,0), (265680,588341333924,0), (272160,837793111499,0), (288360,932074098299,0), 
  (317520,466561725974,0), (317639,623794211212,0), (333720,560842712774,1), (340200,810294490349,0), (362880,95330340449,0), (385560,439063104824,1), 
  (408240,782795869199,0), (408359,252562825687,0), (424440,877076855999,0), (453600,411564483674,0), (476280,755297248049,0), (476399,238813515112,1), 
  (492480,849578234849,0), (498960,40333098149,0), (521640,384065862524,0), (560520,822079613699,0), (567000,12834476999,1), (567119,926279043862,0), 
  (612360,700300005749,0), (628560,794580992549,0), (635040,1044032770124,0), (635159,912529733287,1), (657720,329068620224,0), (680400,672801384599,0), 
  (696600,767082371399,0), (703080,1016534148974,0), (725760,301569999074,1), (725879,541298347762,0), (741960,395850985874,1), (748440,645302763449,1), 
  (787320,24619600349,0), (793919,527549037187,0), (816480,617804142299,0), (839160,961536906674,0), (855360,1055817893474,0), (861840,246572756774,0), 
  (878040,340853743574,0), (884520,590305521149,1), (884639,156317651662,1), (907200,934038285524,1), (923400,1028319272324,1), (929880,219074135624,1), 
  (952560,562806899999,1), (952679,142568341087,1), (975240,906539664374,1), (1014120,285856501274,1), (1020600,535308278849,0), (1043399,830033869837,0), 
  (1059480,973322030024,1), (1065960,164076893324,0), (1082160,258357880124,0), (1088640,507809657699,1), (1111320,851542422074,1), (1111439,816284559262,0), 
  (1134000,136578272174,0), (1150200,230859258974,0), (1156680,480311036549,0), (1172880,574592023349,1), (1179360,824043800924,1), (1202040,109079651024,0), 
  (1202159,445053173737,0), (1218240,203360637824,1), (1224720,452812415399,1), (1240920,547093402199,0), (1247400,796545179774,0), (1270080,81581029874,1), 
  (1270199,431303863162,0), (1286280,175862016674,0), (1292760,425313794249,0), (1308960,519594781049,0), (1315440,769046558624,1), (1354320,148363395524,0), 
  (1360800,397815173099,1), (1360919,60072477637,0), (1377000,492096159899,0), (1406160,26583787574,0), (1428840,370316551949,1), (1428959,46323167062,0), 
  (1445040,464597538749,1), (1451520,714049316324,0), (1474200,1057782080699,1), (1513080,437098917599,1), (1519560,686550695174,1), (1519679,733788695812,1), 
  (1535760,780831681974,1), (1542240,1030283459549,0), (1564920,315319309649,0), (1587600,659052074024,0), (1587719,720039385237,0), (1632960,287820688499,1), 
  (1649160,382101675299,0), (1671840,725834439674,1), (1678320,975286217249,1), (1678439,348807999712,1), (1723680,604054831724,0), (1739880,698335818524,1), 
  (1746360,947787596099,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 851104322524, [
  (170219,425765813162,0), (690239,467973619187,0), (1466100,504838556524,0), (2551500,963089657524,0), (3742319,504155547662,1), (3912300,1022815169524,1), 
  (4017600,616823891524,1), (5103000,1075074992524,1), (5273219,537751148162,0), (8344739,635951621687,1), (8845319,616140882662,0), (8855039,647150155187,1), 
  (8991119,3421121162,0), (10206000,221186813149,0), (10716300,243583880149,1), (11566800,280912325149,1), (12757500,333172148149,0), (15070979,537191221487,1), 
  (15309000,445157483149,1), (17860500,557142818149,0), (18030719,817714485662,1), (18550739,859922291687,1), (19221300,616868330149,1), (19440000,934426744399,0), 
  (20922300,691525220149,1), (21602819,896104220162,0), (22258919,294582992162,1), (23133719,929699820662,0), (24256379,738764824487,1), (25515000,893098823149,0), 
  (27094500,192523900024,1), (27216119,1019288088662,1), (27361919,406568327162,1), (28236719,1041685155662,1), (29427300,1064809670149,1), (30383100,696146837149,0), 
  (30618000,39210643774,1), (32319119,53414574287,1), (32464919,518553662162,1), (33169500,151195978774,1), (33339719,75811641287,0), (34462379,962735494487,0), 
  (34635600,882789062149,0), (35599500,565808350024,0), (35721000,263181313774,0), (36411239,174012114812,1), (39473039,241203315812,0), (39973619,221392576787,0), 
  (40824000,487151983774,0), (40994219,243789643787,1), (43137479,75251714612,1), (43375500,599137318774,1), (44736300,658862830774,1), (44955000,976421245024,0), 
  (45222419,798516999662,0), (46097219,355774978787,1), (48357000,47876175649,1), (48478500,823107988774,0), (48988800,845505055774,0), (50058000,122533065649,0), 
  (51540300,957490390774,0), (52322879,276825317612,1), (53581500,1047078658774,1), (53751719,523752981287,0), (56133000,81205144399,0), (57712500,458489070649,1), 
  (57834119,613341249287,0), (58684500,193190479399,0), (60045300,252915991399,0), (60997979,467200387112,0), (61236000,305175814399,0), (63082919,112606822787,0), 
  (63957719,747723651287,0), (64297800,439558216399,1), (64477739,789931457312,0), (65253600,70895383399,1), (65367000,794445075649,1), (66339000,529146484399,0), 
  (67529819,826113385787,1), (67675619,213393624287,1), (67699800,588871996399,1), (68040119,837311919287,0), (68890500,641131819399,1), (69060719,859708986287,1), 
  (70183379,668773990112,1), (71203979,691171057112,1), (71442000,753117154399,1), (73288919,336577492787,1), (73872000,89870676274,1), (73993500,865102489399,1), 
  (75286379,780759325112,0), (77735819,1050084055787,0), (77745539,3234478937,1), (77881619,437364294287,0), (78858479,859149059612,1), (78975000,313841346274,1), 
  (79266719,5820806912,1), (80562600,742807393399,0), (81818219,61813474412,1), (82158300,145596712024,1), (82984619,549349629287,1), (83008800,182925157024,0), 
  (83961479,971134394612,0), (86046419,616540830287,0), (88043879,1060722662612,0), (88217100,904549024,1), (88330500,724454241274,1), (89064479,5260880237,1), 
  (89812800,481552717024,0), (90768600,112889884024,0), (91854000,571140985024,0), (92024219,285784144412,1), (94170600,262203664024,0), (95095739,383984617937,0), 
  (95596319,364173878912,1), (96835500,19879841899,0), (97127219,397769479412,0), (97467300,817508722024,0), (98317800,854837167024,1), (98536500,94536731899,0), 
  (98803919,896504167787,1), (99678719,453762146912,0), (100699319,476159213912,0), (100801379,262827150737,1), (100869300,966822502024,0), (101821979,285224217737,0), 
  (101825100,598159669024,0), (105802319,588144548912,0), (106191000,430492736899,0), (107163000,165194145649,0), (111007379,486797820737,1), (112027979,509194887737,0), 
  (112266000,389164815649,0), (113456819,756122551412,1), (113967119,767321084912,1), (114112919,154601323412,0), (114817500,501150150649,1), (117130979,621180222737,1), 
  (117134100,192212829649,0), (118559819,868107886412,1), (119215919,266586658412,0), (119799000,1027747856899,1), (119920500,725120820649,1), (122472000,837106155649,0), 
  (123162239,999903960437,1), (123662819,980093221412,0), (123672539,1011102493937,0), (126870419,434564660912,0), (127340100,640154169649,0), (127745219,1069681489412,1), 
  (128265239,34030446062,0), (128867879,878746493237,0), (128935800,42943488274,1), (129041100,714811059649,1), (129154500,360501902524,0), (129888479,901143560237,1), 
  (131327039,101221647062,0), (131463119,535351462412,1), (131487300,154928823274,1), (132848219,103807975037,1), (133368239,146015781062,1), (133970879,990731828237,1), 
  (134991479,1013128895237,0), (135229500,319173981274,1), (135739800,341571048274,0), (136420319,182197709537,1), (136430039,213206982062,0), (136566119,647336797412,1), 
  (136930619,193396243037,0), (137076419,658535330912,1), (137781000,431159316274,1), (139141800,490884828274,0), (140097600,122221995274,1), (140332500,543144651274,0), 
  (141022739,313993783562,0), (141533039,325192317062,1), (142179419,770520665912,1), (142762500,957757022524,1), (143394300,677527053274,0), (144244800,714855498274,1), 
  (144350100,308864220274,0), (145435500,767115321274,1), (145605719,383771312537,1), (147748979,215233383362,0), (149323619,927300134912,1), (149688119,473359580537,0), 
  (150538500,991085991274,0), (151729319,518153714537,1), (152118000,290511068149,0), (154290539,605155654562,1), (154450800,84937988899,1), (154791119,585344915537,0), 
  (154936919,1050484003412,0), (155406600,794134005274,1), (155641500,137197811899,1), (157958100,906119340274,1), (159393539,717140989562,0), (159553800,308908658899,1), 
  (159659100,980776230274,0), (159894119,697330250537,0), (160039919,84610489037,1), (160623000,663795518149,0), (161254800,383565548899,1), (162105300,420893993899,1), 
  (163057979,551189388362,0), (165609479,607182055862,1), (165612600,164216495899,1), (167427000,962423078149,1), (168399000,697124486899,0), (169089239,929913126062,0), 
  (169589819,910102387037,1), (169599539,941111659562,0), (169759800,756849998899,0), (170712479,719167390862,0), (170715600,388187165899,1), (172141319,966095054537,0), 
  (173267100,500172500899,0), (174192239,1041898461062,0), (174794879,808755658862,1), (174968100,574829390899,0), (175815479,831152725862,0), (175932000,257848678774,0), 
  (176053500,1033080491899,0), (176563800,1055477558899,0), (177254039,31230812687,1), (177390119,465360628037,1), (177754619,11420073662,0), (178605000,67206977524,1), 
  (178775219,33817140662,1), (182736000,556476238774,0), (182857619,123405408662,1), (183469979,999130728362,0), (183878219,145802475662,1), (185000879,1032726328862,1), 
  (185068800,350903159524,0), (185174100,1022770730899,0), (185287500,668461573774,1), (186259500,403162982524,0), (187596119,689331298037,0), (187960619,235390743662,1), 
  (188811000,515148317524,0), (190390500,892432243774,1), (190512119,291383411162,1), (191362500,627133652524,0), (191872800,649530719524,0), (192655379,122845481987,0), 
  (193675979,145242548987,1), (193914000,739118987524,1), (195615119,403368746162,0), (196465500,851104322524,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 2866736631151, [
  (1677359,641559448688,1), (3232019,1249476876113,1), (7517459,2115410885438,1), (8879339,2027961596588,1), (13982339,82216400963,0), (14288400,377862560776,0), 
  (17860500,2180826454276,0), (22826459,2745328394813,0), (29291339,712133910338,0), (29638019,1446339984863,0), (32375700,1962143980651,1), (34148520,844945097851,1), 
  (35721000,1494916277401,0), (37746119,258984363488,0), (39844019,788426141738,1), (42184919,1379193222488,0), (43817760,1701342578251,0), (50050019,130512298613,0), 
  (50236200,1276233803776,0), (51200219,420785397113,0), (51710519,549568532363,1), (53581500,809006100526,1), (57312360,967527563626,0), (60361859,2517313809938,0), 
  (61137720,2610891616726,1), (61678260,1015432401376,1), (67563839,670139409713,0), (69060600,2154696542776,1), (71442000,123095923651,1), (72666839,1957970762213,0), 
  (75172860,281617386751,1), (76407959,99674855438,1), (78677039,241173362588,0), (78998220,1924981439851,0), (85730400,867798401401,0), (85957200,3137989998151,1), 
  (86921100,1468786365901,0), (87730020,2020791115351,0), (89302500,2670762294901,1), (91327619,846907372238,1), (94575719,1666622248988,1), (99678719,2954453601488,0), 
  (101533619,188993529113,1), (103590900,181888224526,0), (104781719,1008708405863,0), (105292019,1137491541113,0), (110395019,2425322893613,0), (115259760,2191278418876,0), 
  (121678200,1766169644401,0), (123451020,648970761601,1), (124886459,2633343059813,1), (125023500,1298941941151,1), (131351339,600148575338,1), (133120260,1505368242001,0), 
  (136454339,1887979927838,0), (137361539,2116927723838,0), (139538700,1080259467526,0), (150012119,2722661733488,0), (150440220,2414917280476,1), (150651900,2378045072026,0), 
  (152110019,18526963613,0), (158363100,1958722206526,1), (158363219,1596631414613,1), (160744500,3160698135526,0), (164475360,85643050501,0), (165321119,119002694738,0), 
  (168569219,938717571488,0), (173672219,2226548923988,1), (175032900,671824065151,1), (176223600,1272812029651,1), (177414419,3170958582488,0), (178605000,2474787958651,1), 
  (184932839,1188071584088,1), (190035839,2475902936588,0), (190943039,2704850732588,1), (192893400,3219490436401,0), (196046039,759105536963,1), (204021720,357186749851,1), 
  (210794519,1894281324863,1), (210980700,1570195308151,0), (211944719,2184554423363,0), (212753520,452996425351,1), (215897519,3182112677363,1), (218056860,1261489068001,0), 
  (218902619,706925703488,0), (222093900,2867980912651,1), (222422760,1309393905751,1), (224005619,1994757055988,0), (227253719,2814471932738,0), (230995919,525305043113,0), 
  (232186500,417057428026,0), (232356719,868726737113,0), (235917360,575578891126,1), (236098919,1813136395613,0), (239742720,2218942944226,0), (239954400,2182070735776,1), 
  (240283260,623483728876,1), (246701700,198374954401,0), (249627539,1347028545713,1), (253777860,3123245262376,1), (257603220,1533032767351,1), (257814900,1496160558901,0), 
  (262278119,1952762555363,1), (264335400,475849728901,0), (264376019,2482204333613,0), (264562200,2746041325651,0), (265526100,1076837693401,1), (267381119,7017359738,0), 
  (267907500,2278813622401,1), (272484119,1294848712238,0), (275463720,847122590476,1), (275732219,2114563588988,0), (280835219,168818393363,0), (282422700,2060131148776,0), 
  (282690119,636934869113,1), (285768000,1592903445526,0), (285938219,1456649745863,1), (289498860,1751424908626,1), (289680419,2401059404363,1), (293324220,161212413601,0), 
  (297651359,963517286813,0), (298106039,647120201963,1), (299206019,1571434714238,0), (300056400,2337605923276,0), (301247100,2938593887776,0), (302056020,257022089101,1), 
  (302301839,1706003758463,1), (303628500,906993268651,1), (308312039,3222782906963,0), (313415039,1277037711338,1), (317916900,1651695746401,0), (318143700,688310795026,1), 
  (318518039,2564869063838,0), (318800459,3067286232938,0), (319107600,2252683710901,0), (319916520,2804688460351,1), (321489000,221083091776,1), (325219860,379604554876,0), 
  (329313719,2702486597738,0), (329585760,427509392626,0), (334416719,756741402113,0), (336271619,1224857877863,0), (337777020,2118778283476,1), (338158919,1701151060613,0), 
  (339519719,2044572754613,0), (343080360,2927270926126,1), (347117400,1300186222651,0), (348364919,1043237217488,1), (353637900,279875392651,0), (356335859,2839271648063,0), 
  (360940860,2241360749251,0), (361438859,893526452438,1), (361893539,577129367588,0), (364766220,651148254226,0), (366541859,2181357804938,1), (366996539,1864960720088,0), 
  (371644859,235612609313,0), (372099539,3152792072588,1), (372689100,194953180276,1), (375070500,1396929109276,0), (377484959,1709464046063,1), (384750119,524949534113,1), 
  (387998219,1344664410863,1), (389358900,2141631587026,0), (389853119,1812780886613,1), (392931000,711018932401,1), (401946419,1631160226238,0), (406369019,2747280731738,0), 
  (407219400,1455721410151,0), (410791500,25108755526,1), (411472019,801535536113,0), (414522360,183630218626,0), (415475039,1165052376338,0), (417255419,2261077735613,1), 
  (418888260,231535056376,0), (420123359,2769280813688,1), (420578039,2452883728838,1), (421678019,143621692988,1), (425306700,3040002830026,0), (425681039,507138533213,1), 
  (425963459,1009555702313,1), (426270600,1370799197776,0), (427079520,1922803947226,0), (428652000,2572775126776,1), (430784039,1794969885713,0), (431066459,2297387054813,1), 
  (432382860,2731296589876,0), (436169459,351641859188,1), (436419900,1104211886401,1), (436748760,2779201427626,1), (442940400,83901056401,1), (443167200,2354092653151,0), 
  (446682719,3220418772113,0), (450243360,2045386413001,1), (454068720,455173917976,0), (455527919,2219083234988,1), (458290019,2916147506738,0), (465053519,1389458544863,0), 
  (468103860,1359476236126,1), (470156519,2677289897363,0), (470836919,2849000744363,1), (471929220,3002840289226,1), (473704859,123627274313,1), (478661400,1945657250776,1), 
  (478807859,1411458626813,1), (478888200,982272299401,1), (479262539,1095061541963,0), (479852100,2546645215276,0), (480362519,2019376054238,0), (484365539,2382892894463,1), 
  (484647959,2885310063563,1), (490330260,721470897001,1), (496215839,2139946931588,1), (497016119,2988626904113,0), (500094000,3062710967401,1), (507861900,1594147727026,0), 
  (514212419,861261048113,0), (514382400,573836897026,1), (518635019,1977381553613,1), (519315419,2149092400613,1), (521685360,2535322253626,1), (523227719,3136429770863,1), 
  (524418419,203347204988,1), (528841019,1319467710488,1), (532844039,1682984550713,0), (533433600,488914684651,0), (534242520,1040919434101,1), (537492359,53636439938,0), 
  (538229459,239656524188,0), (539047019,661553867363,0), (539545860,1849412076751,1), (543371220,259199581726,1), (543582900,222327373276,1), (543911760,1897316914501,0), 
  (549797339,2727869940338,1), (550103400,2435593091401,1), (550330200,1472208140026,1), (551294100,3036581055901,1), (554900339,782124744713,1), (557406360,1163501899876,0), 
  (561772260,1211406737626,1), (569154600,2350670879026,0), (569963520,2902675628476,1), (572896919,2737015409363,1), (575659019,200503132988,0), (576809219,490776231488,0), 
  (577319519,619559366738,0), (579303900,2084083567651,1), (581912219,1778607583988,1), (585970859,2587304644313,1), (586051200,100387786276,0), (589396500,2866736631151,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 288176846974, [
  (2167020,1842918431524,1), (3942659,741943785437,0), (8294400,1348793509849,1), (12304019,230813683262,0), (16363739,1839171950162,1), (18030719,151179667262,1), 
  (19845119,2911307104637,0), (20412000,2569878047599,1), (25515000,2331909210724,0), (27359759,896545761812,1), (28747019,386348870762,0), (31128419,2594326392512,0), 
  (31445939,733005696662,1), (40143600,356301259099,1), (41463900,1418784344224,0), (48025019,1014711028262,0), (48988919,2986275065012,1), (53751719,935077012262,1), 
  (57524159,1917789802937,1), (57663900,509347883599,1), (58559760,2170588114249,0), (58956660,2906580621499,0), (60555600,2638002459724,1), (63787500,2163931208224,1), 
  (64059660,2668611784624,0), (67166939,1516903041662,1), (69945239,3015017967662,0), (73426619,853576574012,1), (83746019,1798608373262,1), (84709919,536595861887,1), 
  (89472719,1718974357262,1), (89942400,774868667974,1), (94021020,793055915899,1), (95045400,536899831099,0), (98801759,2464340451812,1), (101935260,1764641274874,1), 
  (105666239,565338764537,1), (107163000,1757984368849,0), (107435160,2262664945249,1), (109034100,1994086783474,1), (109147619,1637473919012,0), (111105659,3093635820437,1), 
  (112266000,1520015531974,1), (115457400,2818601031724,1), (116662259,2856289124312,0), (118049519,2346092233262,1), (119086200,3080522287474,1), (120430919,1320493206887,1), 
  (121451400,2385102244849,1), (123526739,957287437037,1), (125193719,2502871702262,1), (126554400,2147133407974,1), (128966159,252007944812,0), (129292200,2604584613724,1), 
  (130535820,599259072274,1), (131657400,1909164571099,1), (134522759,14661248687,1), (135910019,2738040905762,0), (137781000,330171347599,1), (138291419,1712441879387,0), 
  (138608939,3084697731662,0), (143054219,2894820374762,1), (145310760,1358694435499,0), (147306600,1826108780974,1), (152409600,1588139944099,0), (156469439,243069856037,1), 
  (157808520,2668810277149,0), (158832900,2412654192349,0), (160914719,53192499137,1), (162461700,2674575448099,1), (162911520,2430841440274,0), (164826900,1979155405474,1), 
  (170825760,168850251124,0), (173048519,524775187637,1), (174329939,635018528537,1), (178775219,445141171637,1), (181156500,3157801056349,1), (191872919,2888287896887,1), 
  (194968739,2525082127037,1), (200408159,1819802634812,0), (206287020,2024894600899,0), (207311400,1768738516099,0), (207352019,1072259047637,0), (208769519,1308672532637,0), 
  (211390020,1786925764024,1), (212829239,2917030799537,0), (214201260,2996479959874,1), (216043200,1792690934974,0), (218268659,2211751307312,0), (219429000,2989823053849,0), 
  (221300100,3225925468474,0), (224804160,22958245249,0), (226403100,2987956631599,1), (227593919,438608693762,0), (230689739,75402923912,0), (232356719,1620987189137,0), 
  (234171119,1147538078387,1), (236455200,840815587474,1), (237698820,2069066594149,1), (241558200,602846750599,1), (242801820,1831097757274,0), (243923400,3141003256099,0), 
  (245454419,830557366262,0), (245771939,2202813218537,1), (252031619,1539486750887,0), (257576760,2590533120499,0), (260933519,2248105065137,0), (262679760,2352564283624,1), 
  (263076660,3088556790874,0), (263314919,1222506038762,0), (263632439,2594761891037,0), (267907500,2345907377599,1), (268077719,2404884534137,0), (268179660,2850587953999,0), 
  (269778600,2582009792224,0), (269892119,1931435423387,0), (273010500,2107938540724,0), (278794019,2640053737637,0), (279830700,434868748099,1), (280280520,191134740274,0), 
  (284271239,1251248941412,0), (284933700,196899911224,0), (285938219,2796833206637,0), (287752619,2323384095887,1), (289710659,545969449187,1), (293422500,1156063193224,0), 
  (296654519,3032002410137,1), (298072019,34839347012,1), (299035919,2006403383762,1), (300952260,2184586281124,0), (305613119,2715332768387,1), (306055260,1946617444249,0), 
  (307571159,937918121687,0), (308051100,2414031789724,0), (311555160,2444641114624,1), (313154100,2176062952849,0), (315932519,426788019512,0), (317213939,537031360412,1), 
  (319577400,3000577201099,1), (321659219,347154003512,0), (323206200,28921908724,0), (323656020,3018764449024,1), (324449820,1257172915399,1), (325431659,1329866794187,0), 
  (325571400,2567078414224,1), (328309200,3024529619974,1), (330674400,2329109577349,1), (330988259,1092520098062,1), (331967160,1492765767124,1), (332375519,582323207012,0), 
  (333566100,1224187605349,1), (334756919,2790300728762,1), (335074439,928980032912,1), (341334119,265653565262,0), (341901000,512147516974,1), (343292159,1721815466687,0), 
  (352934939,1320928705412,0), (353824200,1834685435599,1), (357380219,1131051348512,0), (359194619,657602237762,1), (366709259,1876417443062,0), (367031520,2612817609649,0), 
  (368096519,1366220552012,1), (370795439,1712877377912,0), (374945760,350826420499,0), (375240719,1523000021012,1), (377055119,1049550910262,1), (380048760,112857583624,0), 
  (380173500,344169514474,1), (380445660,848850090874,1), (385276500,106200677599,0), (388655939,2104826050412,0), (391434239,369364428287,0), (398443320,2656989602899,1), 
  (399564900,733318553599,0), (402430259,2660314788062,1), (403817519,2150117897012,1), (405235019,2386531382012,1), (409294739,761313100787,1), (413218260,182848417999,1), 
  (418321260,3178456129249,0), (420290759,3052263460562,0), (421678019,2542066569512,1), (423424260,2940487292374,1), (423821160,442903251499,0), (424376939,2888723395412,1), 
  (428822219,2698846038512,1), (435472200,1260760593724,0), (435922020,1017026585899,1), (437837400,565340551099,1), (440575200,1022791756849,0), (442237439,47095519787,0), 
  (442940400,327371714224,0), (446682719,3090794711012,0), (446921820,2013073926649,1), (448043400,89402877349,1), (448497119,2617345600262,1), (459270000,1506017365099,0), 
  (460097939,439044192287,0), (461696760,2772509289874,0), (464543219,249166835387,0), (466357619,3009294272762,0), (466799760,2534540452999,0), (473872259,994532929937,0), 
  (479297520,611079746524,0), (482403719,641115507887,0), (483950700,616844917474,0), (485194320,1845095924149,1), (487211760,1582665105499,0), (490297320,1607127087274,0), 
  (491418900,2917032586099,0), (492711660,2080688775874,0), (493120019,876284711387,0), (494310600,1812110614099,1), (494537519,1112698196387,1), (497814660,1842719938999,1), 
  (498597239,2721056463287,0), (500264219,1033064180387,1), (502078619,559615069637,0), (502645500,1100070525724,0), (504036659,2015776971062,0), (509593259,1778430274937,0), 
  (510709320,655251739774,1), (510980519,1268233383887,0), (511830900,1965157238599,1), (513361919,242634357512,0), (513679439,1614890209787,0), (514568700,2422608444349,0), 
  (521897159,2407725643562,1), (523697400,3182553370474,1), (530984160,1912710773374,1), (531222419,634583030012,1), (534318239,271377260162,1), (535815000,1170061360099,0), 
  (535985219,1816961525387,1), (537686100,1406163774724,1), (537799619,1343512414637,0), (540918000,932092523224,1), (546021000,694123686349,0), (549400439,2398787554787,0), 
  (553291020,2010896434024,1), (554084820,249304900399,1), (559187820,11336063524,0), (560309400,1321241562349,1), (564562019,2444079401387,1), (566433000,2975824886974,0), 
  (573962760,770771426749,0), (575958600,1238185772224,0), (579065760,532802589874,0), (582422519,2836028073887,1), (586164600,762248098474,1), (589396500,288176846974,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 9037250074249, [
  (2775719,5134835344337,1), (6066900,815971133374,0), (6399540,4101786766474,0), (6690719,11156417160587,0), (7352219,13043577435587,1), (8202719,5461237044962,1), 
  (9548219,13779826699337,1), (10659719,8467213768712,0), (10664280,1614368307949,0), (10767600,11127183795124,1), (11013300,1452791442499,0), (11226600,7836207356374,1), 
  (11502540,11198857372099,0), (11618100,9974668055749,1), (12950219,11474795220587,0), (13800719,3892454829962,1), (15123719,7666775379962,0), (15870600,4212089358874,1), 
  (15974219,84434989337,0), (17180219,11055319288712,1), (17234219,2344534080587,1), (17328719,4615866268712,1), (17860500,12858749631124,0), (18451080,9745333149949,0), 
  (18824400,11552565126499,1), (18935219,1192018341212,1), (19157040,826215717724,0), (21999719,783775506212,0), (22113000,7096170934249,1), (22661219,2670935781212,1), 
  (23927400,4637470690249,0), (25122780,10045930822324,1), (25401719,12490909069337,1), (26913719,6795728953712,1), (27386219,4140224852462,0), (28023300,6426806738749,1), 
  (28179900,12887057035249,0), (28236600,12810222652624,1), (28259219,1102153566212,0), (28628100,936518310124,0), (29722140,5192295811099,0), (30788219,1835193373712,0), 
  (31208580,6469762101199,1), (32637719,8255389656212,0), (33339600,5895128216374,0), (33615540,9257778232099,1), (33974640,13441882156099,1), (34870500,3820599885499,1), 
  (35040719,5959986546212,0), (35891219,12389811197462,1), (36039719,5950358177462,0), (36890219,12380182828712,1), (37378800,7761298647499,0), (38229300,6608782908124,0), 
  (39077640,6526787719849,0), (39860219,9700607805587,0), (39973500,10917670491124,0), (40564080,7804254009949,1), (40937400,9611485986499,1), (41372219,4005427689962,0), 
  (42132780,1007781076699,0), (42481800,846204211249,1), (43086600,9368080824499,1), (44226000,5155091794249,0), (46097219,5474716761212,1), (48081719,11136197586212,0), 
  (48293219,6210966024962,1), (49499219,3169685282462,0), (50292900,10945977895249,0), (50349719,9599509933712,0), (50498219,3160056913712,0), (51254219,7318549376837,0), 
  (51835140,3251216671099,0), (53751719,7294478454962,1), (55239300,11582798204374,1), (55728540,7316699092099,1), (56087640,11500803016099,0), (56357219,3861002158712,0), 
  (56938140,10348287276724,0), (59421719,3452759323712,1), (59705100,12203635421374,1), (60342300,4667703768124,1), (61190640,4585708579849,0), (62086500,8976591351124,0), 
  (63050400,7670406846499,0), (64245780,13078866978574,0), (67643219,4888349104337,0), (67854719,13975282584962,1), (68210219,4504177191212,1), (68493719,11318173755587,1), 
  (72405900,9004898755249,0), (77841540,5375619952099,0), (78794219,6674411507462,0), (79096500,13950606647374,0), (79644719,13104236158712,1), (80495219,5521895768087,0), 
  (80537580,9684674426824,1), (81818100,10262556281374,1), (82455300,2726624628124,0), (82944540,12472690557724,1), (82952219,8527872491837,1), (83303640,2644629439849,0), 
  (84790080,3922095729949,1), (85220219,6991184839337,0), (86354219,6222841013087,1), (86565719,1297609451837,0), (86707800,10976210973124,1), (86921100,3347461845124,0), 
  (87197040,6710111860849,1), (87771719,12268493751212,0), (88452000,1272933514249,0), (88622219,4686153360587,0), (89302500,120417774874,0), (89526719,2405192803712,1), 
  (90377219,8835017454962,0), (91810800,4061116536874,1), (92591219,1996949968712,1), (93441719,8426774619962,0), (93555000,8370004119874,1), (95369400,5911303875874,1), 
  (96564780,11319764007949,1), (98355719,426563025587,1), (99206219,6856387676837,1), (99621900,148725178999,1), (99701219,8745152679962,1), (99954540,3434540812099,0), 
  (100551719,1162812289337,1), (100817280,5557185311074,0), (101663219,9862364400587,1), (103080719,1895852096837,1), (105057540,10531611417724,0), (105276719,2632101360587,1), 
  (105416640,703550299849,1), (106127219,9061926011837,0), (106312500,5094433071124,0), (106482719,13602985659962,1), (107333219,6020645269337,1), (109034100,1406382705124,0), 
  (109425600,3544843404499,0), (109938719,2587168973087,1), (110519640,7800620905474,1), (111415500,12191503676749,0), (112006080,9078087195574,0), (112152719,9761266528712,0), 
  (112379400,10885319172124,1), (113574780,2281614262324,1), (113664719,4066086413087,1), (114137100,8503453310749,1), (115668000,6428924979874,1), (116631900,5122740475249,0), 
  (117539219,13117715874962,1), (118389600,2740874613874,1), (118412219,10079644588712,0), (118781100,4879335313249,0), (121791719,3230344005587,0), (122067540,1493461672099,1), 
  (123641219,9650540288087,0), (124838219,10396417920587,1), (127170540,8590532277724,1), (128425500,3153353931124,1), (129016080,39937449949,1), (130863719,11095758437462,0), 
  (130933800,7094052693124,1), (131147100,13477468606999,0), (131423040,2827953580849,0), (131714219,3513418046837,0), (132375719,5400578321837,1), (132678000,11402940276124,0), 
  (134119080,7137008055574,0), (134492400,8944240032124,0), (135683219,824214654962,0), (136036800,178958256874,0), (136250219,440042741837,0), (137100719,6869867393087,0), 
  (137951219,13299692044337,0), (138824219,10261620758087,1), (139085219,12531348218087,1), (139935719,4949007827462,0), (140147219,23776266212,1), (141353219,10994660565587,0), 
  (141988140,7194033674224,1), (142884000,11584916445499,0), (143202719,3402691806212,0), (143847900,10278731940874,0), (145043280,1675027031074,0), (145392300,1513450165624,1), 
  (148950900,3363637504624,1), (150538500,1212274791124,0), (151086719,6735070230587,0), (151129080,12111023351824,0), (151937219,13164894881837,0), (152432219,1041494843087,0), 
  (153046800,5152973553124,0), (153282719,7471319494337,1), (153543719,9741046954337,0), (154394219,2158706563712,1), (155811719,8204359301837,0), (156232080,5195928915574,1), 
  (156662219,622018911212,1), (158639040,7983945046474,1), (158858219,1358268174962,0), (159213719,5899327823087,1), (159894000,2546766699874,0), (160064219,12329152474337,0), 
  (160914719,4746812083712,1), (161063219,12319524105587,1), (161819219,2465851526837,0), (162615600,12870881375749,0), (162669719,8895676178087,0), (162903780,5496526587949,0), 
  (163252800,5334949722499,0), (164883719,2057608691837,1), (164997000,9643837305499,0), (165734219,8487433343087,1), (166395719,10374593618087,1), (167156280,13746112932949,0), 
  (167718600,5955786939499,0), (169797719,8069562139337,1), (170270219,5414058038087,0), (170648219,487221748712,0), (171143219,2375986751837,0), (171396540,4708373997724,0), 
  (173105219,3493198472462,0), (173672219,3109026559337,1), (175649040,12957960342724,0), (176277719,13687715304962,0), (176499540,11805444603349,0), (176858640,1977383485474,1), 
  (177569219,2692760083712,1), (178345080,3254849775574,1), (180530219,3800343435587,0), (180752040,6042865906474,1), (180867600,4818676590124,1), (181380719,10230168086837,1), 
  (182007000,605687559874,0), (184256219,5279260875587,1), (184728600,10929802235749,1), (185016780,3555447447949,1), (185106719,11709085526837,1), (185295719,2239584861212,1), 
  (185579100,9777286496374,1), (186214140,3311875394224,1), (187700580,4589341684324,1), (188981219,6748549946837,0), (189831600,4014707799499,0), (189831719,13178374598087,0), 
  (190223100,6153168498874,0), (190682219,5596034207462,1), (191816219,4827690381212,0), (192027719,13914623861837,0), (193233719,10873343119337,1), (193509540,2767294857724,0), 
  (193517219,3675174641837,1), (194988719,1010042171837,0), (195083219,3281374359962,1), (195839219,7439866823087,0), (196465500,9037250074249,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 9665728990403, [
  (170219,8635720039189,0), (850500,7360697511653,1), (1701000,5055666032903,0), (1908900,4492213893653,0), (2551500,2750634554153,0), (3402000,445603075403,0), 
  (3402119,4256160229564,1), (3793619,8396358792064,1), (4252500,12152736638528,1), (7132979,7607756877964,0), (7824719,12275243426689,0), (8278319,11660568365689,0), 
  (8505119,11353230835189,1), (9355500,12334712807903,0), (10413900,9466229189903,1), (11056500,7724649850403,1), (11907000,5419618371653,0), (12055439,1560075763489,0), 
  (15592500,9443313672278,1), (16794000,6186999361028,1), (17180219,13609735335439,1), (18046739,2782686027364,1), (18252119,2815756264564,0), (19561500,12698665146653,1), 
  (19769400,12135213007403,0), (21410939,2894567672239,0), (21572579,11394209172589,1), (22283219,6694640899189,0), (24448500,13466046136028,0), (25471919,11715064932814,1), 
  (26675579,4479114736339,1), (27216000,5965546879778,0), (30928079,12728701081339,1), (31241819,8566973486314,0), (32602500,5379179222903,1), (34870619,3649572998314,0), 
  (35494319,2804394789439,0), (35721000,10939562176028,0), (35907239,6604185584239,1), (36172800,5044368746903,0), (36571500,8634530697278,1), (39293219,11668656195439,0), 
  (40159739,841606887364,1), (41107500,10353194519153,1), (42003479,2391106689214,1), (42481919,2676915187189,0), (43685579,9453130032589,0), (44677800,10018384043153,0), 
  (45076500,13608545993528,0), (45528300,7713352564403,0), (46777500,8998483036028,1), (47628000,6693451557278,0), (48251819,13540988782564,0), (48626939,8050559137864,1), 
  (48788579,2538035596339,0), (49612500,1315044773528,1), (50463000,13022178336653,1), (51313500,10717146857903,1), (51358979,3725598597964,0), (51664500,9765864025403,0), 
  (51837419,4011407095939,1), (52504319,7778410085689,1), (52687919,2858891356564,0), (53581500,4570396247903,1), (53751719,6088053667939,0), (54033300,12687367860653,0), 
  (56133000,11667466853528,1), (56940419,11108477701564,1), (56983619,1708493858314,0), (58020239,4663106444239,0), (58117500,6289060069778,1), (59818500,1678997112278,1), 
  (61384439,4774988089114,0), (61687800,5954249593778,0), (62086619,8805564463939,1), (62937000,7239380065403,1), (64638000,2629317107903,0), (65798579,7512050892589,1), 
  (67473000,8958043887278,0), (68323500,6653012408528,1), (69174000,4347980929778,0), (69697919,7832906652814,1), (70364819,11599909642564,0), (70739939,6109479997864,0), 
  (70901579,596956456339,0), (71442000,12213395361653,1), (71612219,9909553224814,0), (71893800,6318201932528,0), (71982000,10749883311653,1), (72832500,8444851832903,0), 
  (74800919,917812216564,0), (75154079,8846542801339,1), (75864719,4146974527939,0), (77679000,9321996226028,1), (79720319,12934401551314,0), (80133239,2722027304239,0), 
  (81194400,13806697822403,1), (81249300,8987185750028,1), (81337500,13418867129153,1), (84199619,6864485323939,1), (84591119,11004683886439,0), (84823319,6019307115064,0), 
  (87675300,5583557396903,1), (88622219,871403479189,1), (89302619,13961555929564,0), (89699400,4768548076778,0), (89754300,13961201046278,1), (90693000,2075685904778,1), 
  (91332479,5606019014839,0), (93555119,8198977232689,1), (93725219,7968474084814,1), (93838500,7562893255403,0), (93946619,12339175795189,1), (94591739,11153589818614,1), 
  (95584979,13855605359839,1), (96180300,10557572693153,1), (96913919,12988898118439,0), (97977719,2205895387939,0), (98259300,4923051300653,1), (98347500,9354732679778,0), 
  (100687979,6940510923589,0), (101166419,7226319421564,0), (102370079,14002534266964,0), (103834800,3824454426278,0), (105913800,12202098075653,0), (106002000,2621614412903,1), 
  (106269419,311224985314,0), (106312619,4923406183939,0), (106709400,704413627403,1), (107559900,12411547190528,1), (110713439,7989900414739,1), (110772900,3703650493028,0), 
  (111601739,2115440072989,0), (111699000,1193727327278,0), (113190300,6493438243778,0), (113445479,3664939874839,1), (114965939,2227321717864,1), (115127579,10726963218214,0), 
  (115357500,5290598230403,1), (115838219,6027394944814,1), (116064900,3373397444903,0), (117697979,11914526219839,1), (118548479,10762010480464,1), (119380079,4964384521339,0), 
  (120230579,3811868781964,0), (122545800,9162422061278,0), (122800979,4999431783589,0), (123719400,10652444219903,0), (123774300,5832932147528,1), (124483079,12061455126964,1), 
  (124569900,8347412741153,1), (124713000,7959582047903,1), (125420400,6042381262403,0), (125563500,5654550569153,0), (127782900,13651681085528,0), (129559500,8836726441028,0), 
  (130200300,2429303794403,1), (131050800,124272315653,1), (132848219,11001410241064,0), (133074900,13321428037403,0), (133714739,174360932989,1), (137240579,8785884078214,1), 
  (137781119,4316818952689,1), (138404819,3471640743814,0), (138705300,7403319090653,0), (139555800,5098287611903,1), (141723000,3895447598528,1), (142181939,7383313183489,1), 
  (142203719,12335902149814,0), (142573500,1590416119778,0), (142668000,1334301511028,0), (142884119,11413889558314,1), (143054219,11183386410439,1), (143280900,13685380376153,0), 
  (144792900,9587546636153,0), (144913979,3058352643589,1), (145392419,3344161141564,1), (145435500,7845967296653,1), (145643400,7282515157403,0), (146493900,4977483678653,1), 
  (146596079,10120375986964,1), (147306719,5420807713564,0), (148060800,10072302908153,1), (148911300,7767271429403,1), (150495419,10441231747189,1), (150935400,6952262109278,1), 
  (151162319,196069695064,0), (151699079,3205281550714,1), (151785900,4647230630528,0), (154148400,12256530453653,1), (154998900,9951498974903,1), (155641500,8209919635403,1), 
  (155849400,7646467496153,1), (156033119,12278517072064,0), (156265319,7293140300689,0), (159191939,12357328479739,1), (159353579,6844804938214,1), (159583500,11538446712278,1), 
  (159850919,11775723655939,0), (159894119,2375739812689,1), (160064219,2145236664814,0), (160434000,9233415233528,0), (160517819,1530561603814,0), (160744619,1223224073314,0), 
  (162445500,3781832847278,0), (162653400,3218380708028,0), (163503900,913349229278,0), (164146500,13183934931653,1), (164294939,5442234043489,0), (164354400,12620482792403,1), 
  (164997000,10878903452903,1), (164997119,9472810418314,0), (165167219,9242307270439,0), (165388619,13613008980814,1), (166033739,12427423004239,1), (167026979,1117273503589,1), 
  (167505419,1403082001564,0), (168939000,195265487903,1), (169419719,3479728573564,1), (170286239,6664844307364,0), (171801000,6450816664778,1), (172008900,5887364525528,1), 
  (172129979,8214344109214,1), (172859400,3582333046778,0), (173275319,12267155596939,0), (173502000,1840753707278,1), (173812079,1264202410714,1), (175276800,6372120797528,1), 
  (176688000,7218197654153,1), (177444000,5169280784153,1), (177711419,1585058170939,1), (179455500,13729863439778,1), (180306000,11424831961028,1), (180513900,10861379821778,0), 
  (181156500,9119800482278,1), (181304939,10416249339739,1), (182177219,204157524814,0), (182398619,4574859235189,1), (182630819,13601647505689,0), (182857619,13294309975189,1), 
  (183043739,3389273258614,1), (183249119,3422343495814,1), (186043500,9887181471653,1), (186407939,3501154903489,1), (186429719,8453743869814,1), (186656400,8226095294903,1), 
  (187501619,11671929840814,1), (187960500,4691713694153,1), (189018900,1823230076153,1), (189869400,13530363639278,1), (191362500,9483752821028,0), (194548500,849031726028,0), 
  (195388319,10326076456939,1), (195399000,12556165289153,0), (195925079,13335288312589,1), (196249500,10251133810403,1), (196465500,9665728990403,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 20172854857387, [
  (4048499,11076740064506,0), (10376219,13755429277706,1), (13977360,21352407056212,1), (14594580,5680272728362,0), (17656380,12340600527487,1), (22963500,7070570662387,1), 
  (24450779,25060135540556,1), (25685219,17795300237831,0), (28747019,8514515599706,0), (32547539,1638589367531,1), (33135599,11185925766131,0), (36095339,16506908958656,0), 
  (39157139,7226124320531,0), (39759779,3878109425306,0), (42821579,19819221862556,0), (45382799,24506581364381,0), (49805280,19219299729862,0), (54397980,16598842890862,1), 
  (54772319,17904485939456,1), (58174200,20609597663887,1), (65785079,13268079765056,1), (66300120,14665389418912,1), (68846879,3987295126931,0), (69089760,15128822063587,0), 
  (69361920,21325717218037,1), (71408099,8674654628756,0), (72151560,21789149862712,1), (72423720,2764147941787,1), (76238820,22072686065662,0), (77531699,15334982427881,1), 
  (77735819,11353343841956,1), (77769720,12791901427537,0), (80797619,2072559203831,1), (80831520,19452229226662,1), (85015980,7536429655987,0), (88145939,10064952562781,0), 
  (90323100,2266399790887,0), (91810379,22658050104806,0), (93044819,15393214802081,1), (93384900,8926727590012,0), (94872179,13377265466681,1), (94915800,24867840027262,0), 
  (100495199,8783840330381,1), (103041720,18923631782287,0), (106822919,11462529543581,1), (107119379,1476023989556,0), (107362260,10106279788837,0), (108893160,825495150712,1), 
  (109918620,19670600629912,0), (114511320,17050143790912,0), (119070119,24783185141831,0), (122131919,15502400503706,0), (125193719,6221615865581,1), (125533800,15805426792387,0), 
  (126520499,18173810670131,1), (127064700,6524642154262,1), (128595600,22465754591512,1), (135603839,4933224586406,1), (136721520,16521546346537,0), (139268279,17526322128431,0), 
  (142572960,23645306790337,1), (143190180,7973172462487,0), (145095419,8951258406206,1), (145129320,7987730556037,0), (146660220,23928842993287,1), (155019539,8735659973156,1), 
  (155505539,7662867127031,0), (158567339,23603979564281,1), (159169979,20255964669056,1), (159213600,13403341356637,1), (161629139,14323194926156,1), (165293579,1694395392806,0), 
  (171120719,18341228745956,1), (176869980,5571087026737,0), (194895720,16958289153037,0), (199901639,11811923788781,0), (203303520,8424473362537,0), (210549780,3169001590987,0), 
  (215142480,548544751987,1), (215516819,22490285407706,0), (215856900,23120868801262,1), (217387800,13840084163137,1), (218578619,13209500769581,1), (222379139,6333574537406,0), 
  (222967199,15880910936006,0), (229834260,24300421000087,1), (230106420,5275419079162,1), (235214399,3979669458881,1), (235452420,15303172564912,0), (236983320,6022387926787,0), 
  (238276199,19920781896131,1), (240045120,12682715725912,0), (241542119,6658358672081,0), (244229580,766916155237,0), (245760480,16708028592487,0), (247291380,7427243954362,1), 
  (248005800,4777670928262,0), (249536700,20718783365512,0), (251067600,11437998727387,0), (251466239,6442760239031,0), (251952239,5369967392906,0), (261239699,13369639798631,1), 
  (263514060,21898335564337,1), (268106760,19277878725337,1), (269132220,12901087129162,1), (270629219,6767544373706,1), (272194020,19561414928287,1), (275255820,999845652037,1), 
  (277491539,15832730578781,1), (279440280,14305943156737,0), (281039339,5479153094531,0), (281641979,2131138199306,0), (282876419,20088199971956,1), (283216500,18316697929762,1), 
  (285938219,10807415333831,0), (287264999,22759610138381,0), (287809200,15696241090762,0), (289340100,6415456452637,1), (289738739,3931489101656,0), (290326799,13478825500256,0), 
  (292800539,19872601538906,1), (293286539,18799808692781,1), (297193860,19496250128587,1), (297466020,471248207662,0), (298724760,10215465490462,0), (298996920,16412360644912,1), 
  (300012779,22112121596681,0), (300255660,934680852337,1), (303317460,7595008651462,1), (305873820,17159329492537,1), (315025319,10916601035456,1), (318427200,6633827855887,0), 
  (319311839,2967881957156,1), (319958100,22574940293137,1), (321489000,13294155655012,1), (321887639,19981787240531,1), (322373639,18908994394406,1), (325435439,9628209756281,0), 
  (326038079,6280194861056,0), (329099879,22221307298306,1), (331661099,1686769724756,0), (333935460,23754492491962,0), (334722899,17627882162006,1), (335466360,14473707853837,0), 
  (336083580,24023470601362,1), (337614480,14742685963237,1), (337988819,4365458937956,0), (341789339,22711429781156,0), (348398939,3077067658781,1), (353637900,20172854857387,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 14396203336747, [
  (2517480,8662740826972,0), (4048380,24603853264222,1), (5579280,15323068626097,0), (7110180,6042283987972,1), (7416479,5546120324861,1), (10478279,21487232762111,0), 
  (24902759,744375802286,1), (37728180,22201767828472,0), (50928059,10134346142036,0), (51812579,9695176986611,1), (58174200,14832946143247,0), (77837879,19085147326361,1), 
  (88792200,5770532908372,0), (90323100,21711645345622,0), (92262359,23564187441911,0), (94915800,19091188506622,0), (95324159,14283402803786,1), (95902380,22638510634972,1), 
  (106924979,19194333027986,1), (119172179,7293091550861,1), (125533800,10028775271747,1), (127064700,747990633622,1), (129582180,20236425199222,0), (145197479,16683061890611,1), 
  (147374759,7841446407911,1), (148259279,7402277252486,1), (159621959,21162102006161,1), (162683759,11881317368036,1), (163261980,17834339763472,0), (164792880,8553555125347,0), 
  (166323780,24494667562597,1), (171222779,851135154986,1), (185647259,5330175270536,1), (188709059,21271287707786,0), (191770859,11990503069661,1), (198472680,6151469689597,0), 
  (200003580,22092582126847,0), (211672559,14720145610286,0), (214734359,5439360972161,0), (241644179,14390162156486,1), (251067600,5661347206747,0), (252598500,21602459643997,1), 
  (255115980,15868997134222,0), (256068659,18869202272036,1), (259130459,9588417633911,0), (267669479,23780132496236,1), (270731279,14499347858111,0), (282093959,3037275536411,0), 
  (283216500,12540046409122,0), (284747400,3259261770997,0), (285155759,18978387973661,0), (288795780,13466911698472,0), (290326680,4186127060347,1), (311181059,3146461238036,1), 
  (318427200,857176335247,1), (319958100,16798288772497,0), (320944680,20345610900847,0), (324006480,1784041624597,0), (325537380,17725154061847,0), (327068280,8444369423722,0), 
  (337206359,12536431577786,1), (341152679,2816477784236,1), (352515359,16576302537911,1), (353637900,14396203336747,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 6445081017607, [
  (686999,6728745898991,1), (6565860,10919268435307,0), (8096760,1638483797182,0), (9627660,17579596234432,1), (10110539,20481291605891,1), (11158560,8298811596307,0), 
  (23650499,177603801491,0), (41776560,24458295436807,1), (43307460,15177510798682,1), (58174200,6881823824107,1), (68046599,4326660463241,0), (75456360,22056210001057,0), 
  (76987260,12775425362932,0), (90323100,13760523026482,0), (91854000,4479738388357,0), (93384900,20420850825607,0), (94071899,13716630802991,1), (106557239,18188391871766,0), 
  (109619039,8907607233641,1), (124002900,11358437590732,0), (135406199,1924575027491,1), (135644339,18297577573391,0), (147891539,6396336096266,1), (150953339,22337448533516,0), 
  (161431499,11314545367241,0), (162275400,6335895315982,0), (165779460,4149754934557,0), (173916839,15786306436016,0), (187456799,20704515706991,1), (202521060,8407997297932,0), 
  (203003939,15895492137641,1), (228791099,8912459931491,0), (231852899,24853572368741,1), (237731760,21947024299432,1), (247400039,20044548799391,1), (252598500,13651337324857,0), 
  (257878199,9021645633116,0), (260939999,24962758070366,0), (271411560,19544938863682,1), (284747400,20530036527232,1), (296388839,22883377041641,0), (299212499,22451486932991,1), 
  (299450639,13602592403516,0), (318427200,18127951091482,1), (323019900,15507494252482,1), (353637900,6445081017607,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 7099004717183, [
  (1069319,14017395156454,0), (2721719,23918631876829,0), (6123600,11248061378933,1), (7288380,10947425193083,0), (11736900,8045280797933,0), (19391400,34249849187933,0), 
  (21432600,21620703033308,0), (22597380,21320066847458,0), (22691340,28545502865258,0), (23644019,6485314850704,0), (25685219,21188989336204,0), (29911680,28611245367083,0), 
  (30345840,12713576129633,1), (31687319,24390036810829,1), (33339719,34291273531204,1), (34700400,2585995716683,0), (37906380,31692708501833,0), (38000340,38918144519633,0), 
  (44396100,16161417952058,1), (45220680,38983887021458,0), (46996319,8558110075204,0), (48648719,18459346795579,1), (50009400,12958637371058,1), (53309340,7254291048383,0), 
  (54262019,16857956505079,0), (54650819,21660394270204,0), (56303219,31561630990579,1), (59705100,26534059606433,0), (60869880,26233423420583,0), (61916519,29960240700079,1), 
  (63228600,3232444394558,0), (63957719,2627420059954,1), (65318400,23331279025433,1), (66970800,1097257340558,1), (68618340,17626932702758,0), (68788440,6065380075133,0), 
  (71612219,15729704254954,1), (74674019,37785215983204,1), (76178880,36606065074958,1), (76272840,1795005967133,0), (76442940,32269948465133,1), (77225519,14128313964454,0), 
  (79266719,28831988449954,1), (83833380,20774138339333,1), (83927340,27999574357133,1), (84880019,27230598159454,0), (86921219,41934272644954,0), (89934300,37674467384933,1), 
  (90323100,5242847789558,1), (92534519,40332882354454,1), (93846600,23977727703308,0), (94575719,13000061714329,0), (97588800,21842540649308,1), (99236340,38372216011508,0), 
  (102230219,26102345909329,0), (105243300,6010613913683,1), (105292019,6121362511954,1), (106890840,22540289275883,1), (107843519,24500955618829,1), (108062219,14065922134954,1), 
  (109884719,39204630104329,0), (114715440,37183305038258,0), (122369940,21351378302633,1), (122472000,6007147700933,0), (123152519,8669028883204,1), (125193719,23372703368704,1), 
  (126092819,31851059755204,1), (128206800,551328832433,0), (130024440,5519451567008,0), (130807019,21771313078204,0), (133747319,2916848824579,1), (135861300,26755897222433,1), 
  (135910019,16494004166329,1), (137508840,1249077459008,0), (137781000,16379789355308,0), (138461519,34873597273204,0), (138680219,24438563789329,1), (143564519,29596288361329,0), 
  (146334719,37540847984329,0), (148886219,13883945965579,0), (149056319,29121417214579,1), (151219019,662077430704,0), (153090000,26752431009683,1), (160642440,26264734875758,1), 
  (162737100,7599872459558,1), (164195219,40088514355579,1), (166479300,5464685405558,1), (169298219,34811205443704,1), (172019819,26391774673954,1), (176952719,5876994513079,0), 
  (178046100,17972514113933,0), (183708000,5461219192808,1), (184607219,18979278708079,1), (187328819,10559847938329,0), (189491519,24137003280079,1), (191260440,4973523058883,0), 
  (191362500,31665787582808,1), (194084219,15183775746829,1), (197146019,37239287475079,1), (199017000,15833860847183,0), (202637819,36764416328329,1), (203099400,32612063663558,1), 
  (206671500,1934111558,1), (207570719,16249636167454,0), (209393219,41388344136829,0), (214326000,26206502501558,0), (218408400,948210192308,0), (228928680,37346101497083,1), 
  (232356719,38658701596204,1), (233085719,31899586733704,0), (237289500,20747217420308,0), (240011219,9724490665579,1), (243413100,24896274082058,0), (247665719,22826774860579,1), 
  (251892180,31886816415833,0), (252598500,31119859074683,0), (253667819,26027822335204,1), (255320219,35929059055579,0), (262974719,6994848124954,0), (263703719,235733262454,1), 
  (267201180,222962944583,0), (275289840,10529862097133,1), (279644400,402281684183,0), (282510180,10595604598958,0), (285938219,4265205584329,0), (287298900,26606850074183,1), 
  (290598840,20902503751508,0), (291940319,7466253058954,1), (293592719,17367489779329,0), (296994600,40182272309558,1), (297819180,20968246253333,0), (305907840,31275145405883,1), 
  (307249319,33670821448954,1), (308901719,1535563043704,1), (312303600,8518418838308,0), (316556219,14637847238704,1), (317916900,5315638257308,0), (319958100,34722987228308,1), 
  (322558319,17838894713329,0), (324210719,27740131433704,0), (336091680,25881602826458,1), (336525840,9983933589008,1), (337867319,2006967977704,0), (344086380,28963065961208,0), 
  (344350440,24626949351383,0), (345133019,10306814407579,0), (351834840,20356575243383,1), (355727819,4554634348954,0), (357841800,30031468271183,1), (358230600,39636343801433,0), 
  (359659440,34999591005758,0), (360442019,36511382797579,0), (360660719,26076349313704,1), (360830819,41313820562704,0), (362483219,9178562157454,1), (365496300,14199541535558,0), 
  (367143840,30729216897758,0), (370137719,22280846352454,1), (373539600,7972490330183,0), (374798340,14897290162133,1), (375751019,20679456061954,0), (380805300,24572183189933,1), 
  (383405519,33781740256954,1), (385446719,6448919616829,0), (386345819,14927276003329,0), (390107340,25269931816508,0), (392372100,37080011898308,0), (394000319,28029560198329,1), 
  (396114300,34944824844308,0), (397667880,2212569063083,0), (397931940,39912947578883,0), (398714519,17949813521329,1), (400755719,32653488006829,1), (401654819,41131844393329,0), 
  (405322380,28417137453083,1), (405416340,35642573470883,0), (411472019,25774788804454,1), (412976880,12585210717458,1), (413240940,8249094107633,1), (414023519,2117886785704,1), 
  (414242219,33719348427454,1), (415335600,31620726817058,0), (416793719,10062446408704,0), (419077800,29485539763058,0), (421896719,4785137496829,1), (426781019,9942862068829,1), 
  (428549940,18621735762008,1), (438299100,26161441735808,1), (439028219,14091918730579,0), (442041300,24026254681808,1), (442090019,36147430458829,0), (443594880,33330494026208,1), 
  (443858940,28994377416383,0), (443961000,13650146814683,0), (444641519,12490528440079,1), (444860219,2055494956204,0), (446682719,27194202925579,1), (449695800,8194327946183,1), 
  (455066219,33537372258079,0), (455236319,6738348381454,1), (457399019,20315503723204,1), (459950519,38695096830079,0), (461262600,20702156654558,1), (461991719,11362276189954,1), 
  (466924500,8190861733433,0), (467823719,41362347541204,1), (474579000,34395430123433,1), (475259519,22863170094454,0), (477300719,37566844579954,0), (478029719,30807729717454,1), 
  (482233500,18563503387808,1), (483132719,25530420805579,1), (495671519,1753934446954,1), (497542500,28936145042183,1), (498441719,9698494069954,1), (499535100,25615513227683,1), 
  (500264219,34837202039329,1), (500993219,28078087176829,0), (503277300,23480326173683,0), (506096219,22800778264954,0), (507918719,5902991108704,0), (510980519,27958502836954,1), 
  (515573219,19005275303704,0), (520506000,23476859960933,0), (523956719,25348444636204,1), (524588400,40255062777308,1), (528160500,7644933225308,1), (535108680,34616458956458,1), 
  (535815000,33849501615308,1), (538536719,16275632763079,0), (539897400,8591209306058,1), (542763180,18784532220833,1), (544538819,19476680237704,1), (547551900,34795777696058,0), 
  (553845719,443706027454,0), (555206400,18963850960433,1), (557247600,6334704805808,0), (558072180,29157173875208,0), (558778500,28390216534058,0), (559847819,3644753502079,0), 
  (561500219,13545990222454,1), (569154719,26648274417454,1), (572556600,16707346460183,0), (574087500,38762858188433,0), (578169900,13504565879183,1), (580211100,875419724558,0), 
  (584463719,10816347681829,0), (587865600,27079988114558,1), (588690180,7865962058333,0), (589396500,7099004717183,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 48939370284016, [
  (2721719,37125966023483,0), (9045119,12687196023608,0), (9703800,23849144854516,1), (31298400,52810330030516,0), (38782919,22625731563233,1), (41844600,34994396443141,1), 
  (48648719,43551124619108,1), (55630800,36699462045766,0), (56133000,46321713078391,0), (60555719,2461838785358,0), (63163919,48432129873233,0), (65836800,21231487648891,0), 
  (68655719,45186688212233,0), (73758719,27576994283483,1), (77225400,10689845903641,1), (83575919,32964155476358,0), (87431400,50192672824891,1), (87771600,47844713634391,0), 
  (89634719,27762081156608,1), (99123480,5272063535566,1), (105121919,13582915761983,0), (109884719,52118002746608,1), (121791719,11028716912858,0), (125193719,54259722278483,1), 
  (125533919,53085742683233,0), (126894719,48389824302233,0), (130296719,36650028349733,0), (132405840,14646474431416,0), (134994719,36143872410983,0), (143564400,47575015619266,1), 
  (148962240,28644330236041,1), (149914919,23921339675108,1), (150708719,21182053952858,1), (154197119,6526447246733,0), (155256480,2654406329941,1), (157032119,51714085271108,1), 
  (168070680,42479813230066,1), (174609119,46029274167983,0), (176385719,3251290958483,1), (184388400,40673919349891,0), (191872919,44042926881983,0), (194889240,41494647427291,0), 
  (194934600,22857985762516,0), (196635719,27607212548483,0), (205095240,26026673030416,0), (205140600,7390011365641,1), (208542719,41488728032858,1), (211150919,32488217802608,0), 
  (211389480,36749124316,0), (211944719,29748932080358,0), (216253919,14878523873858,1), (218926800,9095076968266,0), (221745719,11633082212858,1), (240521400,38056262144266,0), 
  (250727400,22588287747391,0), (251022240,38876990221666,0), (261228240,23409015824791,0), (261273600,4772354160016,0), (264853800,21945394159516,0), (273520919,37141830612608,0), 
  (274881719,32445912231608,0), (275233680,17493085358191,0), (282981719,20199960340358,0), (283386719,3096422350358,0), (284607119,51238147597358,1), (297901919,7977427604483,0), 
  (298695719,5238141882233,0), (302184119,45553336494233,1), (305019119,35770173200483,1), (312708600,39814209710641,0), (320986800,19327736953891,1), (321160680,30343402549441,1), 
  (321489000,28949987986516,0), (322914600,24346235313766,1), (331366680,14875428152566,1), (331695000,13482013589641,0), (336117719,41012790359108,0), (339859919,28099014811358,0), 
  (341220719,23403096430358,1), (341628840,54863207863291,0), (349320719,11157144539108,0), (349725719,49024407867233,0), (358185240,13890262349791,1), (364240919,53905413121358,1), 
  (364479480,42871139761816,1), (365034719,51166127399108,0), (368391240,53393089271041,1), (369732719,50659971460358,0), (371358119,26727357399233,0), (372016800,51929467605766,1), 
  (377622000,26332330780891,0), (388935119,21042546296108,1), (390711719,33235364404733,1), (406198919,19056199010108,1), (414318240,11272605144166,1), (419871600,14827481838766,1), 
  (420612480,40253482556191,0), (426270719,4762204208483,0), (428149800,49311810400141,1), (430077600,54330308760016,0), (430579919,44862597320108,0), (430818480,24785508159316,1), 
  (431373719,42123311597858,0), (443961000,8246699178391,1), (446682719,44265031129733,0), (453894840,49627893452041,0), (457050719,24192548603483,0), (459950400,7834219861141,0), 
  (467434919,27623077137608,0), (476745480,37635825350566,0), (484282800,46694153194516,1), (484456680,2739017471941,0), (484785000,1345602909016,1), (492949919,49516210130108,0), 
  (494488800,31226178797641,0), (497307719,50184033786608,0), (505877400,20684537052391,0), (509619719,46962011280983,0), (512227919,37961501050733,1), (513021719,35222215328483,1), 
  (516423600,2868603465016,1), (519345119,10783445328608,1), (522822719,17106365460983,1), (523389719,15149732802233,0), (524448119,48144552717983,0), (526629600,42371430386266,0), 
  (532137600,9592167427516,0), (540918000,53698747021516,1), (551124000,38230772624641,1), (558948719,41647373924108,1), (561057840,24641165580166,1), (572216400,2598905449891,0), 
  (572556600,250946259391,1), (577614240,38639021384791,0), (579360719,26179399527233,1), (582762600,39753773180641,0), (585684119,1740629527358,1), (589161719,8063549659733,1), 
  (603261119,51026619742358,0), (606096119,41243456448608,1), (606984840,37491482771416,0), (620524919,49040272456358,0), (623541240,51489338576041,1), (625287719,32604558122858,1), 
  (640596719,34746277654733,0), (642978000,8960605689016,0), (645699719,17136583725983,0), (652855680,49856847173191,0), (653184000,48463432610266,0), (657606719,31018099210358,0), 
  (669173400,48050953293016,1), (671376719,54176622049733,0), (679674240,48871681370416,0), (679719600,30235019705641,0), (685227600,52426558065016,0), (689880240,33403706973541,0), 
  (693505800,31940085308266,0), (712038719,8093767924733,0), (726553919,12974773178858,1), (735852600,27617362500016,0), (742101480,20264100258691,1), (746013240,30786049767916,1), 
  (760018680,24870119301316,0), (760347000,23476704738391,1), (770280840,9887097693916,0), (773274719,16660646052233,0), (778377719,54021753441608,1), (781439400,42815638881766,1), 
  (786837240,23884953498541,1), (790284719,12932467607858,1), (793686719,1192671655358,1), (798789719,38553779044733,0), (803487719,38047623105983,1), (805771800,26704770897016,1), 
  (806274000,36327021929641,0), (813304919,43434784298858,0), (816151680,22252462095691,0), (816480000,20859047532766,0), (817587119,26039891870483,1), (818796719,40189342637858,0), 
  (826413840,7269440488291,1), (827366400,695154754891,0), (837572400,40197981676141,1), (837999119,10571917473608,1), (842970240,21267296292916,1), (848523600,24822172987516,1), 
  (855262919,8585570187608,0), (862407000,33709364724016,0), (872613000,18241390327141,1), (875334719,49262376704108,1), (877035719,43392478727858,0), (879643919,34391968497608,0), 
  (880437719,31652682775358,0), (882546840,4651783282666,0), (886761119,7213912775483,0), (899103240,18649639087291,0), (899148600,12977422516,0), (899235119,19138795601108,0), 
  (904338119,1529101672358,1), (904656600,22204515781891,1), (905397480,47630516499316,0), (906114719,13721919780983,0), (928473840,17502100473916,0), (940879919,42958846625108,1), 
  (941673719,40219560902858,0), (945982919,25349152696358,0), (955236240,16031981881666,1), (955281600,52366121535016,1), (960789600,19586858576266,0), (962085719,24751586505983,0), 
  (966394919,9881178299483,0), (968409119,312816506108,0), (969570000,8722636852141,0), (979503840,50103831125791,1), (985986119,49598806721108,1), (1003249919,47612459435108,0), 
  (1004610719,42916541054108,1), (1012710719,30670589162858,0), (1013115719,13567051172858,1), (1014994800,11950703010766,1), (1025022719,27448566657233,1), (1025200800,51453529932016,1), 
  (1027630919,18448056426983,0), (1033689719,13245982107233,1), (1034748119,46240802022983,0), (1035636840,47486173920166,0), (1045842840,32018199523291,1), (1057341600,7627980202516,0), 
  (1058487480,35494105818691,1), (1059204719,35139115099733,1), (1071301680,20348711400691,0), (1071630000,18955296837766,1), (1081507680,4880737003816,0), (1081836000,3487322440891,0), 
  (1086258719,36015444784733,1), (1089660719,24275648832233,1), (1093969919,9405240625733,0), (1099461719,6159798964733,1), (1108326240,3895571201041,1), (1108371600,40229710854391,0), 
  (1113561119,49122869047358,0), (1114381919,48908067546983,0), (1114620480,32876448613066,1), (1124826480,17408474216191,0), (1127763000,16337639632141,1), (1132363800,26466802060141,1), 
  (1137640680,2263079798191,1), (1137969000,869665235266,0), (1147902840,42250859508916,1), (1153958400,457185918016,0), (1156339919,14058853435733,1), (1164459240,1277913995416,0), 
  (1165800719,52087784481608,0), (1173009719,11504654586608,1), (1175617919,2504144356358,1), (1176411719,54735659952233,1), (1178793000,48939370284016,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 23131391386729, [
  (680400,77166181946479,0), (1020719,40600803257327,0), (1263719,33235101163577,1), (2381400,53448621204604,0), (2721719,68443157171702,0), (3230280,36923914080679,1), 
  (4082400,29731060462729,1), (4422719,16883242515452,0), (6123600,33030895000729,0), (6123719,44725596429827,1), (6292080,41873665887679,1), (6366719,37359894336077,1), 
  (7484400,61698207549604,1), (7824600,9313334258854,0), (7824719,72567950344202,0), (8505000,63348124818604,0), (9525719,21008035687952,0), (10206000,39630564076729,1), 
  (10886400,14263086065854,0), (11226600,41280481345729,0), (11226719,48850389602327,1), (11395080,50123252232679,0), (11469719,41484687508577,1), (11907000,15913003334854,0), 
  (12927719,76692743516702,0), (12995640,54727307088079,1), (13096080,26405691490804,1), (13436280,53423086770679,0), (13608000,71597711163604,0), (14797080,2688130748929,0), 
  (14871719,17767126766702,1), (15114600,43784820057604,1), (15309000,47880150421729,1), (15454800,70802215337479,1), (16329600,49530067690729,1), (16498080,58372838577679,1), 
  (16572719,45609480681077,0), (17010000,24162589679854,0), (17078040,61326976164079,0), (17155800,47084654595604,1), (18030719,1415268118577,0), (18856800,23367093853729,0), 
  (19391400,54479819497729,1), (19731719,29257622032952,0), (19974719,21891919939202,0), (21432719,57099975947327,0), (21500640,15541771949329,0), (22258800,55334240940604,0), 
  (23133719,5540061291077,0), (23201640,71226479778079,1), (23376719,77576627767952,0), (23959800,31616680198729,0), (25077719,26016713111702,1), (25320600,60283992747604,0), 
  (25515000,64379323111729,0), (25583040,22141441025329,0), (26535719,61224769119827,0), (27284040,77826148854079,0), (27361800,63583827285604,0), (28236719,9664854463577,0), 
  (28479719,2299152369827,0), (28985040,54108588112204,0), (29937719,37507208377952,1), (30005640,55758505381204,1), (30180719,30141506284202,1), (31706640,32040944639329,0), 
  (33582719,6423945542327,1), (34088040,62358174457204,0), (35040719,41632001550452,1), (35283719,34266299456702,0), (35789040,38640613715329,1), (36741719,69474355464827,0), 
  (36984719,62108653371077,1), (38442719,17914440808577,0), (39803400,8075896307104,0), (40143719,45756794722952,1), (40652280,70953457753804,0), (41844719,73599148637327,0), 
  (42087719,66233446543577,0), (43545600,67060438673854,0), (43545719,22039233981077,1), (43714080,75903209560804,0), (45755280,79203044098804,1), (45927000,17975399921104,0), 
  (46607400,72010190480854,1), (47190719,70358239716077,1), (48648600,75310025018854,1), (49157280,31767922615054,1), (50349719,54006381067952,0), (50518080,60435235163929,1), 
  (50592719,46640678974202,0), (50858280,8050361873179,1), (51710400,857508255229,0), (52050600,27874903535104,1), (52050719,2446466411702,1), (52219080,36717674422054,0), 
  (52293719,74483032888577,1), (52536600,77814363730729,1), (52559280,63735069701929,0), (52731000,2507425524229,1), (53751600,4157342793229,0), (53751719,30288820326077,0), 
  (55695719,50765472146702,1), (56278800,57396637526854,1), (56813400,9107094600229,1), (57153600,36124489880104,0), (57322080,44967260767054,1), (57396719,78607826061077,1), 
  (57834000,10757011869229,1), (57979800,33679076784979,1), (59535000,66441719697979,1), (60555719,62255967412952,1), (60798719,54890265319202,0), (62256719,10696052756702,0), 
  (63957719,38538406671077,1), (64638000,74691306042979,0), (64706040,32453423956579,0), (65658719,66380760585452,0), (65726640,34103341225579,0), (65901719,59015058491702,0), 
  (66407040,8735863214704,0), (66484800,73895810216854,1), (67427640,10385780483704,1), (68185800,50178249474979,0), (69809040,40703010301579,1), (70761719,70505553757952,1), 
  (71004719,63139851664202,0), (71587800,2743127991229,1), (72462719,18945639101702,0), (73211040,72670157388454,0), (74163719,46787993016077,1), (74406719,39422290922327,1), 
  (74912040,48952596646579,1), (75864719,74630346930452,1), (76613040,25235035904704,1), (77565719,23070432274202,1), (77633640,26884953173704,0), (77808719,15704730180452,0), 
  (79266719,50912786188577,1), (79509719,43547084094827,1), (79775280,1863172114429,1), (80967719,78755140102952,0), (81716040,33484622249704,0), (82668600,77372421605104,1), 
  (82668719,27195225446702,0), (82911719,19829523352952,0), (84369600,53654860863229,0), (84369719,55037579361077,0), (84612719,47671877267327,1), (85730400,2919904841479,1), 
  (86070719,3477664704827,0), (86579280,65797466288179,0), (87771719,31320018619202,1), (87940080,15062510266429,0), (88014719,23954316525452,0), (89472600,61904447208229,0), 
  (89641080,70747218095179,1), (91173719,7602457877327,0), (91854000,12819408455479,0), (92874600,14469325724479,1), (92874719,35444811791702,1), (93555000,68504116284229,0), 
  (93700800,12023912629354,1), (94235400,43136638273354,0), (94575719,63287165706077,1), (95256000,44786555542354,0), (96276600,46436472811354,1), (96276719,11727251049827,0), 
  (96519719,4361548956077,0), (97977719,39569604964202,0), (98146080,31561682956429,0), (98486280,58579078236304,1), (99338400,51386224618354,1), (99678719,67411958878577,0), 
  (100164600,48940811523229,1), (100359000,53036141887354,0), (101379719,15852044222327,1), (101865600,25223250781354,1), (102740400,3951103134604,1), (103761000,5601020403604,0), 
  (104441400,59635810963354,0), (104781719,71536752051077,0), (104849640,44415324156829,1), (105024719,64171049957327,0), (105267600,57190397868229,0), (105462000,61285728232354,1), 
  (105607800,4805524577479,0), (106482719,19976837394827,1), (106550640,20697763414954,1), (108669600,9755276384479,0), (108864000,13850606748604,1), (108932040,51014993232829,0), 
  (109009800,36772671664354,0), (109884719,75661545223577,1), (110127719,68295843129827,1), (110565000,69535314577354,0), (110633040,27297432490954,1), (111585719,24101630567327,1), 
  (111653640,28947349759954,0), (112071600,41722423471354,1), (112334040,3579871749079,1), (113286719,51943984481702,0), (113354640,5229789018079,0), (114035040,59264579577829,1), 
  (114112800,45022258009354,0), (114987719,384069825452,0), (116688719,28226423739827,0), (117174600,49972009816354,1), (118457640,13479375363079,1), (118632719,48703075560452,1), 
  (119138040,67514165922829,0), (120090719,4508862997952,1), (121791719,32351216912327,0), (123492719,60193570826702,0), (123735719,52827868732952,1), (125193719,8633656170452,1), 
  (126894719,36476010084827,1), (127643040,28328630784079,1), (128838719,56952661905452,0), (129104280,28674327735679,0), (130296600,48498869397604,0), (130296719,12758449342952,1), 
  (130977000,23131391386729,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 61192511639377, [
  (4252619,43019728643951,0), (10376219,21837702528701,1), (32066399,74320323019001,1), (32217059,55583363377601,0), (45212580,59474656600477,0), (48162600,120336499792627,1), 
  (55136700,2027726209627,0), (56303219,115191477418076,1), (58752659,5831078670476,1), (63471600,14426369216377,1), (65828700,110216891669002,0), (73143119,119995648289576,1), 
  (77993399,41564612531501,0), (78144059,22827652890101,0), (93409200,115580855899627,1), (101107559,6449797646351,1), (104679659,99184853559851,0), (119070119,87239937802076,1), 
  (122472000,96677864667502,0), (123920399,8808902044001,0), (146081880,6204165952102,1), (162980100,82667432732002,0), (163757819,37752818370326,1), (180659160,101416639658452,0), 
  (189321300,54568579074127,0), (196417019,92927992924826,1), (219380519,76550137681076,1), (221980500,38809442806252,1), (230825819,15941674640951,1), (244616760,65300435909827,1), 
  (244944000,6053732318752,1), (245590380,74445229467727,1), (256851119,115082291716451,1), (268553880,41689518980227,0), (278575319,81973027528451,0), (288271019,27416571949826,0), 
  (288829800,122809642589752,0), (291809099,79634027164751,0), (303118200,108033177636502,0), (307628399,3895545470876,1), (311793300,90053932102252,0), (323724600,105596430073252,0), 
  (326081700,75277467149002,1), (328429080,117889006969852,1), (330591899,113627175604001,0), (331865219,44766699869951,0), (341403660,124345636999702,0), (353706059,78512360718851,1), 
  (354828719,28388844626201,1), (360699599,30500461433501,0), (367416000,41539085346877,0), (371668619,33193015497701,0), (376518899,80871465116501,1), (377792219,12010989382451,0), 
  (380241659,28760076011726,0), (382397760,120985143738577,0), (382725000,61738440147502,1), (391025880,77174872008352,1), (399633059,45756650231351,0), (405688500,28982729660002,1), 
  (406334880,97374226808977,0), (414533819,11028318067826,0), (422596559,29378794987601,1), (427937580,60020585108602,0), (434265300,125539285130377,0), (437497319,120759948200951,0), 
  (440912160,66477215138452,0), (446196600,14972297724502,0), (446682719,88986909028076,0), (466210080,47464229421727,1), (469160100,108326072613877,0), (479184660,53920859451577,0), 
  (484469100,2415942037627,1), (486826200,98206464490252,0), (494942519,6125360132951,0), (499097700,83371073920252,1), (504869760,30361011389827,1), (506387819,71626382469701,0), 
  (517906019,115856990266076,1), (527833260,123714786279202,1), (543469500,84667437488752,1), (544407599,25587104860376,1), (563833019,83101279778576,1), (567079380,120303224150227,0), 
  (578340119,11901803680826,1), (578693160,122161922967202,0), (584463719,116829262942451,0), (588682080,82949582449852,0), (595009800,22358797094752,0), (600064319,104902024869701,0), 
  (601303619,121633433813951,1), (606304559,24465438414476,1), (609876659,117200494327976,1), (613298099,102563024506001,1), (624607200,27781686942127,0), (630390719,84073552454951,0), 
  (642978000,26799015627502,0), (652231559,117819213303851,0), (653354219,67695697211201,1), (665614260,53290008731077,0), (666587880,62434802288977,1), (678767159,68066928596726,1), 
  (689551380,29679091801477,0), (690095819,66713025896576,0), (693157619,56122012838951,1), (694518300,90599860610377,0), (698007899,103800462457751,0), (699281219,34939986723701,1), 
  (706449600,106142358581377,1), (721122059,68685647572601,0), (724115700,96022750457752,1), (726463080,12524804901727,0), (732790800,78043504923502,1), (758986319,17579460165326,0), 
  (765122760,121531072246702,1), (783772319,99988668296576,1), (793468019,45432212717951,1), (803395260,108974716559827,0), (804913319,110933235054701,0), (812023380,65164444829602,0), 
  (846587700,5398618109002,0), (852662819,50855102565326,0), (884860200,118951747799002,1), (890157600,96315645435127,0), (897131700,104116357229002,0), (908402159,30397861536101,1), 
  (922792619,18452945778326,0), (925867260,18350584211077,0), (927793559,47394435755726,0), (928916219,123380405039951,1), (931249019,73274566632326,0), (934787099,125492021847251,1), 
  (949804380,120849152658352,1), (950606399,49753540153376,0), (954329159,123751636425476,1), (972767880,88093442170852,1), (973720559,14638725268226,1), (974843219,90624694552451,0), 
  (980714099,92736311359751,1), (984381660,89952140987827,0), (993043800,43104080403502,0), (1000256159,90995925937976,1), (1007332200,28327615450252,1), (1012629600,5691513086377,1), 
  (1019603700,13492224880252,1), (1020770219,57868984064951,0), (1034548319,73264167994076,0), (1042611059,91614644913851,0), (1048666500,120698719025002,1), (1057511819,56886312750326,0), 
  (1072276380,30225020309602,1), (1080475319,40508457506576,1), (1082297819,13186035504701,0), (1086611760,41279581552327,1), (1086939000,108142363338127,1), (1092552300,111345143919127,1), 
  (1105261319,122917665637826,0), (1114957019,68361210059201,0), (1115515800,78589433431627,1), (1126402319,7752747019076,0), (1127447100,94131931402627,0), (1128224819,106539810394076,1), 
  (1142075700,48977577908377,0), (1145126160,112881138329077,1), (1147460580,514377722977,0), (1150410600,61376220915127,0), (1151188319,90161955150326,0), (1157384700,69176932709002,0), 
  (1158551219,85711337979326,1), (1164422099,87822954786626,0), (1180392059,119456998828226,0), (1183847519,19227644327951,0), (1183964159,86082569364851,0), (1186447500,50273941476877,1), 
  (1187385599,71445099542876,1), (1198354619,74137653607076,0), (1203204899,121816103225876,0), (1209411000,17518230989377,0), (1210057380,85909728138352,0), (1210349099,55067244299126,1), 
  (1221318119,57759798363326,0), (1226168399,105438247982126,1), (1227441719,36577772248076,1), (1237987800,114074786459752,1), (1244281619,41381943119576,0), (1249919100,3507799053877,0), 
  (1250405219,20199917004326,0), (1252854659,36949003633601,0), (1253296800,8164655883502,1), (1267245119,25004087875826,0), (1269932580,35999730751102,1), (1272246059,53945577853226,1), 
  (1273368719,3822061760576,1), (1276260300,101518430772877,0), (1290548700,86741965819627,0), (1295209559,37567722609476,1), (1331883000,53003584017502,0), (1333073819,112571020579076,1), 
  (1346864760,6340157032327,0), (1347192000,73202938818127,0), (1356037319,96193165335326,1), (1369441080,104240794266727,1), (1370801880,108838725479602,1), (1392404580,71485083779227,0), 
  (1410663600,26436796395127,0), (1413482519,107668062644201,0), (1414041300,31093653224752,1), (1428329700,16317188271502,0), (1436446019,91290207400451,1), (1440601200,1481797701502,1), 
  (1446700500,15334516956877,0), (1450953119,20090731302701,0), (1459409519,74912352156701,1), (1469336760,41825510060452,1), (1480040219,108640335320576,0), (1492627500,75932581358752,1), 
  (1493273880,18214593130852,1), (1503003719,92262480076826,0), (1505453159,109011566706101,0), (1519843619,97066650948326,0), (1524693899,18635615190251,0), (1524844559,126008140925726,0), 
  (1527838200,84558251787127,1), (1527851160,113427066837202,0), (1530185580,1060306231102,0), (1531838099,77996241640376,1), (1533135600,61922149423252,0), (1540109700,69722861217127,1), 
  (1543160160,7516936260952,0), (1547808059,109630285681976,0), (1550801700,51802541299627,1), (1551380159,76255856218601,1), (1553149080,94414081120477,1), (1566123660,100870711150327,1), 
  (1570771559,93252430438226,1), (1571894219,43128914345576,0), (1592136000,18064159497502,1), (1593584399,95611534835876,1), (1593735059,76874575194476,0), (1594857719,26751059101826,0), 
  (1607445000,38263514298127,1), (1608635819,42146243030951,1), (1615745880,53699946158977,0), (1620270659,27122290487351,1), (1631054880,73899300959602,1), (1631599319,25768387787201,1), 
  (1652657580,36545659259227,1), (1654018380,41143590472102,0), (1658985300,102064359281002,1), (1673273700,87287894327752,0), (1688595660,10246578801577,1), (1711546200,74731538640877,0), 
  (1712008019,20865429852326,0), (1729917000,73748867326252,0), (1734971519,4487574608576,0), (1738509599,56705029823501,1), (1752553260,100239860429827,1), (1752880500,40993156838752,1), 
  (1753526880,109384653987727,1), (1768189500,61192511639377,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 88223743118989, [
  (1166400,66365805517489,0), (8709239,68111938888232,1), (12150119,48482429463707,0), (15411060,7506393431014,1), (21952620,82491320473039,0), (31382759,95272950916382,0), 
  (35380919,19978028914082,1), (38374560,50088817064764,0), (39037259,102370021522007,0), (40994219,109255537609457,0), (45927000,47279105009614,1), (60317460,48742193411389,0), 
  (61338060,92671240698514,1), (77599739,5876088961982,1), (85254239,12973159567607,0), (88801920,122380496800039,1), (90843120,84129105997414,1), (91854000,6334466900239,1), 
  (96349619,440720748707,0), (100443359,47206978712132,1), (101039400,23367436353739,0), (107265060,51726602589139,1), (107927759,40134171595757,1), (111765420,38853435056914,1), 
  (117539219,54116758288832,0), (124002900,65949859987489,0), (125193719,61213828894457,0), (134728920,81435858690664,1), (152171460,92962402569514,1), (153192060,10781964479764,0), 
  (154144739,76846795018232,1), (160744500,7972252424614,0), (161799239,83943865623857,1), (169333859,111080614162757,0), (169453739,91040936229482,0), (169929900,25005221878114,0), 
  (172894619,71411426804957,0), (175134960,9435340826389,0), (176155560,53364388113514,1), (180549119,78508497410582,0), (183708000,50554676058364,1), (188470919,35809955649707,0), 
  (188675039,52813808916107,1), (192127259,118201948257632,1), (196329539,59910879521732,1), (198098460,52017764460139,1), (199119060,95946811747264,0), (201738719,6075049573832,0), 
  (206671500,93137099692114,1), (230689739,21708015697607,1), (238344239,28805086303232,1), (245878859,55941834842132,1), (245998739,35902156908857,1), (265220039,123784514972357,0), 
  (270629219,69948685024457,0), (275562000,94774885216489,0), (276326759,70160239542632,0), (295473420,1184367996289,1), (312915960,12710911875139,1), (314889239,99775792359482,0), 
  (321489000,53830247107114,1), (322423859,803055521507,0), (322543739,106872862965107,1), (324113519,57484183975457,1), (330198239,113969933570732,0), (330674400,70863216560614,0), 
  (335879460,55293335508889,0), (342921600,93573842498614,0), (344452500,96412670740864,1), (345217259,7924389616382,0), (347174219,14809905703832,1), (357074039,82839876862982,1), 
  (362483219,29004046915082,1), (367416000,12885608997739,1), (406623359,78870832183382,1), (421762259,78895095672632,1), (423719219,85780611760082,0), (425964539,20604026936732,1), 
  (431373719,92877682365707,0), (433619039,27701097542357,0), (434775600,11684566279864,1), (436306500,14523394522114,0), (437983200,77684723252614,1), (439028219,99974752971332,0), 
  (441273539,34798168147982,1), (446682719,107071823576957,1), (457739100,54266989913614,0), (460436400,35247880554364,1), (483288239,3692374929482,1), (498477359,37926194074007,0), 
  (510164039,98671803598607,0), (523227719,51933044256332,0), (529837200,121904932410739,0), (552800700,38377870667614,0), (567367859,101799829524632,0), (569057519,32371472601707,0), 
  (572216519,97354296132332,0), (575253900,122050513346239,1), (584463719,108709609101332,0), (586709039,43533024277982,0), (592118219,115806679706957,0), (594363539,50630094883607,0), 
  (599772719,122903750312582,0), (621691200,40015656191989,0), (636378239,19524301665107,0), (637948019,96245108052332,1), (641447100,16597922852989,1), (641967120,97231390192414,1), 
  (643912859,46661050204007,1), (644144400,123688298870614,1), (644654700,82598079825739,0), (648761519,42215516811707,0), (651567359,53758120809632,0), (667618200,125180503459489,0), 
  (668663219,60667900386332,0), (687374100,101762770120489,0), (687894120,56286752083039,1), (713034900,125326084394989,1), (725306519,113186222867957,0), (728112359,124728826865882,0), 
  (732961019,120283293473582,0), (736508700,708803606989,0), (747453539,66462021619232,0), (752862719,12626191671332,1), (779748120,100506961241164,0), (781925400,854384542489,0), 
  (789944400,39745291597489,1), (791038019,112077034787957,0), (798692519,119174105393582,1), (806347019,161690622332,1), (819133560,110686881466639,0), (823998539,11323242298607,0), 
  (865060560,69742243357264,1), (871602120,18617685022414,1), (881798400,83965500755614,1), (882892019,71132396678582,0), (905952719,28458118406957,1), (910987560,28797605247889,1), 
  (917529120,103782532289914,1), (927725400,43020862646239,0), (930957419,93678377510957,0), (933951060,71380028881639,0), (940492620,20255470546789,0), (967091519,23090687963582,1), 
  (978857460,112615828862014,0), (979878060,30435390772264,1), (996615900,44658648170614,0), (999580619,81238139951207,1), (1010394000,70208102350864,0), (1024784460,71671190752639,0), 
  (1025805060,115600238039764,0), (1042542900,3714010061239,1), (1046795519,32934732173582,1), (1054450019,40031802779207,1), (1056321000,29263464241489,0), (1065506400,46296433694989,0), 
  (1070711460,30726552643264,0), (1076125619,26099360630582,1), (1076232420,61782432398164,1), (1088469900,88878857328739,0), (1091701919,116607374852207,1), (1099195920,104364856031914,1), 
  (1100717100,111589483266739,0), (1111433400,5351795585614,0), (1115686019,96808367624207,1), (1116638460,115891399910764,1), (1117659060,33710961821014,1), (1123340519,103905438229832,0), 
  (1125211500,30901249765864,0), (1130995019,111002508835457,0), (1145122920,63420217922539,1), (1146644100,70644845157364,1), (1148175000,73483673399614,0), (1152670619,97070066686832,1), 
  (1157360400,90516642853114,1), (1160325119,104167137292457,1), (1163586060,118875809088514,1), (1171138500,116066097033364,0), (1192571100,29700207047989,1), (1194102000,32539035290239,1), 
  (1195778700,95700364020739,1), (1199885519,48766658909207,0), (1209513060,77931170979139,1), (1214013420,65058003446914,0), (1217065500,75121458923989,1), (1231455960,76584547325764,0), 
  (1238498100,114865054315489,1), (1252446419,13426886816582,1), (1259940420,24113365337539,1), (1261461600,31337992572364,0), (1273271519,54754541434832,1), (1277382960,35639909216389,1), 
  (1291739519,7822020799832,0), (1305867420,109278212605039,0), (1308919500,119341668082114,0), (1313415119,119999064028082,1), (1321069619,986649256832,1), (1330352100,32975778096739,0), 
  (1354846500,78397029972739,1), (1356523200,15448873326364,1), (1360630019,71695656250457,1), (1379486700,58031296960114,0), (1397881919,22161742946582,1), (1399242600,34613563621114,1), 
  (1400773500,37452391863364,1), (1401538259,104553735554507,0), (1422206100,77195987254864,0), (1424903400,58176877895614,0), (1437175019,16556876929832,0), (1444829519,23653947535457,0), 
  (1445169600,119778410888614,1), (1448377200,59669082484489,0), (1455409739,22253944205732,0), (1466505119,9721505386832,0), (1470830400,17232239786239,1), (1474159619,16818575992457,0), 
  (1474426919,93132449002832,1), (1482081419,100229519608457,0), (1489735919,107326590214082,0), (1491096600,78833772779239,0), (1517267700,61306868008864,0), (1521374519,94624653591707,0), 
  (1537543620,118522602009289,1), (1539609239,100321720867607,1), (1558359119,94886352654332,0), (1558626419,45090740287832,1), (1563194700,20362229899489,1), (1571894219,15355834211957,1), 
  (1573935419,59284881499082,0), (1609121700,105527077166989,1), (1616154239,45182941546982,1), (1622856060,87757884125389,0), (1632085200,22000015423864,1), (1635171419,116061446344082,1), 
  (1638827759,72343953575132,1), (1642558619,46844643939332,1), (1642825919,123158516949707,0), (1643030039,14052884839232,0), (1646482259,79441024180757,1), (1648439219,86326540268207,1), 
  (1650480419,4146102178457,1), (1652361120,79215749424289,1), (1677501900,22145596359364,1), (1692699239,116153647603232,1), (1698288120,38271111314914,0), (1700353739,123250718208857,0), 
  (1707888359,24277981370882,1), (1708484400,103618927048114,1), (1711449119,110718279389957,1), (1714710060,5868607906639,0), (1723027259,24302244860132,0), (1727025419,75116808234707,0), 
  (1730681759,31399315465757,1), (1732638719,38284831553207,1), (1736652960,4521984253264,0), (1737673560,48451031540389,0), (1744215120,123435958582414,1), (1754411400,62674288938739,0), 
  (1765137420,78160287641914,1), (1768189500,88223743118989,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 98569100520692, [
  (8845319,86665936752796,1), (10206000,52347153499442,1), (10988579,45240881556271,0), (11056500,69513572143817,0), (15309000,29236179988817,0), (19197119,65026370554546,1), 
  (25515000,109123718344442,1), (26365500,180651611942,0), (30618000,86012744833817,1), (33339719,81643394478046,0), (39852000,20172033647567,1), (41674500,56957216456942,0), 
  (53251139,9351368121496,0), (55161000,76948598492567,0), (56915579,4296243446896,1), (61236000,73456389146942,1), (65124119,24081732445171,1), (70470000,7615677960692,1), 
  (77735819,88303722277171,0), (79266719,40698756368671,0), (91854000,60900033460067,1), (100699319,4776660534046,1), (102842579,89461090714396,1), (123662819,47359084167796,0), 
  (148769579,48516452605021,0), (168068639,96154000913371,1), (169589819,6414446058421,0), (173947500,36408351870692,1), (181336439,103942580962621,1), (189256500,93184916715692,0), 
  (204299939,20415519219496,0), (204565500,23851996183817,1), (211069919,109756112986921,0), (213995639,55209362803996,0), (219874500,80628561028817,1), (237289500,95839457980067,0), 
  (250226939,105580366486996,0), (252598500,26506537448192,1), (259922639,14264724694621,1), (263587079,9209600020021,0), (267907500,83283102293192,1), (270459000,8672872849442,1), 
  (271795619,28995089018296,0), (286618500,82615856338817,0), (295974000,19227490673192,1), (302923919,27866836768171,1), (305849639,99429571962121,1), (309514079,94374447287521,0), 
  (316264500,50440736486942,1), (319117439,107218152011371,0), (325887419,70449260401921,0), (326592000,6671134986317,0), (331695000,109669646852567,1), (336798000,86558673341942,1), 
  (347004000,40336726320692,0), (352107000,17225752810067,1), (357210000,120224264676317,0), (363649619,73215298176421,1), (365044439,66273513901996,1), (368712000,58124174749442,0), 
  (372519000,50891344144442,1), (374740139,101067357486496,0), (377500500,25328025113192,0), (382725000,4669397123192,1), (386977619,56421497402671,1), (394777919,72087045926296,0), 
  (398034000,61445961968192,1), (399330000,45567819062567,0), (410971439,25328875792621,0), (414639000,102344383907567,1), (417741419,114669469560046,1), (432904619,15476859293296,0), 
  (440661179,93755728311646,0), (440704919,31142407816921,1), (446682719,91470107624296,0), (486588179,52811090202271,0), (492609719,50525469514921,1), (509595419,32780193341296,1), 
  (522085500,43101030988817,0), (526054500,81174489536942,1), (532515179,11866452092896,0), (538536719,9580831405546,1), (547722119,102279492085171,0), (555478679,54448875726646,1), 
  (570685619,18752430342046,1), (583321500,17988319615067,1), (591948000,65995366202567,1), (601405679,13504237617271,0), (607427219,11218616929921,0), (616612619,103917277609546,1), 
  (630390719,53801040563671,0), (632772000,7217063494442,1), (637753500,107763229840067,1), (642978000,87104601850067,1), (647332679,98669084884771,0), (648081000,63993628339442,1), 
  (653062500,38430309308192,1), (653354219,96383464197421,0), (658287000,17771681318192,1), (663390000,120770193184442,0), (678699000,51437272652567,0), (704214000,61991890476317,0), 
  (722244719,98021249721796,1), (734832000,49435534789442,0), (736128000,33557391883817,1), (739186679,16779808666021,1), (751437000,90333956728817,0), (765450000,36879179102567,1), 
  (768171719,57076611612421,0), (768784079,63256522324396,0), (768852000,105544853680067,1), (777357119,23665786915171,1), (780759000,93655743947567,0), (785113679,101944655933521,0), 
  (789604319,21154515777796,0), (791135219,99659035246171,0), (799470000,92988497993192,1), (814098719,16131973503046,0), (822919619,42097373213296,1), (830088000,80432142306317,0), 
  (831040679,61000017824146,0), (832234500,81720418045067,1), (858883500,31090603810067,1), (860638079,107476731482521,1), (870241439,120320436206371,1), (881458319,65374724935921,0), 
  (882989219,17769759027421,1), (889501500,18534248123192,1), (904421819,107957148569671,1), (920119500,5977892436317,0), (925864139,114169641681496,0), (935428500,62754457281317,0), 
  (937737119,2790520628296,1), (943933500,108309158348192,1), (952492079,25587455263771,1), (954261000,64539556847567,1), (962095439,38431159987621,1), (964467000,18317609826317,0), 
  (968865419,1662268378171,1), (971791139,73225003572121,1), (975455579,68169878897521,1), (979776000,75094174671317,1), (985058939,81013583621371,1), (989860500,26419882129442,1), 
  (995085000,5761254139442,1), (996381000,115992596610692,1), (998419079,110752302531271,1), (1000188000,108759766005692,0), (1006627619,4428306152671,1), (1008022439,123596007255121,1), 
  (1025703000,119314383829442,0), (1041012000,49981463297567,0), (1056321000,106758028142567,0), (1057617000,90879885236942,0), (1063645139,117445212730246,0), (1074181500,88924363543817,0), 
  (1075518119,6066091677046,0), (1088129819,70288081509046,0), (1089490500,19591443011942,1), (1090341000,36757861656317,1), (1102248000,24868751923817,1), (1104799500,76368007856942,0), 
  (1105650000,93534426501317,1), (1113236579,71445449946271,0), (1117557000,81645316768817,1), (1120108500,7035087325067,0), (1120959000,24201505969442,1), (1129609919,47520263060671,0), 
  (1134056819,29343443399671,0), (1136200079,114027873580021,1), (1144408619,7703877201421,1), (1150726500,120588217015067,1), (1152573419,90102686694421,1), (1155499139,35555936511496,1), 
  (1165063500,31636532318192,1), (1168766939,43344516560746,1), (1195681500,19080176631317,1), (1201426139,120720783778996,1), (1221463919,91740472218796,1), (1224389639,37193722035871,1), 
  (1236627119,118657347328921,0), (1244383679,70826730970396,0), (1256917500,120076950634442,0), (1285956000,75640103179442,1), (1290354419,93378257743171,0), (1301265000,6307182647567,0), 
  (1306368000,109305694513817,0), (1311349500,83742375482567,0), (1314468000,104649415386317,0), (1317870000,47205604586942,1), (1321677000,39972773981942,0), (1328481119,36768071110171,1), 
  (1336237679,115046940128521,1), (1336281419,52433619633796,0), (1341967500,71186019795692,0), (1359201179,31519878385396,0), (1363797000,91425813745067,0), (1374408119,121932918377671,0), 
  (1379106000,22092893213192,1), (1382208419,11488981524421,1), (1393119000,94747600963817,1), (1394415000,78869458058192,1), (1396521000,37303790164442,0), (1405128179,116684725652896,1), 
  (1405171919,54071405158171,0), (1408428000,25414680431942,1), (1410979500,76913936365067,1), (1411830000,94080355009442,0), (1423737000,82191245276942,1), (1427139000,24747434477567,0), 
  (1428091679,33157663909771,1), (1441597500,64357580678192,1), (1442448000,81523999322567,1), (1443298619,123570703902046,1), (1451055179,75740087543521,0), (1457076719,73454466856171,0), 
  (1457757000,12191078790692,1), (1473066000,68967643635692,1), (1486552500,88959025671317,1), (1489225619,82626065792671,0), (1496982179,34795449434146,1), (1503003719,32509828746796,1), 
  (1512189119,125208489426421,1), (1517170500,76402669984442,1), (1535152619,41681427683296,0), (1542909179,119960296701646,0), (1547399819,39170156545921,1), (1547788500,63846314297567,0), 
  (1558116119,84263851317046,1), (1565872679,36433234958521,0), (1571894219,34147614271171,1), (1588836179,79015658592271,0), (1593326819,124335003813421,0), (1594857719,76730037904921,1), 
  (1597239000,53075058176942,1), (1602220500,27511739145692,0), (1604043119,43319213207671,1), (1605339000,48418779049442,1), (1617821219,119312461538671,1), (1620648000,105195343894442,0), 
  (1639253819,83390365704046,1), (1640784719,35785399795546,0), (1651266000,92638988207567,0), (1663748219,78367823429296,0), (1681884000,80082632520692,0), (1683990000,38516964626942,0), 
  (1685180819,42445727594671,0), (1697193000,10749711988817,0), (1708144319,85028151228421,1), (1717159500,77459864873192,0), (1718010000,94626283517567,1), (1733319000,25293362985692,0), 
  (1748628000,82069927830692,0), (1755602219,122588032587421,0), (1760535000,70180818098192,1), (1763086500,121680074031317,1), (1768189500,98569100520692,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 140171476295558, [
  (3742200,53963298990308,1), (4768200,3516423761558,1), (4787399,160793876043154,1), (5670119,36232106010454,1), (9779519,210606100555204,1), (10546319,153307485556579,1), 
  (11329319,207191688429079,0), (12133800,185475454640183,0), (13608000,173169821675558,1), (18133319,215441274774079,0), (19491599,157448210469904,0), (19981080,182271865276208,0), 
  (20638800,206099420502683,1), (22269600,40662477831683,1), (22680119,56856071872954,0), (23315159,175141390749679,1), (24381119,58918468459204,0), (25318559,188157404760679,0), 
  (25741800,218473800020183,0), (29697599,169822589987404,0), (32122559,196406991105679,1), (35721000,226792132918058,0), (36061319,184243434350329,0), (36501599,178072176332404,0), 
  (39279600,81910409556683,0), (40325159,195765356612179,1), (41375880,223565628036458,0), (41391119,79542434321704,0), (41870160,26082097817483,1), (42328559,208781370623179,0), 
  (42751800,21514926033308,1), (46267319,196617813867829,0), (47784600,102534375419183,0), (49880880,5982788187083,0), (51597119,91916813839204,0), (52050719,108347239976329,1), 
  (52340760,30298553060483,0), (53071319,204867400212829,0), (53751719,110409636562579,0), (57518399,224728170216904,1), (58174200,185956680510308,0), (58385880,26606754049583,0), 
  (58401119,100166400184204,1), (59036159,218451719060929,0), (61392600,135532720799183,0), (63277319,217241779730329,1), (65418599,213132918298654,1), (70761719,131033602425079,1), 
  (74417519,50770365120829,1), (76229399,9207726953779,1), (77112119,122852762632954,0), (77855760,92170450647983,1), (78049559,13884893222554,1), (80287200,1372186040933,1), 
  (82918080,96682406946833,1), (82958760,104544830165483,0), (87318119,135227142150454,1), (87771719,151657568287579,0), (90153000,120578708726183,1), (91423080,117306372809333,1), 
  (95059559,34508859085054,1), (96526080,129680752326833,1), (98323200,230380048249058,1), (98658000,141202674588683,1), (99781319,76229505202204,0), (102400200,54994497283433,1), 
  (103426200,4547622054683,0), (103761000,153577054106183,1), (104781719,172281534150079,1), (105688800,174132273415808,1), (106482719,174343930736329,0), (110791800,186506652933308,0), 
  (110905200,75618463145933,1), (111767159,44179207522804,0), (111931200,25171587917183,1), (113770559,57195221533804,1), (114193800,194756239278308,1), (115824600,29319296607308,1), 
  (117709319,45031664778454,1), (119296800,207130618795808,0), (120771000,194824985831183,0), (123039119,178537470461704,1), (123492719,194967896598829,1), (124329600,49943262469808,0), 
  (127148519,114704659294579,0), (129843119,186787056806704,1), (130780559,77819187396304,0), (132834600,70567228332308,1), (133698719,207342276116329,1), (134719319,65655630640954,1), 
  (135159599,59484372623029,1), (137354519,127079038812079,1), (137937600,82941607849808,0), (140502719,215591862461329,1), (143435880,232846412674583,0), (145970399,93765986990029,1), 
  (146442600,103565573712308,1), (147790559,98443153258804,0), (148538880,7013986480208,1), (149033160,47737261973108,0), (149914800,43170090188933,0), (154947600,124189539574808,0), 
  (159213719,71419198204,0), (162641160,80735607353108,1), (162718319,152538178893454,0), (165337200,207611844665933,1), (165548880,48261918205208,1), (167968080,64715259859958,0), 
  (168008760,72577683078608,0), (169419719,12445798715704,0), (170880599,102794700934279,0), (171146160,101359573215608,1), (173075519,170389367123329,0), (174868200,177788935299683,1), 
  (174887399,128826728956279,0), (176473080,85339225722458,1), (176513760,93201648941108,0), (176707559,133503895225054,1), (178945200,2403384334058,1), (179879519,178638953468329,0), 
  (182347200,10652970679058,0), (184978080,105963191584958,1), (187450319,129589924814704,1), (188811000,121609907019308,0), (190085519,191013332985829,1), (191878200,219036867024683,1), 
  (191897399,149450694818779,1), (192213000,129859493364308,1), (192780119,24888924786079,0), (194481119,26951321372329,1), (197316000,142233872881808,1), (198586080,138961536964958,1), 
  (200219159,151423830007804,1), (205140719,55756127026954,1), (206601599,146105029245529,0), (208796519,213699695434579,0), (209379600,17976115382933,0), (210608399,172137057267529,1), 
  (211944719,64005713371954,1), (212428559,176814223536304,0), (213991200,34452372555308,0), (214326000,183481804606808,0), (217954800,208161817088933,0), (219980880,180255299725208,1), 
  (223171319,172900253125954,0), (225806519,234323661297079,1), (226389600,59224047107933,1), (227599200,67450717935308,0), (227618399,192761023130029,0), (227934000,216480149986808,1), 
  (228485880,200879265587708,0), (228501119,68199253097329,1), (233377319,185274632643454,1), (236990880,221503231450208,0), (240861719,99066455338204,1), (242093880,233877610967708,0), 
  (242322599,189415357556779,0), (242588160,36394080748733,0), (247212119,90885615546079,0), (248149559,220124551847554,0), (250598880,16294771118333,0), (251093160,57018046611233,0), 
  (251170319,21575995666579,1), (253058760,40610535991733,0), (253605600,125220737867933,0), (256196160,69392426128733,1), (258892200,196268663441558,1), (258892319,216210581437204,1), 
  (259103880,36918736980833,1), (261527519,39427183896454,1), (261563760,61234501854233,0), (262110600,145844703730433,1), (263156159,227732503699054,0), (263339399,236071351441279,1), 
  (264857159,229794900285304,0), (267397200,216892629304058,0), (269881319,44262358115329,0), (270068760,81858467716733,1), (272500200,229267008821558,0), (272711880,69917082360833,1), 
  (273206160,110640357853733,1), (274881719,140314387063204,0), (275131080,86370424015583,1), (276582719,142376783649454,1), (278537519,60051149758954,0), (280238519,62113546345204,1), 
  (281005200,11684168972183,1), (281867159,12212060435929,0), (282366000,110266725794933,0), (283636080,106994389878083,1), (283870559,25228074446929,0), (286891319,64886323977829,0), 
  (289396800,143196324622058,0), (295974000,143265071174933,0), (297244080,139992735258083,0), (297901800,163820290484558,1), (298877159,32836026298429,1), (299041200,2485225468433,1), 
  (299376000,151514657519933,1), (300880559,45852040309429,0), (303118200,65306480214683,1), (303798719,175375129029454,0), (303901319,85510289840329,1), (304479000,163889037037433,0), 
  (305259599,27517225536154,1), (305602319,87572686426579,1), (306406800,184444256347058,1), (308037600,19007313676058,1), (311509800,196818635864558,1), (312984000,184513002899933,1), 
  (316070399,61798839903154,0), (317588159,55522388747179,1), (317890559,66476006171929,0), (319591559,68538402758179,1), (321489000,205136968762433,1), (326276399,74173219420654,1), 
  (328519800,238066567589558,1), (334598159,76146354609679,1), (335648880,222534429743333,0), (336601559,89162368620679,1), (339519719,218685457340704,1), (340540319,76998811865329,0), 
  (340751880,234908809260833,0), (341246160,37425279041858,1), (344153880,4951589893958,1), (344804159,88520734127179,0), (346323719,226935043685704,0), (349256880,17325969411458,1), 
  (353611559,109786334483179,1), (355118760,49891320629858,1), (357550200,197299861734683,0), (357550319,97622777727829,0), (357761880,37949935273958,0), (357990599,91451519709904,0), 
  (359691599,93513916296154,1), (360181080,54403276928708,1), (360185519,159046185898954,0), (363359160,91047590284358,1), (366266880,58573901136458,0), (366989519,167295772243954,0), 
  (367416000,78299578708058,1), (368726760,82889666009858,1), (370319159,119456682920929,0), (372322559,132472696931929,1), (374560200,340987747808,0), (374560319,118246743590329,0), 
  (375240719,23788979940079,1), (375921000,98923544570558,0), (376261319,120309140176579,1), (377231760,103513631872358,1), (380369160,132295522009358,0), (380708399,140169910180654,1), 
  (381591119,15608140147954,0), (382294080,108025588171208,0), (382528559,144847076449429,0), (384426000,119547510433058,0), (385700519,189982134692704,1), (390839760,136511977252358,0), 
  (392250719,44412945802579,1), (392931000,140171476295558,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 85584192503156, [
  (10069920,1265151296042981,1), (15989519,1384152180791053,0), (18370800,1744988485799906,1), (20084879,1885212413514103,0), (20266319,1554623990048803,0), (26331599,1835363305930828,1), 
  (30618000,2136637597528781,1), (41640599,740230718632078,1), (61236000,2043829751147531,0), (69679440,915225449347556,1), (77225519,1291344334409803,0), (96629879,697271979834103,0), 
  (100297440,822417602966306,1), (102876599,647422872250828,1), (122472000,1858214058385031,1), (164112599,554615025869578,1), (183708000,1672598365622531,1), (204738840,410557004692181,0), 
  (208678799,1892491691369953,0), (247082400,942834064982156,0), (262294200,433922975920781,0), (265210319,1183392604523803,1), (280337879,418848440690353,0), (286584599,368999333107078,1), 
  (292912200,341115129539531,1), (308318400,757218372219656,1), (323530200,248307283158281,1), (325765919,186430094730553,0), (341573879,326040594309103,0), (341755319,2139313422250678,0), 
  (347820599,276191486725828,0), (354148200,155499436777031,1), (367075919,566205694684303,1), (369554400,571602679457156,1), (387001919,93622248349303,1), (392386799,1614068152226203,0), 
  (400172400,478794833075906,1), (402809879,233232747927853,1), (409056599,183383640344578,0), (415384200,2113744995421406,0), (428311919,473397848303053,0), (446682719,1303099994951428,1), 
  (464227319,1953697729488178,1), (507918719,1210292148570178,1), (523324800,1201252357239281,0), (538876800,167255097318656,0), (561193920,1738471312587356,1), (569154719,1117484302188928,0), 
  (584560800,1015636664476781,0), (586699319,1768082036725678,0), (590185440,1481353312273181,1), (591811920,1645663466206106,1), (612019919,194974309159303,0), (622429920,1552855619824856,1), 
  (639099720,1549968264604106,0), (647254919,771119526932428,0), (653047920,1460047773443606,0), (673255919,102166462778053,1), (673596000,187672823522531,0), (683665920,1367239927062356,1), 
  (688564919,1150895126886178,1), (691626719,931868609426428,0), (691966800,1847077116819281,0), (700335720,1364352571841606,1), (704214000,94864977141281,0), (711711479,1241950918262728,1), 
  (712657440,1110121926748181,1), (714283920,1274432080681106,0), (735512519,1365590611514803,0), (749800919,1058087280504928,1), (761571720,1178736879079106,1), (765450000,2053110535785656,1), 
  (768171719,1887789427153303,1), (786480840,791069174855306,1), (792189720,1085929032697856,0), (796068000,1960302689404406,1), (796748519,1272782765133553,1), (811036919,965279434123678,0), 
  (814098719,746252916663928,1), (817098840,698261328474056,0), (829407719,1794981580772053,0), (857984519,1179974918752303,1), (859442400,1230538388764031,0), (878334840,512645635711556,1), 
  (890643719,1702173734390803,0), (919220519,1087167072371053,0), (920678400,1044922696001531,1), (935890200,536011606940156,0), (939570840,327029942949056,0), (970188840,234222096567806,0), 
  (997126200,350395914177656,0), (1013115719,1516558041628303,1), (1041692519,901551379608553,0), (1043150400,673691310476531,0), (1057001519,1950280043716678,1), (1067343599,257629917449578,1), 
  (1074351719,1423750195247053,0), (1094436479,1733832504083353,1), (1105066800,1581764527402406,1), (1111909799,1595506582949953,1), (1128579599,164822071068328,1), (1135587719,1330942348865803,1), 
  (1181854800,362151574719281,0), (1189815599,72014224687078,0), (1204171920,1933367789987981,0), (1212472800,269343728338031,0), (1233163440,1676249789673806,0), (1234381799,1409890890187453,1), 
  (1234789920,1840559943606731,1), (1243090800,176535881956781,0), (1265407920,1747752097225481,1), (1285956000,475377147304406,1), (1301945519,1579048658191678,1), (1306040879,2080108890914728,0), 
  (1312695720,1652056895623481,0), (1316574000,382569300923156,1), (1325017440,1397826250530056,0), (1326643920,1562136404462981,0), (1343313720,1559249049242231,1), (1355635440,1305018404148806,0), 
  (1356853799,1224275197424953,0), (1357261920,1469328558081731,1), (1363181519,1486240811810428,1), (1367276879,1987301044533478,0), (1367458319,1656712621068178,1), (1373931720,1466441202860981,1), 
  (1386253440,1212210557767556,0), (1387879920,1376520711700481,1), (1388832599,842319349651453,0), (1404549720,1373633356479731,1), (1408428000,104145761779406,1), (1418089799,1131467351043703,1), 
  (1460076840,893157805874681,1), (1469664000,2062391320423781,0), (1489930319,1471096928305678,1), (1490694840,800349959493431,0), (1502420400,1425434866164656,0), (1521312840,707542113112181,0), 
  (1548250200,823715930722031,0), (1550485919,474134418512428,1), (1551930840,614734266730931,0), (1563656400,1239819173402156,1), (1612402319,1285481235543178,0), (1617106799,1901772476008078,1), 
  (1624892400,1054203480639656,1), (1627711319,190348648244428,0), (1640104200,545292391578281,1), (1670722200,452484545197031,1), (1673638319,1192673389161928,1), (1678342799,1808964629626828,0), 
  (1688947319,97540801863178,1), (1701340200,359676698815781,1), (1734193919,195710879368678,0), (1750183319,4732955481928,0), (1775503919,575486479322428,0), (1793874719,1405188625970803,1), 
  (1836739919,482678632941178,1), (1855110719,1312380779589553,0), (1875195479,1622463088425853,0), (1877767920,2035456421007356,0), (1897975919,389870786559928,0), (1928934000,670273624705031,1), 
  (1936431479,1529655242044603,1), (1955673720,1846953373024106,1), (1959552000,577465778323781,0), (1977582719,1126765086827053,1), (1990170000,484657931942531,0), (2038818719,1033957240445803,1), 
  (2047527720,1568529833880356,1), (2051406000,299042239180031,0), (2054127719,2082685904553928,0), (2058903479,1344039549282103,1), (2069533800,802178617799906,1), (2082024000,206234392798781,0), 
  (2082704519,1467679242534178,0), (2112642000,113426546417531,1), (2115363719,1989878058172678,1), (2145398400,1620331343565281,0), (2164290840,902438590512806,1), (2176016400,1527523497184031,1), 
  (2176939800,1633619070142406,1), (2181375479,1158423856519603,1), (2191228200,1018612408122656,1), (2192005800,430947232274906,0), (2205176519,1282063549771678,1), (2206634400,1434715650802781,1), 
  (2238175800,1448003377379906,0), (2242611479,1065616010138353,0), (2268793800,1355195530998656,0), (2292063599,545334241231453,1), (2313700200,647381022597656,0), (2319156479,2021536827865228,1), 
  (2342957519,1315269710428,1), (2344318200,554573176216406,0), (2347052879,502375502433478,1), (2353299599,452526394850203,0), (2414535599,359718548468953,1), (2459101799,1697595213969328,1), 
  (2475771599,266910702087703,0), (2520337799,1604787367588078,1), (2537007599,174102855706453,0), (2571912000,865170102105656,0), (2576188919,2135394868736803,1), (2581573799,1511979521206828,0), 
  (2591996879,131144116908478,0), (2592178319,1944416944850053,1), (2598243599,81295009325203,0), (2602530000,772362255724406,0), (2642809799,1419171674825578,1), (2659887720,1856234157662231,0), 
  (2678734919,278501370902428,1), (2690505720,1763426311280981,1), (2712511800,997075095200531,1), (2714650319,1758801252087553,0), (2743129800,904267248819281,1), (2776650840,1190142914294681,1), 
  (2780590799,138423394764328,1), (2789299800,1921323393924281,1), (2801206919,92885678139928,0), (2819917800,1828515547543031,0), (2821132919,1764163483211803,0), (2834206200,1213508885523281,1), 
  (2842234920,1255870511404856,1), (2862442919,77831758678,0), (2871226440,998752511090681,1), (2903470920,1070254818642356,1), (2911771800,1550092008399281,1), (2932462440,813136818328181,1), 
  (2938987919,955998649485553,0), (2942389800,1457284162018031,0), (2959594319,1387569866562553,1), (2963080440,720328971946931,1), (2964706920,884639125879856,0), (3018594719,1692892949752678,1), 
  (3020149919,390607356769303,0), (3079830719,1600085103371428,1), (3109865400,840745433962781,0), (3142621919,204991664006803,1), (3222387479,1724551719445228,0), (3232337400,469514048437781,0), 
  (3241629720,92885076418481,1), (3245167919,491959417579303,1), (3263538719,1321661564227678,1), (3283623479,1631743873063978,0), (3307424519,1755383566316053,0), (3317766599,62733440048953,0), 
  (3324871800,1284779418982406,0), (3344859479,1538936026682728,1), (3372755879,19774701250978,1), (3386010719,1136045871465178,0), (3406095479,1446128180301478,1), (3416725800,1006355879838656,0), 
  (3440238599,2020978998693328,0), (3485212920,1450766988805481,1), (3491132519,1476960027172303,1), (3493513800,1930604178562406,0), (3495227879,1978020259895353,1), (3515830920,1357959142424231,0), 
  (3524131800,1837796332181156,1), (3536379000,85584192503156,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (446682719,1330147380099038,1), (446779919,63953727375038,0), (472810079,564915750736838,0), (473218319,820941662953913,0), (475531679,1557134748381713,1), (477300719,1237339533717788,0), 
  (501529439,336300071244638,1), (501795119,1591865506894163,1), (503836319,728133816572663,0), (506655119,454159161493538,1), (506972639,176876815127513,1), (507918719,1144531687336538,1), 
  (534046079,379300057974338,1), (534454319,635325970191413,1), (536767679,1371519055619213,0), (562765439,150684378482138,0), (563031119,1406249814131663,0), (565072319,542518123810163,1), 
  (569154719,958915994574038,1), (569251919,1836583593256913,1), (593383439,57876532100888,0), (593649119,1313441967750413,0), (595282079,193684365211838,0), (598003679,1185903362856713,1), 
  (625900079,100876518830588,1), (626308319,356902431047663,1), (629127119,82927775968538,0), (630390719,773300301811538,1), (1088714639,557388985290638,1), (1114155119,1879569830676038,0), 
  (1118509679,1752031225782338,0), (1119332639,464581138909388,1), (1120278719,1432236011118413,0), (1120375919,166042358394413,1), (1144773119,1786761984294788,0), (1146406079,667004381756213,0), 
  (1146814319,923030293973288,1), (1149127679,1659223379401088,0), (1149633119,649055638894163,1), (1150896719,1339428164737163,0), (1177024079,574196535374963,1), (1179745679,1566415533019838,1), 
  (1180251119,556247792512913,0), (1180568639,278965446146888,0), (1181611919,2124287917038788,0), (1207642079,481388688993713,1), (1208050319,737414601210788,0), (1212132719,1153812471974663,0), 
  (1236361439,252773009501513,1), (1236627119,1508338445151038,1), (1238260079,388580842612463,1), (1241804639,93349753384388,0), (1242750719,1061004625593413,1), (1242847919,1938672224276288,0), 
  (1266979439,159965163120263,0), (1267245119,1415530598769788,0), (1272422639,541907003138,0), (1273465919,1845864377895038,0), (1730869679,2039735549564213,1), (1732638719,1719940334900288,0), 
  (1732735919,453746682176288,1), (1756867439,818900872427138,0), (1759174319,1210734617755163,0), (1761487679,1946927703182963,1), (1761993119,936759962676038,0), (1762310639,659477616310013,0), 
  (1763256719,1627132488519038,0), (1789384079,861900859156838,0), (1792105679,1854119856801713,1), (1792928639,566669769928763,0), (1793971919,268130989413788,0), (1818369119,1888850615314163,0), 
  (1822723679,1761312010420463,1), (1823546639,473861923547513,0), (1848987119,1796042768932913,1), (1851028319,932311078611413,0), (1853341679,1668504164039213,0), (1853847119,658336423532288,0), 
  (1854164639,381054077166263,1), (1855110719,1348708949375288,1), (1879339439,447669486902138,1), (1879605119,1703234922551663,0), (1881238079,583477320013088,0), (1881646319,839503232230163,1), 
  (1883959679,1575696317657963,0), (1912264319,746695385848913,1), (1916346719,1163093256612788,1), (1916443919,2040760855295663,1), (2373847679,90770775557963,1), (2375616719,1914836812300913,1), 
  (2375713919,648643159576913,0), (2399845439,1013797349827763,0), (2400111119,125501534070413,0), (2402152319,1405631095155788,1), (2404465679,2141824180583588,0), (2406234719,1822028965919663,1), 
  (2435083679,2049016334202338,1), (2436852719,1729221119538413,1), (2436949919,463027466814413,0), (2466524639,668758400948138,1), (2491699439,735373810684013,0), (2493598079,871181643794963,1), 
  (2496319679,1863400641439838,1), (2496825119,853232900932913,0), (2498088719,1543605426775913,1), (2498185919,277411774051913,0), (2522317439,642565964302763,0), (2524216079,778373797413713,1), 
  (2524624319,1034399709630788,1), (2526937679,1770592795058588,1), (2528706719,1450797580394663,0), (2552935439,549758117921513,0), (2553201119,1805323553571038,0), (2555242319,941591863249538,1), 
  (2557555679,1677784948677338,1), (2558061119,667617208170413,0), (2559324719,1357989734013413,1), (3018594719,2109733289701538,0), (3018691919,843539636977538,0), (3043089119,320398011471038,0), 
  (3045130319,1600527572556413,0), (3047443679,192859406577338,0), (3049212719,2016925443320288,1), (3049309919,750731790596288,0), (3073707119,227590165089788,1), (3075340079,1251693813958088,0), 
  (3078567119,1233745071096038,1), (3078884639,956462724730013,1), (3079927919,657923944215038,0), (3104325119,134782318708538,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [137865, 137895, 145929, 146055, 146769, 147315, 154793, 154875, 155505, 156375, 156473, 156765, 164829, 164955, 165669, 173693, 173775, 174405, 175665, 175695, 183143, 183225, 183729, 184569, 193179, 193305, 194175, 194565, 336023, 343875, 345219, 345473, 345765, 345795, 353325, 353829, 353955, 354669, 354825, 355215]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,8),(2,0,13),(7,0,92),(18,0,102),(8,0,64),(16,0,197),(19,0,69),(13,0,39),(3,0,173),(4,0,179),(9,0,193),(10,0,194),(20,0,86),(21,0,75),(11,0,74),(12,0,65),(17,0,105),(22,0,39),(23,0,42),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,14,31),(7,82,62),(18,163,37),(8,54,121),(16,219,153),(19,73,131),(13,3,46),(3,30,212),(4,204,167),(9,19,214),(10,88,28),(20,181,236),(21,79,139),(11,186,1),(12,126,199),(17,90,180),(22,147,186),(23,237,5),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,21,7),(7,44,15),(18,26,161),(8,25,124),(16,96,38),(19,165,244),(14,0,20),(3,198,28),(4,201,32),(9,175,127),(10,135,79),(20,255,85),(21,45,110),(11,181,33),(12,148,10),(17,214,60),(22,122,175),(23,55,100),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,27,10),(7,113,112),(18,75,212),(8,111,216),(16,33,230),(19,207,18),(13,110,16),(3,104,155),(4,116,170),(9,62,16),(10,14,226),(20,163,229),(21,156,227),(11,2,105),(12,71,164),(17,40,150),(22,77,130),(23,21,69),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,6,16),(7,33,66),(18,39,174),(8,125,232),(16,74,10),(19,84,148),(14,8,27),(3,211,42),(4,163,9),(9,23,225),(10,203,157),(20,232,65),(21,111,182),(11,109,218),(12,175,33),(17,169,16),(22,154,214),(23,223,246),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,21,7),(7,98,15),(18,84,222),(8,19,122),(16,244,204),(19,81,146),(13,70,113),(3,123,194),(4,174,23),(9,215,163),(10,117,69),(20,11,92),(21,5,77),(11,29,136),(12,248,93),(17,113,210),(22,128,184),(23,7,44),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,23,19),(7,9,30),(18,141,108),(8,149,47),(16,192,148),(19,72,139),(15,0,23),(5,0,27),(6,0,35),(9,82,51),(10,210,176),(20,259,90),(21,60,125),(11,128,15),(12,74,220),(17,112,215),(22,162,235),(23,225,249),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,18,22),(7,105,26),(18,144,112),(8,182,67),(16,49,2),(19,95,160),(13,64,122),(3,16,154),(4,57,198),(9,76,46),(10,211,177),(20,127,193),(21,104,181),(11,152,42),(12,235,110),(17,240,103),(22,176,249),(23,181,211),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,15,4),(7,95,36),(18,150,118),(8,130,26),(16,23,235),(19,25,105),(13,35,88),(3,25,172),(4,79,16),(9,28,244),(10,136,94),(20,172,241),(21,159,233),(11,37,177),(12,56,203),(17,151,254),(22,207,17),(23,25,77),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,14,31),(7,47,62),(18,98,70),(8,44,185),(16,216,183),(19,15,90),(13,59,119),(3,63,12),(4,31,192),(9,147,105),(10,34,4),(20,88,144),(21,49,119),(11,154,51),(12,229,113),(17,186,39),(22,126,206),(23,173,203),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,26,4),(7,103,20),(18,154,127),(8,110,10),(16,141,117),(19,154,238),(15,12,32),(5,19,9),(6,45,37),(9,34,250),(10,85,53),(20,223,57),(21,189,13),(11,243,132),(12,124,26),(17,20,140),(22,230,50),(23,18,66),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,9,1),(7,75,57),(18,159,134),(8,37,183),(16,239,209),(19,155,240),(13,132,51),(3,39,209),(4,132,78),(9,170,139),(10,239,201),(20,18,103),(21,9,82),(11,64,202),(12,232,118),(17,213,67),(22,256,71),(23,9,48),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,30,28),(7,7,102),(18,183,206),(8,61,246),(16,84,57),(19,70,142),(14,55,24),(3,23,52),(4,112,150),(9,97,73),(10,114,86),(20,12,102),(21,52,124),(11,242,162),(12,129,59),(17,165,25),(22,116,212),(23,64,108),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,3,31),(7,73,79),(18,1,21),(8,144,79),(16,16,242),(19,113,190),(13,94,26),(3,150,192),(4,35,69),(9,242,217),(10,251,232),(20,179,252),(21,162,241),(11,69,249),(12,44,239),(17,250,118),(22,70,159),(23,27,82),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,15,4),(7,111,36),(18,192,213),(8,159,95),(16,58,25),(19,248,63),(14,1,33),(3,35,71),(4,81,117),(9,199,173),(10,184,164),(20,250,89),(21,117,193),(11,165,93),(12,155,92),(17,134,242),(22,151,244),(23,226,253),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,32,7),(7,88,1),(18,77,140),(8,196,157),(16,178,165),(19,234,50),(15,44,28),(5,10,34),(6,28,11),(9,12,3),(10,195,182),(20,16,113),(21,68,137),(11,185,153),(12,48,22),(17,62,184),(22,158,11),(23,228,257),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,27,10),(7,63,112),(18,80,145),(8,223,186),(16,28,15),(19,252,78),(13,49,133),(3,57,190),(4,185,99),(9,6,247),(10,196,183),(20,135,210),(21,108,192),(11,208,173),(12,208,163),(17,197,64),(22,167,23),(23,187,219),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,24,25),(7,52,6),(18,85,153),(8,171,134),(16,6,247),(19,194,12),(13,17,102),(3,65,205),(4,206,125),(9,208,196),(10,115,103),(20,187,7),(21,166,247),(11,91,66),(12,35,12),(17,108,221),(22,196,51),(23,32,86),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,18,22),(7,35,26),(18,100,170),(8,71,50),(16,227,221),(19,60,138),(13,114,63),(3,79,18),(4,48,195),(9,91,81),(10,220,206),(20,41,124),(21,16,91),(11,111,89),(12,205,169),(17,164,33),(22,248,103),(23,15,62),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,32,7),(7,3,1),(18,34,113),(8,129,104),(16,190,185),(19,124,213),(13,123,69),(3,110,48),(4,34,186),(9,114,103),(10,54,41),(20,202,40),(21,86,173),(11,53,21),(12,89,61),(17,246,123),(22,137,257),(23,240,22),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,20,1),(7,64,40),(18,152,53),(8,217,225),(16,170,174),(19,47,132),(15,20,5),(5,35,37),(6,23,26),(9,227,229),(10,55,57),(20,28,120),(21,70,150),(11,216,221),(12,40,43),(17,163,38),(22,29,157),(23,232,4),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,15,4),(7,42,36),(18,156,60),(8,244,249),(16,19,22),(19,74,152),(13,105,67),(3,193,204),(4,140,154),(9,218,219),(10,56,58),(20,140,222),(21,113,198),(11,237,244),(12,192,200),(17,46,172),(22,41,168),(23,189,224),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,6,16),(7,84,66),(18,119,10),(8,100,105),(16,69,73),(19,233,55),(14,49,32),(3,62,82),(4,30,55),(9,26,27),(10,92,95),(20,29,123),(21,57,135),(11,47,56),(12,106,115),(17,131,251),(22,108,243),(23,71,121),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,24,25),(7,70,6),(18,125,25),(8,204,214),(16,40,46),(19,136,235),(14,57,38),(3,72,99),(4,208,25),(9,118,122),(10,168,172),(20,8,105),(21,120,211),(11,225,236),(12,132,144),(17,87,211),(22,144,21),(23,233,6),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,27,10),(7,63,112),(18,199,145),(8,118,162),(16,62,82),(19,44,135),(14,13,5),(3,200,96),(4,202,107),(9,241,4),(10,216,233),(20,46,132),(21,61,147),(11,77,117),(12,97,142),(17,227,114),(22,236,133),(23,75,132),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,13),(7,14,92),(18,13,194),(8,209,11),(16,245,11),(19,89,181),(13,4,116),(3,107,17),(4,118,27),(9,125,144),(10,93,110),(20,198,42),(21,172,1),(11,150,195),(12,19,62),(17,55,191),(22,193,86),(23,40,93),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,32,7),(7,88,1),(18,185,140),(8,116,168),(16,188,210),(19,76,162),(13,22,148),(3,152,67),(4,76,203),(9,248,10),(10,3,16),(20,110,191),(21,63,149),(11,10,71),(12,171,238),(17,100,230),(22,114,10),(23,184,221),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,27,10),(7,113,112),(18,29,212),(8,111,160),(16,214,230),(19,216,49),(13,97,73),(3,126,45),(4,178,97),(9,22,41),(10,198,218),(20,56,137),(21,21,103),(11,168,224),(12,178,245),(17,129,1),(22,241,139),(23,17,79),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,29,22),(7,76,11),(18,82,149),(8,236,114),(16,20,233),(19,118,20),(15,39,42),(5,38,23),(6,12,41),(9,59,24),(10,33,2),(20,108,253),(21,238,131),(11,24,158),(12,165,54),(17,229,212),(22,52,252),(23,74,159),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,9,1),(7,58,57),(18,147,44),(8,68,243),(16,159,134),(19,123,29),(13,65,76),(3,24,27),(4,59,63),(9,69,47),(10,20,250),(20,248,154),(21,152,65),(11,217,130),(12,16,172),(17,43,27),(22,121,79),(23,218,33),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,18,22),(7,89,26),(18,117,8),(8,35,206),(16,176,146),(19,203,110),(14,36,44),(3,124,143),(4,123,142),(9,231,207),(10,132,104),(20,131,35),(21,160,73),(11,200,122),(12,206,123),(17,83,66),(22,225,191),(23,254,96),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,17,16),(7,55,50),(18,157,65),(8,7,175),(16,12,240),(19,199,107),(15,13,21),(5,21,25),(6,2,7),(9,25,1),(10,162,133),(20,117,9),(21,240,140),(11,58,229),(12,157,84),(17,85,69),(22,178,138),(23,80,163),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,13),(7,32,92),(18,162,69),(8,174,99),(16,116,98),(19,200,108),(13,134,8),(3,46,68),(4,136,158),(9,166,141),(10,43,18),(20,149,73),(21,54,216),(11,119,49),(12,14,182),(17,9,256),(22,199,155),(23,59,156),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,14,31),(7,114,62),(18,104,219),(8,237,148),(16,87,60),(19,10,172),(13,142,14),(3,73,97),(4,121,146),(9,192,162),(10,146,116),(20,83,225),(21,123,33),(11,62,231),(12,139,68),(17,99,88),(22,88,49),(23,20,125),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,30,28),(7,37,102),(18,221,168),(8,90,48),(16,150,140),(19,208,119),(13,130,12),(3,148,37),(4,19,113),(9,35,21),(10,147,127),(20,258,170),(21,153,72),(11,245,197),(12,5,212),(17,154,147),(22,245,222),(23,220,41),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,21,7),(7,78,15),(18,189,131),(8,203,152),(16,193,177),(19,112,17),(14,56,10),(3,33,139),(4,115,20),(9,87,74),(10,185,173),(20,145,72),(21,92,3),(11,55,4),(12,160,121),(17,226,216),(22,60,44),(23,115,198),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,27,10),(7,29,112),(18,4,177),(8,45,5),(16,137,125),(19,141,52),(13,95,141),(3,158,51),(4,38,148),(9,238,220),(10,65,48),(20,68,219),(21,207,115),(11,124,87),(12,79,37),(17,54,47),(22,13,253),(23,88,175),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,6,16),(7,65,66),(18,197,142),(8,53,18),(16,166,152),(19,21,196),(14,2,15),(3,40,156),(4,85,199),(9,194,177),(10,249,240),(20,133,53),(21,163,76),(11,232,189),(12,190,150),(17,185,176),(22,95,76),(23,258,101),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,26,4),(7,103,20),(18,175,127),(8,202,158),(16,91,80),(19,125,35),(13,124,10),(3,208,102),(4,207,110),(9,96,79),(10,230,215),(20,208,130),(21,93,6),(11,247,206),(12,252,214),(17,96,93),(22,198,177),(23,213,28),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,21,7),(7,13,15),(18,16,198),(8,195,150),(16,111,105),(19,19,193),(13,54,80),(3,177,83),(4,94,212),(9,128,112),(10,171,159),(20,155,84),(21,56,222),(11,149,110),(12,2,219),(17,128,120),(22,64,48),(23,65,158),(24,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [363279, 364119, 364275, 364373, 364695, 372729, 372855, 374115, 381593, 381675, 382179, 383273, 383565, 383595, 391043, 391125, 392723, 393045, 534219, 534765, 534795, 542243, 542955, 543669, 543825, 543923, 544215, 552279, 553119, 553373, 553695, 561225, 562569, 562823, 570675, 571305, 572019, 572175, 572273, 572565]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,4,8),(2,9,1),(7,58,57),(18,47,44),(8,224,219),(16,187,186),(19,191,102),(14,21,40),(3,157,151),(4,77,72),(9,54,53),(10,39,37),(20,150,80),(21,96,15),(11,83,80),(12,151,147),(17,80,78),(22,190,188),(23,119,200),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,27,10),(7,45,112),(18,56,57),(8,69,70),(16,160,161),(19,103,16),(14,29,48),(3,171,174),(4,40,43),(9,151,153),(10,108,111),(20,138,63),(21,167,81),(11,3,5),(12,179,181),(17,31,32),(22,219,220),(23,1,104),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,14,31),(7,82,62),(18,32,37),(8,222,226),(16,85,86),(19,210,122),(13,44,84),(3,113,117),(4,164,171),(9,60,61),(10,82,84),(20,215,136),(21,97,17),(11,18,22),(12,243,247),(17,200,202),(22,63,65),(23,215,35),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,26,4),(7,18,20),(18,90,97),(8,43,46),(16,249,1),(19,100,13),(15,8,25),(5,29,30),(6,29,31),(9,202,203),(10,142,144),(20,125,44),(21,243,155),(11,103,106),(12,135,137),(17,35,36),(22,171,174),(23,84,172),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,23,19),(7,74,30),(18,40,45),(8,24,27),(16,72,77),(19,166,83),(13,125,21),(3,118,131),(4,37,51),(9,106,108),(10,122,124),(20,93,249),(21,128,46),(11,107,114),(12,120,122),(17,52,53),(22,84,85),(23,26,135),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,30,28),(7,37,102),(18,123,168),(8,245,29),(16,179,191),(19,5,188),(14,50,12),(3,70,166),(4,33,129),(9,17,30),(10,170,179),(20,157,91),(21,100,23),(11,102,144),(12,141,176),(17,181,187),(22,55,74),(23,126,204),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,3,31),(7,108,79),(18,164,214),(8,78,115),(16,126,136),(19,41,220),(13,78,1),(3,210,81),(4,169,54),(9,159,167),(10,40,60),(20,81,237),(21,212,126),(11,184,223),(12,57,95),(17,4,10),(22,8,28),(23,91,185),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,30,28),(7,91,102),(18,176,5),(8,238,28),(16,103,112),(19,178,99),(13,37,93),(3,8,111),(4,8,111),(9,52,63),(10,155,166),(20,173,101),(21,64,234),(11,203,251),(12,233,21),(17,76,86),(22,59,83),(23,72,166),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,32,7),(7,3,1),(18,6,113),(8,127,197),(16,39,71),(19,164,94),(15,40,18),(5,20,17),(6,14,8),(9,183,211),(10,243,10),(20,162,95),(21,105,31),(11,61,125),(12,66,133),(17,75,92),(22,100,135),(23,10,114),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,27,10),(7,99,112),(18,9,115),(8,143,227),(16,135,158),(19,195,114),(13,29,101),(3,106,80),(4,105,75),(9,169,198),(10,244,11),(20,26,201),(21,161,85),(11,81,151),(12,226,36),(17,208,219),(22,106,145),(23,227,53),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,18,22),(7,19,26),(18,203,78),(8,15,85),(16,171,201),(19,88,9),(14,14,46),(3,206,182),(4,205,190),(9,234,5),(10,25,50),(20,166,100),(21,101,25),(11,133,212),(12,130,216),(17,28,41),(22,183,218),(23,130,209),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,2,25),(7,97,107),(18,22,132),(8,76,151),(16,238,14),(19,257,182),(15,2,29),(5,39,36),(6,13,10),(9,120,150),(10,120,156),(20,134,70),(21,245,174),(11,161,250),(12,116,196),(17,244,2),(22,164,211),(23,89,182),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,18,22),(7,68,26),(18,33,139),(8,8,84),(16,97,118),(19,258,183),(13,98,31),(3,136,128),(4,180,173),(9,13,42),(10,9,31),(20,180,115),(21,67,242),(11,235,68),(12,221,42),(17,178,193),(22,189,227),(23,76,168),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,32,7),(7,34,1),(18,193,79),(8,60,136),(16,56,88),(19,71,253),(13,103,38),(3,163,159),(4,168,161),(9,36,58),(10,100,131),(20,104,19),(21,130,66),(11,163,254),(12,99,177),(17,3,14),(22,78,120),(23,34,143),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,20,1),(7,100,40),(18,88,12),(8,139,12),(16,29,81),(19,251,175),(15,14,41),(5,2,18),(6,4,21),(9,143,181),(10,101,148),(20,171,109),(21,107,37),(11,86,192),(12,50,161),(17,177,199),(22,224,24),(23,13,124),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,15,4),(7,77,36),(18,94,17),(8,164,32),(16,130,164),(19,11,198),(13,89,36),(3,26,94),(4,61,134),(9,131,168),(10,102,150),(20,36,209),(21,165,90),(11,98,219),(12,211,69),(17,58,82),(22,231,38),(23,230,58),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,23,19),(7,74,30),(18,107,45),(8,98,218),(16,232,21),(19,80,3),(15,27,7),(5,22,40),(6,3,25),(9,78,121),(10,241,19),(20,139,76),(21,248,178),(11,190,67),(12,103,236),(17,102,125),(22,37,96),(23,90,188),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,20,1),(7,16,40),(18,52,210),(8,77,201),(16,48,93),(19,144,79),(13,24,112),(3,77,175),(4,122,10),(9,251,40),(10,228,7),(20,114,37),(21,132,74),(11,193,72),(12,90,217),(17,115,138),(22,208,5),(23,37,149),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,9,1),(7,41,57),(18,121,165),(8,172,126),(16,54,30),(19,245,239),(14,37,28),(3,134,15),(4,130,11),(9,221,210),(10,200,186),(20,256,246),(21,203,196),(11,13,220),(12,249,188),(17,143,255),(22,169,18),(23,47,190),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,24,25),(7,106,6),(18,166,216),(8,63,21),(16,229,217),(19,241,236),(13,135,115),(3,53,153),(4,139,24),(9,160,145),(10,112,96),(20,32,27),(21,94,89),(11,182,137),(12,38,1),(17,73,190),(22,142,247),(23,112,234),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,5,10),(7,69,96),(18,110,155),(8,120,72),(16,198,181),(19,42,36),(13,144,127),(3,85,187),(4,127,15),(9,179,165),(10,207,197),(20,200,197),(21,175,168),(11,116,78),(12,167,127),(17,157,13),(22,33,136),(23,83,206),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,26,4),(7,18,20),(18,220,97),(8,207,190),(16,175,168),(19,229,226),(15,26,24),(5,28,24),(6,42,36),(9,38,32),(10,208,204),(20,24,20),(21,146,143),(11,32,16),(12,125,114),(17,72,198),(22,181,47),(23,51,195),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,18,22),(7,105,26),(18,7,112),(8,182,166),(16,5,2),(19,189,185),(13,96,91),(3,165,138),(4,42,18),(9,226,223),(10,134,129),(20,190,188),(21,250,249),(11,187,178),(12,112,102),(17,117,235),(22,217,82),(23,139,245),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,30,28),(7,23,102),(18,201,76),(8,191,184),(16,45,42),(19,61,59),(14,3,63),(3,47,29),(4,88,67),(9,187,180),(10,63,61),(20,4,2),(21,208,204),(11,46,34),(12,234,227),(17,239,119),(22,42,160),(23,52,196),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,17,16),(7,55,50),(18,178,65),(8,89,80),(16,203,199),(19,168,167),(13,126,121),(3,213,196),(4,211,194),(9,86,83),(10,32,29),(20,98,96),(21,134,133),(11,63,52),(12,29,23),(17,155,19),(22,141,7),(23,247,140),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,29,22),(7,110,11),(18,11,120),(8,154,145),(16,131,128),(19,56,53),(15,34,33),(5,5,1),(6,40,38),(9,232,228),(10,81,80),(20,242,239),(21,28,26),(11,143,134),(12,183,168),(17,243,122),(22,250,115),(23,133,239),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,12,19),(7,87,46),(18,18,126),(8,83,73),(16,224,223),(19,57,54),(13,56,52),(3,185,168),(4,98,80),(9,116,113),(10,238,235),(20,49,48),(21,99,98),(11,213,204),(12,32,28),(17,175,50),(22,9,134),(23,116,236),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,13),(7,14,92),(18,50,194),(8,109,131),(16,63,78),(19,225,232),(14,22,26),(3,162,21),(4,84,152),(9,48,55),(10,109,121),(20,38,45),(21,136,141),(11,141,166),(12,186,223),(17,141,5),(22,132,16),(23,164,19),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,18,22),(7,4,26),(18,58,207),(8,213,247),(16,35,50),(19,133,137),(14,30,34),(3,178,41),(4,44,119),(9,146,156),(10,181,192),(20,13,15),(21,210,215),(11,76,95),(12,222,255),(17,95,223),(22,161,53),(23,54,197),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,17,16),(7,93,50),(18,96,23),(8,181,210),(16,124,133),(19,128,134),(15,9,11),(5,31,4),(6,30,1),(9,195,205),(10,205,221),(20,245,251),(21,30,34),(11,169,201),(12,166,209),(17,97,225),(22,117,3),(23,136,244),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,14,31),(7,31,62),(18,42,195),(8,155,193),(16,184,196),(19,205,209),(13,128,139),(3,127,3),(4,41,124),(9,98,110),(10,191,202),(20,212,216),(21,177,179),(11,172,207),(12,152,185),(17,111,238),(22,25,170),(23,87,214),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,30,28),(7,71,102),(18,160,136),(8,20,82),(16,7,37),(19,143,150),(13,107,137),(3,207,149),(4,145,101),(9,204,224),(10,193,213),(20,147,153),(21,201,214),(11,108,174),(12,17,75),(17,160,44),(22,187,90),(23,256,155),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,6,16),(7,101,66),(18,130,114),(8,235,51),(16,24,59),(19,217,230),(14,58,7),(3,89,55),(4,1,183),(9,100,129),(10,36,66),(20,22,33),(21,213,221),(11,92,167),(12,207,27),(17,196,84),(22,34,200),(23,57,199),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,5,10),(7,69,96),(18,171,155),(8,199,22),(16,121,139),(19,214,221),(15,30,37),(5,15,7),(6,24,18),(9,154,176),(10,71,89),(20,257,6),(21,32,39),(11,198,17),(12,158,244),(17,201,89),(22,242,149),(23,138,248),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,18,22),(7,51,26),(18,14,49),(8,40,135),(16,3,47),(19,231,246),(13,32,68),(3,112,164),(4,106,156),(9,164,200),(10,52,83),(20,152,168),(21,206,220),(11,138,246),(12,6,100),(17,6,158),(22,54,232),(23,259,157),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,15,4),(7,42,36),(18,19,60),(8,244,92),(16,236,22),(19,159,176),(13,5,43),(3,121,181),(4,131,188),(9,107,148),(10,236,12),(20,204,218),(21,256,19),(11,25,129),(12,80,187),(17,168,61),(22,80,4),(23,147,255),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,27,10),(7,81,112),(18,211,15),(8,6,108),(16,18,65),(19,34,48),(14,23,39),(3,9,69),(4,175,26),(9,65,99),(10,165,199),(20,30,51),(21,217,226),(11,126,239),(12,191,47),(17,45,192),(22,156,87),(23,60,201),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,14,31),(7,114,62),(18,190,219),(8,142,13),(16,182,218),(19,145,157),(13,25,66),(3,167,19),(4,86,149),(9,233,15),(10,139,178),(20,118,129),(21,144,157),(11,139,255),(12,254,101),(17,209,107),(22,2,192),(23,252,153),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,26,4),(7,49,20),(18,27,67),(8,220,75),(16,115,143),(19,30,45),(15,3,17),(5,41,11),(6,15,27),(9,111,152),(10,189,229),(20,5,23),(21,35,47),(11,230,88),(12,146,18),(17,49,195),(22,109,40),(23,141,251),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,9,1),(7,25,57),(18,38,74),(8,137,9),(16,207,241),(19,31,46),(13,99,147),(3,141,2),(4,184,36),(9,7,45),(10,77,113),(20,69,79),(21,102,116),(11,48,155),(12,3,104),(17,234,135),(22,131,58),(23,131,243),(24,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [580043, 580125, 580629, 580755, 581469, 590205, 591465, 591495, 732669, 733215, 733245, 740693, 740775, 741405, 742119, 742665, 751569, 752115, 752145, 761273, 769043, 769629, 770469, 770625, 771015, 771045, 778493, 779079, 779205, 779919, 780465, 787943, 788025, 788655, 789369, 789525, 789915, 931665, 931695, 939225]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,0,8),(2,11,13),(7,53,72),(18,92,169),(8,36,176),(16,144,200),(19,24,38),(15,15,31),(5,3,33),(6,5,39),(9,136,186),(10,174,222),(20,58,75),(21,154,176),(11,146,39),(12,88,241),(17,233,139),(22,166,111),(23,67,205),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,6,16),(7,33,66),(18,101,174),(8,58,200),(16,246,55),(19,43,66),(13,90,149),(3,34,180),(4,66,210),(9,124,171),(10,175,224),(20,160,182),(21,209,225),(11,164,65),(12,251,128),(17,126,7),(22,179,123),(23,3,161),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,30,28),(7,71,102),(18,64,136),(8,165,62),(16,41,95),(19,204,219),(14,41,6),(3,120,61),(4,166,108),(9,190,235),(10,212,5),(20,59,78),(21,148,164),(11,228,118),(12,153,45),(17,194,94),(22,254,197),(23,169,36),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,3,31),(7,24,79),(18,105,182),(8,14,146),(16,231,32),(19,249,1),(13,74,120),(3,38,202),(4,89,28),(9,70,119),(10,91,152),(20,211,226),(21,2,24),(11,59,196),(12,72,225),(17,17,170),(22,209,152),(23,148,2),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,15,4),(7,60,36),(18,68,148),(8,23,163),(16,9,76),(19,120,129),(14,52,9),(3,137,84),(4,133,83),(9,31,75),(10,21,75),(20,47,60),(21,218,232),(11,156,60),(12,180,78),(17,156,51),(22,27,229),(23,68,207),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,24,25),(7,5,6),(18,179,89),(8,30,211),(16,226,43),(19,65,85),(13,145,55),(3,170,1),(4,45,90),(9,37,90),(10,214,17),(20,220,234),(21,7,27),(11,85,8),(12,58,253),(17,132,26),(22,72,43),(23,152,11),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,18,22),(7,105,26),(18,191,112),(8,182,117),(16,194,2),(19,197,215),(13,81,2),(3,189,31),(4,100,153),(9,184,246),(10,59,123),(20,82,99),(21,104,127),(11,94,42),(12,235,159),(17,189,103),(22,124,94),(23,134,250),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,32,7),(7,67,1),(18,128,51),(8,242,177),(16,149,220),(19,6,26),(13,86,7),(3,6,58),(4,87,143),(9,206,14),(10,158,219),(20,233,3),(21,183,205),(11,36,226),(12,108,46),(17,12,173),(22,14,240),(23,94,231),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,21,7),(7,98,15),(18,204,222),(8,81,103),(16,157,163),(19,101,192),(14,4,45),(3,54,105),(4,92,144),(9,172,185),(10,130,138),(20,142,224),(21,251,84),(11,100,123),(12,15,31),(17,42,48),(22,239,255),(23,105,8),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,3,31),(7,39,79),(18,24,63),(8,228,1),(16,106,109),(19,97,187),(13,57,9),(3,197,36),(4,103,159),(9,109,117),(10,38,51),(20,169,254),(21,138,231),(11,23,50),(12,64,87),(17,232,236),(22,215,221),(23,162,73),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,17,16),(7,8,50),(18,187,215),(8,31,55),(16,68,79),(19,161,255),(13,61,15),(3,11,66),(4,91,147),(9,132,142),(10,141,154),(20,94,176),(21,219,51),(11,211,234),(12,198,231),(17,59,63),(22,102,113),(23,137,30),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,5,10),(7,69,96),(18,83,155),(8,113,167),(16,44,67),(19,86,180),(15,45,35),(5,14,43),(6,33,20),(9,243,8),(10,143,161),(20,159,247),(21,190,29),(11,121,176),(12,149,215),(17,231,241),(22,251,20),(23,107,12),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,13),(7,48,92),(18,87,158),(8,133,192),(16,138,155),(19,111,201),(13,50,13),(3,76,7),(4,196,114),(9,236,2),(10,145,163),(20,21,121),(21,246,83),(11,148,199),(12,51,105),(17,121,130),(22,1,32),(23,46,229),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,30,28),(7,37,102),(18,93,168),(8,90,140),(16,123,140),(19,37,127),(13,18,143),(3,86,20),(4,5,151),(9,182,201),(10,64,78),(20,87,161),(21,42,129),(11,31,90),(12,134,195),(17,15,23),(22,31,57),(23,183,95),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,9,1),(7,75,57),(18,62,134),(8,102,156),(16,147,172),(19,179,14),(14,31,17),(3,186,119),(4,49,200),(9,138,158),(10,247,13),(20,146,231),(21,252,88),(11,131,191),(12,4,55),(17,153,159),(22,107,140),(23,109,14),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,24,25),(7,22,6),(18,109,188),(8,248,56),(16,100,114),(19,174,8),(13,117,83),(3,100,49),(4,58,213),(9,72,89),(10,169,187),(20,178,10),(21,142,239),(11,57,112),(12,49,111),(17,91,98),(22,81,110),(23,165,81),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,30,28),(7,54,102),(18,133,46),(8,119,221),(16,142,180),(19,259,98),(14,59,51),(3,95,140),(4,6,46),(9,93,130),(10,106,153),(20,151,244),(21,253,95),(11,159,6),(12,250,85),(17,252,11),(22,233,30),(23,111,16),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,12,19),(7,2,46),(18,180,95),(8,17,112),(16,92,119),(19,254,96),(13,40,19),(3,22,64),(4,17,62),(9,39,67),(10,24,62),(20,185,25),(21,145,244),(11,84,180),(12,41,140),(17,188,205),(22,210,259),(23,167,85),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,26,4),(7,86,20),(18,122,31),(8,66,170),(16,53,90),(19,68,158),(13,47,23),(3,50,93),(4,4,53),(9,57,85),(10,119,160),(20,111,196),(21,224,71),(11,11,115),(12,170,30),(17,8,29),(22,97,146),(23,142,43),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,17,16),(7,8,50),(18,30,215),(8,106,2),(16,228,26),(19,77,177),(15,4,1),(5,42,26),(6,16,44),(9,101,155),(10,1,42),(20,143,235),(21,80,180),(11,43,179),(12,184,73),(17,110,137),(22,56,127),(23,179,98),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,2,25),(7,12,107),(18,99,103),(8,173,93),(16,17,89),(19,67,170),(15,16,19),(5,6,8),(6,6,9),(9,126,188),(10,242,35),(20,184,34),(21,197,50),(11,210,127),(12,119,39),(17,37,68),(22,112,205),(23,117,23),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,21,7),(7,28,15),(18,66,72),(8,59,234),(16,151,213),(19,247,93),(14,42,47),(3,129,146),(4,172,191),(9,175,239),(10,22,79),(20,186,43),(21,187,40),(11,41,214),(12,189,109),(17,249,21),(22,195,26),(23,210,144),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,6,16),(7,17,66),(18,71,81),(8,153,86),(16,132,195),(19,151,4),(14,53,54),(3,142,169),(4,137,160),(9,23,77),(10,87,157),(20,167,14),(21,4,106),(11,222,147),(12,224,138),(17,207,237),(22,228,61),(23,118,24),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,26,4),(7,49,20),(18,54,67),(8,57,239),(16,51,110),(19,7,116),(13,87,100),(3,87,114),(4,47,71),(9,189,245),(10,68,128),(20,243,106),(21,188,43),(11,233,157),(12,20,194),(17,127,152),(22,75,163),(23,45,235),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,21,7),(7,78,15),(18,116,131),(8,52,233),(16,83,129),(19,149,2),(13,20,33),(3,60,92),(4,141,176),(9,215,20),(10,8,69),(20,195,55),(21,151,254),(11,135,70),(12,24,201),(17,149,171),(22,204,36),(23,170,92),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,2,25),(7,43,107),(18,59,73),(8,107,39),(16,34,104),(19,227,75),(13,27,41),(3,91,125),(4,135,162),(9,237,43),(10,98,167),(20,122,214),(21,228,78),(11,75,256),(12,154,82),(17,222,253),(22,93,185),(23,145,50),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,23,19),(7,109,30),(18,172,3),(8,194,147),(16,8,94),(19,140,256),(15,36,43),(5,32,12),(6,43,22),(9,82,161),(10,99,176),(20,189,52),(21,199,59),(11,238,194),(12,107,70),(17,148,179),(22,238,91),(23,120,29),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,9,1),(7,10,57),(18,137,202),(8,74,42),(16,145,222),(19,64,173),(14,11,19),(3,43,160),(4,128,29),(9,140,213),(10,149,217),(20,192,54),(21,191,48),(11,73,28),(12,174,136),(17,106,142),(22,62,173),(23,212,150),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,15,4),(7,77,36),(18,181,17),(8,164,128),(16,107,164),(19,106,212),(13,146,11),(3,176,75),(4,50,165),(9,28,94),(10,23,94),(20,107,203),(21,53,158),(11,145,101),(12,94,53),(17,183,217),(22,19,129),(23,191,113),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,27,10),(7,113,112),(18,143,212),(8,180,138),(16,127,202),(19,243,92),(14,18,25),(3,56,184),(4,95,2),(9,240,56),(10,209,26),(20,177,31),(21,8,114),(11,252,215),(12,210,162),(17,57,101),(22,99,213),(23,122,31),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,8),(2,9,1),(7,58,57),(18,196,44),(8,68,41),(16,75,134),(19,237,87),(13,82,106),(3,199,108),(4,104,21),(9,170,249),(10,126,201),(20,199,71),(21,152,10),(11,160,130),(12,16,237),(17,248,27),(22,68,182),(23,174,97),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,11,13),(7,90,72),(18,28,138),(8,215,212),(16,4,101),(19,224,82),(15,10,22),(5,16,13),(6,34,32),(9,50,134),(10,223,45),(20,194,62),(21,202,69),(11,9,7),(12,98,96),(17,247,34),(22,104,234),(23,127,38),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,6,16),(7,65,66),(18,35,142),(8,241,240),(16,113,189),(19,250,104),(13,77,111),(3,78,74),(4,197,193),(9,44,123),(10,225,46),(20,66,165),(21,255,112),(11,38,35),(12,9,7),(17,136,167),(22,119,246),(23,63,242),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,3,31),(7,56,79),(18,43,151),(8,187,188),(16,102,173),(19,184,33),(13,62,85),(3,88,90),(4,7,14),(9,242,71),(10,151,232),(20,116,217),(21,55,169),(11,170,171),(12,81,83),(17,30,79),(22,143,15),(23,194,123),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,15,4),(7,95,36),(18,218,118),(8,198,205),(16,122,208),(19,58,171),(14,43,61),(3,191,203),(4,52,65),(9,199,33),(10,73,164),(20,183,50),(21,12,121),(11,27,30),(12,193,197),(17,162,206),(22,223,98),(23,128,39),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,2,25),(7,12,107),(18,208,103),(8,96,101),(16,31,120),(19,163,23),(13,75,109),(3,133,145),(4,177,189),(9,102,197),(10,44,137),(20,1,128),(21,195,58),(11,40,44),(12,256,8),(17,74,124),(22,67,203),(23,49,238),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,30,28),(7,37,102),(18,55,168),(8,90,97),(16,64,140),(19,51,169),(13,6,45),(3,103,122),(4,60,74),(9,137,222),(10,246,76),(20,205,77),(21,153,20),(11,188,197),(12,5,11),(17,104,147),(22,194,69),(23,176,102),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,8),(2,15,4),(7,95,36),(18,111,118),(8,130,229),(16,211,235),(19,211,130),(13,118,53),(3,109,135),(4,64,82),(9,64,92),(10,234,6),(20,61,228),(21,184,109),(11,113,205),(12,86,173),(17,146,24),(22,22,202),(23,202,171),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,29,22),(7,59,11),(18,48,61),(8,189,33),(16,169,206),(19,22,206),(13,129,60),(3,144,161),(4,56,70),(9,80,115),(10,70,97),(20,221,148),(21,11,185),(11,54,140),(12,230,63),(17,220,116),(22,172,92),(23,178,146),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,8),(2,12,19),(7,104,46),(18,167,217),(8,49,169),(16,248,52),(19,223,147),(13,108,58),(3,5,98),(4,155,39),(9,191,230),(10,72,107),(20,156,97),(21,36,223),(11,241,104),(12,77,204),(17,18,166),(22,73,6),(23,103,61),(24,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [939855, 940569, 941115, 941145, 948675, 949179, 950175, 950273, 950595, 958125]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,4,8),(2,9,1),(7,94,57),(18,173,2),(8,4,123),(16,234,27),(19,156,91),(13,79,30),(3,14,116),(4,182,73),(9,135,174),(10,248,30),(20,207,141),(21,87,22),(11,120,253),(12,156,34),(17,182,77),(22,101,35),(23,222,193),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,21,7),(7,13,15),(18,135,198),(8,16,132),(16,13,70),(19,32,222),(14,60,35),(3,101,10),(4,13,120),(9,84,133),(10,180,227),(20,39,213),(21,44,230),(11,227,96),(12,25,145),(17,56,204),(22,180,118),(23,160,129),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,8),(2,3,31),(7,73,79),(18,186,21),(8,144,34),(16,205,242),(19,28,218),(13,42,131),(3,32,147),(4,22,138),(9,29,68),(10,90,140),(20,74,240),(21,186,118),(11,142,20),(12,76,213),(17,245,145),(22,150,89),(23,208,177),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,8),(2,17,16),(7,38,50),(18,124,184),(8,208,88),(16,162,212),(19,109,27),(13,48,140),(3,59,179),(4,12,126),(9,49,88),(10,188,237),(20,227,158),(21,14,194),(11,82,209),(12,218,91),(17,71,218),(22,45,237),(23,180,151),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,8),(2,0,13),(7,83,92),(18,20,129),(8,65,231),(16,243,61),(19,39,242),(13,34,138),(3,130,115),(4,109,102),(9,149,209),(10,190,245),(20,164,112),(21,38,229),(11,12,175),(12,67,240),(17,133,22),(22,201,153),(23,106,70),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,8),(2,24,25),(7,5,6),(18,209,89),(8,179,91),(16,36,99),(19,202,126),(14,16,62),(3,13,4),(4,3,209),(9,212,9),(10,231,27),(20,67,238),(21,235,170),(11,79,240),(12,246,143),(17,203,109),(22,12,226),(23,241,217),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,8),(2,29,22),(7,27,11),(18,200,86),(8,178,94),(16,167,225),(19,228,153),(13,28,136),(3,183,188),(4,93,96),(9,216,18),(10,15,74),(20,126,64),(21,236,171),(11,14,183),(12,60,242),(17,70,224),(22,148,105),(23,99,56),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,8),(2,8,28),(7,80,85),(18,36,146),(8,3,161),(16,108,154),(19,115,40),(15,6,38),(5,44,45),(6,17,19),(9,95,157),(10,67,125),(20,17,206),(21,122,62),(11,97,19),(12,228,131),(17,161,65),(22,258,216),(23,216,192),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,8),(2,5,10),(7,21,96),(18,205,91),(8,230,141),(16,156,215),(19,186,117),(13,104,72),(3,195,201),(4,181,187),(9,11,66),(10,47,105),(20,230,174),(21,18,200),(11,99,26),(12,202,117),(17,174,81),(22,165,125),(23,186,154),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,8),(2,21,7),(7,61,15),(18,106,41),(8,87,38),(16,237,66),(19,121,62),(13,92,71),(3,44,132),(4,68,157),(9,104,178),(10,49,118),(20,175,119),(21,41,237),(11,45,248),(12,52,13),(17,228,144),(22,66,46),(23,110,78),(24,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [959469, 959723, 967493, 967575, 968919, 969075, 969465, 977529, 978525, 986393, 986979, 988073, 988395, 1129569, 1130145, 1138179, 1139273, 1139565, 1147125, 1147755, 1148625, 1149015, 1149045, 1156575, 1157205, 1158075, 1166529, 1166655, 1167525, 1167623, 1167945, 1175979, 1176819, 1177073, 1184925, 1185555, 1186523, 1186815, 1328019, 1328595, 1336755, 1337469, 1338015, 1345493, 1346079, 1346919, 1347075, 1347495, 1355655, 1356623, 1364475, 1364979, 1365819, 1365975, 1366073, 1366395, 1375269, 1375523, 1375845, 1383293, 1384005, 1384719, 1526469, 1526723, 1527015, 1534575, 1535079, 1535205, 1535919, 1536075, 1536173, 1536465, 1536495, 1543943, 1545369, 1545945, 1553393, 1553475, 1553979, 1554819, 1554975, 1555365, 1562925, 1563429, 1563555, 1564523, 1564815]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1564845, 1572293, 1573005, 1573973, 1581743, 1581825, 1582455, 1583715, 1583745, 1724919, 1725173, 1732943, 1733529, 1734525, 1734623, 1742393, 1743105, 1743819, 1744073, 1752429, 1753269, 1753815, 1761293, 1762875, 1763295, 1771455, 1772169, 1772745, 1781775, 1781873, 1782165, 1923945, 1931475, 1931979, 1932105, 1932819, 1933073, 1933365, 1940843, 1940925, 1941555, 1942425, 1942815, 1942845, 1951005, 1951875, 1951973, 1952265, 1952295, 1959825, 1961325, 1961745, 1969275, 1969905, 1970619, 1979229, 1979355, 1980069, 1980615, 1980645, 2121975, 2122073, 2122395, 2131425, 2131523, 2131815, 2139375, 2139879, 2140875, 2141265, 2148825, 2149329, 2149455, 2150169, 2150423, 2158275, 2159775, 2167643, 2167725, 2169225, 2169323, 2177093, 2177805, 2178519, 2178675, 2179065, 2179095]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [137319, 137475, 146925, 147023, 147345, 155379, 156219, 156795, 164243, 165825, 166245, 174279, 175119, 175275, 183855, 184823, 185115, 192593, 194019, 194595, 335925, 336315, 336345, 353243, 354923, 355245, 362775, 372225, 373569, 373725, 373823, 374145, 382305, 383019, 383175, 392469, 393015, 534375, 542829, 544245, 552405, 553665, 561143, 561729, 561855, 570593, 582015, 582045, 589493, 589575, 590919, 591075, 732923, 742275, 742373, 750225, 750729, 751823, 759675, 760179, 760305, 761019, 761175, 761565, 761595, 770723, 780075, 788529, 789945, 931119, 931275, 939729, 940725, 948593, 949305, 950019, 958629, 958755, 959625, 960045, 977025, 977655, 978369, 978945, 986475, 1129725, 1138305, 1147629, 1148723, 1158173, 1165943, 1175393, 1176105, 1177365, 1186425, 1186845, 1328175, 1328565, 1336125, 1337723, 1338045, 1345575, 1347465, 1354943, 1356369, 1356915, 1356945, 1366365, 1373843, 1375815, 1384875, 1385265, 1526625, 1534493, 1544025, 1544655, 1545623, 1545915, 1554105, 1564269, 1572879, 1582329, 1725465, 1733655, 1734915, 1734945, 1742475, 1744365, 1751843, 1751925, 1752555, 1753425, 1753845, 1761375, 1761879, 1762719, 1762973, 1770825, 1771329, 1772423, 1772715, 1780193, 1780905, 1781619, 1923525, 1923623, 1923915, 1931393, 1932975, 1942269, 1950293, 1950375, 1960329, 1961169, 1961423, 1970775, 1970873, 2121819, 2122365, 2129843, 2129925, 2130555, 2131845, 2140719, 2150325, 2150715, 2150745, 2158905, 2159873, 2168355, 2169069, 2169615, 2177175, 2178773]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [137573, 145343, 145425, 164325, 165923, 166215, 175373, 184725, 185145, 192675, 194273, 335769, 343793, 344379, 344505, 345375, 362693, 363405, 364665, 372143, 391629, 391755, 392625, 534473, 542325, 551693, 551775, 553275, 562725, 563115, 563145, 571179, 572595, 581625, 581723, 590079, 591173, 732825, 741279, 742695, 750143, 750855, 751725, 759593, 769125, 769755, 778575, 780173, 780495, 789623, 931373, 939143, 940823, 950565, 958043, 960015, 968079, 968205, 969173, 969495, 976943, 978623, 978915, 987105, 987819, 987975, 988365, 1129823, 1130115, 1137593, 1137675, 1139019, 1139175, 1139595, 1147043, 1148469, 1156493, 1157079, 1157919, 1158465, 1158495, 1166025, 1167369, 1167915, 1175475, 1176975, 1177395, 1184843, 1185429, 1186269, 1328273, 1336043, 1336629, 1337625, 1346205, 1347173, 1355025, 1355529, 1356525, 1364393, 1365105, 1373925, 1374429, 1374555, 1375425, 1383375, 1383879, 1384973, 1385295, 1527045, 1544529, 1545525, 1555073, 1555395, 1562843, 1564425, 1572375, 1573719, 1573875, 1574265, 1574295, 1583169, 1583325, 1583423, 1725075, 1725495, 1733025, 1734369, 1742979, 1743975, 1744395, 1753523, 1762005, 1763265, 1770743, 1772325, 1780275, 1780779, 1782195, 1923369, 1933395, 1941429, 1942523, 1950879, 1951719, 1959743, 1960455, 1961715, 1969193, 1969779, 1971165, 1971195, 1978643, 1978725, 1980225, 1980323, 2130429, 2131269, 2139293, 2140005, 2140973, 2141295, 2148743, 2158193, 2158779, 2159619, 2160165, 2160195, 2168229, 2169645, 2177679]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([137319, 137475, 137573, 137865, 137895, 145343, 145425, 145929, 146055, 146769, 146925, 147023, 147315, 147345, 154793, 154875, 155379, 155505, 156219, 156375, 156473, 156765, 156795, 164243, 164325, 164829, 164955, 165669, 165825, 165923, 166215, 166245, 173693, 173775, 174279, 174405, 175119, 175275, 175373, 175665, 175695, 183143, 183225, 183729, 183855, 184569, 184725, 184823, 185115, 185145, 192593, 192675, 193179, 193305, 194019, 194175, 194273, 194565, 194595] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([137319, 137475, 137573, 137865, 137895, 145343, 145425, 145929, 146055, 146769, 146925, 147023, 147315, 147345, 154793, 154875, 155379, 155505, 156219, 156375, 156473, 156765, 156795, 164243, 164325, 164829, 164955, 165669, 165825, 165923, 166215, 166245, 173693, 173775, 174279, 174405, 175119, 175275, 175373, 175665, 175695, 183143, 183225, 183729, 183855, 184569, 184725, 184823, 185115, 185145, 192593, 192675, 193179, 193305, 194019, 194175, 194273, 194565, 194595] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([959469, 959723, 967493, 967575, 968919, 969075, 969465, 977529, 978525, 986393, 986979, 988073, 988395, 1129569, 1130145, 1138179, 1139273, 1139565, 1147125, 1147755, 1148625, 1149015, 1149045, 1156575, 1157205, 1158075, 1166529, 1166655, 1167525, 1167623, 1167945, 1175979, 1176819, 1177073, 1184925, 1185555, 1186523, 1186815, 1328019, 1328595, 1336755, 1337469, 1338015, 1345493, 1346079, 1346919, 1347075, 1347495, 1355655, 1356623, 1364475, 1364979, 1365819, 1365975, 1366073, 1366395, 1375269, 1375523, 1375845, 1383293, 1384005, 1384719, 1526469, 1526723, 1527015, 1534575, 1535079, 1535205, 1535919, 1536075, 1536173, 1536465, 1536495, 1543943, 1545369, 1545945, 1553393, 1553475, 1553979, 1554819, 1554975, 1555365, 1562925, 1563429, 1563555, 1564523, 1564815] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1564845, 1572293, 1573005, 1573973, 1581743, 1581825, 1582455, 1583715, 1583745, 1724919, 1725173, 1732943, 1733529, 1734525, 1734623, 1742393, 1743105, 1743819, 1744073, 1752429, 1753269, 1753815, 1761293, 1762875, 1763295, 1771455, 1772169, 1772745, 1781775, 1781873, 1782165, 1923945, 1931475, 1931979, 1932105, 1932819, 1933073, 1933365, 1940843, 1940925, 1941555, 1942425, 1942815, 1942845, 1951005, 1951875, 1951973, 1952265, 1952295, 1959825, 1961325, 1961745, 1969275, 1969905, 1970619, 1979229, 1979355, 1980069, 1980615, 1980645, 2121975, 2122073, 2122395, 2131425, 2131523, 2131815, 2139375, 2139879, 2140875, 2141265, 2148825, 2149329, 2149455, 2150169, 2150423, 2158275, 2159775, 2167643, 2167725, 2169225, 2169323, 2177093, 2177805, 2178519, 2178675, 2179065, 2179095] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([137319, 137475, 146925, 147023, 147345, 155379, 156219, 156795, 164243, 165825, 166245, 174279, 175119, 175275, 183855, 184823, 185115, 192593, 194019, 194595, 335925, 336315, 336345, 353243, 354923, 355245, 362775, 372225, 373569, 373725, 373823, 374145, 382305, 383019, 383175, 392469, 393015, 534375, 542829, 544245, 552405, 553665, 561143, 561729, 561855, 570593, 582015, 582045, 589493, 589575, 590919, 591075, 732923, 742275, 742373, 750225, 750729, 751823, 759675, 760179, 760305, 761019, 761175, 761565, 761595, 770723, 780075, 788529, 789945, 931119, 931275, 939729, 940725, 948593, 949305, 950019, 958629, 958755, 959625, 960045, 977025, 977655, 978369, 978945, 986475, 1129725, 1138305, 1147629, 1148723, 1158173, 1165943, 1175393, 1176105, 1177365, 1186425, 1186845, 1328175, 1328565, 1336125, 1337723, 1338045, 1345575, 1347465, 1354943, 1356369, 1356915, 1356945, 1366365, 1373843, 1375815, 1384875, 1385265, 1526625, 1534493, 1544025, 1544655, 1545623, 1545915, 1554105, 1564269, 1572879, 1582329, 1725465, 1733655, 1734915, 1734945, 1742475, 1744365, 1751843, 1751925, 1752555, 1753425, 1753845, 1761375, 1761879, 1762719, 1762973, 1770825, 1771329, 1772423, 1772715, 1780193, 1780905, 1781619, 1923525, 1923623, 1923915, 1931393, 1932975, 1942269, 1950293, 1950375, 1960329, 1961169, 1961423, 1970775, 1970873, 2121819, 2122365, 2129843, 2129925, 2130555, 2131845, 2140719, 2150325, 2150715, 2150745, 2158905, 2159873, 2168355, 2169069, 2169615, 2177175, 2178773] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([137573, 145343, 145425, 164325, 165923, 166215, 175373, 184725, 185145, 192675, 194273, 335769, 343793, 344379, 344505, 345375, 362693, 363405, 364665, 372143, 391629, 391755, 392625, 534473, 542325, 551693, 551775, 553275, 562725, 563115, 563145, 571179, 572595, 581625, 581723, 590079, 591173, 732825, 741279, 742695, 750143, 750855, 751725, 759593, 769125, 769755, 778575, 780173, 780495, 789623, 931373, 939143, 940823, 950565, 958043, 960015, 968079, 968205, 969173, 969495, 976943, 978623, 978915, 987105, 987819, 987975, 988365, 1129823, 1130115, 1137593, 1137675, 1139019, 1139175, 1139595, 1147043, 1148469, 1156493, 1157079, 1157919, 1158465, 1158495, 1166025, 1167369, 1167915, 1175475, 1176975, 1177395, 1184843, 1185429, 1186269, 1328273, 1336043, 1336629, 1337625, 1346205, 1347173, 1355025, 1355529, 1356525, 1364393, 1365105, 1373925, 1374429, 1374555, 1375425, 1383375, 1383879, 1384973, 1385295, 1527045, 1544529, 1545525, 1555073, 1555395, 1562843, 1564425, 1572375, 1573719, 1573875, 1574265, 1574295, 1583169, 1583325, 1583423, 1725075, 1725495, 1733025, 1734369, 1742979, 1743975, 1744395, 1753523, 1762005, 1763265, 1770743, 1772325, 1780275, 1780779, 1782195, 1923369, 1933395, 1941429, 1942523, 1950879, 1951719, 1959743, 1960455, 1961715, 1969193, 1969779, 1971165, 1971195, 1978643, 1978725, 1980225, 1980323, 2130429, 2131269, 2139293, 2140005, 2140973, 2141295, 2148743, 2158193, 2158779, 2159619, 2160165, 2160195, 2168229, 2169645, 2177679] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([137319, 137475, 137573, 137865, 137895, 145343, 145425, 145929, 146055, 146769, 146925, 147023, 147315, 147345, 154793, 154875, 155379, 155505, 156219, 156375, 156473, 156765, 156795, 164243, 164325, 164829, 164955, 165669, 165825, 165923, 166215, 166245, 173693, 173775, 174279, 174405, 175119, 175275, 175373, 175665, 175695, 183143, 183225, 183729, 183855, 184569, 184725, 184823, 185115, 185145, 192593, 192675, 193179, 193305, 194019, 194175, 194273, 194565, 194595] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
