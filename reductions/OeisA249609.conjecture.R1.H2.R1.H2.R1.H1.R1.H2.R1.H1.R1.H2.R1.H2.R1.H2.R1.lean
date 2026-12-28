import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 545 on 63 classes mod 198450.
   Unconditionally proves 130/693 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (220 col-22 checks), H2 (168 col-23 checks), and H3 (175 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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
private def orb1 : Orbit := (3556553, 965506, [
  (360,1288829,0), (720,1612152,1), (1080,1935475,0), (1440,2258798,0), (1535,35670,0), (1800,2582121,0), 
  (2160,2905444,1), (2520,3228767,0), (2880,3552090,0), (3240,318860,0), (3600,642183,0), (3960,965506,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 9685022411, [
  (2615,8807398723,0), (7560,518815361,1), (10175,7890778018,0), (15120,1435436066,0), (17735,6974157313,1), (22680,2352056771,0), 
  (25295,6057536608,0), (30240,3268677476,1), (32855,5140915903,0), (37800,4185298181,0), (40415,4224295198,1), (45360,5101918886,0), 
  (47975,3307674493,0), (52920,6018539591,0), (55535,2391053788,0), (60480,6935160296,0), (63095,1474433083,1), (68040,7851781001,0), 
  (70655,557812378,1), (75600,8768401706,0), (78215,9724019428,0), (83160,9685022411,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 104851514384, [
  (22680,1026055322909,1), (45360,888562217159,0), (68040,751069111409,1), (78215,1024643994637,1), (113400,476082899909,1), (136080,338589794159,1), 
  (158760,201096688409,0), (181440,63603582659,1), (204120,984807391184,0), (226800,847314285434,0), (236975,928398820612,1), (249480,709821179684,0), 
  (272160,572328073934,1), (294840,434834968184,0), (317520,297341862434,1), (385560,943559459459,1), (395735,832153646587,0), (408240,806066353709,0), 
  (430920,668573247959,0), (453600,531080142209,1), (476280,393587036459,0), (498960,256093930709,0), (521640,118600824959,1), (544320,1039804633484,1), 
  (554495,735908472562,1), (589680,764818421984,0), (612360,627325316234,1), (635040,489832210484,0), (657720,352339104734,1), (680400,214845998984,0), 
  (713255,639663298537,0), (748440,861063596009,1), (771120,723570490259,1), (793800,586077384509,1), (816480,448584278759,0), (839160,311091173009,0), 
  (861840,173598067259,0), (872015,543418124512,0), (884520,36104961509,1), (907200,957308770034,1), (929880,819815664284,0), (952560,682322558534,1), 
  (975240,544829452784,1), (997920,407336347034,1), (1020600,269843241284,1), (1030775,447172950487,1), (1043280,132350135534,0), (1065960,1053553944059,0), 
  (1088640,916060838309,1), (1111320,778567732559,1), (1134000,641074626809,0), (1179360,366088415309,0), (1189535,350927776462,0), (1202040,228595309559,0), 
  (1224720,91102203809,0), (1247400,1012306012334,0), (1270080,874812906584,1), (1292760,737319800834,1), (1315440,599826695084,1), (1348295,254682602437,0), 
  (1360800,324840483584,0), (1383480,187347377834,1), (1406160,49854272084,1), (1428840,971058080609,1), (1451520,833564974859,0), (1474200,696071869109,0), 
  (1496880,558578763359,0), (1507055,158437428412,1), (1542240,283592551859,1), (1564920,146099446109,0), (1587600,8606340359,0), (1610280,929810148884,0), 
  (1632960,792317043134,1), (1665815,62192254387,0), (1701000,379837725884,1), (1723680,242344620134,0), (1746360,104851514384,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 476999429824, [
  (1563755,1042738472507,0), (2074055,466013997257,1), (2551500,588984764824,1), (2584355,967148371382,0), (3402000,626313209824,1), (5103000,700970099824,0), 
  (7177055,88063491632,1), (7687355,589197865757,0), (8505000,850283879824,0), (10206000,924940769824,1), (11056500,962269214824,1), (12280055,787971835382,0), 
  (12757500,1036926104824,1), (13300655,712381734257,1), (13810955,135657259007,1), (15309000,71052590449,1), (16362455,485611430882,1), (17860500,183037925449,0), 
  (18403655,334431228632,0), (18711000,220366370449,1), (20412000,295023260449,1), (21465455,107660925257,1), (22963500,407008595449,1), (24527255,958749471257,0), 
  (25037555,382024996007,0), (25547855,883159370132,0), (26058155,306434894882,0), (28066500,630979265449,1), (28609655,656389066757,0), (28917000,668307710449,1), 
  (29119955,79664591507,1), (29630255,580798965632,1), (30140555,4074490382,0), (30650855,505208864507,1), (32692055,354028662257,1), (33169500,854949935449,1), 
  (34733255,202848460007,0), (35721000,966935270449,1), (36264155,628392733007,0), (39123000,38390201074,1), (39836255,902756803757,0), (40824000,113047091074,1), 
  (41674500,150375536074,0), (42387755,174852126257,1), (42898055,675986500382,0), (43375500,225032426074,0), (43408355,99262025132,0), (43918655,600396399257,0), 
  (44226000,262360871074,0), (45927000,337017761074,0), (46777500,374346206074,0), (46980455,373626095882,1), (47490755,874760470007,0), (48001055,298035994757,0), 
  (48478500,449003096074,1), (49329000,486331541074,0), (49531955,723580267757,0), (51030000,560988431074,0), (51062855,71265691382,0), (51880500,598316876074,1), 
  (52593755,496809964382,0), (54124655,922354237382,1), (54432000,710302211074,0), (56133000,784959101074,1), (56676155,194449559882,1), (58684500,896944436074,0), 
  (59535000,934272881074,0), (59737955,1045538105882,1), (60758555,969948004757,1), (61268855,393223529507,1), (62086500,1046258216074,1), (64638000,80384701699,1), 
  (64840955,667587600257,1), (66339000,155041591699,0), (69741000,304355371699,0), (70454255,790771468757,0), (71442000,379012261699,0), (71985155,138456892382,1), 
  (73993500,490997596699,1), (74536655,488411064257,0), (75046955,989545438382,0), (75557255,412820963132,1), (76545000,602982931699,0), (77395500,640311376699,1), 
  (77598455,261640760882,0), (78619055,186050659757,1), (79129355,687185033882,1), (79947000,752296711699,1), (80660255,34870457507,1), (82498500,864282046699,0), 
  (82701455,961549104632,1), (83211755,384824629382,1), (85763255,734778801257,1), (86751000,1050924271699,0), (88314755,6874123757,1), (89302500,85050757324,0), 
  (89845655,432418396757,1), (90153000,122379202324,0), (91376555,857962669757,1), (91854000,197036092324,0), (92907455,205648093382,0), (93417755,706782467507,0), 
  (94405500,309021427324,1), (94438355,631192366382,1), (95256000,346349872324,1), (95458955,555602265257,0), (96957000,421006762324,0), (96989855,981146538257,1), 
  (98520755,328831961882,1), (100359000,570320542324,0), (102603155,26471557382,1), (102910500,682305877324,0), (103623755,1028740305632,1), (104611500,756962767324,0), 
  (107163000,868948102324,0), (108013500,906276547324,1), (108216455,149655425882,1), (109237055,74065324757,0), (110257655,1076334073007,0), (110565000,1018261882324,1), 
  (111278255,1000743971882,1), (112266000,15059922949,0), (113116500,52388367949,1), (113319455,849563769632,0), (113829755,272839294382,0), (115668000,164373702949,1), 
  (116381255,622793466257,0), (118219500,276359037949,0), (119920500,351015927949,0), (120771000,388344372949,0), (120973955,821567435882,0), (122472000,463001262949,1), 
  (123322500,500329707949,1), (124035755,594797132507,0), (124546055,18072657257,1), (125023500,574986597949,1), (126587255,944751304382,1), (127575000,686971932949,0), 
  (129138755,216846626882,0), (130126500,798957267949,0), (130159355,141256525757,0), (130977000,836285712949,1), (133731455,415620596507,0), (134241755,916754970632,0), 
  (135229500,1022927937949,1), (135262355,841164869507,0), (136080000,1060256382949,1), (137781000,57054423574,0), (140332500,169039758574,1), (141183000,206368203574,0), 
  (141385955,387624262757,1), (143427155,236444060507,1), (144447755,160853959382,0), (146286000,430338873574,0), (146999255,510808131257,1), (147987000,504995763574,1), 
  (150061055,284037827882,1), (150538500,616981098574,0), (151591955,709582100882,0), (152102255,132857625632,1), (153090000,728966433574,0), (153940500,766294878574,0), 
  (155641500,840951768574,0), (157715555,256041494132,0), (158193000,952937103574,0), (159043500,990265548574,0), (159756755,104861291882,0), (160744500,1064922438574,0), 
  (162818555,955949837882,1), (163296000,99048924199,0), (164349455,303635261507,0), (164859755,804769635632,1), (165847500,211034259199,0), (165880355,729179534507,1), 
  (167921555,577999332257,1), (168399000,323019594199,1), (168431855,1274857007,0), (169249500,360348039199,0), (170983355,351229028882,1), (171801000,472333374199,0), 
  (172514255,776773301882,1), (174555455,625593099632,1), (175065755,48868624382,1), (176053500,658975599199,1), (176904000,696304044199,0), (177106955,975547271507,0), 
  (177617255,398822796257,1), (178127555,899957170382,0), (179148155,824367069257,0), (179455500,808289379199,1), (180168755,748776968132,1), (180679055,172052492882,1), 
  (182007000,920274714199,1), (183708000,994931604199,1), (184558500,1032260049199,1), (185271755,370826462507,0), (185782055,871960836632,0), (186259500,29058089824,0), 
  (186802655,796370735507,1), (187110000,66386534824,0), (188811000,141043424824,0), (191362500,253028759824,0), (191905655,418420229882,0), (192415955,919554604007,0), 
  (192926255,342830128757,0), (193436555,843964502882,0), (194764500,402342539824,0), (195477755,692784300632,1), (195988055,116059825382,0), (196465500,476999429824,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 810650169983, [
  (13955,33455924794,0), (429755,787386823669,0), (713255,860488361794,0), (1280255,1006691438044,1), (1341900,450949126358,0), (1871100,51016314233,0), 
  (3831755,586746431794,0), (3912300,202196516483,0), (5683955,417627837919,0), (6988055,969466683169,0), (7371000,398481923108,1), (7517255,459207578044,1), 
  (7824600,671601712358,1), (8367755,678512192419,0), (10073700,858140247233,1), (10716300,1065416807108,0), (11089355,517999878919,0), (11907000,973962116858,0), 
  (12487955,16347054169,0), (12790355,956609107669,1), (14099400,856895965733,0), (17010000,274053773108,1), (19202400,156987621983,1), (21243600,308167824233,1), 
  (21772800,986093861483,0), (24381000,939744375608,1), (24664500,302050106858,0), (25231500,104520418733,0), (27229955,584050488544,0), (27305555,819116001919,1), 
  (27759155,73791383419,1), (28576800,771455302733,1), (28609655,293095997794,1), (29346755,698731766794,1), (29767500,680000612483,0), (30485700,214224570983,1), 
  (31468500,87411548108,1), (31841555,910881762544,1), (31959900,562934461358,1), (32748755,498091374919,0), (33547500,440994874358,0), (33580355,928094323294,0), 
  (34416900,784831328858,1), (34563155,750369449044,1), (35413655,969674063419,1), (35721000,222727161233,1), (35734955,621378933544,1), (35905055,880811626294,1), 
  (36434255,370552521169,0), (36779400,500720386358,0), (36812255,468021238669,1), (37001255,516755597419,0), (38612700,616542255983,1), (38815655,769033671544,0), 
  (39552755,96810591169,0), (39666155,988338285919,0), (39836255,169912129294,0), (40994100,433632875483,1), (41253755,535419819919,0), (42525000,8088602483,0), 
  (42709055,479530842544,0), (42935855,106868533294,0), (43035300,584813077733,0), (43092000,888417763733,0), (43238255,1047130586794,0), (44088755,188576351794,0), 
  (44226000,493358387483,0), (44636855,545477762044,1), (45908100,877426610483,0), (46640255,846490194919,1), (46810355,28064038294,1), (47358455,384965448544,1), 
  (47490755,1065794809294,0), (47495700,755487023483,0), (48138300,962763583358,1), (48208955,604270062919,1), (49329000,871308893108,1), (49896000,673779204983,1), 
  (50519700,779854202858,1), (51370200,1022489095358,0), (53959500,874938047483,1), (54942300,748125024608,1), (55150200,783483357233,0), (57073055,949765559419,1), 
  (58854600,139671371108,1), (59175900,782239075733,1), (60366600,690784385483,1), (60895800,290851573358,1), (61122600,427411467983,0), (61954200,568844798483,0), 
  (62086500,199396883108,1), (62459555,182977085044,1), (62653500,1867194983,0), (63310055,402281699419,0), (64160555,621586313794,1), (64354500,487136979983,0), 
  (65866500,1038249994358,1), (66509100,167667704858,1), (66882155,461074000294,1), (67076100,1047996866108,1), (67430255,817975410544,0), (67562555,420945921919,0), 
  (67907700,111571347233,0), (68469755,8155534294,1), (68890500,1062617173733,0), (70114055,1000915669,1), (71455955,131443092919,1), (71820000,580976543108,1), 
  (72802800,454163520233,1), (75254855,895431933919,1), (75273755,684733599919,1), (75557255,757835138044,1), (77036400,488277571358,0), (77409455,588716544169,1), 
  (78227100,396822881108,1), (78430055,1067453851294,1), (78959255,557194746169,0), (79266600,573614544233,1), (79526255,703397822419,1), (79814700,274883294108,0), 
  (80357855,55541921419,1), (80811455,388076152294,0), (81648000,390705163733,0), (81855900,426063496358,1), (83079455,972888457294,1), (84369600,951565049858,0), 
  (84936600,754035361733,1), (85234055,666173067544,0), (85560300,860110359608,1), (86751000,768655669358,1), (87261300,267521295233,0), (87331955,991552679794,1), 
  (88452000,176066604983,1), (90644400,59000453858,1), (93762900,589375443233,1), (94438355,452675100169,1), (94896900,194316066983,0), (96597900,679585851983,1), 
  (98180555,770900093794,0), (98747555,917103170044,1), (101209500,582013444358,1), (101776500,384483756233,0), (103283555,1008868930669,1), (104989500,343007706233,0), 
  (105121800,1051418640233,1), (106312500,959963949983,0), (106520400,995322282608,0), (106879500,762434261858,0), (107176955,719366101669,0), (107592755,395438151169,0), 
  (108443255,614742765544,1), (108504900,842897798858,0), (110087555,607588146919,0), (110257655,867020839669,0), (110975855,405496093294,0), (111108155,8466604669,1), 
  (112776300,1556124608,1), (113829755,925813140544,1), (114151055,577518010669,0), (114377855,204855701419,0), (114458400,385624347608,0), (114680255,67258905544,1), 
  (115058255,164727623044,1), (115247255,213461981794,1), (115530755,286563519919,0), (116159400,870894132608,1), (117061655,465740055919,0), (117350100,779439442358,1), 
  (117382955,117444926044,1), (118082255,944477363044,0), (118630355,223519923919,1), (118649255,12821589919,0), (118800455,482952616669,0), (118932755,85923128044,1), 
  (118937700,657499855358,1), (119480855,442824538294,0), (119637000,90522251858,1), (120955055,176237226919,0), (121262400,170985788858,0), (122334755,963141585544,0), 
  (123492600,256322761733,0), (123719400,392882656358,0), (125207555,194901449419,0), (125736755,762501193669,0), (125906855,1021933886419,1), (127915200,224593583483,0), 
  (128344955,788320034794,1), (128406600,700116496733,1), (130296600,41684202983,0), (130896455,368375028544,1), (132394500,496469091233,0), (134095500,981738876233,1), 
  (136798200,363538350983,0), (137648700,606173243483,1), (138631500,479360220608,0), (139004555,518933090044,1), (139198500,281830532483,0), (141556055,98988083794,0), 
  (143942400,892669058858,0), (143975255,76072566169,1), (144244800,356176352108,0), (145449455,887344104169,0), (146715755,782720768044,1), (146829155,596389613419,0), 
  (148157100,825581547983,1), (148851455,686703712294,1), (150098855,792778710169,1), (150198300,976761750233,0), (150779255,752650631794,1), (151389000,885307059983,0), 
  (151762055,574925757544,0), (151799855,153529089544,1), (152253455,486063320419,0), (152579700,793852369733,0), (152782655,1053663064669,1), (153103955,705367934794,0), 
  (153633155,195108829669,0), (154351355,811442932669,0), (154653755,673846136794,0), (155509200,312211739108,0), (157035155,1072327287169,1), (157210200,797481524108,1), 
  (158055755,473205744919,1), (158193000,670668501233,1), (158533200,336578918483,0), (158603855,830107155169,0), (159586655,652382280919,1), (161627855,531998045794,1), 
  (162313200,97573180358,1), (164065955,298384194169,0), (165564000,258500254358,0), (165880355,550662268294,0), (166428455,907563678544,0), (167094900,910814830733,1), 
  (167411255,729838804294,0), (167529600,4874208608,1), (167718600,1016889828608,0), (168058800,682800245858,1), (168569100,181665871733,0), (169249500,591345555608,1), 
  (170440200,499890865358,0), (170950500,1076615340608,1), (171158400,34114823858,0), (171517500,879085652483,0), (173029500,352339817483,0), (178321500,664447093733,0), 
  (183065400,197426770733,0), (184572455,196767871669,0), (185390100,788771553608,0), (185900400,287637179483,1), (187539755,530753764294,0), (188503655,563727224044,1), 
  (188824955,215432094169,1), (189018900,818012168858,1), (190091255,110808758044,0), (191079000,1070393933108,1), (192453755,719988242419,1), (193776755,1061128753669,0), 
  (196182000,370485589358,1), (196465500,810650169983,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 354839742109, [
  (1204655,1030397573012,1), (1733855,7701870137,0), (2924555,131818949762,1), (3075755,917479026887,1), (3118500,697017154609,1), (3231900,356706164359,1), 
  (4115255,255936029387,0), (4625555,617088734762,1), (5367600,414668944234,0), (5613300,755187314734,1), (5816255,741205814387,1), (6931355,1011422280137,1), 
  (7233755,427024735637,0), (7465500,586068720859,0), (7484400,529350222484,0), (8084255,669659628137,1), (11566800,134601916609,0), (11623500,1042305270859,1), 
  (13111655,115850670512,0), (13437900,986623673734,1), (15989400,874638338734,0), (17269655,703255228637,1), (17860500,648801246484,1), (18257400,535571629984,1), 
  (18573755,69293804387,0), (19065155,736436068637,0), (20199155,700662975512,1), (21186900,367075176859,1), (21389855,824780055137,1), (22486055,323127230387,0), 
  (23284800,538474953484,1), (23303700,481756455109,1), (23676755,447244310012,1), (25004700,766385848234,1), (25944755,375698123762,1), (26875800,540548755984,1), 
  (27537300,711119011609,1), (29257200,939029906359,0), (30140555,351123564137,0), (32748755,161059565012,1), (33490800,90533613484,0), (34587000,34437255859,0), 
  (35135100,545318501734,0), (36042300,1056407127859,0), (36571500,546148022734,1), (36585455,560992377137,1), (38059655,406701471137,0), (38952900,944629173109,1), 
  (39250355,530818550762,0), (40824000,718792080859,1), (40856855,390318431387,0), (43092000,379725372109,1), (43375500,606806745859,1), (43975355,561407137637,1), 
  (45076500,891436138984,0), (45279455,1005304562762,1), (45506255,567006404387,1), (47207255,1052276189387,1), (47344500,552369430234,0), (47609100,836169302359,0), 
  (47628000,779450803984,0), (47660855,175679872637,0), (47892600,1063250676109,0), (48024900,666221187484,1), (49928855,104133686387,0), (50444100,951265341109,0), 
  (51667655,1055283203012,0), (51861600,1008813360484,0), (51880500,952094862109,0), (52145100,158035884859,0), (53562600,215583904234,1), (55920155,112739966762,0), 
  (55995755,1044499430012,0), (56643300,671198313484,0), (56794500,217450326484,1), (56997455,994935550262,1), (57621155,598009751762,1), (59024700,1069679463859,1), 
  (60059255,1006134083762,0), (61047000,390094384609,1), (61609055,705743791637,1), (63277200,164464672609,0), (63291155,419144286137,0), (65148300,1016486429734,1), 
  (65205000,846330934609,0), (65521355,959577217637,1), (66225600,1017108570484,0), (67000500,847367835859,1), (67562555,248470340387,1), (67789355,888031031387,1), 
  (68753255,372587420012,1), (69528155,761321698637,1), (69943955,496704499637,1), (70005600,451997389234,0), (74007455,458339153387,1), (74768400,171100840609,1), 
  (75481655,304048247387,1), (75557255,157948861262,1), (75897455,39431048387,1), (76034700,682396846984,0), (76866300,342500617234,1), (77182655,789318032387,1), 
  (78373355,913435112012,1), (79020900,343744898734,1), (79096500,116870905234,0), (80471255,362218407512,0), (81661955,486335487137,1), (82285655,89409688637,1), 
  (82838700,743055570109,1), (83349000,289514963359,1), (84629255,949622965637,1), (85082855,73026648887,1), (85423055,1032367685387,0), (85900500,177529628359,0), 
  (85933355,315661541387,0), (86613755,78625915637,0), (87072300,972418126609,1), (87091200,915699628234,1), (87601500,462159021484,0), (87804455,202742995262,1), 
  (88314755,563895700637,1), (88465955,271696928387,0), (88716600,349344165484,0), (89429855,834112166387,1), (89732255,249714621887,1), (90153000,350173686484,1), 
  (92378255,525530354387,1), (92515500,805373335234,1), (92534400,748654836859,1), (94419455,892282326512,0), (96673500,183751035859,1), (98128800,127862058484,1), 
  (98331755,68256903137,0), (101039400,16084103734,0), (102489755,655661461262,1), (103477500,244409758984,0), (104025600,755291004859,0), (105291900,188728161859,1), 
  (105443100,812839024234,0), (106326455,1055594273387,0), (106572155,311306556137,1), (107144100,19609567984,1), (107730000,417053817109,0), (108367655,344487396137,1), 
  (112530600,22720271734,1), (112587300,930423625984,0), (112606200,873705127609,0), (113829755,297930530012,0), (115247255,1061608300637,0), (115700855,185011983887,1), 
  (116839800,25208834734,1), (116948255,469019236262,0), (117742055,551763956012,1), (119807100,821134234234,1), (120274655,507799343012,1), (121654355,805597382012,0), 
  (122051255,846969741887,0), (123643800,85867557859,0), (124097400,880341295609,0), (124546055,337125397262,1), (125420400,143622957484,0), (125736755,461242476887,1), 
  (126441000,314400593359,0), (127915200,201793117609,1), (128349900,1052985353734,1), (128552855,138869878262,0), (130839755,839192982512,1), (131501255,908146915637,0), 
  (132167700,374437175734,0), (132602400,147770562484,1), (132678000,998755418359,0), (133032155,913746182387,1), (133849800,715785067234,1), (135602555,257802451637,0), 
  (136420200,547081233859,1), (136930500,93540627109,0), (138494255,867189316262,0), (139198500,832332767734,1), (139482000,1059414141484,1), (141183000,266184685234,1), 
  (141750000,720347432734,1), (142298100,153369829234,1), (142406555,43163892887,0), (143451000,1004976825859,0), (143597255,167280972512,1), (145298255,652550757512,0), 
  (145449455,360351985262,1), (146002500,892991490859,1), (146115900,552680500609,0), (146413355,922767223262,0), (146923655,206061079262,0), (148251600,610643280484,0), 
  (148416755,823639463762,1), (149550755,787866370637,1), (149947655,829238730512,1), (152220600,556205964859,1), (152239500,499487466484,1), (152442455,319394385887,1), 
  (154370255,366366012512,1), (154507500,160420757734,1), (154823855,567628545137,0), (156321900,104739160609,0), (156354755,573227811887,0), (156865055,934380517262,0), 
  (158055755,1058497596887,0), (158830655,369373026137,1), (159308100,843946061734,1), (159818400,390405454984,1), (160725600,901494081109,0), (161174255,151727453762,0), 
  (161968055,234472173512,0), (163158755,358589253137,1), (163309955,66390480887,0), (163806300,279249640984,0), (164070900,563049513109,0), (164160455,309025373387,1), 
  (164349455,482706332762,1), (165199955,725341225262,1), (168772055,19833614762,1), (169759800,736523092234,1), (170440200,850374849484,0), (170454155,811092958637,1), 
  (171588155,775319865512,0), (172141200,57145393234,0), (172684355,273667040762,1), (173931755,557674293137,0), (174163500,455419163359,0), (174182400,398700664984,1), 
  (174692700,1023018907609,1), (174725555,640419012887,1), (175203000,569478300859,0), (175916255,764536092512,1), (176691155,75411521762,1), (178732355,442163493887,1), 
  (178926300,174522614734,1), (179034755,935624798762,1), (179455500,742122358984,1), (180338855,301663374512,0), (182020955,15063869012,1), (182720255,549897533762,0), 
  (183708000,914766417109,1), (183721955,500333654012,0), (186146100,65233222984,1), (186632555,803730959762,0), (186689255,963621132512,1), (186826500,179084980234,0), 
  (187431300,519810730984,1), (188640900,123403383109,0), (188824955,878284159637,1), (189448655,481358361137,0), (190493100,1032143638609,1), (192780000,636358431484,0), 
  (193096355,707610213887,1), (193328100,69380827984,1), (194254200,523750955734,1), (194764500,70210348984,0), (195331500,524373096484,1), (195477755,955844373137,1), 
  (195879600,1035254342359,0), (196465500,354839742109,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 2221452532636, [
  (3572100,1966685895511,0), (6156455,2215412959148,1), (7144200,1711919258386,0), (7517255,403116954398,0), (13017155,353967835148,1), (14288400,1202385984136,1), 
  (14685300,2251937429386,0), (15908855,2161597784273,0), (16362455,1557499116023,0), (16872755,1686282251273,1), (17723255,2978779659398,1), (21465455,2845330468523,0), 
  (21975755,2974113603773,1), (22826255,1033034463773,1), (23814000,523008285136,0), (25004700,438086072761,1), (35721000,2907362709511,0), (36117900,723337606636,0), 
  (39293100,2652596072386,1), (41674500,2482751647636,0), (43124855,1485019718648,0), (45449555,2430984729023,0), (50406300,2937847606261,1), (53581500,1633529523886,0), 
  (60725700,1123996249636,0), (60985355,2758852904273,1), (62629655,1377389368898,1), (66428555,1976821981523,0), (67869900,614462975386,1), (68980055,2620737657773,0), 
  (69433655,2016638989523,1), (69490355,2749520793023,1), (71442000,359696338261,1), (71838900,1409247783511,1), (77395500,3168661824511,0), (78586200,3083739612136,0), 
  (79696355,2091606949898,1), (86127300,390181235011,1), (93271500,3114224508886,1), (95969255,2246208926273,1), (98034300,2774535659386,0), (101809355,127197531773,1), 
  (112322700,1755469110886,1), (114307200,536073240886,1), (114566855,113199364898,1), (114907055,1276913637773,1), (115360655,672814969523,0), (115894800,1500702473761,0), 
  (117912155,1316730645773,0), (120260700,111462179011,0), (121848300,1076091411886,0), (122561555,3208660666523,0), (123015155,2604561998273,0), (123525455,2733345133523,1), 
  (125023500,3005349877636,0), (128595600,2750583240511,1), (129989255,2208880481273,0), (130386155,871900009523,1), (133277855,2679529958648,1), (133731455,2075431290398,0), 
  (133755300,226869288136,1), (138834455,129686094773,1), (139311900,1986283329136,1), (140195255,1550966638148,0), (142884000,1731516692011,0), (145298255,2838797990648,0), 
  (146456100,1476750054886,1), (151615800,2186612650636,0), (152102255,244471063148,0), (152612555,373254198398,0), (159076355,3082366094273,0), (160744500,457683506386,1), 
  (161141400,1507234951636,0), (168148355,701122373648,0), (168488555,1864836646523,1), (168942155,1260737978273,1), (169792655,2553235386398,1), (173591555,3152667999023,1), 
  (173761655,2117736861398,0), (175032900,2672193506011,1), (176596655,3192485007023,1), (179001900,233401766011,1), (181246055,1850838479648,1), (182177100,2162660231761,1), 
  (183570755,2796803490023,1), (183967655,1459823018273,1), (184558500,1992815807011,1), (186802655,2534571163898,1), (188673755,851058294398,1), (191962355,1321707771773,1), 
  (193290300,2447911765636,0), (195274800,1228515895636,1), (196862400,2193145128511,0), (198879755,193144451273,1), (201431255,837060127523,1), (202419000,718982621386,0), 
  (205197300,1598689641886,0), (205683755,832394071898,1), (210786755,2120225424398,0), (211150800,1174078580011,1), (219485700,579623093386,1), (221470200,2593803771511,0), 
  (221729855,1289045382398,1), (227173055,507014459648,0), (229724555,1150930135898,0), (230178155,546831467648,1), (231765755,1666062676898,1), (232186500,1829503860136,0), 
  (237038855,1918962891773,1), (237549155,2047746027023,1), (238140000,1404892798261,0), (239930555,493016292773,0), (240918300,2284599818761,1), (242255255,1438981303148,1), 
  (245997455,1305532112273,0), (247755155,1389832183898,1), (250047000,555670674511,0), (252461255,781067460023,1), (255206700,1265533270261,1), (256203455,647618269148,1), 
  (258778800,1010766633136,1), (267907500,2515414037011,1), (271479600,2260647399886,0), (271876500,76622297011,0), (285768000,1241580851386,1), (290620355,2506885900523,0), 
  (290927700,1951443447136,0), (291130655,2635669035773,0), (291721500,816969789511,1), (293001755,952156166273,0), (300939755,81159116273,1), (301336655,1977755192648,0), 
  (304025400,1017299111011,0), (307200600,2946557576761,1), (307597500,762532473886,0), (309784955,1235541277898,1), (310295255,1364324413148,1), (312846755,2008240089398,1), 
  (317949755,62494893773,1), (319990955,577627434773,1), (323052755,1350326246273,1), (326648700,2637353624011,1), (327442500,1502879966386,0), (328155755,2638157598773,1), 
  (328633200,1417957754011,1), (330220800,2382586986886,1), (334586700,993346692136,0), (338928755,2841908694398,1), (342921600,398891205511,1), (344201855,3094808909273,0), 
  (345303000,229046780761,1), (347093555,1668862310273,0), (353637900,2868167842261,1), (356019300,2698323417511,0), (357210000,2613401205136,1), (359624255,1956913477523,1), 
  (363366455,1823464286648,1), (365941800,3068497163761,1), (371531255,650417902523,1), (375070500,1339568019511,1), (375467400,2389119464761,0), (376634255,1938249255023,1), 
  (378642600,1084801382386,0), (379039500,2134352827636,0), (387350555,1409118547148,0), (393327900,1115286279136,1), (398090700,775597429636,0), (398884500,2874700320136,1), 
  (401979155,2945184058898,0), (406028700,2365167045886,0), (410370755,1470088340648,1), (410791500,2025478196386,0), (411188400,3075029641636,1), (411334655,994772807648,0), 
  (414363600,1770711559261,0), (414760500,2820263004511,0), (416947955,2411387295398,0), (420860255,1243006966898,0), (421540655,336858964523,1), (426700355,2357572120523,0), 
  (427153955,1753473452273,0), (430215755,2526172263773,1), (433811700,1461507606511,0), (434605500,327033948886,1), (434808455,451643932898,0), (435318755,580427068148,1), 
  (435796200,242111736511,1), (436169255,1872924476273,0), (440932055,1997041555898,0), (445524755,3156089773148,0), (446512500,2711388373261,1), (449947355,2116492579898,1), 
  (452466000,2286777311386,0), (453746255,2715925192523,0), (463182300,1522477400011,0), (463952255,2058011349398,0), (464373000,1437555187636,1), (464769900,2487106632886,0), 
  (471517200,928021913386,0), (471776855,2954827240523,1), (473104800,1892651146261,1), (474668555,1528880641523,1), (475632455,1053565108523,0), (476879855,1009082044898,0), 
  (480281855,2945495129273,0), (485805600,3142531913011,1), (488900255,1168350076898,1), (489377700,2887765275886,0), (489750755,2460847485023,0), (490965300,618817960636,1), 
  (494003255,2456181429398,0), (496521900,2378232001636,1), (499106255,510436233773,1), (500094000,2123465364511,0), (500490900,3173016809761,1), (503528855,2704415588648,0), 
  (504209255,1798267586273,0), (508825800,2578561323136,0), (509822555,3214882074023,0), (512374055,625221202148,1), (514382400,1104398816011,1), (517954500,849632178886,0), 
  (518351400,1899183624136,1), (521526600,594865541761,0), (521923500,1644416987011,0), (523114200,1559494774636,0), (523908000,425021117011,1), (528250055,2116803650273,0), 
  (528703655,1512704982023,1), (532639800,880117075636,1), (533863355,299841589898,1), (535815000,2809375541386,1), (539387100,2554608904261,0), (541971455,1627489950398,1), 
  (544012655,2142622491398,1), (547584755,3044104438148,0), (552687755,1098359242523,1), (553538255,2390856650648,0), (553675500,1535542355761,0), (557247600,1280775718636,1), 
  (563404055,569228534648,1), (568360800,1566027252511,0), (571932900,1311260615386,1), (573836855,2842841905523,0), (577489500,3070674656386,1), (578939855,897096709898,0), 
  (580267800,716805128761,1), (584042855,2184928062398,1), (589396500,2221452532636,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 1151619492214, [
  (316355,506032448027,1), (713255,1723250825402,1), (1020600,2456248644964,0), (1507055,924111032027,1), (1701000,1170283714714,1), (3094655,2559407993402,1), 
  (4762800,1850594624839,1), (10829700,1701591915214,0), (11226600,2568233979964,1), (20412000,1375590162214,1), (22056300,3118206402964,1), (24527255,384092861027,1), 
  (25515000,1431582829714,0), (29880900,1263915897589,1), (31638600,2792204649964,1), (32319000,1506239719714,1), (35380800,2186550629839,1), (36434255,1331302152902,0), 
  (36911700,909917810839,1), (39973500,1590228720964,1), (47968200,1031235257089,0), (49531955,2696590028777,1), (51030000,1711546167214,0), (53897855,3151685987402,0), 
  (54205200,2177529588964,0), (54294755,1135327816652,1), (55622700,1115224258339,1), (56676155,1971484984652,1), (57663900,490906015714,1), (60248255,3225720736652,1), 
  (67392455,2500615692527,1), (70591500,1926184725964,1), (72949055,140213687027,0), (74536655,1775510648402,0), (75014100,34565775589,1), (78108755,3029746400402,1), 
  (82474655,251265810902,1), (85252955,2304641356277,0), (89618855,2759737314902,0), (90015755,743379144152,1), (90946800,640530866089,1), (94405500,2187483840964,0), 
  (95969255,2833772064152,0), (98771400,2019816908839,1), (99508500,2243476508464,0), (101525855,473370058652,1), (103113455,2108667020027,0), (103704300,780512534839,0), 
  (107876255,547404807902,0), (109204200,1703147267089,0), (110257655,1383561975902,0), (113910300,892497869839,0), (113967000,2402122399714,1), (115814255,2256736518527,0), 
  (118389600,510503449339,0), (124286400,2299780246339,1), (125339855,2367788642402,0), (129308855,1605666223652,1), (129389400,2355772913839,1), (134719200,1983110604589,1), 
  (137246855,81421386152,0), (138834455,1716718347527,1), (142884000,2719414182214,0), (144391055,2589892890152,0), (154110600,902452121839,1), (156435300,1359103432339,0), 
  (156694955,1520744011277,0), (157285800,1368435543589,1), (161060855,1975839969902,1), (162251555,2393918553902,1), (162445500,2934052740964,1), (167411255,2049874719152,0), 
  (171574200,231784393339,1), (172764900,2831710587589,0), (174555455,1324769675027,0), (178094700,2459048278339,1), (178127555,2579005427027,0), (179318255,2997084011027,0), 
  (182800800,1648398881089,1), (183991500,1014748527214,1), (185271755,1853900382902,1), (185522400,2971692256339,0), (186259500,3195351855964,0), (189637655,2308996341527,1), 
  (191646000,1098737528464,1), (196125300,716743107964,0), (197486100,1378389795589,1), (200547900,2058700705714,0), (200718000,120421199089,1), (205821000,176413866589,1), 
  (206671500,185745977839,1), (207498155,2113022005277,0), (208688855,2531100589277,0), (208712700,2795004283339,1), (213848555,2187056754527,0), (217420655,207715958402,0), 
  (222977255,1080890501027,0), (232502855,1191942624902,0), (233693555,1610021208902,1), (236471855,429820206152,1), (236552400,298042383214,1), (238853255,1265977374152,0), 
  (243186300,2310978779839,1), (247188155,958950914027,0), (250047000,661683651589,0), (250760255,2213186666027,0), (251691300,2404299892339,0), (255150000,717676319089,1), 
  (256713755,1070003037902,1), (261273600,2078298139339,0), (268223855,799993952402,0), (268620755,2017212329777,1), (268701300,2590942117339,0), (269414555,1218072536402,1), 
  (269438400,2814601716964,0), (269551800,2600274228589,0), (269608500,876322210339,0), (274574255,874028701652,1), (279134100,2274272475589,0), (281718455,148923657527,1), 
  (285290555,1403159409527,1), (286481255,1821237993527,1), (287298900,3010576053214,1), (288943200,1519615745839,1), (291154500,2190594544714,0), (293422500,1137621325339,0), 
  (298525500,1193613992839,1), (299578955,3186525869402,1), (303944855,408045279902,1), (304819200,615956306464,0), (310295255,482080029152,1), (312984000,1352259884089,0), 
  (315851855,1355254571777,1), (315875700,737273752714,1), (318087000,1408252551589,1), (320978700,793266420214,0), (322202255,1429289321027,0), (322509600,2750210149339,0), 
  (324583655,2265446489027,1), (327612600,2806202816839,1), (328155755,286105692902,1), (330140255,3138621031652,0), (332318700,1995553419589,1), (333712355,1159280235527,1), 
  (334530000,2666532218464,1), (336490655,3212655780902,0), (338872055,815236400777,0), (340540200,1007904978964,1), (340856555,434175191402,1), (341901000,1669551666589,1), 
  (346016255,90131356652,1), (346266900,1501884734464,1), (359251200,1213211426464,0), (363876755,3127733568527,0), (372519000,2005507671589,0), (375386855,2857724483027,1), 
  (376577555,42226518902,1), (381737255,2931759232277,1), (386070300,645196921714,1), (388881455,2206654188152,1), (392080500,2220146230339,1), (396106200,2695461763339,1), 
  (396503100,328527279964,0), (397296900,2061811409464,0), (399597755,2735784896027,0), (403930800,841171257964,0), (412435800,934492370464,0), (412492500,2444116900339,0), 
  (413886155,1285574807777,1), (415894500,2481445345339,1), (424602455,1814705515652,1), (425193300,1074474039214,0), (428174555,3068941267652,1), (429365255,253443303527,0), 
  (429445800,1121134595464,0), (430159055,2687880058277,0), (430296300,1130466706714,1), (431746655,1089600471527,1), (435318755,2343836223527,1), (439481700,3171399437089,1), 
  (439684655,2798932182152,1), (439878600,804464953714,1), (440672400,2537749083214,1), (440875355,3217010766152,0), (446002200,2165086773964,1), (446035055,2872966931402,1), 
  (448043400,1540768531339,1), (450708300,1354437376714,0), (453429900,2677730751964,0), (454167000,2901390351589,1), (457545155,2602957845902,0), (458532900,2733723419464,0), 
  (458735855,3021036429902,0), (459270000,2957383019089,0), (461514155,1840835427152,0), (465393600,1084428291214,1), (467467655,697651799027,1), (468455400,1764739201339,0), 
  (468625500,3060036242839,0), (471039755,1951887551027,0), (473024255,1570826341652,0), (475405655,2406983509652,0), (476620200,2501042778964,1), (478831500,3172021577839,0), 
  (479682000,3181353689089,1), (482549855,1681878465527,0), (482857200,413760562714,1), (482946755,2899096842902,1), (483740555,2099957049527,0), (485328155,501677462777,0), 
  (486315900,1960713537589,1), (490884755,1374852005402,0), (495274500,1196724696589,1), (496044455,1030808170652,1), (499243500,162415699714,0), (500410355,1485904129277,1), 
  (508769100,1560365964964,1), (513135000,1392699032839,1), (513904955,834833834402,1), (518270855,1289929793027,0), (519461555,1708008377027,1), (522207000,414382703464,1), 
  (527423400,256047882589,0), (528160500,479707482214,0), (531765455,638859498152,1), (535815000,563696483464,1), (536131355,1093955456777,1), (536528255,2311173834152,0), 
  (537322055,1512034040777,1), (537459300,2306312724214,1), (537856200,3172954788964,1), (542481755,1167990206027,1), (542619000,638353373464,0), (546814800,2408965947964,1), 
  (546847655,1623086164652,1), (555182555,1316059704527,1), (557960855,135858701777,0), (560342255,972015869777,1), (564675300,2604940284214,0), (564708155,1427111828402,0), 
  (565898855,1845190412402,1), (571536000,955645155964,1), (572249255,1919225161652,1), (573180300,2698261396714,1), (578202755,776041533527,1), (580187255,394980324152,0), 
  (582762600,2372259643714,0), (588919055,1305172241402,1), (589396500,1151619492214,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 2031558541409, [
  (189000,1256474857034,1), (1360800,4858255039034,0), (1752755,13110717128662,1), (2414255,10374334729912,0), (2551500,12586176365159,1), (3231900,6993442093034,0), 
  (3453755,69091656787,1), (4871255,10219317993037,0), (5816255,12315413869912,1), (6463800,11955325644659,0), (7654500,5671081928909,0), (9034200,12623919570659,0), 
  (9639000,4538785763909,1), (10257755,3951249936787,0), (10352255,5562076028662,0), (10886400,10632965480534,0), (11675255,89311231162,1), (11958755,4921789506787,1), 
  (13376255,1059850801162,0), (14742000,11635856369534,0), (17156255,9444234308662,1), (17293500,8178309151409,0), (17425800,9036967076534,0), (20274755,6552835173037,0), 
  (20412000,2395510880159,0), (21314255,10259757141787,0), (21451500,5138633137034,1), (21975755,7523374743037,1), (23814000,2456169603284,1), (24527255,8979184098037,0), 
  (24607800,7608117154034,1), (25661255,284767116787,0), (26228255,9949723668037,0), (26511755,770036901787,1), (27045900,7418053154909,0), (28917000,9553240208909,1), 
  (29630255,11890802808037,1), (30561300,4211228659034,0), (30764255,3196385826787,0), (31827600,419384477909,0), (32148900,502958718659,0), (32848200,13048530632534,0), 
  (33679800,12440595429659,0), (33882755,304986691162,0), (34166255,5137464966787,1), (34922255,4011908659912,0), (35489255,13676865211162,0), (35550900,563617441784,0), 
  (35583755,1275526261162,1), (36571500,13192763596409,0), (37284755,2246065831162,1), (38688300,12919125356534,0), (41674500,6277669160159,1), (41958000,12121126154534,0), 
  (42387755,5157684541162,1), (43238255,5642954326162,1), (44088755,6128224111162,0), (45076500,6338327883284,1), (46545755,5973207374287,1), (47061000,5206031718284,0), 
  (47873700,471955371284,1), (48308400,11300211434909,1), (48624755,13387051311787,1), (49688100,4240884034784,0), (51176255,830695624912,1), (51219000,2166355703909,0), 
  (52164000,12303102323909,1), (52976700,7569025976909,0), (53349755,9855365654287,1), (53411400,4385116998659,1), (53444255,11466191746162,1), (54110700,2918523870659,1), 
  (54942300,2310588667784,1), (56279255,3742314334912,0), (57834000,3062756834534,1), (58452755,12766984364287,0), (59364900,988228503659,1), (59397755,850915199287,1), 
  (59818500,1930460669534,1), (60744600,7941066145409,1), (61949255,2306724554287,1), (62596800,5950112055284,0), (62615700,10076253199409,0), (62937000,10159827440159,1), 
  (63839255,6498916308037,1), (64689755,6984186093037,0), (65256755,2636977602412,0), (65540255,7469455878037,1), (66957755,3607517172412,0), (67052255,5218343264287,0), 
  (67359600,8837467276034,0), (68399100,11580589532909,0), (71007300,6489300705284,1), (72462600,1922372839784,1), (73194755,11836883943037,0), (73856255,9100501544287,0), 
  (73993500,13860009550784,1), (75462755,8460215022412,0), (75557255,10071041114287,1), (76313255,8945484807412,1), (77225400,4809728060534,1), (77258255,11041580684287,1), 
  (77641200,11511842980034,0), (78189300,5060450782784,0), (78756300,2735199729659,0), (79342200,4536089820659,0), (79998755,1706877181162,1), (80627400,4870386783659,0), 
  (81081000,5812618949534,1), (82271700,13540540275659,0), (82361255,13953199394287,0), (84062255,911573922412,1), (84483000,5873277672659,1), (84818255,13798182657412,0), 
  (85730400,11967457389284,1), (87464255,2852653062412,0), (88503755,6559575031162,1), (88598255,8170401123037,0), (89302500,7126891283909,1), (89661600,1450582771034,0), 
  (90153000,10645097225159,1), (90204755,7530114601162,1), (92477700,13722516445034,0), (93323255,4638715465537,1), (95256000,3730002788909,1), (95501700,1321177495034,0), 
  (97127100,5865189842909,1), (97670255,8675890482412,0), (98520755,9161160267412,1), (99371255,9646430052412,0), (100127255,8520873745537,0), (101455200,11936454041909,1), 
  (102206255,1922552641162,0), (102230100,12962260448534,1), (103269600,1693217663534,0), (105513755,2252805689287,0), (105745500,9755435952659,0), (106558200,5021359605659,1), 
  (106931255,12403032025537,0), (106992900,1837450627409,0), (107025755,1693075537,0), (108013500,454431740159,0), (108297000,6297888734534,0), (109860755,6289980706162,1), 
  (110711255,6775250491162,0), (111415500,515090463284,1), (113626800,6859992902159,1), (113829755,3883851355537,0), (114869255,7590773324287,1), (115530755,4854390925537,1), 
  (116178300,3402445684034,1), (116518500,7612161068909,0), (117231755,5824930495537,1), (117987755,4699374188662,0), (118271255,9531852464287,1), (119315700,1745788556909,0), 
  (119429100,12490470379784,0), (121980600,9032923161659,1), (122334755,8736549205537,1), (122618255,13569027481162,0), (123606000,13576935509534,1), (124035755,9707088775537,1), 
  (124886255,10192358560537,0), (125552700,4192357056284,0), (126044100,13386871510409,1), (129989255,13103977270537,1), (130272755,3924290504287,1), (130806900,2262061689284,1), 
  (130839755,13589247055537,0), (132186600,9214899331034,0), (132678000,4397248743284,1), (132923700,1988423449409,0), (133580255,4254543552412,0), (134038800,7223945240909,1), 
  (134057700,11350086385034,0), (135281255,5225083122412,1), (135375755,6835909214287,0), (136982255,6195622692412,1), (137643755,3459240293662,0), (138399755,2333683986787,0), 
  (139344755,4429779863662,1), (139841100,12854422718534,0), (142449300,7763133890909,0), (143243100,12915081441659,0), (143786255,10077780972412,0), (144414900,2504696581784,1), 
  (145298255,7826668358662,1), (146115900,9541108464284,1), (146475000,3864799951409,0), (148983755,588060732412,0), (149083200,12785676165659,0), (150401255,10738287068662,0), 
  (150684755,1558600302412,0), (151440755,433043995537,1), (153713700,802208419409,0), (154559255,11553809901787,0), (154842755,2374123135537,1), (155301300,11106103520909,1), 
  (155504255,13649905778662,1), (155787755,4470219012412,1), (155925000,7147110858284,0), (157871700,11774697446909,1), (159945755,5285741845537,1), (162308255,3519899016787,1), 
  (162974700,4859603010659,1), (163442255,8837647077412,0), (163711800,11645292170909,0), (165242700,9570763840034,1), (166844255,10778726217412,0), (168261755,6916787511787,1), 
  (168450755,10138439695537,1), (168545255,11749265787412,0), (168569100,7139023028534,0), (169112255,7402057296787,0), (169962755,7887327081787,0), (170813255,8372596866787,0), 
  (171569255,7247040559912,1), (171663755,8857866651787,0), (171801000,12100906580159,1), (172084500,3932198532659,0), (172897200,13210287227534,1), (173672100,223928592284,0), 
  (174768300,1333309239659,1), (175916255,11284215576787,1), (176955755,978972503662,1), (177263100,13521668672909,1), (177617255,12254755146787,0), (178000200,6295192791284,0), 
  (178373255,11129198839912,0), (178434900,3111283813034,0), (178467755,12740024931787,0), (178794000,11447140342034,1), (182153255,5501417305537,0), (182857500,1788923648909,0), 
  (183570755,1639478599912,0), (184842000,656627483909,1), (185068800,8133826087784,0), (185271755,2610018169912,1), (186505200,13452922120034,0), (186972755,3580557739912,0), 
  (187620300,4676278869659,0), (187960500,8885994254534,0), (188957255,9383575585537,0), (189945000,7753698089534,0), (190563755,8743289063662,1), (190871100,13764303565409,1), 
  (191981255,4881350358037,0), (192628800,5154808796534,1), (192926255,6977446234912,1), (193347000,7814356812659,0), (194103000,4714022075159,0), (194532755,6337159713037,1), 
  (195048000,838603653284,0), (195477755,8433255589912,0), (196030800,5215467519659,1), (196465500,2031558541409,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 8643676399753, [
  (1039500,4788477552253,1), (1847255,2689012987904,1), (3402000,12586493402878,0), (3685500,70576864753,1), (4252500,3063073872253,1), (4441500,8731294555378,0), 
  (4531055,90123694904,0), (5953500,12040564894753,0), (6666755,3942626599154,0), (6836855,13053566812529,1), (7347155,12362057368904,0), (7517255,7460832540404,1), 
  (9634055,7187194300529,0), (10395000,12128183050378,1), (10768055,2536692194279,1), (12109955,1237247547779,0), (12450155,5446962932654,1), (12620255,545738104154,0), 
  (14364000,5051332019128,1), (14647500,6547580522878,1), (15592500,6864353854753,0), (16041155,4732537971404,1), (16159500,9856850862253,0), (16443000,11353099366003,0), 
  (17199000,6001652014753,0), (17860500,4822176842878,0), (19273055,9694421523029,0), (20317500,8448220514128,1), (20520455,1776436197779,0), (21262500,8764993846003,1), 
  (22302000,4909794998503,0), (22996355,9838654486904,1), (23109755,6571171267904,0), (23814000,8219065337878,0), (25377755,11282332097279,1), (25661255,3113624049779,1), 
  (28099355,2923560050654,0), (28779755,11342990820404,0), (29200500,8623456825378,1), (29649155,4975172863904,1), (31501355,2984218773779,1), (33372455,5119405827779,1), 
  (33882755,4427896384154,1), (34020000,6035351305378,1), (34298555,11130011303654,0), (35626500,5172649465378,0), (35999555,4154258144279,1), (38178000,4626720957253,1), 
  (38929055,13158708599279,0), (39123000,4943494289128,0), (40970255,10392670824779,1), (41580000,8569537960378,0), (41782955,5658594477779,0), (44258855,13720812766904,1), 
  (46116000,4485183936628,0), (46777500,3305708764753,1), (49135055,13340684768654,0), (49329000,2759780256628,1), (49361855,6805718330654,1), (50042255,1212984058529,1), 
  (50085000,11420497947253,0), (52159055,939345818654,1), (52731000,6702597259753,0), (52839455,9358776588404,1), (53487000,1351149908503,0), (54432000,1667923240378,1), 
  (54715500,3164171744128,0), (55315355,3408829835654,1), (56038500,805221400378,1), (56983500,1121994732253,1), (57172500,6790215415378,1), (58112555,11554622365529,1), 
  (59440500,4748038403503,0), (59535000,576066224128,0), (60385500,5064811735378,1), (62086500,30137716003,0), (62937000,4518883227253,1), (63139955,2147128394654,0), 
  (63215555,4639527929279,1), (63839255,680535266654,1), (64638000,13496374249753,1), (64921500,980457711628,1), (65691455,12701746218404,0), (67071155,5642418818279,1), 
  (70591500,2881097702878,1), (70699955,13180276145279,1), (71442000,7369843214128,0), (71631000,13038063897253,1), (72576000,13354837229128,1), (73175855,7230329392529,1), 
  (73289255,3962846173529,0), (73899000,10995886885378,0), (74101955,13240934868404,1), (75897455,12883722387779,0), (75973055,1363956880529,1), (76577855,7290988115654,0), 
  (77301000,926538846628,1), (79947000,10220803201003,0), (80230500,11717051704753,1), (80797500,697383670378,1), (81000455,5968627951529,0), (81680855,375893679404,0), 
  (82210055,3810525379904,0), (82498500,9674874692878,1), (82782000,11171123196628,0), (84931655,9463918375154,0), (84955500,13300918364128,1), (85050000,9128946184753,0), 
  (85333500,10625194688503,1), (88452000,13071763187878,0), (89165255,8916641895404,1), (89208000,7720315836628,1), (89448755,747933847904,1), (89491500,9216564340378,1), 
  (89581055,1606591773029,1), (90153000,8037089168503,0), (90715055,10968254708654,0), (91962455,3050269383404,0), (92610000,11663132839753,0), (95161500,11117204331628,0), 
  (95445000,12613452835378,0), (95988155,13164100485779,0), (96158255,8262875657279,0), (98658000,10888049155378,0), (99144455,1621419460904,0), (100221755,12616824006029,0), 
  (100359000,5853375136003,1), (102206255,11484527841029,1), (102603155,48336574529,1), (102816000,9479418807253,0), (102943355,4258051959404,0), (103099500,10975667311003,1), 
  (103642655,2791458831404,0), (105097955,12236696007779,1), (105324755,5701729569779,1), (105740555,12403844489279,1), (106312500,9250263631003,1), (107309255,4569433404779,0), 
  (107352000,5395064783503,1), (107706155,7145407180154,1), (108216455,6453897736529,0), (108297000,5711838115378,0), (109147500,10200583626628,0), (110371055,420376743029,0), 
  (110711255,4630092127904,1), (110754000,9337881786628,0), (111467255,1529757390404,0), (112412255,11666504010404,1), (113224955,6932427663404,0), (113305500,8791953278503,0), 
  (113829755,12859458898529,1), (114018755,12084375214154,0), (114250500,9108726610378,0), (114529055,11392865770529,1), (115951500,4074052591003,1), (116381255,9401911680404,1), 
  (116518500,7066549598503,0), (119632055,4477771334279,0), (119920500,11009366601628,0), (120676500,5657919250378,0), (121054500,2982195574753,1), (121484255,2486817244154,0), 
  (121621500,5974692582253,1), (121900055,9188932163654,0), (123468755,1354521079154,1), (124173000,5428764074128,0), (124362000,11096984757253,0), (124905155,6673617111404,0), 
  (126757355,4682663021279,1), (128571755,8451591684779,1), (129478955,10336056016529,1), (129554555,12828455551154,0), (131123255,4994044466654,0), (131827500,3790978549753,1), 
  (132370655,11088224183279,1), (133528500,12768469572253,0), (133812000,252553034128,0), (134241755,13223411237279,0), (134284500,7417022221003,1), (134657555,5913361114904,0), 
  (135229500,7733795552878,1), (135281255,1954368452279,1), (137133455,13975579404029,1), (137214000,4195370037253,0), (137473655,4173129747029,0), (137643755,13284069960404,0), 
  (137781000,7187867044753,0), (138513155,6916252003904,1), (138537000,1836419693503,1), (138820500,3332668197253,1), (140332500,6641938536628,1), (140365355,4925297913779,1), 
  (142033500,1607264517253,0), (142066355,11961709796279,1), (142746755,6368975524154,1), (143162555,13071090443654,1), (143923500,2240811181003,1), (145435500,5550081520378,0), 
  (145543955,502603012154,1), (147420000,2011656004753,1), (147987000,5004153012253,0), (150401255,10008498911654,1), (151578000,603025656628,0), (151672500,10443218519128,0), 
  (152725955,13085918131529,0), (153292955,10760667078404,1), (154672655,3701339678279,0), (155504255,3093404475404,1), (155787755,8936861469779,1), (156397500,12027085178503,0), 
  (156775500,9351361502878,0), (157224155,243792460154,0), (158906255,3154063198529,1), (159894000,11797930002253,0), (160083000,3453985643503,0), (160890755,2021767033529,0), 
  (161287655,4597740808904,1), (161784000,12431476666003,1), (162157055,12242087894279,1), (163296000,1728581963503,1), (164997000,10706072986003,1), (165048755,12994256061029,0), 
  (165280500,12202321489753,0), (165993755,9118837639154,0), (167430155,425768629529,1), (168399000,636724947253,1), (170950500,90796439128,1), (171663755,13890657191654,1), 
  (173502000,13557032972878,0), (173648255,12758361026654,0), (174385355,5531885145029,1), (175084655,4065292017029,0), (175108500,12694331132878,0), (175392000,178414594753,0), 
  (176766755,6975562755404,1), (176904000,3487684934128,0), (177943500,13644651128503,0), (178486655,4125950740154,1), (178605000,12465175956628,0), (182007000,2395827917878,1), 
  (183708000,11373318940378,1), (185971055,12666698956154,0), (186259500,10827390432253,1), (187299000,6972191584753,1), (187823255,10675744866029,1), (187866000,9964688592253,0), 
  (188163455,873295209029,1), (190714955,11427913032779,0), (190795500,6743036408503,1), (193252500,10369080079753,1), (194197500,10685853411628,1), (194910755,2628354264779,0), 
  (195048000,1162433881003,0), (195647855,9414043425029,1), (195804000,9823151571628,1), (196465500,8643676399753,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 1180968123658, [
  (2517480,18682222919683,0), (3332795,15447456088544,0), (4761635,6377763806894,1), (4864860,11483245659208,1), (5000940,11065913644108,0), (6156455,10735486476194,1), 
  (7416360,3658270376083,1), (7823435,8561477839394,0), (8401775,7292497351619,1), (9457560,22620187224958,1), (11667695,4577412904544,1), (12825540,12291219851233,0), 
  (17280995,8580888630794,1), (18370800,20506837311283,1), (19901700,15811852141408,0), (20648975,16027353481619,1), (22486055,22381961316194,1), (23132435,19480048001894,0), 
  (26500415,1704615777344,0), (26772575,20394781546619,1), (27045900,19123818424033,1), (30107700,9733848084283,0), (31365275,23670352595369,1), (31638600,5038862914408,1), 
  (32181755,4075158677069,1), (32589995,19499458793294,0), (33100295,19863411132044,1), (34733255,5894920370819,0), (37216715,9347614891094,1), (37795055,8078634403319,1), 
  (38135255,25135867346069,1), (39565260,5951170110208,0), (40789980,2195181974308,1), (41606460,24913086959083,1), (42727955,3189541319444,0), (44974440,14584119585358,1), 
  (48036240,5194149245608,0), (48376440,4150819207858,0), (49907340,24677731113358,0), (50213520,23738734079383,0), (50552555,17177442872069,1), (53275320,14348763739633,1), 
  (53581500,13409766705658,0), (53683560,13096767694333,0), (54806220,9653778569758,1), (55112400,8714781535783,1), (55145255,20453013920819,0), (56643300,4019796365908,0), 
  (57629880,994139256433,1), (58174200,24546708271408,1), (58480380,23607711237433,0), (60758555,24456489647069,1), (60997860,15887068958083,1), (63685440,7644761659858,1), 
  (63787500,7331762648533,0), (64466735,23738290365269,0), (64738895,17206559059169,0), (66849300,23163689384158,0), (67188335,8864771455019,0), (68380200,18468704214283,0), 
  (69331595,20482130107919,1), (71407980,9183066878308,0), (72938880,4488081708433,1), (73516055,8333401040444,1), (73754195,15229084685294,0), (75761375,4890411915869,1), 
  (77904635,16507770568769,0), (79878960,8426046013708,0), (81409860,3731060843833,0), (82056240,1748733772108,1), (85220100,17267661496408,1), (85424220,16641663473758,0), 
  (85695215,18701189996969,0), (86783855,17796161847944,1), (88486020,7251693134008,0), (88792200,6312696100033,0), (89778780,3287038990558,1), (90016920,2556707964133,1), 
  (90323100,1617710930158,1), (92840580,19118965726183,0), (95221980,11815655461933,0), (96208560,8789998352458,0), (96411515,1122292035344,1), (97467300,4929677212783,1), 
  (100529100,20761603948408,1), (101786675,23451981192119,1), (102603155,3856787273819,1), (105154655,5676548967569,1), (107638115,9129243487844,0), (110496960,15413930917708,0), 
  (112027860,10718945747833,1), (113558760,6023960577958,1), (114850355,12591643403819,0), (117095675,9148654279244,1), (119238935,20766012932144,0), (119579135,12601348799519,1), 
  (121621500,6518935758658,0), (122165820,4849607698258,1), (122947115,20047813650344,1), (124683300,22350862494283,0), (124989480,21411865460308,1), (125227620,20681534433883,0), 
  (128628455,22418356550069,1), (129036695,12620759590919,0), (131179955,24238118243819,1), (132678000,23054503682533,1), (133460460,20654844595708,1), (133663415,2468915688719,1), 
  (134241755,1199935200944,0), (137745815,5380534398719,1), (140875655,5931315604694,0), (143120975,2488326480119,1), (144175595,15010713282044,0), (145435500,9151524342283,0), 
  (145707660,8316860312083,1), (146966400,4456539172408,0), (146999255,10298743669694,1), (151048800,17158475794783,1), (153054815,16299104561219,1), (155641500,3073520285158,0), 
  (157205255,17577790444694,1), (157376520,22974434168008,1), (160267055,19761504477194,1), (160913435,16859591162894,0), (163261980,4924824514933,0), (163975235,19043305195394,1), 
  (165609360,22947744329833,0), (165778295,13603430905544,0), (169044215,10888346458469,1), (170200895,8350385482919,1), (171629735,24502590276644,0), (177584400,11444424076408,1), 
  (178809120,7688435940508,1), (179080115,9638776762094,0), (179115300,6749438906533,0), (180646200,2054453736658,1), (180679055,9097700951819,0), (182177100,22581365642158,0), 
  (184149095,1483818025169,0), (184455275,6746568843494,1), (185203715,14006204827094,1), (186292355,13101176678069,1), (187517075,8930282875994,1), (190852200,21198346754908,0), 
  (191056320,20572348732258,0), (192858215,19465489908344,1), (192926255,17832557081819,0), (193844795,8398912461419,0), (197655035,17842262477519,0), (198539555,21836032808069,0), 
  (198879755,13671368675444,0), (200309760,17415668780833,1), (202350960,11155688554333,1), (202657140,10216691520358,0), (204084815,2250544285469,0), (204969335,6244314616019,1), 
  (205718940,826721180608,0), (209596055,21314367789194,0), (210651840,10920332708608,0), (210958020,9981335674633,1), (212795100,4347353470783,0), (213542375,2269955076869,0), 
  (214326000,24874265376283,0), (217387800,15484295036533,0), (218374380,12458637927058,1), (219393815,13169114447969,0), (224258675,9912954190619,1), (224429940,19109260330483,1), 
  (224564855,15175705008944,0), (228273035,14457505727144,0), (231846300,21586562582908,1), (232152480,20647565548933,1), (234192515,23723732271719,1), (236199695,13385059502294,0), 
  (237322355,24274513477694,0), (237867840,3119620914733,1), (240384155,1236330434819,0), (240622295,8132014079669,1), (240929640,18951547650358,1), (242800740,13213232442733,1), 
  (245862540,3823262102983,0), (246576960,1632269023708,1), (248005800,22472179940533,1), (249536700,17777194770658,0), (250217100,15690534695158,1), (250590155,8515377209819,0), 
  (251373780,12143212566808,0), (251475840,11830213555483,0), (252054180,10056552491308,1), (253651955,10699091242319,1), (253891260,4422570287458,1), (256680900,21089161053283,0), 
  (256953060,20254497023083,0), (257156015,14879690440094,1), (258211800,16394175883408,0), (259163195,4541017670669,0), (261273600,7004205543658,0), (262224995,6724731703169,1), 
  (262531175,11987482521494,0), (263995200,23879462317033,1), (265490915,4009647256094,1), (265832280,18245480113183,0), (266409455,19797899711069,0), (266647595,1471686280544,1), 
  (271444415,25070355925094,0), (272806380,22079111414683,1), (278588615,4943791592219,0), (279677255,4038763443194,1), (283861715,17111931451094,0), (285427800,8593464089533,1), 
  (288115380,351156791308,0), (288556475,5327154722369,0), (289340100,21817065730783,0), (290632860,17852411587333,0), (291891600,13992090447658,1), (292672895,20033255556794,0), 
  (294101735,10963563275144,1), (294986255,14957333605694,0), (298048055,17141047638194,0), (301416035,24587512489019,0), (304681955,21872428041944,0), (304921260,24476344152583,1), 
  (306042755,14435668586819,1), (306180000,20616023012908,0), (307743755,24056142074444,0), (309547980,10287055639183,0), (309989075,20613152949869,1), (310295255,654006692819,0), 
  (312132335,7008614527394,0), (313222140,24240988306858,0), (316283940,14851017967108,0), (318121020,9217035763258,1), (320060160,3270054548083,0), (321011555,8297005806569,1), 
  (321182820,25048962498883,1), (324379535,15743470657394,0), (324719735,7578806524769,1), (326353860,9190345925083,1), (326489940,8773013909983,0), (326522795,2138932234919,1), 
  (330639215,16845033069344,0), (330707255,15212100242819,0), (330945395,22107783887669,0), (331252740,19388290456858,0), (332068055,7775340787694,1), (332374235,13038091606019,1), 
  (336014375,13952825150744,0), (341696880,12579955373308,0), (342444155,23583004034069,0), (342886415,357992123969,0), (344893595,15241216429919,0), (345948215,2541706156469,1), 
  (347036855,1636678007444,1), (348432840,17143917701233,0), (348534900,16830918689908,1), (350269920,11509935497383,0), (353025540,3058962191608,1), (353331720,2119965157633,1), 
  (353602715,8000991237719,0), (353637900,1180968123658,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 26876394096203, [
  (1530900,37467407153828,0), (4115255,7950374872129,1), (4422600,1423993872953,1), (5103000,20143275829328,0), (9185400,6349482190703,1), (11769755,21052659067129,1), 
  (12757500,31061845991828,1), (20752200,30321809569703,1), (21975755,10498041243379,0), (26025300,38777635573328,0), (27386100,34179704360453,1), (28066500,10862491191203,1), 
  (28406700,41240379732203,0), (29630255,23600325438379,1), (32148900,39105192678203,0), (37284755,36702609633379,0), (42387755,31425300721504,0), (44939255,7768398702754,1), 
  (46437300,11845162505828,0), (52050600,8642381924828,1), (52593755,20870682897754,1), (57696755,15593373985879,1), (58004100,35817489884828,0), (59705100,19560952087328,0), 
  (60248255,33972967092754,1), (61236000,30151965144953,0), (62766900,40742978202578,1), (65351255,28695658180879,1), (65658600,4699564921703,0), (73005755,41797942375879,1), 
  (74333700,22678810455953,0), (76545000,9952610344328,0), (80660255,12863731445254,0), (81988200,33597380618453,1), (83211755,31243324552129,1), (85730400,31462193564453,0), 
  (90866255,2309113621504,0), (98520755,15411397816504,1), (100018800,4202163392078,1), (103623755,10134088904629,1), (106175255,28513682011504,0), (107163000,11590395868703,1), 
  (113829755,41615966206504,1), (116348400,33099979088828,1), (118932755,36338657294629,1), (120771000,7647578865578,1), (125363700,39420618038453,0), (126587255,7404446364004,0), 
  (129138755,25784039470879,0), (130126500,2309611230578,1), (134241755,20506730559004,0), (135569700,25954381504703,0), (136793255,38886323665879,1), (137781000,13228181393078,1), 
  (141693300,26281938609578,1), (141896255,33609014754004,0), (145435500,24146751555578,0), (147476700,38268102299078,1), (149550755,4674803823379,0), (151389000,9285364389953,1), 
  (152102255,23054396930254,1), (153090000,35065321718078,1), (155981700,41058403562828,0), (156151800,14210852707703,1), (157205255,17777088018379,1), (159756755,36156681125254,0), 
  (160744500,3947396754953,1), (164859755,30879372213379,1), (165167100,20531491657328,1), (167411255,7222470194629,1), (171290700,20859048762203,1), (172311300,27919724133953,1), 
  (172514255,1945161282754,1), (176053500,25784537079953,0), (180168755,15047445477754,0), (180476100,332136856703,1), (182720255,33427038584629,0), (187823255,28149729672754,0), 
  (190374755,4492827654004,0), (191362500,5585182279328,0), (198029255,17595111849004,0), (202929300,29557509658328,1), (203132255,12317802937129,0), (206671500,27422322604328,1), 
  (209733300,6567853593953,1), (210786755,25420087132129,1), (212795100,27749879709203,0), (218441255,38522371327129,0), (220992755,14865469308379,0), (225892800,20276725020203,1), 
  (226095755,9588160396504,1), (228647255,27967753503379,0), (232526700,24134619810953,0), (233750255,22690444591504,0), (234738000,11408419699328,0), (240351300,8205639118328,1), 
  (241404755,35792728786504,1), (241712100,3607707905453,1), (242392500,22326989861828,0), (243956255,12135826767754,1), (249059255,6858517855879,0), (258552000,36035861288078,1), 
  (259265255,38340395157754,0), (264368255,33063086245879,1), (265356000,13046205223703,0), (266376600,20106880595453,1), (272022755,4128875315254,1), (273010500,23964775386203,0), 
  (274574255,22508468422129,1), (279677255,17231159510254,0), (282228755,35610752617129,0), (286108200,16491620697203,0), (288319500,3765420585578,1), (289883255,6676541686504,1), 
  (296314200,3025384163453,1), (297537755,19778825881504,0), (302640755,14501516969629,0), (307710900,11808767271953,0), (310295255,27603801164629,0), (312133500,28392862174328,1), 
  (314344800,15666662062703,0), (320501255,17049183340879,0), (325604255,11771874429004,0), (326592000,16321776272453,0), (327612600,23382451644203,0), (330674400,2527982633828,1), 
  (333258755,24874158624004,0), (334246500,27240346434953,0), (338328900,13446552796328,0), (342241200,26500310012828,0), (347514300,34956136016453,1), (349555500,7040991634328,1), 
  (349895700,37418880175328,1), (351119255,27421824995254,1), (356222255,22144516083379,1), (358773755,40524109190254,0), (361292400,4165768158203,0), (364864500,28878131959328,0), 
  (365204700,17219525374703,1), (366428255,11589898259629,1), (373539600,4820882367953,0), (374082755,24692182454629,1), (380173500,8678777158703,0), (382725000,26330465588078,0), 
  (384255900,36921478645703,0), (386840255,32517157737754,0), (387147600,878065364828,0), (394802100,11796635527328,1), (402149255,16685231002129,0), (404700755,35064824109004,0), 
  (413343000,27968251112453,1), (414873900,38559264170078,0), (417458255,853304266504,0), (418786200,9576526260953,1), (420009755,19232897373379,0), (423889200,2843407994078,1), 
  (424059300,18032352264578,0), (427664255,32335181568379,1), (432767255,27057872656504,1), (433074600,24352991214203,0), (435318755,3400970637754,1), (436306500,18687466474328,0), 
  (437837400,29278479531953,0), (440421755,40160156851504,0), (441409500,11954348207453,1), (441749700,295741622828,0), (446852700,35599118481578,1), (448076255,11225945920879,0), 
  (448383600,4153636413578,0), (451615500,40524606799328,0), (453146400,9079124731328,0), (454677300,19670137788953,1), (457058700,22132881947828,1), (458282255,671328097129,1), 
  (459270000,9406681836203,0), (462331800,30588707951453,0), (463385255,37430514310879,0), (465936755,13773612292129,1), (466924500,20325251998703,1), (468965700,34446602742203,1), 
  (471039755,8496303380254,0), (472367700,1933527147203,1), (472878000,5463864833078,0), (477640800,10389353150828,0), (478694255,21598587575254,0), (482233500,125897198078,0), 
  (486348755,34700871770254,1), (488357100,453454302953,0), (488900255,11043969751504,0), (493800300,24098224577078,0), (494003255,5766660839629,0), (495841500,38219575320578,1), 
  (496554755,24146253946504,1), (497542500,21963037523078,0), (501657755,18868945034629,1), (502645500,15229919256203,1), (507238200,4966463303453,1), (509312255,31971229229629,0), 
  (511863755,8314327210879,0), (512851500,1763682722453,1), (515913300,22945708837703,0), (516763800,14817439938953,1), (516966755,3037018299004,1), (524418300,25736010101453,0), 
  (524621255,16139302494004,0), (533263500,16867704780578,0), (534827255,5584684670254,0), (538876800,13664924199578,1), (539930255,307375758379,0), (545000400,13992481304453,1), 
  (547381800,16455225463328,1), (547584755,13409659953379,0), (548572500,38704845105578,0), (554015700,20313120254078,1), (555239255,26511944148379,0), (557790755,2855042129629,0), 
  (562893755,39614228343379,0), (563201100,41822703474203,1), (564221700,6846883720328,1), (569494800,15302709723953,1), (578202755,23782301607754,0), (578510100,21623348673578,0), 
  (579190500,40342630629953,1), (580754255,125399589004,0), (589396500,26876394096203,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 34885297259206, [
  (7517255,49914154602908,0), (25515000,53684835372331,0), (29630255,6921118074158,1), (39803400,40025424135706,1), (40403255,32489547547283,1), (44939255,49041602201033,1), 
  (48341255,33970242532283,1), (52050600,20464385744581,0), (52390800,21447990270331,1), (54432000,27349617424831,0), (55712255,19639230356033,0), (57413255,12103550521658,1), 
  (61122600,28370239325206,0), (65351255,13584245506658,1), (66339000,6804974507956,0), (68753255,53483687156033,1), (72722255,54224034648533,1), (74050200,10776409985581,0), 
  (80660255,733928315408,0), (88111800,14784862837831,1), (91740600,6953044006456,0), (95969255,42854412442283,1), (99371255,27783052773533,0), (100359000,50194625764831,1), 
  (101072255,20247372939158,1), (110565000,24731960219206,1), (119977200,33621418325581,0), (120430800,53256491465956,1), (122472000,4187317302331,0), (131544000,12093170882956,1), 
  (132678000,33695453074831,1), (133585200,17994798037456,1), (137360255,42722207532908,1), (144164255,12579488195408,0), (146512800,400968697831,1), (146999255,36667222683533,0), 
  (160801200,41712358779331,1), (182687400,13372914405706,0), (182720255,43330350116033,1), (189151200,32061400394956,1), (189718200,15377140831831,0), (191225255,5651950944158,0), 
  (192893400,42881050178206,1), (194934600,48782677332706,1), (200297255,38756060251658,1), (205400255,16149020748533,0), (207522000,30205243467331,1), (208235255,40236755236658,0), 
  (213338255,17629715733533,1), (216934200,39094701573706,0), (221843255,34922117879783,1), (228647255,4779398542283,1), (229214255,20591105703533,0), (230542200,23468081285581,0), 
  (233037000,49004781580456,1), (233750255,37143160357283,0), (243956255,46899882669158,0), (249026400,40263392972581,1), (249059255,24292843166033,1), (254729255,17497510824158,1), 
  (258778800,50136455604706,0), (259232400,14800727426956,0), (259265255,34049565477908,1), (270345600,28608208162081,0), (271739255,52082315116658,0), (275141255,37010955447908,1), 
  (283079255,38491650432908,1), (305159400,37645735766956,0), (310295255,27862375719158,1), (315398255,5255336216033,1), (331695000,4425286139206,1), (338078255,33044808166658,1), 
  (341901000,33933421911706,0), (345983400,45736676220706,0), (357096600,4573355637706,1), (358490255,52558252790408,1), (361325255,21675185960408,0), (361892255,37486893121658,1), 
  (365374800,46831332870331,1), (365941800,30147073307206,0), (373539600,15467040170206,0), (373799255,39707935599158,0), (374933255,16360548603533,0), (375921000,22352271850456,1), 
  (376634255,8824868769158,1), (381737255,41188630584158,0), (387828000,1807628933581,1), (388168200,2791233459331,1), (395345255,35873993227283,1), (395539200,5779064411206,1), 
  (397046255,28338313392908,1), (398034000,31315764706081,0), (402116400,43119019015081,0), (409147200,45123245441206,1), (419726255,1156984025408,0), (438437255,28206108483533,1), 
  (441919800,48259145891581,0), (446375255,29686803468533,1), (448076255,22151123634158,1), (454167000,28698107500456,0), (458282255,31907845946033,0), (466787255,49200248092283,1), 
  (468001800,50374424441581,1), (470496600,20940323418331,1), (472537800,26841950572831,0), (478694255,51421290569783,0), (482290200,36715013204956,1), (483084000,2362889552956,1), 
  (486065255,37090278393533,0), (494003255,38570973378533,1), (501374255,24239961202283,0), (502702200,40760483431831,1), (504176400,8375568831331,0), (509879255,41532363348533,1), 
  (514382400,37883704603831,0), (520085255,51289085660408,0), (521786255,43753405826033,0), (522920255,20406018830408,0), (524621255,12870338996033,0), (528023255,52769780645408,0), 
  (529011000,25207897892956,0), (529724255,45234100811033,1), (538423200,34097355999331,0), (538876800,53732429139706,0), (543332255,39919463454158,1), (548629200,8634690453706,1), 
  (549082800,28269763594081,0), (551124000,34171390748581,0), (552031200,18470735711206,0), (566012255,12738134086658,1), (571115255,45101895901658,0), (572816255,37566216067283,1), 
  (575164800,30385042144081,0), (580721400,9803381852581,0), (585144000,22590240687331,0), (596063255,26196593861033,0), (605215800,25652106388456,0), (606269255,35953316172908,1), 
  (607257000,31553733542956,1), (609671255,20881956504158,0), (611372255,13346276669783,1), (617803200,7074672523081,0), (618370200,45361214278081,0), (619877255,30638678816033,0), 
  (626681255,495959478533,1), (634052255,41135748620408,0), (642978000,24890606110456,1), (645586200,14107973701831,1), (647093255,20009404102283,0), (651142800,48497114728456,1), 
  (651483000,49480719254206,1), (652763255,13214071760408,1), (653184000,54398741882956,1), (657299255,29766126414158,1), (663390000,28936076337331,1), (672462000,36841929917956,1), 
  (672608255,16915809222908,1), (676010255,1844449554158,0), (677224800,50612393278456,1), (677711255,49279571037908,0), (678585600,54546811381456,1), (687884400,44784800873206,1), 
  (688791600,29084145835831,0), (692307000,2600858389831,1), (693020255,36429253846658,0), (698123255,13822214343533,0), (703080000,15424734599206,1), (703793255,7026882001658,1), 
  (719523000,26318419131706,1), (723605400,38121673440706,1), (742349255,37777743922283,0), (744050255,30242064087908,1), (748099800,53970397976581,1), (748440000,54954002502331,0), 
  (749153255,7635024584783,1), (755130600,1003823084581,0), (758646000,29491336956706,0), (759359255,17391746896658,1), (779625000,16852547620456,1), (785441255,30109859178533,0), 
  (785748600,34557429083956,1), (790544255,7502819675408,0), (803779200,31717667630581,1), (805853255,49623303802283,1), (811263600,53356967197081,1), (816480000,31791702379831,0), 
  (824191200,35763137857456,0), (825698255,53325041264783,0), (826686000,6329036834206,0), (830768400,18132291143206,1), (837799200,20136517569331,0), (841881600,31939771878331,0), 
  (850500000,20210552318581,0), (856883255,43436114043533,1), (860706000,49718688091081,1), (870571800,23272418019706,1), (872192255,30585796852283,0), (873893255,23050117017908,1), 
  (876728255,47137851506033,0), (881685000,37079898754831,0), (890336255,41823214149158,1), (896653800,25387696569706,0), (897107400,45022769710081,1), (897140255,11680494811658,1), 
  (899148600,50924396864581,0), (901189800,1855222700956,0), (902243255,44044256626658,0), (910748255,6365857454783,0), (918426600,33367584899581,0), (928746000,26556387968581,1), 
  (938531255,11548289902283,1), (941366255,35636024390408,1), (945075600,18798603886456,1), (945415800,19782208412206,0), (948737255,21305012214158,1), (950438255,13769332379783,0), 
  (955541255,46133094194783,0), (958376255,15250027364783,0), (971984255,9935390007908,0), (977281200,38618763899956,1), (980683200,48454809157456,0), (999767255,15117822455408,0), 
  (1004870255,47481584270408,1), (1020179255,34631267079158,1), (1021880255,27095587244783,0), (1024569000,10427389024831,1), (1024715255,51183321732908,1), (1034208000,1648983042331,1), 
  (1034921255,5969242726658,0), (1035909000,6567005671081,1), (1037189255,14245270053533,1), (1045127255,15725965038533,1), (1055333255,25482687350408,0), (1058735255,10411327681658,0), 
  (1069588800,48973052402206,0), (1071209255,28444077320408,1), (1077753600,17608759702081,1), (1080135000,24493991382331,1), (1092042000,3949348465456,1), (1101827255,2743442937908,1), 
  (1105876800,25625665406581,1), (1108631255,27571524918533,1), (1111466255,51659259406658,1), (1117443600,4097417963956,1), (1125074255,46344622049783,1), (1127649600,33605553736456,0), 
  (1130371200,41474389942456,0), (1137969000,26794356805456,1), (1147187255,3351585521033,1), (1152257400,13134945568831,0), (1167599255,22865030144783,1), (1169867255,31141057471658,1), 
  (1172702255,257990641658,0), (1177092000,29967274630456,0), (1177805255,32621752456658,1), (1178793000,34885297259206,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 63378971503564, [
  (713255,72663319413452,1), (1020600,57810500720689,1), (1360800,55954343793064,0), (2414255,13885016705327,1), (3061800,46673559154939,0), (3742200,42961245299689,0), 
  (4115255,34508982567827,1), (4762800,37392774516814,1), (5816255,55132948430327,1), (7517255,75756914292827,0), (8164800,18831205240564,1), (9218255,16978611584702,0), 
  (9525600,11406577530064,0), (10206000,7694263674814,1), (10546200,5838106747189,1), (10919255,37602577447202,1), (11566800,269635964314,1), (12620255,58226543309702,0), 
  (12927600,72247276824439,0), (13608000,68534962969189,0), (14321255,78850509172202,0), (15309000,59254178331064,0), (16022255,20072206464077,1), (17690400,46261079837689,1), 
  (17723255,40696172326577,0), (18370800,42548765982439,0), (18711000,40692609054814,1), (19424255,61320138189077,1), (20071800,33267981344314,0), (20412000,31411824416689,0), 
  (20752200,29555667489064,0), (21432600,25843353633814,0), (22113000,22131039778564,0), (22826255,23165801343452,1), (24527255,43789767205952,1), (25855200,1713313574689,0), 
  (26228255,64413733068452,1), (27216000,73690954434814,0), (27556200,71834797507189,1), (27929255,5635430360327,1), (29597400,60697855941439,0), (29630255,26259396222827,0), 
  (30618000,55129385158564,1), (31331255,46883362085327,0), (32319000,45848600520439,1), (32659200,43992443592814,0), (32999400,42136286665189,1), (33032255,67507327947827,1), 
  (33679800,38423972809939,0), (34700400,32855502027064,1), (36434255,29352991102202,1), (36741600,21718560461314,0), (37081800,19862403533689,0), (37422000,18006246606064,1), 
  (38135255,49976956964702,0), (38782800,10581618895564,1), (39836255,70600922827202,1), (40483800,1300834257439,1), (41504400,75134632045189,1), (41537255,11822620119077,0), 
  (42865200,67710004334689,0), (43238255,32446585981577,1), (43545600,63997690479439,1), (45927000,51004591986064,1), (46640255,73694517706577,0), (48341255,14916214998452,0), 
  (48648600,36155336565064,1), (50042255,35540180860952,1), (50689800,25018394999314,1), (51030000,23162238071689,0), (52390800,15737610361189,1), (53444255,76788112585952,0), 
  (55112400,888354940189,1), (55145255,18009809877827,0), (55792800,76578309655564,0), (56473200,72865995800314,1), (58547255,59257741602827,0), (58854600,59872897306939,0), 
  (59194800,58016740379314,1), (59535000,56160583451689,1), (60248255,479438894702,0), (61236000,46879798813564,0), (61949255,21103404757202,1), (62937000,37599014175439,0), 
  (64638000,28318229537314,0), (65318400,24605915682064,0), (65351255,62351336482202,1), (65998800,20893601826814,0), (66339000,19037444899189,1), (67052255,3573033774077,0), 
  (67359600,13468974116314,1), (68040000,9756660261064,1), (68380200,7900503333439,0), (68720400,6044346405814,0), (68753255,24196999636577,0), (69741000,475875622939,1), 
  (70081200,78021987265939,0), (71442000,70597359555439,0), (72122400,66885045700189,0), (72155255,65444931361577,0), (72802800,63172731844939,0), (73483200,59460417989689,0), 
  (73823400,57604261062064,0), (73856255,6666628653452,1), (74163600,55748104134439,0), (75184200,50179633351564,1), (75557255,27290594515952,0), (77225400,39042691785814,1), 
  (77258255,47914560378452,0), (77905800,35330377930564,1), (78246000,33474221002939,1), (78959255,68538526240952,0), (80287200,22337279437189,0), (80660255,9760223532827,0), 
  (81648000,14912651726689,1), (82361255,30384189395327,1), (84062255,51008155257827,0), (84369600,63396305689,0), (85763255,71632121120327,0), (86070600,70184880238189,0), 
  (86410800,68328723310564,1), (87091200,64616409455314,1), (89165255,33477784274702,0), (89812800,49767154034314,0), (90493200,46054840179064,0), (90866255,54101750137202,0), 
  (91173600,42342526323814,1), (94268255,15947413291577,1), (95969255,36571379154077,0), (97670255,57195345016577,1), (98658000,1507073916064,1), (99371255,77819310879077,0), 
  (100018800,73484714776189,1), (100359000,71628557848564,0), (101039400,67916243993314,1), (102400200,60491616282814,1), (102773255,39664974033452,0), (103420800,54923145499939,0), 
  (103761000,53066988572314,0), (104101200,51210831644689,1), (104441400,49354674717064,1), (104474255,60288939895952,1), (104781600,47498517789439,1), (105462000,43786203934189,1), 
  (105802200,41930047006564,1), (106175255,1510637187827,0), (107163000,34505419296064,0), (107876255,22134603050327,1), (108183600,28936948513189,1), (109544400,21512320802689,0), 
  (109577255,42758568912827,1), (110565000,15943850019814,1), (110905200,14087693092189,1), (111278255,63382534775327,1), (111925800,8519222309314,0), (112266000,6663065381689,1), 
  (112946400,2950751526439,1), (112979255,4604232067202,0), (114680255,25228197929702,1), (115668000,67503764676064,0), (116008200,65647607748439,0), (117369000,58222980037939,0), 
  (118082255,66476129654702,0), (119783255,7697826946577,1), (120090600,43373724616939,0), (120771000,39661410761689,0), (121111200,37805253834064,0), (121484255,28321792809077,1), 
  (121791600,34092939978814,0), (122472000,30380626123564,1), (123185255,48945758671577,0), (124173000,21099841485439,0), (124886255,69569724534077,1), (126587255,10791421825952,0), 
  (127915200,682115281564,1), (128288255,31415387688452,0), (129276000,72659756141689,1), (129989255,52039353550952,1), (130977000,63378971503564,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (79402268570625, 75474070998016, [
  (234455,68552376444488,0), (428400,47142852707641,1), (1393655,66596918940488,1), (1411200,830591587516,1), (1562400,60892163282641,0), (2124455,34293677595113,1), 
  (2910600,20774730427141,1), (2981255,15586976707238,1), (3258455,77260273141988,0), (3371855,73616705839613,1), (3402000,37319734152391,1), (3485255,69973138537238,1), 
  (3906000,78720435994891,0), (4158000,20018518345516,1), (4203455,20429789431988,0), (4228655,54910004951738,1), (4246200,35203868025016,0), (5249255,22117899230363,1), 
  (6383255,65084494777238,1), (7005600,79247492900266,0), (7648200,76451799750016,1), (7706255,49043632439738,1), (9639000,33538673744266,1), (10395000,16237457937391,1), 
  (11574455,21804720489488,1), (12733655,19849262985488,0), (13867655,62815858532363,0), (15195600,37388480705266,1), (15498000,78109355524891,0), (15926400,49778137234516,1), 
  (16443000,36632268623641,1), (16589255,54772511845988,1), (16783200,72517969224391,0), (17236800,14495878597891,0), (17836655,14693271519863,0), (18706055,13226678391863,1), 
  (19139400,35799671483266,0), (19706400,42674326770766,0), (19782000,33003978333016,0), (20034000,53704329254266,1), (21314255,8826899007863,1), (21735000,74328295116766,0), 
  (21772800,69493120897891,1), (21823200,10111376225641,0), (22448255,51793494554738,0), (23103455,74854143791363,0), (23935055,21667227383738,0), (24048455,18023660081363,0), 
  (24242400,18269300500141,1), (24980855,23355337182113,1), (25069055,64633822930613,0), (25225200,51359307950641,1), (26203055,28198149906863,0), (26316455,24554582604488,1), 
  (26455055,55391230821863,1), (26838000,56797924133641,1), (27216000,8446181944891,1), (27362255,26242692402863,0), (27972000,70547234708641,0), (28060200,6330315817516,0), 
  (28539000,77421889996141,1), (28576800,72586715777266,0), (28609655,65565720647363,0), (28949855,54635018740238,1), (29857055,25486480321238,0), (30197255,14555778414113,0), 
  (31122000,11692546941766,0), (31386600,57248595980266,0), (32087255,59699348135363,0), (32369400,10936334860141,0), (33112800,48181689506641,0), (35607600,46669265343391,1), 
  (35721000,32163742686766,1), (36434255,52366382495363,1), (37699200,43797187134391,1), (38588855,62540872320863,1), (38606400,7155274452016,0), (38815655,55253737716113,1), 
  (39009600,8514928497766,1), (39206255,33881198277863,1), (39463200,29895106441891,0), (39836255,22461631994738,0), (39924455,63740117743238,0), (40226855,1089092556488,1), 
  (40257000,7758716416141,1), (40597200,43644417016891,0), (40710600,29138894360266,0), (40970255,65428227541613,0), (41050800,65024594961016,0), (42159600,29062509301516,0), 
  (42331055,21705419913113,0), (44561255,55918287727238,0), (44793000,62755958716141,1), (45549000,45454742909266,0), (45637200,60640092588766,0), (46463855,38899696637738,0), 
  (46494000,3977656008016,0), (47287800,61243534552891,1), (48056400,68798016863266,0), (48303455,15082835319488,1), (48341255,66803158599113,1), (48429455,28679375776988,1), 
  (48530255,7795700714738,1), (49588655,26723918272988,0), (50017055,57071702114363,0), (50652000,27924371926141,0), (50740200,43109721605641,0), (51176255,55116244610363,0), 
  (51534000,20973331579891,0), (51566855,33743705172113,0), (51597000,65849553595516,1), (52353000,48548337788641,0), (53159400,51267645880141,1), (53444255,61647167133488,1), 
  (53671055,54360032528738,0), (54767255,45606304795988,0), (55200600,28375043772766,0), (56183400,61465051223266,1), (56926800,19308137299141,0), (57035255,52137227319113,0), 
  (58824455,38762203531988,0), (59051255,31475068927238,0), (59421600,17795713135891,0), (60790055,28541882671238,0), (61097400,68110551334516,0), (62823600,59043644860891,0), 
  (63310055,62265886109363,0), (63730800,22401732178516,1), (64040855,29962644763988,0), (64071000,58287432779266,1), (64864800,36151042753516,1), (65431800,43025698041016,0), 
  (65918255,57866106725363,0), (66540600,7063612381516,1), (66674255,60043080899738,0), (67334400,64329490926391,0), (69930000,23455845989266,0), (69967800,18620671770391,0), 
  (70383600,44836023933391,1), (71109455,14586332437613,0), (71215200,17864459688766,0), (72268655,12630874933613,1), (72545855,74304171368363,0), (72853200,73014472106266,1), 
  (73402655,55597470480488,1), (74309855,26448932061488,1), (74423255,22805364759113,0), (74554200,14236169398141,0), (74813855,1432825320863,0), (75557255,65771960305988,1), 
  (75645455,27648177483863,0), (76061255,40755853565363,0), (76167000,19674785581141,1), (76204800,14839611362266,1), (76973400,22394093672641,0), (78241055,6008290339988,1), 
  (78278855,57728613619613,0), (80282255,19826347467863,1), (80400600,33951153061516,0), (81648000,33194940979891,0), (82184855,2807756378363,1), (83016455,29023108541363,1), 
  (84024455,58393163630738,0), (84289055,23424083734988,1), (84604055,57415434878738,1), (84906455,74166678262613,1), (85352400,35761478953891,0), (85851455,17336194552613,1), 
  (86637600,30170092653391,0), (86751000,15664569996766,0), (86897255,19024304350988,1), (87053400,56385444816391,1), (87091200,51550270597516,1), (87595200,13548703869391,0), 
  (87885000,29413880571766,0), (88031255,61990899897863,1), (88144655,58347332595488,1), (88258055,54703765293113,0), (88338600,50794058515891,0), (89165255,25555226874113,1), 
  (89278655,21911659571738,1), (89392055,18268092269363,1), (90354600,57592328744641,1), (90488255,9514364536613,0), (91337400,11280067624516,1), (92988000,11883509588641,0), 
  (93890255,59011882606613,1), (94545455,2670263272613,0), (94658855,78428964540863,0), (95029200,68393176051891,1), (95142600,53887653395266,0), (95490455,25242048133238,0), 
  (97146000,35830225506766,0), (97380455,70385617854488,1), (97897055,62609618873738,0), (98280000,49579536081766,0), (98514455,33949944830738,0), (99225000,8102449180516,1), 
  (99275400,28122973078891,0), (99459455,56521729691363,1), (99761855,73272973075238,0), (99875255,69629405772863,0), (100391855,61853406792113,1), (100505255,58209839489738,1), 
  (100787400,72922810035766,1), (101694600,36280897353391,1), (102564000,4474158889891,0), (104096255,48699899675363,1), (104328000,69974346768016,1), (105084000,52673130961141,0), 
  (105121800,47837956742266,1), (105462000,4321388772391,1), (105998855,31681308585863,1), (107498255,18795149174738,1), (108103055,52297635942488,1), (108266855,38212231108988,1), 
  (108725400,10363446919516,1), (109123655,19505530221113,1), (109166400,6887926746391,1), (110257655,62472125767988,1), (111018600,8171195733391,1), (112979255,54428779081613,0), 
  (113059800,64680862196641,0), (114168600,28718776537141,1), (114869255,20170080232238,1), (114962400,6582386511391,0), (115151400,61808783987641,1), (116008200,5146347406891,0), 
  (116343455,52205973871988,1), (116461800,26526525351016,1), (116802000,62412225951766,1), (117704255,8483166243488,1), (118011600,66491188089016,1), (119191055,57759167643113,0), 
  (120010055,66734412046238,0), (120236855,59447277441488,0), (120325055,21323494619363,1), (121048200,22142022978766,0), (121572455,60646522863863,1), (122618255,62334632662238,1), 
  (122661000,27580639161766,1), (122731655,58691065359863,0), (123039000,58631165543641,1), (123089400,78651689442016,0), (123492600,609074917141,1), (123752255,25898959638488,1), 
  (123795000,41329949736766,0), (124399800,43369430805391,0), (124601400,44049257828266,0), (124999655,65221987882988,0), (125113055,61578420580613,0), (126209255,52824692847863,1), 
  (126945000,61877530540516,0), (127343255,16389019824113,0), (128142000,41100794560516,1), (129838055,15632807742488,0), (129843000,61724760423016,0), (130379855,42337024281488,0), 
  (130493255,38693456979113,1), (130977000,75474070998016,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 122364429062812, [
  (2381400,66400691107687,1), (11259455,19221785722016,0), (27078755,92521786746266,1), (28066500,12268846590937,1), (31671455,36509521812641,1), (44939255,28830127465016,1), 
  (45246600,67929290930437,1), (48511355,41313692684141,0), (48988800,70064477984437,1), (50519700,25079968914937,1), (57186455,89646563270141,0), (66339000,22641488245312,1), 
  (67359600,34688310657937,1), (67869900,103766464552687,1), (72495455,71084993993891,0), (73005755,36837078917516,1), (83519100,78301932584812,1), (90323100,116577586876687,1), 
  (94438355,111738470232266,1), (101889900,42925765258312,1), (103623755,125823425741891,0), (118932755,107261856465641,0), (130126500,81965719461562,1), (135772655,112066027337141,1), 
  (140842800,19293126728812,0), (141896255,79419502551266,1), (144958055,41497469891,0), (158736155,84223673422766,1), (160267055,107589413570516,0), (165847500,125276047772812,0), 
  (172514255,42296363998766,1), (173534855,99910019222891,0), (185782055,34616969651141,0), (194254200,61232567897437,1), (208745555,6774615736766,0), (209255855,98636186037266,1), 
  (210276455,30140355884516,0), (218441255,112721141546891,0), (219461855,44225311394141,0), (229635000,58490793612187,1), (233239955,2298001970141,0), (236812055,14781567189266,1), 
  (243243000,8932616819062,1), (259775555,113048698651766,0), (261306455,10304953422641,0), (262634400,111712757282062,1), (267907500,68863435266562,1), (293762700,37757642048062,0), 
  (301417200,65054067454312,0), (301587300,88080118752562,1), (310295255,1351725889391,0), (311283000,13360703607187,1), (319480655,15436681399016,0), (332748455,7757287051391,1), 
  (334246500,95249979825937,1), (342444155,113703812861516,1), (348567755,81057288075641,1), (350576100,35780167674187,1), (362142900,88237831432687,0), (369797400,115534256838937,1), 
  (370000355,29849194013516,0), (380206355,101547804747266,1), (390379500,1168300259062,0), (401638955,50339710685141,1), (403169855,73705450832891,1), (423889200,123468417823687,0), 
  (424059300,20384983745062,0), (424602455,22497356770766,1), (426100500,44478628570312,0), (432224100,116759563046062,1), (440421755,95797357795016,1), (448076255,86516573156891,1), 
  (454507200,106544634071812,0), (462161700,7731574101187,1), (463385255,67955003880641,1), (466447055,114686484176141,0), (471039755,58674219242516,1), (472027500,82147695630937,1), 
  (507271055,23152470980516,1), (507578400,102431972643937,1), (511320600,104567159697937,0), (516966755,2989511413766,1), (520335900,63853024736437,0), (522887400,30915338079562,1), 
  (527172755,74688122147516,0), (528160500,114175501440937,1), (530234555,121419602443016,1), (530541900,58211763485812,0), (531765455,18675857213891,0), (535644900,118445875548937,1), 
  (540950855,32760812723516,1), (555239255,82695073600016,0), (569494800,34579124956312,1), (576671855,31486979537891,1), (582795455,124949940128891,1), (584803800,89171975768812,0), 
  (586845000,113265620594062,1), (603174600,53795808442312,0), (604025100,42816579556687,0), (609808500,69045411435937,1), (618006155,31814536642766,0), (640969655,3972182728391,0), 
  (647093255,97435143319391,1), (650632500,46480366433437,0), (654237455,122402273757641,1), (668322900,45109479290812,0), (683631900,99702330103312,0), (687917255,5901130123766,1), 
  (691966800,92993475325687,0), (693020255,41750435490641,1), (713942555,24790256504891,0), (715983755,13908081576266,0), (723638255,4627296938141,1), (726497100,101230929926062,0), 
  (730239300,103366116980062,1), (746601755,102894428400641,1), (747079200,112974458723062,1), (747589500,55943127240937,1), (756774900,38255043577687,1), (763749000,99556749167812,0), 
  (764972555,4954854043016,0), (769565255,75052074486266,1), (770585855,6556244333516,1), (773104500,104894716802812,0), (787936055,103221985505516,1), (788413500,33378082238437,0), 
  (792528755,47209720571891,0), (803245055,84660416229266,0), (803552400,64944881752687,0), (807294600,67080068806687,1), (811377000,115267358457187,1), (829747800,79891191130687,0), 
  (844886700,111457990644937,1), (848661755,63223623476891,1), (852711300,35670981972562,0), (860195700,39941356080562,0), (870061500,114357477610312,0), (871625255,35381269562516,1), 
  (879790055,117962055224891,1), (884860200,99872174528062,0), (886221000,31861614160312,0), (887241600,43908436572937,0), (909354600,10667456300437,0), (910885500,91792432607812,0), 
  (924663600,65260307112937,0), (925717055,62277347396141,0), (945618755,113812998563141,1), (949158000,102165074262187,0), (954293855,36036383772266,0), (962458655,118617169434641,0), 
  (968039100,9757575453562,1), (968582255,85970644648766,1), (976236755,76689860010641,0), (985422155,90774815520266,1), (991545755,58128290734391,1), (992023200,103693674084937,1), 
  (992533500,46662342602812,1), (997976700,26839071885562,0), (1005801300,77161548590062,0), (1023184355,78618807406016,0), (1037472755,2443582905641,1), (1044616955,27410713343891,0), 
  (1045127255,119272283644391,0), (1048666500,78690148412812,1), (1071630000,34469939254687,1), (1083399755,72868360453766,0), (1091054255,63587575815641,1), (1109425055,91757486834891,0), 
  (1115005500,105076692972187,1), (1136470955,42150783063266,1), (1152767700,46371180731812,1), (1154298600,1386671662312,1), (1170458100,45000293589187,1), (1182397955,112575560611391,1), 
  (1197706955,94013991335141,1), (1206892355,108098946844766,1), (1209411000,21367655059687,1), (1227101400,19996767917062,0), (1238020655,36727893215891,0), (1247206055,50812848725516,0), 
  (1250745300,67880763951937,1), (1252786500,91974408777187,0), (1260984155,8885539301516,1), (1283947655,107152670764016,1), (1291059000,102347050431562,1), (1297215455,99473276416391,0), 
  (1299564000,118664246952187,0), (1315043100,70173663686062,1), (1324058400,29459528724562,1), (1333957055,29703613078016,1), (1334264400,23818267473937,0), (1339367400,84052379537062,0), 
  (1352838155,23625609020891,1), (1354846500,35561796270937,1), (1362023555,37710564530516,0), (1366616255,107807784973766,0), (1388356200,31752428458687,1), (1388526300,54778479756937,1), 
  (1390567500,78872124582187,0), (1407747600,8423083544812,0), (1412543255,52123077145016,0), (1413531000,34651915424062,1), (1413563855,109736732369141,1), (1418974200,14828644706812,1), 
  (1429860600,101291588649187,1), (1444692155,38365678740266,0), (1446700500,110899930392187,1), (1457959955,30686284392641,1), (1460308500,61341753599062,1), (1472045400,10715983278937,1), 
  (1490619155,108790456288391,1), (1492627500,22459512075937,1), (1495008900,92605259497687,0), (1500111900,26729886183937,1), (1503886955,101111061940766,1), (1510998300,113192830126312,1), 
  (1519195955,82549492664516,1), (1520694000,38473414980937,0), (1526850455,73268708026391,0), (1528381355,96634448174141,1), (1541138855,123202968902891,0), (1549100700,100539420482437,1), 
  (1549270800,123565471780687,0), (1550324255,11178439035641,1), (1565633255,118726355136266,1), (1567471500,65163253155937,0), (1590605100,43969095296062,0), (1592136000,125094071603437,1), 
  (1596251255,81603216583766,0), (1605436655,95688172093391,1), (1606967555,119053912241141,0), (1607274900,30551385740812,0), (1615099500,80873862445312,0), (1618704455,88008777745766,0), 
  (1619214755,53760862669391,1), (1620235355,111374517893516,1), (1642178255,25918508755016,1), (1655446055,18239114407391,1), (1657487255,7356939478766,1), (1663918200,5547860068687,0), 
  (1665141755,124185640217516,1), (1671742800,55870336773187,0), (1675347755,69774765574391,0), (1678409555,116506245869891,1), (1679940455,13762500640766,1), (1688582700,65478678516187,0), 
  (1690964100,9514940561062,0), (1701883355,54415976879141,1), (1711546200,21258469358062,1), (1721241900,72648539589562,1), (1725867455,84187278188891,0), (1728386100,30866811101062,0), 
  (1729439555,96670843408016,0), (1735052855,98272233698516,0), (1737571500,13178727437812,0), (1745055900,17449101545812,1), (1752880500,67771578250312,1), (1768189500,122364429062812,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 33291594107704, [
  (7144200,111504951705079,1), (10716300,87556887815329,0), (17042855,80507769006722,0), (27556200,118783998480079,0), (29290055,68934084634472,0), (32351855,2985920852972,0), 
  (36231300,96655696284079,1), (38272500,46939806810829,0), (38815655,101968825248347,1), (43885800,99385338824704,0), (50519700,863440725079,1), (51573155,121440275371472,0), 
  (52593755,57421058985347,0), (72972900,84536083403704,1), (78075900,86355845097454,0), (82158300,113033551527829,1), (83381855,80871721345472,1), (84199500,63317662054579,1), 
  (89812800,115763194068454,1), (93587855,71226984368597,1), (95936400,92725011025579,0), (112776300,123952121690329,0), (121484255,86901198424097,0), (125533800,2392040547829,1), 
  (130126500,79695517298329,0), (134241755,106372648547222,1), (142373700,33619151212579,1), (144617855,23003299484222,0), (146488955,94798964174972,0), (154143455,56038040098097,0), 
  (159926855,71590936707347,1), (174012300,19679776638454,0), (176053500,96073372542079,1), (198029255,77620413785972,0), (199017000,104262300163954,0), (210786755,97091863909097,0), 
  (213508355,52483438922972,1), (229635000,115180870326454,0), (236471855,62310152069222,1), (246677855,52665415092347,0), (250557300,46976202044704,0), (255863255,107039894501597,0), 
  (261783900,25757780695579,0), (275562000,5449240193329,1), (305362355,91790291507972,1), (307233455,37476470821847,0), (310295255,97637792417222,1), (313834500,19097452896454,1), 
  (321489000,21827095437079,1), (351119255,59058844509722,1), (358230600,9707482556704,0), (358773755,20297920432847,1), (359761500,35475308140204,0), (360304655,113433323918972,1), 
  (363876755,78530294632847,0), (366428255,107646481732847,1), (367416000,38204950680829,1), (369660155,94083191242097,0), (371531255,39769370555972,1), (372008700,115508427431329,0), 
  (374082755,68885557655972,0), (374252855,121270430946722,1), (382725000,43664235762079,0), (390379500,46393878302704,0), (407422355,121452407116097,0), (413343000,54582805924579,1), 
  (422528400,83080274048704,0), (441952655,36275428103972,0), (442973255,98365697094722,1), (450084600,42463193044204,1), (450627755,59604773017847,1), (451615500,68231018627704,0), 
  (455730755,117837147217847,1), (459270000,70960661168329,1), (470189255,30609903364097,0), (474579000,76419946249579,0), (477130500,77329827096454,0), (511863755,1736351156597,0), 
  (516966755,59968725356597,0), (518975100,67029975909829,1), (522750155,75521621965847,0), (525098700,43991792866954,0), (527172755,50323988379722,0), (528160500,95527444033954,0), 
  (530404655,36760697888972,1), (532242900,122205150464329,1), (532275755,108556362579722,0), (533806655,75582280688972,0), (534997355,63947937593597,1), (546021000,101896609962079,0), 
  (549796055,81490440321347,0), (558268200,55820243876329,1), (593511755,50687940718472,1), (594532355,112778209709222,1), (601166255,11927016641597,1), (603717755,41043203741597,1), 
  (608820755,99275577941597,0), (610829100,99785686397329,0), (620014500,2173669144579,1), (623279255,12048334087847,1), (627158700,80387026741954,0), (630933755,99396895387847,1), 
  (650122200,88575954363829,1), (656245800,65537771320954,0), (657299255,21935705957222,0), (675840155,56960052689597,0), (679719600,124352469262954,1), (683494655,18199128612722,0), 
  (685365755,89994793303472,0), (685843200,101314286220079,1), (693020255,51233869226597,1), (693497700,104043928760704,0), (694551155,18259787335847,0), (695741855,6625444240472,0), 
  (702683100,6431911507954,1), (715950900,61607086062454,0), (719012700,113142737229454,1), (732790800,92834196727204,1), (743539955,98074535223722,1), (748132655,125261774928347,0), 
  (754256255,119474932742222,0), (755276855,55455716356097,0), (757318055,53526768960722,0), (761877900,77984941306204,0), (761910755,80714008665347,0), (763441655,47739926774597,1), 
  (769565255,41953084588472,0), (785351700,10690153871329,0), (833352755,13200849827222,1), (838455755,71433224027222,0), (840464100,55565477239204,0), (844239155,86986120636472,1), 
  (846110255,32672299950347,0), (871285055,92954938991972,0), (881798400,120749341109329,1), (893535300,24047204703454,1), (901222655,106700205652097,0), (904761900,2828783354329,0), 
  (916498800,32236132325329,0), (916531655,29178357498347,1), (918062555,122313760984472,1), (922655255,23391515312222,0), (946096200,68012647224454,0), (947830055,83674154353847,1), 
  (977734800,54073272650329,0), (999200255,14110730674097,0), (1004983655,29663627283347,0), (1016720555,113154293792597,1), (1028254500,21645119267704,1), (1032029555,35632445638847,1), 
  (1046625300,78640055515954,0), (1054279800,81369698056579,0), (1056864155,117254823475847,0), (1057374455,22190472594347,1), (1060403400,58331515013704,1), (1061967155,49377712298972,1), 
  (1062987755,111467981289722,0), (1065028955,109539033894347,0), (1075745255,4829946035972,0), (1077243300,89558625678454,1), (1083366900,66520442635579,1), (1090000800,94108029912829,1), 
  (1094593500,45302021286454,1), (1105512755,92299824782222,1), (1108574555,26351661000722,1), (1116026100,27723123324829,0), (1132388555,45883769846972,0), (1140520500,61679876530204,1), 
  (1147697555,94471407070097,1), (1148175000,64409519070829,0), (1158073655,11102058007097,1), (1161953100,44100978568579,0), (1163484000,69868804152079,1), (1175220900,99276153123079,1), 
  (1177465055,55831800439472,1), (1188999000,78967612620829,1), (1194102000,80787374314579,0), (1208593355,57942724004222,0), (1209411000,86246659395829,0), (1210464455,3628903318097,0), 
  (1215024300,12582706032829,0), (1218118955,90977464618097,1), (1222711655,118164704322722,1), (1230843600,68667761434204,0), (1240029000,97165229558329,1), (1244111400,123842935988704,1), 
  (1285956000,113543084802079,1), (1290038400,14111305855579,1), (1299256655,108883919684597,1), (1301265000,119002369883329,0), (1308442055,37148913716972,0), (1308919500,121732012423954,0), 
  (1315246055,114792079316972,1), (1322697600,101423471921704,0), (1322900555,76031155240097,0), (1331883000,3811454668954,1), (1335965400,30489161099329,1), (1336475700,81114931419454,0), 
  (1347192000,9270739750204,0), (1354846500,12000382290829,1), (1363554455,111176819418722,0), (1364031900,40497850414954,1), (1377810000,20189309912704,1), (1378863455,33654971264972,0), 
  (1383456155,60842210969597,1), (1391588100,125990254787329,0), (1399445555,66750370601972,1), (1435506755,74708795075972,1), (1439046000,42026450237704,0), (1445882855,117448931389847,0), 
  (1446700500,44756092778329,0), (1447753955,63135110703722,0), (1453877555,57348268517597,0), (1459968300,99931267332829,0), (1460478600,24447552276079,1), (1463062955,111722747926847,1), 
  (1474256700,4139011773829,1), (1475990555,57469585963847,1), (1479052355,117630907559222,0), (1483442100,32636479897954,1), (1490586300,110849837495329,1), (1499294255,45956560314722,1), 
  (1510488000,67503113950204,1), (1522735200,21426747864454,0), (1522768055,86828407956347,0), (1530082355,69407222674847,1), (1531953455,15093401988722,0), (1536513300,1118207362204,1), 
  (1538554500,77511803265829,0), (1539607955,102441963288722,1), (1552332600,57203262763579,1), (1566110700,36894722261329,0), (1582440300,17496062605954,1), (1584481500,93889658509579,0), 
  (1591625700,45993530730079,1), (1593189455,83334465504347,1), (1600843955,44573541427472,1), (1602342000,100258824437704,1), (1620712800,31144275309079,1), (1622754000,107537871212704,0), 
  (1635001200,61461505126954,0), (1639796855,60308414206097,0), (1644389555,87495653910722,0), (1650310200,66920790208204,1), (1651330800,42062845471579,0), (1660038755,114743552338472,0), 
  (1680417900,27213590050579,1), (1683479700,78749241217579,1), (1701032855,2439992344847,1), (1702563755,95575395830972,0), (1708484400,37222279366204,0), (1726344900,43591445294329,0), 
  (1736583755,105462767700347,1), (1742707355,99675925514222,1), (1749818700,102406143236329,1), (1752062855,80325792837347,0), (1767371855,2803944683597,1), (1768189500,33291594107704,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (126109485376875, 87805104261767, [
  (2584355,3115972710706,0), (12757500,47224418491142,1), (15309000,64330178412392,0), (16362455,33251226359206,0), (22963500,115647458176142,1), (25037555,103603213439581,0), 
  (25547855,11304900332581,1), (28066500,23749492641767,0), (43375500,274566792392,1), (45927000,17380326713642,1), (48001055,111792141061456,0), (58684500,102909126319892,0), 
  (76545000,96539960391767,0), (80660255,5736429549706,0), (91854000,73065034542392,0), (94438355,35871683198206,1), (104611500,32484348771767,1), (107163000,49590108693017,0), 
  (108216455,66006936846706,0), (109237055,7519796009581,0), (122472000,26115182843642,1), (126587255,22114284793456,0), (127575000,60326702686142,1), (137781000,2640256994267,0), 
  (150538500,88169056600517,0), (153090000,105274816521767,0), (159756755,75979230928456,0), (164859755,35762497496581,1), (176904000,96782595284267,1), (177106955,90573719712331,0), 
  (178127555,32086578875206,1), (185782055,34816221415831,1), (191905655,62221832523706,0), (192415955,96033004793581,1), (207522000,49832743585517,0), (208745555,43005149037706,1), 
  (214869155,70410760145581,0), (235588500,111886617342392,0), (238140000,2882891886767,1), (250590155,41112596876206,0), (250897500,88411691493017,1), (261103500,30725245801142,1), 
  (276412500,7250319951767,1), (290871000,20109969254267,0), (291721500,109884879479267,1), (291924455,5408872444831,1), (296824500,17986913944892,1), (306723155,103166470633081,0), 
  (310295255,87625705768456,1), (312133500,120621473472392,1), (320501255,7192238904706,0), (321011555,41003411174581,0), (321489000,99269602932392,1), (327442500,97146547623017,0), 
  (337851455,21786727688581,0), (346526555,92138714768956,0), (348567755,101273918471581,0), (352107000,52319751233642,0), (357210000,86531271076142,1), (359761500,103637030997392,1), 
  (360814955,29975655310456,1), (364864500,11739065463017,1), (375613655,1623768121831,0), (380173500,114373624990517,1), (382725000,5369899534892,0), (383575500,95144809759892,0), 
  (388371155,90246162607456,1), (394494755,117651773715331,0), (398034000,108004459062392,1), (413343000,84529533213017,1), (421540655,18001623365581,0), (428652000,61054607363642,1), 
  (435829055,81948049283956,0), (440421755,7920143582206,0), (443961000,37579681514267,1), (452668955,62731365797956,1), (459270000,14104755664892,1), (467467655,34379478609331,0), 
  (486348755,24297998825956,1), (495841500,91141334033642,1), (497542500,18472183729892,1), (509312255,32486926447831,1), (539930255,43405496610331,1), (572079155,29648098205581,1), 
  (572386500,99876190163642,1), (581742000,78524319623642,1), (585857255,59783351854081,0), (591470555,53377790692081,1), (597901500,18714818622392,0), (622088555,64296360854581,1), 
  (624129755,73431564557206,0), (631784255,76161207097831,1), (641990255,121837225610956,0), (648931500,108611046293642,0), (654237455,50538962449831,0), (655735500,70153415832392,1), 
  (659137500,50924600601767,1), (668015555,80674216098331,1), (668525855,114485388368206,0), (670056755,89809419800956,0), (677711255,92539062341581,1), (679549500,61661194594892,1), 
  (681250500,115101529668017,0), (682303955,18511156639831,0), (693020255,97998347422831,0), (700674755,100727989963456,0), (705064500,106609308430517,1), (713942555,97052071342081,1), 
  (716971500,102363197811767,1), (719523000,119468957733017,1), (723127955,75105745315456,0), (723638255,108916917585331,1), (727177500,44676752119892,1), (732823655,86970591558706,0), 
  (733844255,28483450721581,0), (747589500,55413346113017,1), (748440000,19078770961142,1), (752215055,110700284045206,0), (757795500,123836385798017,1), (760379855,21131613478831,0), 
  (761910755,122565130288456,1), (765450000,49044180184892,1), (769565255,125294772829081,0), (782833055,121618854207706,0), (784874255,4644572533456,1), (785862000,59780774178017,0), 
  (796068000,2094328486142,1), (811920155,31103907560581,1), (814981955,107861455802956,1), (819031500,29936682400517,1), (829270355,45698396344456,0), (834340500,6461756551142,1), 
  (835393955,73104007452331,0), (838455755,23752070317831,1), (857847155,47481762804331,0), (893875500,111340688834267,1), (904081500,53654243142392,1), (906835955,14507680913581,0), 
  (921124355,78454106831956,1), (930309755,56507780805331,1), (932148000,115708116899267,0), (935923055,50102219643331,0), (943577555,52831862183956,1), (955111500,17440985436767,0), 
  (970420500,120075544964267,0), (972664655,88426400913706,0), (977224500,81617914503017,0), (980626500,62389099272392,0), (981850055,66480074887081,0), (989504555,69209717427706,1), 
  (990014855,103020889697581,1), (992533500,58142988653642,1), (995628155,96615328535581,0), (996138455,4317015428581,0), (1000188000,109460268417392,1), (1001038500,73125693265517,0), 
  (1003792955,7046657969206,1), (1011244500,15439247573642,0), (1012468055,77398645049581,0), (1012978355,111209817319456,1), (1023151500,11193136954892,0), (1025703000,28298896876142,0), 
  (1026553500,118073807101142,0), (1038460500,113827696482392,0), (1041012000,4823971026767,1), (1041862500,94598881251767,1), (1069078500,66877844783642,0), (1071630000,83983604704892,0), 
  (1073704055,99235785374581,1), (1079284500,9191399091767,1), (1086939000,60508678855517,1), (1094593500,111825958619267,0), (1095646955,39802368456706,0), (1102248000,37033753006142,1), 
  (1117557000,13558827156767,0), (1130314500,99087626763017,1), (1140520500,41401181071142,0), (1148175000,92718460834892,0), (1150249055,422725403956,0), (1150759355,34233897673831,1), 
  (1171138500,120560814749267,0), (1192093655,124639658619331,0), (1201756500,73610963050517,0), (1215057155,6719100864331,0), (1240879500,41643815963642,0), (1256391455,97124861809831,1), 
  (1285956000,7553613567392,0), (1291909500,5430558258017,1), (1298713500,93082413173642,1), (1299564000,56747838021767,0), (1302115500,73853597943017,1), (1314873000,33272912172392,0), 
  (1332733500,26903746244267,0), (1348042500,3428820394892,0), (1360800000,88957620001142,1), (1362501000,16288469697392,1), (1370155500,67605749461142,1), (1376822255,5554453380331,0), 
  (1400296055,47554553272081,1), (1404888755,99636132947206,0), (1416082500,123290457289892,0), (1422036000,121167401980517,0), (1426321355,6391543759456,1), (1431391500,99815531440517,0), 
  (1431934655,126095467974331,0), (1445712755,30121236245956,0), (1446700500,76340605591142,0), (1450815755,116013988190956,0), (1452654000,74217550281767,0), (1457959955,84932458461706,1), 
  (1458470255,118743630731581,0), (1462009500,52865679741767,1), (1472248355,22769399003206,0), (1473779255,124202915812831,1), (1504397255,9012000598456,1), (1515591000,33758181957392,0), 
  (1519706255,14471285679706,1), (1523245500,85075461721142,1), (1526850455,109499241327331,0), (1541138855,47336181868831,0), (1547059500,76583240483642,0), (1549813955,117688168949206,1), 
  (1550324255,25389855842206,1), (1555937555,18984294680206,0), (1574275500,48862204015517,1), (1575126000,12527628863642,0), (1596251255,41767711085956,0), (1611560255,47226996167206,1), 
  (1615642655,65497403572456,0), (1618704455,16145466437956,1), (1619214755,49956638707831,0), (1621053000,68212336692392,1), (1623604500,85318096613642,1), (1632482555,46280720086456,1), 
  (1632992855,80091892356331,0), (1636362000,44737410843017,0), (1642178255,58145566329706,1), (1643166000,6279780381767,1), (1645717500,23385540303017,0), (1646770955,110227146004831,0), 
  (1654222500,38368244914892,1), (1657487255,63604851410956,0), (1661569655,81875258816206,1), (1665141755,66334493951581,0), (1674327155,44388167924956,0), (1682289000,100422118671767,0), 
  (1688105255,74523421573456,1), (1701883355,104658675221956,0), (1706953500,55595322282392,0), (1712907000,53472266973017,1), (1737571500,8645470583642,0), (1749341255,96360561898456,0), 
  (1756995755,99090204439081,1), (1768189500,87805104261767,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 1313655271478351, [
  (14661455,207613479145018,0), (20071800,87766740611351,0), (37795055,285159590788018,0), (39803400,881170707341726,0), (42217655,1939407892619143,0), (50689800,579648326431976,0), 
  (67732655,763841838456643,0), (69060600,874777277924351,1), (88792200,1668181244654726,1), (101039400,1864933878982976,0), (132710855,1486093122961393,0), (142543800,2055293083893851,1), 
  (153090000,1629201949174601,1), (178637855,1513935476875768,1), (183060455,1024322527300018,0), (183708000,2121083534995226,0), (202078800,272351235080726,1), (214326000,469103869408976,1), 
  (223511400,1688598970858601,0), (230688455,1688414228072518,0), (239841000,1236315399493976,1), (244944000,960985455229601,1), (251440655,875211254114143,0), (254129400,36619305272351,1), 
  (260933400,384133130055476,0), (275562000,1452867041050226,1), (305532455,1813189221540643,1), (306180000,1944748626870851,1), (310295255,1450826141336518,1), (322169400,1367896301696726,0), 
  (365034600,2056530521845601,0), (377654855,919965260035768,0), (395652600,404550856259351,1), (414396455,1799783643730018,0), (426270600,896432442079976,1), (456208200,1139176520281601,0), 
  (500126855,1708831954276393,1), (575651255,2088106686487768,0), (584836655,1236130656707893,1), (609978600,1703860705596851,1), (616475255,207200999827768,0), (627021455,2008085698941268,0), 
  (645392255,304133639381518,1), (659340455,1233655780804393,0), (677711255,1673564972651518,0), (726019655,448295160760393,1), (738947255,996067694068393,1), (753202800,550774774224476,0), 
  (765450000,747527408552726,1), (768884855,1474749941737018,1), (772627055,730637253418018,0), (785521800,1665500129092601,1), (787255655,1914659133584143,0), (796068000,1239408994373351,0), 
  (800183255,318570415485268,1), (820595255,1521978823562143,1), (826686000,1731290580193976,0), (848491655,1237161855001018,1), (857304000,79310914607726,1), (861419255,1784934388309018,0), 
  (866489400,1298806016057351,0), (876728255,1079594755811518,1), (887922000,571192500428351,0), (895099055,1519503947658643,0), (899521655,1029890998082893,1), (903911400,2138201426661101,1), 
  (907993800,1489165220968226,0), (913469855,1959413139505768,0), (918540000,1063074086248976,0), (922655255,1107437109725893,0), (937964255,402097477228393,1), (938611800,1981046806788851,0), 
  (943067255,166984266395893,0), (965147400,978103346895476,0), (969229800,329067141202601,0), (979128455,792302911346893,1), (1026383400,1961866518536726,1), (1038630600,14757901458101,0), 
  (1040364455,114805632763768,1), (1060436255,1190964171469018,1), (1078807055,1630873363316143,1), (1097177855,2070782555163268,0), (1103949000,349484867406476,0), (1108744655,2109555610984768,0), 
  (1144465655,463763135157268,1), (1161102600,1982284244740601,1), (1182908255,1979830865709643,1), (1201279055,275878806149893,0), (1204308000,651625967292101,1), (1205701655,1930127107981018,0), 
  (1215907655,1459900686316018,0), (1219649855,715787997997018,0), (1224072455,226175048421268,1), (1234926000,1143507553112726,0), (1234958855,10448365499518,0), (1244144255,1302333587126518,0), 
  (1252956600,1314067750795601,1), (1265544000,1635389138933351,0), (1296162000,2127270724753976,0), (1306027800,1452042082415726,1), (1325759400,101584797739226,1), (1328173655,575132550814768,0), 
  (1335965400,1694786160617351,1), (1353688655,1543427748059143,0), (1388016000,1459054230808976,0), (1439046000,849616039572101,1), (1448231400,2069111141021726,1), (1451293200,1046368673900351,1), 
  (1464593855,149660135071393,1), (1471365000,1964341394440226,0), (1479870000,790837736863976,1), (1481911200,1538250259720976,0), (1502696255,1538477996252143,1), (1503376655,1792977734995393,0), 
  (1509467400,909013061256101,1), (1516644455,324138886268143,0), (1523415600,1728609464631851,0), (1525829855,1616024107895143,0), (1530900000,181399545627101,1), (1537396655,1654797163716643,1), 
  (1540118255,528934867282768,1), (1592136000,1165162717268351,0), (1601354255,1995298840106518,0), (1612207800,2083135437808226,0), (1635001200,1853796937417226,0), (1650990600,1276944612243101,1), 
  (1662590255,1317801561523393,1), (1696237200,693698857651601,0), (1723826255,640304282940268,0), (1732331255,1677689765824018,0), (1764617400,5683356478601,0), (1798330055,637829407036768,1), 
  (1804080600,1592491289939351,1), (1841195255,1664284188013393,0), (1859566055,2104193379860518,0), (1861607255,723831344683393,0), (1863988655,1614580430284768,1), (1876883400,380008336882976,1), 
  (1895934600,924274795994351,0), (1902431255,986786909430268,1), (1907534255,751673698597768,0), (1908522000,1245596184132101,0), (1917740255,281447276932768,1), (1922843255,46334066100268,1), 
  (1931348255,1083719548984018,0), (1932368855,1465469157098893,0), (1939140000,1737477769952726,1), (1963667255,309289630847143,0), (2024903255,1775653603670893,1), (2045315255,835200760340893,0), 
  (2051406000,2111802750357101,0), (2053820255,1872586243224643,1), (2054840855,110474599932643,1), (2073211655,550383791779768,1), (2082024000,459823084770851,0), (2086139255,1098156325087768,1), 
  (2091242255,863043114255268,1), (2106551255,157703481757768,1), (2124889200,1148457304919726,0), (2129004455,2124611106064393,1), (2143260000,1443586256412101,0), (2147375255,420659046504643,1), 
  (2165746055,860568238351768,0), (2166393600,1338816509830601,1), (2181055055,155228605854268,0), (2186125200,2132220476560976,0), (2204496000,283488176646476,0), (2205516600,657194438074976,1), 
  (2229023255,946570175998393,0), (2235114000,775369762467101,1), (2238175800,1896488546752601,1), (2288218055,1649434932592393,0), (2303527055,944095300094893,0), (2318155655,2128117180261018,1), 
  (2324586600,1379033243262476,1), (2328669000,729997037569601,1), (2333464655,1422777547763518,0), (2339215200,303905902850351,1), (2380719600,494265107761226,0), (2403545855,1909915621435768,0), 
  (2425999055,1732961994335518,0), (2447058600,1202698335138101,0), (2467163255,2123167428454018,0), (2473967255,380442313072768,1), (2490264000,2015901309096476,0), (2491657655,565851766176643,0), 
  (2501863655,95625344511643,0), (2510028455,1005760958023768,0), (2510708855,1260260696767018,0), (2538912600,534481841193101,1), (2571912000,1898344703680226,0), (2572592400,3620959892351,0), 
  (2609707055,1844331409993018,1), (2612736000,1839566400972101,0), (2633828400,987384131533601,1), (2664819455,1020197734127518,0), (2673972000,679468321206476,0), (2706631200,1918762429884101,1), 
  (2750549855,929246044673893,0), (2754972455,439633095098143,0), (2757321000,1184755484837726,1), (2767867200,758664350118476,1), (2789299800,31050834489476,0), (2809371600,949023555029351,0), 
  (2816208455,1905997067921893,1), (2835259655,456544747105393,1), (2841350400,1939180156087976,1), (2848494600,267401483273726,0), (2859721200,90447856173476,0), (2877444455,1228499789338768,1), 
  (2881153800,1506695591951351,0), (2913472800,477559695412601,1), (2920957200,1074211027814726,0), (2931843600,772688646904976,0), (2936946600,497358702640601,1), (2944090800,969441281233226,0), 
  (2948546255,2097387471125893,1), (2962461600,1264570232725601,1), (2971647000,340204082768351,1), (3003625800,1330360683826976,0), (3009782255,1419890192542768,0), (3019307855,695164032134518,1), 
  (3023697600,104472152959976,0), (3032883000,1323967254409601,1), (3050573400,1369958698282976,0), (3116912400,2078391925659851,0), (3133242000,1626108354295226,0), (3141779855,1484030726375143,0), 
  (3145522055,739918038056143,1), (3147563255,1503417254285893,0), (3149944655,250305088480393,1), (3158416800,124889879163851,0), (3163860000,2117989940115851,0), (3163892855,1179827229903268,0), 
  (3188387255,1766372819032768,0), (3215570400,1757689256497976,0), (3218324855,101193815294518,0), (3219652800,1108653050805101,0), (3225096000,957891860350226,1), (3229551455,12717001744393,0), 
  (3231252455,648966348602518,1), (3255714000,1449773446170851,0), (3267994055,1528784732296768,1), (3290787455,1479080974568143,0), (3297931655,2007466979965393,1), (3307764600,1214041516362476,0), 
  (3316950000,289675366405226,1), (3340796855,890060509535143,0), (3344539055,145947821216143,1), (3368012855,350743802230768,0), (3372095255,1877742234690268,0), (3410845200,368871395317226,0), 
  (3432277800,1785119131095101,0), (3439422000,113340458280851,0), (3463268855,1678927203775768,0), (3472081200,1352634566958476,0), (3484328400,1549387201286726,0), (3494567255,522747677524018,1), 
  (3533317200,192536487192851,1), (3536379000,1313655271478351,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (310295255,547626525208718,1), (316078655,569075449705718,0), (322542455,1601923660099718,0), (335810255,2029458472429343,1), (340573055,533808468080843,1), (346696655,1060957035526343,1), 
  (347036855,1566656678474843,1), (360985055,861729525294593,0), (366428255,377478806843093,0), (377654855,2058538264295468,1), (391603055,1353611111115218,1), (397046255,869360392663718,0), 
  (422221055,1845492696935843,1), (426643655,1988004301045718,1), (427664255,1361241978484343,1), (446715455,1810225715310968,0), (463385255,863173202904968,0), (494003255,1355054788725593,0), 
  (507951455,650127635545343,1), (519518255,693025484539343,1), (524621255,1846936374546218,1), (530744855,230223690584843,0), (555239255,194956708959968,0), (561022655,216405633456968,1), 
  (585857255,686838294780593,1), (591980855,1213986862226093,0), (598104455,1741135429671593,1), (605929055,509059709045843,1), (611372255,24808990594343,0), (616475255,1178719880601218,0), 
  (622258655,1200168805098218,1), (628382255,1727317372543718,0), (629743055,1606254692930843,1), (959056655,179282494904468,1), (965520455,1212130705298468,1), (977767655,122566588782593,0), 
  (983551055,144015513279593,1), (989674655,671164080725093,1), (995798255,1198312648170593,1), (1020632855,1668745309494218,0), (1034581055,963818156313968,0), (1040024255,479567437862468,0), 
  (1057374455,543914211353468,1), (1069621655,1598211346244468,1), (1070642255,971449023683093,1), (1075745255,2125359913689968,0), (1081528655,2947586780093,1), (1081868855,508647229728593,1), 
  (1089693455,1420432760509718,0), (1106363255,473380248103718,0), (1118610455,1527677382994718,1), (1136981255,965261833924343,0), (1157053055,787483248189593,0), (1167599255,1457143419744968,1), 
  (1174743455,1357529664629093,1), (1192093655,1421876438120093,0), (1197877055,1443325362617093,0), (1198217255,1949025005565593,0), (1228835255,297045339979343,1), (1234958855,824193907424843,1), 
  (1241082455,1351342474870343,0), (1248907055,119266754244593,0), (1271700455,1843224060690968,1), (1272721055,1216461738129593,1), (1602374855,295189183051718,0), (1603395455,1812288111897218,0), 
  (1620745655,1876634885388218,0), (1621766255,1249872562826843,0), (1626529055,1898083809885218,1), (1646941055,82143615692093,1), (1663610855,1278952354692968,1), (1671435455,46876634067218,0), 
  (1724506655,1757015883385718,0), (1731991055,19240519811468,1), (1732671455,1030639805708468,1), (1744238255,1073537654702468,1), (1749001055,1721748901760843,1), (1749341255,83587293302468,1), 
  (1755464855,610735860747968,1), (1779619055,69769236174593,0), (1800031055,397690293388343,1), (1805474255,2057300826343718,0), (1816700855,1594499032389218,1), (1840855055,1053532407815843,1), 
  (1841195255,1559232050764343,1), (1846978655,1580680975261343,0), (1853102255,2107829542706843,1), (1877596655,2072562561081968,0), (1884060455,961549520069093,1), (1891885055,1873335050850218,0), 
  (1902431255,399133970998718,0), (1908214655,420582895495718,1), (1926925655,363866989373843,1), (2245012655,1543557836708843,1), (2264744255,860079608025593,1), (2281754255,418726738568093,1), 
  (2295362255,1351961193846218,1), (2306588855,889159399891718,0), (2314413455,1800944930672843,0), (2320537055,184232246711468,1), (2343330455,1908189553157843,1), (2356598255,191863114080593,0), 
  (2361701255,1345774004087468,1), (2367824855,1872922571532968,1), (2375649455,640846850907218,0), (2387216255,683744699901218,1), (2392319255,1837655589908093,0), (2422597055,1823837532780218,1), 
  (2429060855,712824491767343,1), (2436885455,1624610022548468,0), (2443009055,7897338587093,0), (2448452255,1667507871542468,0), (2453555255,677557510142468,1), (2465802455,1731854645033468,0), 
  (2478049655,642290528517593,0), (2496080255,1718036587905593,0), (2514791255,1661320681783718,0), (2520914855,44607997822343,1), (2527038455,571756565267843,1), (2534863055,1483542096048968,1), 
  (2545409255,9341016197468,1), (2551192655,30789940694468,0), (2557316255,557938508139968,1), (2570924255,1491172963418093,0), (2882207255,1132315957410593,1), (2888330855,1659464524856093,0), 
  (2889351455,1032702202294718,1), (2894454455,42751840894718,0), (2907722255,470286653224343,0), (2932897055,1446418957496468,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [95770, 97555, 99550, 103645, 105115, 107005, 107110, 111415, 113095, 116560, 120865, 122545, 130315, 131680, 131995, 137875, 143020, 152470, 156775, 160345, 161920, 163810, 171370, 173155, 180820, 182710, 184600, 187015, 188695, 190270, 192055, 193945, 194365, 296005, 298000, 301780, 303565, 305455, 307345, 315010]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,0,53),(14,0,66),(4,0,125),(12,0,119),(16,0,51),(11,0,228),(5,0,158),(6,0,148),(7,0,137),(8,0,131),(17,0,47),(18,0,49),(9,0,148),(10,0,151),(13,0,69),(15,0,101),(19,0,29),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,61,60),(14,105,176),(4,130,48),(12,76,193),(16,204,254),(11,202,170),(5,36,207),(6,173,76),(7,215,104),(8,152,33),(17,116,150),(18,190,229),(9,40,194),(10,197,84),(13,181,240),(15,60,161),(19,212,240),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,41,17),(14,26,112),(4,170,101),(12,131,33),(16,145,180),(11,54,26),(5,239,139),(6,202,115),(7,187,76),(8,50,178),(17,60,113),(18,60,104),(9,147,56),(10,76,247),(13,206,6),(15,123,235),(19,207,234),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,2,25),(14,139,65),(4,13,160),(12,143,48),(16,118,166),(11,106,93),(5,11,203),(6,59,245),(7,15,156),(8,222,112),(17,8,61),(18,2,57),(9,137,63),(10,99,33),(13,47,125),(15,247,135),(19,89,121),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,66,68),(14,153,77),(4,63,2),(12,112,16),(16,214,15),(11,32,19),(5,243,173),(6,71,1),(7,91,231),(8,239,133),(17,214,6),(18,41,88),(9,83,14),(10,88,27),(13,54,131),(15,30,188),(19,117,137),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,13),(3,48,11),(14,165,104),(4,147,97),(12,69,199),(16,34,91),(11,62,56),(5,222,155),(6,41,242),(7,173,75),(8,14,157),(17,124,165),(18,192,243),(9,157,95),(10,6,207),(13,21,96),(15,95,258),(19,216,244),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,47,25),(14,73,12),(4,107,59),(12,171,86),(16,159,193),(11,145,140),(5,157,99),(6,100,39),(7,56,203),(8,140,38),(17,166,216),(18,170,203),(9,186,129),(10,243,192),(13,74,165),(15,98,3),(19,108,132),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,5,60),(14,15,151),(4,72,35),(12,182,100),(16,107,162),(11,115,119),(5,86,29),(6,70,27),(7,146,42),(8,68,220),(17,221,17),(18,42,90),(9,239,196),(10,233,196),(13,37,117),(15,226,162),(19,31,46),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,67,53),(14,27,171),(4,28,1),(12,138,56),(16,185,239),(11,215,221),(5,192,150),(6,184,152),(7,227,131),(8,90,243),(17,18,71),(18,8,68),(9,250,209),(10,184,145),(13,164,234),(15,24,225),(19,94,123),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,32,53),(14,135,119),(4,122,108),(12,163,91),(16,223,28),(11,256,16),(5,63,31),(6,224,204),(7,19,177),(8,9,160),(17,172,230),(18,172,213),(9,48,24),(10,56,41),(13,190,3),(15,131,104),(19,112,135),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,13),(3,70,11),(14,76,74),(4,88,86),(12,173,103),(16,178,234),(11,222,250),(5,250,248),(6,192,191),(7,113,21),(8,177,98),(17,228,31),(18,43,98),(9,103,100),(10,46,45),(13,148,231),(15,5,1),(19,33,53),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,54,4),(14,85,95),(4,46,53),(12,132,65),(16,12,75),(11,84,111),(5,96,104),(6,52,58),(7,184,114),(8,204,122),(17,25,83),(18,9,74),(9,113,118),(10,251,2),(13,254,89),(15,59,69),(19,98,127),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,57,38),(14,136,1),(4,105,135),(12,166,109),(16,1,68),(11,90,134),(5,166,202),(6,63,102),(7,68,244),(8,52,227),(17,233,39),(18,45,108),(9,208,252),(10,119,164),(13,247,82),(15,37,102),(19,35,58),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,43,68),(14,63,109),(4,184,14),(12,24,187),(16,249,61),(11,187,236),(5,186,228),(6,17,56),(7,6,189),(8,187,121),(17,135,191),(18,122,182),(9,127,169),(10,124,175),(13,205,36),(15,86,146),(19,171,196),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,21),(3,40,31),(14,152,21),(4,66,102),(12,128,73),(16,100,161),(11,192,242),(5,256,34),(6,178,226),(7,151,85),(8,71,2),(17,33,96),(18,12,79),(9,220,15),(10,67,113),(13,108,208),(15,94,158),(19,99,129),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,62,46),(14,11,83),(4,30,91),(12,211,150),(16,17,87),(11,176,243),(5,87,159),(6,215,29),(7,183,128),(8,143,84),(17,92,147),(18,158,210),(9,255,69),(10,28,93),(13,133,225),(15,20,124),(19,192,222),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,13,38),(14,131,55),(4,83,155),(12,200,146),(16,148,201),(11,76,150),(5,67,162),(6,119,205),(7,65,10),(8,83,30),(17,38,111),(18,13,83),(9,58,150),(10,110,213),(13,15,122),(15,175,58),(19,13,41),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,76,68),(14,20,159),(4,100,205),(12,194,149),(16,212,38),(11,183,28),(5,242,112),(6,241,121),(7,24,236),(8,194,154),(17,44,127),(18,15,87),(9,171,51),(10,198,60),(13,128,232),(15,212,150),(19,16,45),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,34,25),(14,133,117),(4,67,182),(12,202,161),(16,173,244),(11,154,2),(5,168,48),(6,208,103),(7,119,79),(8,124,92),(17,103,171),(18,166,222),(9,223,124),(10,179,64),(13,80,198),(15,90,53),(19,195,228),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,1,38),(14,162,158),(4,114,37),(12,113,88),(16,78,155),(11,21,147),(5,246,151),(6,42,210),(7,35,4),(8,161,137),(17,48,129),(18,17,91),(9,54,212),(10,39,209),(13,177,23),(15,196,187),(19,105,141),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,64,17),(14,80,81),(4,115,44),(12,186,153),(16,47,127),(11,43,169),(5,141,49),(6,110,25),(7,239,207),(8,63,36),(17,49,133),(18,18,92),(9,29,199),(10,8,186),(13,230,86),(15,243,246),(19,18,47),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,45,38),(14,94,107),(4,201,141),(12,137,117),(16,115,183),(11,72,199),(5,131,33),(6,82,8),(7,84,54),(8,87,62),(17,206,30),(18,181,248),(9,108,28),(10,181,96),(13,203,59),(15,43,63),(19,125,163),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,51,46),(14,144,9),(4,132,95),(12,179,159),(16,131,196),(11,161,52),(5,37,258),(6,237,186),(7,197,182),(8,170,158),(17,57,142),(18,21,101),(9,146,102),(10,77,38),(13,73,204),(15,23,88),(19,22,55),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,32,53),(14,67,119),(4,51,19),(12,23,14),(16,74,160),(11,101,246),(5,90,42),(6,151,122),(7,161,152),(8,74,64),(17,161,243),(18,202,37),(9,184,149),(10,14,238),(13,246,114),(15,75,149),(19,232,15),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,15),(3,36,74),(14,30,116),(4,148,144),(12,170,168),(16,194,31),(11,14,186),(5,224,219),(6,105,98),(7,160,159),(8,45,43),(17,66,146),(18,24,112),(9,5,254),(10,159,156),(13,189,56),(15,57,180),(19,26,60),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,19,17),(14,41,130),(4,23,26),(12,126,127),(16,9,102),(11,40,212),(5,201,204),(6,78,81),(7,1,2),(8,65,67),(17,220,46),(18,183,7),(9,77,81),(10,63,68),(13,162,25),(15,119,250),(19,128,172),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,1,38),(14,56,158),(4,114,124),(12,85,88),(16,81,168),(11,70,240),(5,189,196),(6,48,62),(7,102,106),(8,94,96),(17,128,205),(18,81,173),(9,151,163),(10,240,248),(13,127,249),(15,169,65),(19,226,14),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,56,53),(14,161,90),(4,200,7),(12,133,140),(16,213,54),(11,4,194),(5,134,149),(6,43,67),(7,97,103),(8,244,1),(17,19,114),(18,66,150),(9,132,154),(10,52,72),(13,112,242),(15,249,151),(19,40,91),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,39,46),(14,172,114),(4,158,181),(12,99,104),(16,55,147),(11,118,47),(5,231,251),(6,163,193),(7,168,178),(8,16,26),(17,72,157),(18,25,121),(9,143,167),(10,4,36),(13,228,102),(15,40,214),(19,111,157),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,24,25),(14,89,40),(4,161,191),(12,162,177),(16,23,116),(11,132,74),(5,133,165),(6,231,11),(7,125,138),(8,155,165),(17,74,159),(18,26,123),(9,121,153),(10,236,12),(13,31,175),(15,93,19),(19,28,70),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,21),(3,7,31),(14,13,148),(4,84,119),(12,11,25),(16,222,65),(11,77,3),(5,175,212),(6,146,187),(7,93,105),(8,59,70),(17,174,5),(18,209,48),(9,158,197),(10,167,212),(13,209,78),(15,144,84),(19,238,27),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,67,53),(14,27,171),(4,166,1),(12,192,207),(16,43,138),(11,97,35),(5,144,200),(6,128,168),(7,176,194),(8,80,97),(17,77,164),(18,117,198),(9,232,26),(10,71,123),(13,179,53),(15,207,152),(19,83,130),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,21),(3,63,31),(14,31,174),(4,3,45),(12,180,198),(16,250,95),(11,182,129),(5,182,230),(6,87,141),(7,195,216),(8,86,100),(17,24,122),(18,225,73),(9,110,160),(10,253,49),(13,142,16),(15,219,163),(19,168,206),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,21),(3,18,31),(14,169,48),(4,56,27),(12,169,92),(16,73,203),(11,63,237),(5,194,160),(6,247,216),(7,166,78),(8,82,236),(17,247,134),(18,232,128),(9,135,107),(10,218,188),(13,75,33),(15,17,96),(19,2,76),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,76,68),(14,88,159),(4,100,81),(12,10,149),(16,252,146),(11,168,104),(5,118,92),(6,20,253),(7,145,47),(8,231,139),(17,198,88),(18,103,240),(9,237,210),(10,98,78),(13,105,63),(15,72,164),(19,257,68),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,21),(3,40,31),(14,118,21),(4,66,62),(12,141,73),(16,140,19),(11,211,156),(5,80,71),(6,220,218),(7,80,241),(8,29,186),(17,251,141),(18,165,40),(9,134,128),(10,193,185),(13,44,253),(15,190,50),(19,203,20),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,23,38),(14,39,128),(4,190,192),(12,214,136),(16,90,217),(11,152,99),(5,124,125),(6,142,144),(7,38,205),(8,166,93),(17,104,242),(18,85,224),(9,175,176),(10,114,117),(13,221,180),(15,244,121),(19,164,231),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,5,60),(14,52,151),(4,72,78),(12,160,100),(16,158,39),(11,172,124),(5,103,110),(6,117,130),(7,133,46),(8,192,114),(17,252,144),(18,236,135),(9,246,3),(10,31,40),(13,192,152),(15,44,189),(19,6,79),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,65,4),(14,64,173),(4,154,167),(12,120,49),(16,209,108),(11,200,151),(5,81,101),(6,88,106),(7,225,148),(8,218,142),(17,149,42),(18,141,27),(9,66,86),(10,203,222),(13,167,116),(15,109,259),(19,110,183),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,69,25),(14,24,168),(4,42,87),(12,44,212),(16,96,230),(11,122,94),(5,208,252),(6,38,89),(7,224,157),(8,182,120),(17,51,204),(18,201,99),(9,140,187),(10,81,131),(13,93,57),(15,89,27),(19,159,229),(20,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [319315, 320995, 326350, 330130, 330445, 332020, 333805, 333910, 336325, 341470, 345250, 350920, 357115, 360370, 362575, 367930, 369715, 369820, 379270, 381160, 383050, 385465, 392500, 392815, 494560, 494875, 500230, 500545, 502015, 508315, 513460, 515875, 532255, 534565, 534775, 538345, 539815, 539920, 541810, 549265]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,27,60),(14,140,126),(4,9,69),(12,52,224),(16,46,186),(11,91,73),(5,138,206),(6,9,77),(7,61,246),(8,116,57),(17,118,257),(18,89,234),(9,191,8),(10,65,136),(13,50,17),(15,217,192),(19,78,154),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,12,53),(14,156,142),(4,176,32),(12,12,185),(16,137,26),(11,195,175),(5,244,40),(6,131,199),(7,143,89),(8,135,78),(17,163,56),(18,62,200),(9,201,21),(10,21,91),(13,174,140),(15,14,254),(19,142,217),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,15),(3,36,74),(14,101,116),(4,148,17),(12,220,168),(16,227,139),(11,254,251),(5,98,198),(6,138,238),(7,25,229),(8,76,28),(17,217,126),(18,113,4),(9,73,166),(10,66,171),(13,173,145),(15,179,195),(19,4,82),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,1,38),(14,127,158),(4,114,203),(12,125,88),(16,117,8),(11,51,59),(5,53,185),(6,84,198),(7,212,165),(8,123,77),(17,15,169),(18,171,67),(9,213,78),(10,157,11),(13,104,77),(15,33,76),(19,211,34),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,75,4),(14,38,68),(4,194,82),(12,7,191),(16,202,112),(11,55,64),(5,142,255),(6,252,111),(7,111,57),(8,5,208),(17,168,69),(18,64,208),(9,60,177),(10,89,216),(13,10,245),(15,42,92),(19,147,221),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,61,60),(14,134,176),(4,198,92),(12,84,40),(16,177,82),(11,79,88),(5,27,170),(6,55,177),(7,55,13),(8,150,102),(17,170,73),(18,65,211),(9,36,159),(10,58,195),(13,71,52),(15,97,147),(19,49,134),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,43,68),(14,63,109),(4,120,14),(12,147,114),(16,136,32),(11,1,18),(5,83,218),(6,235,107),(7,18,228),(8,44,4),(17,21,175),(18,246,153),(9,80,203),(10,250,122),(13,244,224),(15,148,216),(19,12,93),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,42,4),(14,150,18),(4,77,179),(12,36,221),(16,242,154),(11,98,112),(5,16,154),(6,34,160),(7,149,115),(8,163,128),(17,70,227),(18,207,120),(9,115,238),(10,239,102),(13,43,22),(15,154,220),(19,166,243),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,19,17),(14,75,130),(4,162,73),(12,90,53),(16,142,35),(11,36,65),(5,236,116),(6,28,166),(7,142,110),(8,73,37),(17,224,132),(18,193,95),(9,93,229),(10,48,199),(13,35,12),(15,224,51),(19,236,50),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,13),(3,48,11),(14,22,104),(4,6,139),(12,80,45),(16,257,167),(11,184,218),(5,210,117),(6,180,91),(7,17,237),(8,13,232),(17,177,87),(18,69,215),(9,152,57),(10,137,43),(13,186,172),(15,130,240),(19,54,140),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,12,53),(14,49,142),(4,176,117),(12,208,185),(16,143,44),(11,230,13),(5,181,94),(6,134,51),(7,199,174),(8,60,34),(17,232,140),(18,119,19),(9,43,215),(10,226,141),(13,124,106),(15,245,127),(19,10,92),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,33,38),(14,82,28),(4,21,183),(12,74,51),(16,86,241),(11,46,105),(5,123,57),(6,50,258),(7,232,211),(8,127,109),(17,185,97),(18,70,223),(9,11,204),(10,220,162),(13,29,19),(15,160,82),(19,57,148),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,52,17),(14,36,7),(4,75,54),(12,31,21),(16,106,11),(11,34,110),(5,21,253),(6,254,223),(7,158,150),(8,79,69),(17,139,45),(18,97,11),(9,138,114),(10,107,79),(13,220,217),(15,99,54),(19,86,174),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,21,68),(14,147,129),(4,38,24),(12,67,59),(16,165,77),(11,163,234),(5,18,3),(6,176,162),(7,191,186),(8,242,238),(17,187,109),(18,72,227),(9,125,112),(10,34,18),(13,139,136),(15,198,176),(19,59,149),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,0,53),(14,71,66),(4,0,204),(12,121,119),(16,70,231),(11,188,11),(5,89,84),(6,64,54),(7,170,169),(8,148,146),(17,244,153),(18,126,34),(9,38,34),(10,143,134),(13,9,7),(15,7,256),(19,103,189),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,15),(3,26,74),(14,19,37),(4,173,189),(12,106,110),(16,171,94),(11,248,95),(5,214,232),(6,74,93),(7,63,70),(8,88,95),(17,43,213),(18,178,84),(9,165,181),(10,201,217),(13,8,14),(15,173,203),(19,220,44),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,9,4),(14,122,146),(4,98,118),(12,167,178),(16,129,41),(11,191,29),(5,247,9),(6,251,19),(7,23,32),(8,234,241),(17,145,65),(18,102,20),(9,202,225),(10,121,154),(13,191,194),(15,227,9),(19,179,5),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,8,17),(14,33,60),(4,58,76),(12,57,68),(16,233,163),(11,15,121),(5,195,223),(6,45,73),(7,155,162),(8,108,118),(17,196,125),(18,75,237),(9,234,9),(10,100,126),(13,239,243),(15,231,18),(19,63,156),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,73,46),(14,92,163),(4,74,127),(12,50,75),(16,63,235),(11,135,253),(5,105,174),(6,171,240),(7,122,139),(8,224,245),(17,203,130),(18,77,247),(9,97,162),(10,187,245),(13,92,99),(15,11,114),(19,69,162),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,55,68),(14,108,4),(4,156,8),(12,5,28),(16,135,53),(11,160,23),(5,82,156),(6,147,219),(7,206,234),(8,247,22),(17,107,29),(18,218,151),(9,168,240),(10,85,169),(13,62,70),(15,71,181),(19,178,3),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,13),(3,35,11),(14,121,25),(4,36,106),(12,184,209),(16,188,125),(11,180,61),(5,58,143),(6,129,201),(7,44,81),(8,21,51),(17,255,183),(18,130,46),(9,241,71),(10,3,83),(13,28,39),(15,126,251),(19,19,109),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,14,25),(14,46,137),(4,126,197),(12,13,38),(16,88,2),(11,127,259),(5,5,107),(6,123,206),(7,41,74),(8,167,206),(17,152,89),(18,107,32),(9,221,59),(10,73,172),(13,18,34),(15,205,83),(19,97,187),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,23,38),(14,3,128),(4,55,151),(12,176,215),(16,18,195),(11,38,196),(5,237,95),(6,248,112),(7,16,49),(8,136,169),(17,4,189),(18,132,55),(9,105,218),(10,75,206),(13,137,166),(15,159,91),(19,24,118),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,20,4),(14,93,44),(4,138,25),(12,58,97),(16,119,45),(11,44,201),(5,43,187),(6,154,22),(7,154,192),(8,17,58),(17,162,94),(18,23,199),(9,195,65),(10,24,144),(13,40,67),(15,167,100),(19,208,39),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,52,17),(14,141,7),(4,145,174),(12,152,101),(16,50,24),(11,258,143),(5,8,44),(6,118,153),(7,1,181),(8,138,67),(17,184,158),(18,249,220),(9,6,44),(10,221,254),(13,38,138),(15,223,26),(19,198,51),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,50,60),(14,58,100),(4,18,57),(12,39,205),(16,151,128),(11,5,148),(5,100,140),(6,24,65),(7,147,77),(8,19,195),(17,82,54),(18,155,133),(9,104,144),(10,161,205),(13,214,42),(15,233,36),(19,131,250),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,75,4),(14,2,68),(4,194,39),(12,20,191),(16,246,221),(11,81,220),(5,225,17),(6,36,99),(7,29,219),(8,211,147),(17,138,123),(18,196,184),(9,222,33),(10,214,17),(13,213,48),(15,141,236),(19,253,116),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,73,46),(14,92,163),(4,74,127),(12,124,75),(16,97,71),(11,85,225),(5,28,111),(6,200,16),(7,168,118),(8,89,26),(17,35,13),(18,96,82),(9,67,133),(10,155,224),(13,121,219),(15,153,252),(19,185,38),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,13),(3,59,11),(14,106,178),(4,116,169),(12,93,37),(16,192,175),(11,7,166),(5,254,72),(6,209,26),(7,242,180),(8,103,46),(17,239,219),(18,136,118),(9,12,85),(10,139,219),(13,129,222),(15,199,46),(19,204,65),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,75,4),(14,145,68),(4,128,206),(12,154,116),(16,84,64),(11,92,252),(5,113,213),(6,207,47),(7,48,248),(8,172,129),(17,245,226),(18,137,124),(9,172,17),(10,19,115),(13,107,216),(15,136,25),(19,126,245),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,15),(3,26,74),(14,86,37),(4,173,70),(12,145,110),(16,198,184),(11,232,162),(5,88,215),(6,109,230),(7,175,136),(8,119,75),(17,194,182),(18,251,235),(9,230,96),(10,104,231),(13,250,101),(15,34,218),(19,202,64),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,13),(3,3,11),(14,17,154),(4,60,159),(12,204,158),(16,99,79),(11,179,113),(5,24,178),(6,104,234),(7,167,132),(8,25,235),(17,101,85),(18,233,219),(9,207,89),(10,189,53),(13,241,95),(15,117,47),(19,25,146),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,1,38),(14,127,158),(4,40,203),(12,29,9),(16,240,236),(11,125,96),(5,229,171),(6,44,249),(7,223,202),(8,223,209),(17,155,148),(18,38,33),(9,170,117),(10,20,225),(13,163,11),(15,107,143),(19,52,188),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,57,38),(14,136,1),(4,168,135),(12,197,181),(16,14,5),(11,233,209),(5,234,190),(6,243,195),(7,92,71),(8,7,237),(17,2,254),(18,59,52),(9,123,74),(10,109,57),(13,88,212),(15,172,229),(19,246,114),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,55,68),(14,138,4),(4,90,52),(12,190,174),(16,247,238),(11,157,130),(5,115,61),(6,96,49),(7,101,86),(8,8,240),(17,117,108),(18,241,230),(9,183,139),(10,69,29),(13,202,65),(15,183,237),(19,30,153),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,20,4),(14,166,44),(4,138,113),(12,105,97),(16,157,152),(11,22,6),(5,197,164),(6,188,157),(7,20,11),(8,53,40),(17,63,52),(18,109,105),(9,13,233),(10,200,165),(13,26,158),(15,29,120),(19,194,56),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,6,46),(14,175,62),(4,178,157),(12,71,61),(16,256,251),(11,214,205),(5,147,132),(6,196,172),(7,100,90),(8,66,61),(17,7,3),(18,144,142),(9,205,185),(10,190,158),(13,32,168),(15,77,166),(19,214,85),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,5,60),(14,84,151),(4,140,121),(12,175,164),(16,126,122),(11,48,30),(5,91,65),(6,256,232),(7,222,213),(8,190,179),(17,64,59),(18,110,106),(9,242,214),(10,166,135),(13,87,218),(15,85,171),(19,106,235),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,65,4),(14,99,173),(4,16,4),(12,129,123),(16,181,179),(11,75,66),(5,75,45),(6,229,211),(7,67,60),(8,217,214),(17,215,212),(18,3,1),(9,62,49),(10,70,54),(13,58,188),(15,138,242),(19,209,81),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,15),(3,71,74),(14,61,164),(4,195,209),(12,63,70),(16,83,89),(11,82,89),(5,50,76),(6,68,83),(7,51,59),(8,175,184),(17,16,20),(18,145,149),(9,72,88),(10,255,15),(13,143,5),(15,118,6),(19,218,90),(20,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [555565, 557245, 560710, 568165, 568270, 570055, 571945, 579505, 581500, 583915, 587170, 588955, 594730, 692905, 698995, 704245, 708445, 711910, 714325, 716215, 723250, 727345, 728920, 730810, 733225, 736795, 738370, 747715, 749710, 752125, 754015, 755695, 757270, 761050, 764830, 770395, 776170, 778060, 779950, 782365]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,10,68),(14,102,57),(4,207,33),(12,130,142),(16,210,215),(11,153,173),(5,179,216),(6,66,108),(7,121,126),(8,11,24),(17,22,28),(18,148,159),(9,228,19),(10,130,180),(13,126,252),(15,49,239),(19,133,7),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,72,60),(14,115,72),(4,165,208),(12,95,107),(16,52,57),(11,255,25),(5,259,52),(6,181,236),(7,193,209),(8,32,49),(17,76,78),(18,116,125),(9,236,32),(10,82,128),(13,238,120),(15,106,45),(19,197,73),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,37,60),(14,47,23),(4,50,104),(12,118,135),(16,93,101),(11,42,86),(5,145,217),(6,221,30),(7,240,9),(8,196,219),(17,231,237),(18,10,16),(9,35,99),(10,227,32),(13,4,160),(15,211,177),(19,213,88),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,44,53),(14,6,16),(4,20,99),(12,47,81),(16,232,245),(11,53,108),(5,135,233),(6,60,155),(7,230,8),(8,159,193),(17,32,40),(18,156,169),(9,42,136),(10,150,242),(13,94,236),(15,185,197),(19,223,102),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,43,68),(14,96,109),(4,184,61),(12,151,187),(16,104,113),(11,136,190),(5,77,180),(6,126,212),(7,117,141),(8,42,72),(17,84,95),(18,122,134),(9,75,169),(10,124,228),(13,155,36),(15,186,204),(19,119,251),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,15),(3,26,74),(14,19,37),(4,110,189),(12,3,35),(16,49,62),(11,80,131),(5,120,226),(6,37,140),(7,73,112),(8,183,221),(17,186,195),(18,47,63),(9,120,211),(10,55,168),(13,64,211),(15,238,10),(19,67,200),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,8,17),(14,33,60),(4,193,76),(12,183,216),(16,120,134),(11,100,158),(5,97,209),(6,14,127),(7,164,196),(8,213,246),(17,90,102),(18,195,206),(9,189,46),(10,234,80),(13,30,184),(15,39,80),(19,176,43),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,14,25),(14,78,137),(4,126,29),(12,222,38),(16,133,149),(11,189,8),(5,15,176),(6,158,46),(7,34,83),(8,56,99),(17,188,207),(18,50,71),(9,226,122),(10,132,22),(13,176,66),(15,21,110),(19,72,205),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,72,60),(14,5,72),(4,165,85),(12,64,107),(16,58,76),(11,39,128),(5,205,102),(6,189,86),(7,3,53),(8,203,6),(17,143,156),(18,177,186),(9,82,231),(10,30,183),(13,196,91),(15,79,182),(19,61,199),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,5),(2,16,15),(3,49,74),(14,113,10),(4,49,175),(12,115,155),(16,191,208),(11,238,83),(5,152,47),(6,182,92),(7,247,45),(8,107,156),(17,41,62),(18,163,179),(9,61,217),(10,97,7),(13,187,76),(15,155,15),(19,139,23),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,16,46),(14,43,132),(4,10,153),(12,144,203),(16,255,21),(11,114,208),(5,146,66),(6,114,33),(7,33,98),(8,23,81),(17,99,121),(18,127,140),(9,50,216),(10,23,202),(13,100,255),(15,255,133),(19,122,258),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,0,53),(14,143,66),(4,142,80),(12,218,43),(16,197,220),(11,49,149),(5,193,121),(6,31,213),(7,243,52),(8,164,229),(17,197,218),(18,54,78),(9,92,18),(10,215,133),(13,13,182),(15,52,201),(19,75,210),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,22,53),(14,91,42),(4,149,111),(12,188,22),(16,10,36),(11,206,67),(5,79,20),(6,10,217),(7,153,220),(8,115,173),(17,202,225),(18,216,245),(9,91,37),(10,191,129),(13,237,149),(15,228,157),(19,17,160),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,12,53),(14,120,142),(4,112,199),(12,148,111),(16,48,123),(11,33,126),(5,220,62),(6,132,239),(7,82,28),(8,189,149),(17,14,91),(18,80,146),(9,64,173),(10,1,106),(13,161,130),(15,174,213),(19,100,1),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,30,17),(14,160,34),(4,202,109),(12,4,195),(16,199,22),(11,197,41),(5,191,55),(6,18,149),(7,129,94),(8,20,228),(17,173,246),(18,147,214),(9,161,39),(10,177,51),(13,24,1),(15,112,184),(19,227,136),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,58,25),(14,14,87),(4,5,134),(12,102,77),(16,187,6),(11,171,31),(5,108,257),(6,227,133),(7,135,107),(8,85,54),(17,176,250),(18,226,51),(9,251,155),(10,244,147),(13,226,215),(15,13,122),(19,201,113),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,16,46),(14,43,132),(4,10,153),(12,223,203),(16,30,110),(11,58,177),(5,93,2),(6,143,57),(7,96,64),(8,132,106),(17,179,253),(18,152,217),(9,20,190),(10,249,170),(13,135,118),(15,137,22),(19,233,144),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,62,46),(14,157,83),(4,103,47),(12,27,6),(16,67,150),(11,102,227),(5,238,167),(6,175,113),(7,134,120),(8,55,31),(17,80,154),(18,44,131),(9,70,4),(10,127,59),(13,170,157),(15,248,145),(19,252,165),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,37,60),(14,79,23),(4,185,143),(12,82,66),(16,200,33),(11,37,178),(5,188,128),(6,170,124),(7,127,116),(8,207,181),(17,235,58),(18,29,111),(9,52,247),(10,210,149),(13,159,146),(15,68,234),(19,66,237),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,20,4),(14,93,44),(4,71,25),(12,34,18),(16,20,105),(11,68,207),(5,161,114),(6,145,97),(7,218,200),(8,230,216),(17,136,210),(18,185,6),(9,126,76),(10,112,62),(13,123,111),(15,125,48),(19,175,84),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,30,17),(14,53,34),(4,202,186),(12,201,195),(16,205,42),(11,231,139),(5,126,106),(6,21,2),(7,187,179),(8,185,178),(17,241,68),(18,197,30),(9,2,235),(10,116,94),(13,235,233),(15,87,55),(19,101,11),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,69,25),(14,170,168),(4,42,41),(12,213,212),(16,182,16),(11,24,203),(5,177,172),(6,136,135),(7,15,14),(8,117,112),(17,190,23),(18,161,228),(9,244,243),(10,142,138),(13,84,83),(15,210,208),(19,239,150),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,54,4),(14,85,95),(4,46,53),(12,62,65),(16,164,237),(11,50,219),(5,60,70),(6,197,203),(7,214,217),(8,10,12),(17,192,26),(18,162,231),(9,219,224),(10,108,111),(13,153,154),(15,257,8),(19,151,62),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,34,25),(14,103,117),(4,136,146),(12,15,17),(16,216,56),(11,78,247),(5,32,54),(6,169,183),(7,56,62),(8,35,38),(17,98,180),(18,53,139),(9,41,55),(10,26,37),(13,115,119),(15,62,78),(19,256,173),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,13,38),(14,29,55),(4,11,31),(12,72,79),(16,114,190),(11,12,204),(5,249,10),(6,165,190),(7,43,58),(8,180,191),(17,248,81),(18,35,129),(9,23,47),(10,92,118),(13,103,109),(15,134,165),(19,74,248),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,56,53),(14,54,90),(4,64,93),(12,206,217),(16,4,103),(11,144,87),(5,78,119),(6,5,40),(7,227,238),(8,233,243),(17,199,34),(18,164,242),(9,109,145),(10,223,252),(13,195,201),(15,241,41),(19,242,158),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,21),(3,40,31),(14,152,21),(4,66,102),(12,54,73),(16,228,72),(11,164,109),(5,240,12),(6,69,116),(7,172,190),(8,126,141),(17,200,36),(18,165,244),(9,84,128),(10,193,235),(13,248,253),(15,31,108),(19,155,71),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,28,46),(14,125,35),(4,123,188),(12,156,189),(16,189,37),(11,193,155),(5,199,19),(6,139,222),(7,7,37),(8,113,144),(17,151,249),(18,188,31),(9,164,245),(10,25,103),(13,41,60),(15,70,194),(19,8,186),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,9,4),(14,50,146),(4,163,34),(12,1,30),(16,132,211),(11,45,9),(5,129,221),(6,164,3),(7,233,12),(8,15,47),(17,115,201),(18,58,160),(9,16,111),(10,174,10),(13,68,85),(15,128,16),(19,259,181),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,64,17),(14,155,81),(4,43,131),(12,55,89),(16,7,111),(11,244,216),(5,69,183),(6,159,12),(7,226,5),(8,162,202),(17,1,106),(18,39,138),(9,248,98),(10,246,86),(13,61,72),(15,206,105),(19,77,255),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,45,38),(14,167,107),(4,133,12),(12,8,41),(16,80,174),(11,10,241),(5,39,169),(6,137,250),(7,68,109),(8,188,227),(17,160,256),(18,191,36),(9,68,180),(10,160,13),(13,27,46),(15,2,168),(19,182,104),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,21),(3,29,31),(14,177,123),(4,94,187),(12,196,2),(16,169,3),(11,120,103),(5,148,4),(6,257,125),(7,151,188),(8,215,2),(17,209,50),(18,167,252),(9,79,193),(10,105,230),(13,151,171),(15,56,232),(19,247,169),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,13),(3,15,11),(14,98,51),(4,96,196),(12,42,83),(16,144,229),(11,138,123),(5,35,184),(6,61,185),(7,108,144),(8,105,151),(17,211,55),(18,168,253),(9,53,179),(10,74,208),(13,210,227),(15,111,32),(19,161,80),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,5),(2,0,7),(3,56,53),(14,124,90),(4,64,171),(12,172,217),(16,13,121),(11,181,174),(5,6,153),(6,15,150),(7,36,88),(8,153,197),(17,11,120),(18,204,61),(9,198,90),(10,163,42),(13,150,178),(15,221,178),(19,107,32),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,19,17),(14,149,130),(4,23,152),(12,87,127),(16,156,248),(11,226,229),(5,241,136),(6,214,120),(7,221,22),(8,198,248),(17,67,167),(18,5,114),(9,94,249),(10,241,140),(13,81,110),(15,81,64),(19,48,241),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,43,68),(14,96,109),(4,120,61),(12,60,114),(16,226,85),(11,210,223),(5,245,163),(6,80,4),(7,124,171),(8,145,201),(17,223,75),(18,246,93),(9,27,203),(10,250,182),(13,200,224),(15,253,12),(19,219,145),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,66,68),(14,45,77),(4,129,89),(12,32,94),(16,40,153),(11,116,142),(5,130,73),(6,53,7),(7,24,99),(8,91,154),(17,229,79),(18,174,14),(9,25,227),(10,229,178),(13,169,199),(15,170,222),(19,167,87),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,5),(2,12,13),(3,48,11),(14,59,104),(4,6,177),(12,210,45),(16,109,206),(11,133,167),(5,109,56),(6,32,244),(7,123,185),(8,110,171),(17,131,236),(18,69,180),(9,101,57),(10,137,90),(13,134,172),(15,230,35),(19,9,193),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,5),(2,6,21),(3,29,31),(14,69,123),(4,94,68),(12,157,2),(16,172,27),(11,159,198),(5,85,38),(6,6,225),(7,208,31),(8,134,210),(17,27,137),(18,212,76),(9,174,141),(10,50,16),(13,97,141),(15,28,115),(19,115,37),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,6,46),(14,175,62),(4,178,157),(12,219,61),(16,60,170),(11,107,146),(5,23,1),(6,259,233),(7,201,26),(8,41,111),(17,181,37),(18,194,56),(9,156,131),(10,120,95),(13,90,132),(15,113,200),(19,190,120),(20,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [785620, 787405, 789295, 793495, 889570, 891460, 891775, 893350, 897445, 905215]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,52,17),(14,111,7),(4,145,137),(12,26,101),(16,124,224),(11,224,17),(5,22,14),(6,179,167),(7,239,69),(8,205,36),(17,234,93),(18,175,22),(9,142,130),(10,44,35),(13,2,49),(15,209,66),(19,170,96),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,34,25),(14,32,117),(4,67,65),(12,98,161),(16,66,176),(11,165,217),(5,74,68),(6,101,95),(7,198,30),(8,101,176),(17,86,193),(18,94,205),(9,182,178),(10,237,232),(13,185,223),(15,4,129),(19,124,42),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,5),(2,2,19),(3,16,46),(14,43,132),(4,150,153),(12,46,122),(16,141,243),(11,185,245),(5,41,51),(6,75,79),(7,39,130),(8,125,212),(17,238,100),(18,250,115),(9,1,7),(10,146,152),(13,156,197),(15,67,202),(19,224,152),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,55,68),(14,70,4),(4,156,172),(12,165,28),(16,218,92),(11,71,137),(5,26,59),(6,246,13),(7,245,95),(8,168,18),(17,240,105),(18,176,28),(9,22,45),(10,153,173),(13,55,98),(15,193,103),(19,254,184),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,5),(2,10,1),(3,64,17),(14,80,81),(4,115,44),(12,186,153),(16,207,127),(11,213,249),(5,46,235),(6,23,194),(7,72,40),(8,226,200),(17,49,208),(18,187,92),(9,119,30),(10,87,9),(13,147,251),(15,73,74),(19,191,143),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,5),(2,4,9),(3,45,38),(14,94,107),(4,201,141),(12,137,117),(16,25,183),(11,235,20),(5,25,227),(6,255,174),(7,163,140),(8,3,225),(17,206,119),(18,86,248),(9,188,116),(10,5,194),(13,113,229),(15,132,142),(19,36,249),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,5),(2,14,3),(3,42,4),(14,8,18),(4,77,15),(12,19,221),(16,130,29),(11,239,27),(5,127,30),(6,161,90),(7,50,27),(8,130,104),(17,110,9),(18,238,154),(9,31,206),(10,211,125),(13,20,144),(15,139,156),(19,225,180),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,5),(2,20,17),(3,27,60),(14,110,126),(4,79,22),(12,96,78),(16,98,253),(11,257,57),(5,13,211),(6,228,156),(7,3,235),(8,27,6),(17,112,12),(18,239,157),(9,10,192),(10,176,101),(13,79,207),(15,191,215),(19,138,95),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,5),(2,18,5),(3,66,68),(14,45,77),(4,129,89),(12,108,94),(16,69,225),(11,60,117),(5,64,7),(6,85,35),(7,87,66),(8,199,174),(17,53,222),(18,189,100),(9,253,200),(10,204,148),(13,193,51),(15,61,116),(19,21,230),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,5),(2,8,11),(3,69,25),(14,97,168),(4,180,164),(12,139,134),(16,59,219),(11,69,141),(5,137,122),(6,94,72),(7,210,204),(8,48,39),(17,10,178),(18,221,143),(9,106,87),(10,61,47),(13,183,45),(15,38,140),(19,215,177),(20,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [906895, 910360, 912775, 914665, 916345, 919810, 920125, 921700, 924115, 925480, 925795, 927370, 929155, 931465, 931675, 936715, 936820, 938710, 940600, 946165, 948160, 950575, 954145, 955720, 957610, 957925, 963280, 966955, 968845, 973045, 974620, 985855, 987745, 988165, 1089910, 1091800, 1095580, 1097365, 1099255, 1108810, 1114795, 1118260, 1123930, 1124245, 1127605, 1135270, 1139050, 1144720, 1149025, 1150915, 1152595, 1156060, 1156375, 1157950, 1163515, 1163620, 1165405, 1167295, 1171495, 1174960, 1179265, 1180945, 1184305, 1186195, 1190395, 1288360, 1288675, 1290250, 1294030, 1297705, 1307260, 1316710, 1318600, 1321015, 1322380, 1322695, 1332145, 1333720, 1335610, 1343170, 1345060, 1347475, 1349365, 1352620, 1354510, 1354825, 1361965, 1363855, 1365745, 1369945, 1371520, 1373305, 1373410, 1375300, 1377715, 1379395, 1384645, 1384750, 1385065, 1388530, 1487125, 1492480, 1492795, 1494265, 1496155, 1496260, 1500565, 1502245, 1505710, 1511695]
set_option maxRecDepth 4096 in
private def list22DefB : List ℕ := [1515475, 1517050, 1519465, 1521145, 1524505, 1530595, 1532170, 1534060, 1541515, 1545925, 1547815, 1549495, 1552960, 1573750, 1577845, 1586980, 1685260, 1691245, 1692715, 1700695, 1704160, 1706575, 1708465, 1713610, 1715500, 1722955, 1723060, 1723375, 1725475, 1729045, 1730515, 1730620, 1732510, 1734400, 1739965, 1744375, 1746265, 1747945, 1751725, 1758865, 1758970, 1760755, 1762645, 1768420, 1770205, 1774615, 1776295, 1781545, 1781650, 1785430, 1881820, 1883710, 1884025, 1885600, 1889380, 1889695, 1891165, 1899145, 1906915, 1908595, 1919620, 1921405, 1921825, 1923715, 1927495, 1928965, 1929070, 1946395, 1949860, 1955530, 1957420, 1961095, 1965295, 1968655, 1970650, 1978105, 1980100, 1980415, 1984195, 2082055, 2084050, 2087830, 2091610, 2093395, 2097595, 2103475, 2114815, 2118070, 2119855, 2119960, 2120275, 2122165, 2125945, 2127415, 2127520, 2129410, 2136865, 2136970, 2138860, 2143165, 2144845, 2150200, 2155765, 2155870, 2159545, 2169100, 2171515, 2174770, 2178550, 2182645]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [97660, 97975, 103330, 126010, 133570, 135355, 135460, 135775, 141445, 144910, 152365, 154360, 164125, 171265, 175045, 194050, 197830, 294220, 296110, 309865, 317425, 324775, 328765, 336115, 339895, 343360, 362260, 364150, 381055, 388720, 392395, 396280, 396595, 492670, 503905, 509995, 517765, 519445, 522910, 523225, 524800, 528580, 528895, 553675, 558820, 579610, 585595, 590950, 591265, 595045, 691120, 693325, 694900, 717895, 721360, 731125, 733015, 747820, 759475, 768505, 784045, 789400, 891355, 897130, 929260, 929575, 952465, 965170, 978400, 980815, 982495, 984070, 991630, 991945, 1088020, 1089805, 1090225, 1099360, 1101145, 1103665, 1120150, 1122565, 1127710, 1133695, 1137160, 1144615, 1146610, 1154170, 1161730, 1173070, 1174855, 1176850, 1182520, 1186300, 1286470, 1295815, 1297810, 1299595, 1302115, 1324270, 1326055, 1326475, 1328365, 1333615, 1356400, 1362070, 1388845, 1508125, 1520830, 1522720, 1524925, 1535950, 1543510, 1551070, 1554850, 1558630, 1560415, 1560520, 1568395, 1569970, 1571860, 1583200, 1583515, 1587295, 1690930, 1694605, 1696495, 1699015, 1719280, 1719595, 1721170, 1725265, 1740070, 1751410, 1753300, 1757080, 1770310, 1772200, 1777870, 1779655, 1781965, 1785745, 1883605, 1897465, 1905025, 1912375, 1916365, 1917730, 1918045, 1932850, 1950175, 1957315, 1959205, 1966870, 1968760, 1973065, 1979995, 2082160, 2088145, 2110510, 2116495, 2122375, 2148310, 2153980, 2167210, 2176555, 2178865, 2182330]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [108895, 118975, 126325, 127900, 137665, 142915, 146800, 158665, 165700, 169480, 179245, 182605, 198145, 296425, 302095, 305560, 311545, 324460, 334225, 341365, 350815, 352810, 355225, 358795, 371605, 373495, 377695, 387145, 390505, 494455, 496450, 504010, 505795, 527215, 530470, 532360, 532675, 543700, 549370, 551260, 561025, 562600, 566380, 576145, 577720, 590845, 693010, 698680, 700465, 702355, 702460, 706765, 721675, 725665, 727030, 730705, 738265, 740260, 742150, 759160, 766615, 766720, 774595, 777955, 789715, 793180, 898915, 900805, 900910, 902695, 935245, 946270, 959500, 965065, 976405, 976510, 987850, 1095895, 1105345, 1111225, 1113115, 1118575, 1125820, 1128025, 1129915, 1130125, 1135165, 1186615, 1190080, 1288255, 1294345, 1303795, 1309675, 1311565, 1313245, 1317025, 1326160, 1328575, 1337500, 1343065, 1351045, 1360180, 1380970, 1382755, 1484920, 1486705, 1486810, 1488700, 1498045, 1510015, 1515160, 1524610, 1526815, 1527025, 1532065, 1541620, 1553275, 1562305, 1564195, 1571755, 1576165, 1579420, 1581205, 1583095, 1683370, 1685155, 1685575, 1687150, 1694710, 1710145, 1713925, 1717915, 1741960, 1749520, 1766845, 1893055, 1893160, 1894945, 1902610, 1912060, 1913950, 1921510, 1923925, 1930960, 1938415, 1938520, 1940410, 1942825, 1944715, 1947970, 1951750, 1974745, 1976320, 1983880, 2080270, 2082475, 2089615, 2091505, 2095915, 2101060, 2105365, 2107045, 2110825, 2112400, 2116180, 2131300, 2141275, 2146420, 2148625, 2157655, 2163745, 2165320, 2167105, 2173195, 2178445]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([95770, 97555, 97660, 97975, 99550, 103330, 103645, 105115, 107005, 107110, 108895, 111415, 113095, 116560, 118975, 120865, 122545, 126010, 126325, 127900, 130315, 131680, 131995, 133570, 135355, 135460, 135775, 137665, 137875, 141445, 142915, 143020, 144910, 146800, 152365, 152470, 154360, 156775, 158665, 160345, 161920, 163810, 164125, 165700, 169480, 171265, 171370, 173155, 175045, 179245, 180820, 182605, 182710, 184600, 187015, 188695, 190270, 192055, 193945, 194050, 194365, 197830, 198145] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list22DefB ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([95770, 97555, 97660, 97975, 99550, 103330, 103645, 105115, 107005, 107110, 108895, 111415, 113095, 116560, 118975, 120865, 122545, 126010, 126325, 127900, 130315, 131680, 131995, 133570, 135355, 135460, 135775, 137665, 137875, 141445, 142915, 143020, 144910, 146800, 152365, 152470, 154360, 156775, 158665, 160345, 161920, 163810, 164125, 165700, 169480, 171265, 171370, 173155, 175045, 179245, 180820, 182605, 182710, 184600, 187015, 188695, 190270, 192055, 193945, 194050, 194365, 197830, 198145] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list22DefB ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([906895, 910360, 912775, 914665, 916345, 919810, 920125, 921700, 924115, 925480, 925795, 927370, 929155, 931465, 931675, 936715, 936820, 938710, 940600, 946165, 948160, 950575, 954145, 955720, 957610, 957925, 963280, 966955, 968845, 973045, 974620, 985855, 987745, 988165, 1089910, 1091800, 1095580, 1097365, 1099255, 1108810, 1114795, 1118260, 1123930, 1124245, 1127605, 1135270, 1139050, 1144720, 1149025, 1150915, 1152595, 1156060, 1156375, 1157950, 1163515, 1163620, 1165405, 1167295, 1171495, 1174960, 1179265, 1180945, 1184305, 1186195, 1190395, 1288360, 1288675, 1290250, 1294030, 1297705, 1307260, 1316710, 1318600, 1321015, 1322380, 1322695, 1332145, 1333720, 1335610, 1343170, 1345060, 1347475, 1349365, 1352620, 1354510, 1354825, 1361965, 1363855, 1365745, 1369945, 1371520, 1373305, 1373410, 1375300, 1377715, 1379395, 1384645, 1384750, 1385065, 1388530, 1487125, 1492480, 1492795, 1494265, 1496155, 1496260, 1500565, 1502245, 1505710, 1511695] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([1515475, 1517050, 1519465, 1521145, 1524505, 1530595, 1532170, 1534060, 1541515, 1545925, 1547815, 1549495, 1552960, 1573750, 1577845, 1586980, 1685260, 1691245, 1692715, 1700695, 1704160, 1706575, 1708465, 1713610, 1715500, 1722955, 1723060, 1723375, 1725475, 1729045, 1730515, 1730620, 1732510, 1734400, 1739965, 1744375, 1746265, 1747945, 1751725, 1758865, 1758970, 1760755, 1762645, 1768420, 1770205, 1774615, 1776295, 1781545, 1781650, 1785430, 1881820, 1883710, 1884025, 1885600, 1889380, 1889695, 1891165, 1899145, 1906915, 1908595, 1919620, 1921405, 1921825, 1923715, 1927495, 1928965, 1929070, 1946395, 1949860, 1955530, 1957420, 1961095, 1965295, 1968655, 1970650, 1978105, 1980100, 1980415, 1984195, 2082055, 2084050, 2087830, 2091610, 2093395, 2097595, 2103475, 2114815, 2118070, 2119855, 2119960, 2120275, 2122165, 2125945, 2127415, 2127520, 2129410, 2136865, 2136970, 2138860, 2143165, 2144845, 2150200, 2155765, 2155870, 2159545, 2169100, 2171515, 2174770, 2178550, 2182645] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ r ∈ ([97660, 97975, 103330, 126010, 133570, 135355, 135460, 135775, 141445, 144910, 152365, 154360, 164125, 171265, 175045, 194050, 197830, 294220, 296110, 309865, 317425, 324775, 328765, 336115, 339895, 343360, 362260, 364150, 381055, 388720, 392395, 396280, 396595, 492670, 503905, 509995, 517765, 519445, 522910, 523225, 524800, 528580, 528895, 553675, 558820, 579610, 585595, 590950, 591265, 595045, 691120, 693325, 694900, 717895, 721360, 731125, 733015, 747820, 759475, 768505, 784045, 789400, 891355, 897130, 929260, 929575, 952465, 965170, 978400, 980815, 982495, 984070, 991630, 991945, 1088020, 1089805, 1090225, 1099360, 1101145, 1103665, 1120150, 1122565, 1127710, 1133695, 1137160, 1144615, 1146610, 1154170, 1161730, 1173070, 1174855, 1176850, 1182520, 1186300, 1286470, 1295815, 1297810, 1299595, 1302115, 1324270, 1326055, 1326475, 1328365, 1333615, 1356400, 1362070, 1388845, 1508125, 1520830, 1522720, 1524925, 1535950, 1543510, 1551070, 1554850, 1558630, 1560415, 1560520, 1568395, 1569970, 1571860, 1583200, 1583515, 1587295, 1690930, 1694605, 1696495, 1699015, 1719280, 1719595, 1721170, 1725265, 1740070, 1751410, 1753300, 1757080, 1770310, 1772200, 1777870, 1779655, 1781965, 1785745, 1883605, 1897465, 1905025, 1912375, 1916365, 1917730, 1918045, 1932850, 1950175, 1957315, 1959205, 1966870, 1968760, 1973065, 1979995, 2082160, 2088145, 2110510, 2116495, 2122375, 2148310, 2153980, 2167210, 2176555, 2178865, 2182330] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H4 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([108895, 118975, 126325, 127900, 137665, 142915, 146800, 158665, 165700, 169480, 179245, 182605, 198145, 296425, 302095, 305560, 311545, 324460, 334225, 341365, 350815, 352810, 355225, 358795, 371605, 373495, 377695, 387145, 390505, 494455, 496450, 504010, 505795, 527215, 530470, 532360, 532675, 543700, 549370, 551260, 561025, 562600, 566380, 576145, 577720, 590845, 693010, 698680, 700465, 702355, 702460, 706765, 721675, 725665, 727030, 730705, 738265, 740260, 742150, 759160, 766615, 766720, 774595, 777955, 789715, 793180, 898915, 900805, 900910, 902695, 935245, 946270, 959500, 965065, 976405, 976510, 987850, 1095895, 1105345, 1111225, 1113115, 1118575, 1125820, 1128025, 1129915, 1130125, 1135165, 1186615, 1190080, 1288255, 1294345, 1303795, 1309675, 1311565, 1313245, 1317025, 1326160, 1328575, 1337500, 1343065, 1351045, 1360180, 1380970, 1382755, 1484920, 1486705, 1486810, 1488700, 1498045, 1510015, 1515160, 1524610, 1526815, 1527025, 1532065, 1541620, 1553275, 1562305, 1564195, 1571755, 1576165, 1579420, 1581205, 1583095, 1683370, 1685155, 1685575, 1687150, 1694710, 1710145, 1713925, 1717915, 1741960, 1749520, 1766845, 1893055, 1893160, 1894945, 1902610, 1912060, 1913950, 1921510, 1923925, 1930960, 1938415, 1938520, 1940410, 1942825, 1944715, 1947970, 1951750, 1974745, 1976320, 1983880, 2080270, 2082475, 2089615, 2091505, 2095915, 2101060, 2105365, 2107045, 2110825, 2112400, 2116180, 2131300, 2141275, 2146420, 2148625, 2157655, 2163745, 2165320, 2167105, 2173195, 2178445] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 545)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 545)).choose k) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h22a h22b h23 hrem q hq
  have hq' : q % 198450 ∈ ([95770, 97555, 97660, 97975, 99550, 103330, 103645, 105115, 107005, 107110, 108895, 111415, 113095, 116560, 118975, 120865, 122545, 126010, 126325, 127900, 130315, 131680, 131995, 133570, 135355, 135460, 135775, 137665, 137875, 141445, 142915, 143020, 144910, 146800, 152365, 152470, 154360, 156775, 158665, 160345, 161920, 163810, 164125, 165700, 169480, 171265, 171370, 173155, 175045, 179245, 180820, 182605, 182710, 184600, 187015, 188695, 190270, 192055, 193945, 194050, 194365, 197830, 198145] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 545) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22a _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22b _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
