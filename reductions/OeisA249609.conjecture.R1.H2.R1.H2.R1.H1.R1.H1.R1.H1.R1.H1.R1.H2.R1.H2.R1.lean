import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 52 classes mod 198450.
   Unconditionally proves 130/572 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (154 col-22 checks), H2 (133 col-23 checks), and H3 (155 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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
private def orb3 : Orbit := (359286283125, 58949364706, [
  (417719,79635893453,0), (1906380,232187912881,0), (2134800,175768634581,0), (2701800,331303822081,1), (2931419,136976532578,0), (3536219,148071375953,0), 
  (4309319,24848006453,0), (4421700,12664067956,0), (4573919,276711320078,0), (4616759,249053707403,0), (4953719,342490360328,1), (5254200,206811482956,1), 
  (5535180,6039750256,1), (6010319,258150787703,0), (6102180,161574937756,1), (6274919,150727818203,0), (6431159,282338237528,0), (6442380,39324280381,0), 
  (7692419,345146802578,0), (8089200,265914854206,0), (8107200,305070220456,1), (8710380,302178747256,1), (8845319,287702473328,1), (9109919,180279503828,0), 
  (9489719,246058544078,1), (9639000,188043570331,0), (10907219,81191245328,0), (10978380,205746931006,0), (11704259,143289779903,1), (12003419,303399183203,1), 
  (13246380,109315114756,1), (13324500,121163439706,0), (13645919,83847687578,1), (14025719,149626727828,0), (14323680,261117457756,0), (14663880,138866800381,1), 
  (15106259,250609059278,0), (15443219,344045712203,0), (15459300,237982709581,0), (15503159,89474605028,1), (15592500,24731623456,0), (16159500,180266810956,1), 
  (16240259,46857963653,0), (17161200,239473872331,1), (17633819,55955043953,0), (17673419,3216271328,0), (18578700,269025557956,1), (19090919,197635255703,1), 
  (19766880,101538355381,0), (19979219,247613895953,1), (19995300,45119077081,1), (20039159,352329071903,1), (20562300,200654264581,0), (20695500,346689461581,0), 
  (20776259,309712430528,0), (20846700,172593741706,1), (21127680,331108292131,0), (21431700,7998012331,1), (21680219,121630394078,0), (22034880,5106539131,1), 
  (22209419,266070738203,1), (22434419,211386541328,0), (22545180,1373694631,0), (22717919,250270338203,1), (23587319,153942212078,0), (23611259,339264116153,0), 
  (23680800,337525229581,1), (25709159,52146160028,0), (25967700,174420662956,1), (26745419,169638921953,1), (27421380,45545687881,1), (27633719,219617562203,0), 
  (28162919,4771623203,0), (28216800,144661597081,0), (28217700,38833480456,0), (28235700,77988846706,1), (28387919,309373709453,1), (28767719,15866466578,1), 
  (28917000,86945698456,0), (29349180,71364529006,1), (29540819,251929380203,0), (29580419,199190607578,1), (30503700,340843313581,0), (31265759,311267782403,0), 
  (31903200,331239632956,1), (32524380,8217242881,1), (32659319,320364862703,0), (32698919,267626090078,0), (33453000,253368349081,1), (34116419,102758791328,0), 
  (34171200,234807816706,0), (34189200,273963182956,0), (34341419,48074594453,0), (34792380,271071709756,0), (35721000,156936532831,1), (35801759,214835966153,0), 
  (35817419,336061572578,1), (36138719,308272619078,0), (36288000,312471720331,0), (36439200,138376000456,1), (36457200,177531366706,0), (37060380,174639893506,1), 
  (37195319,223933046453,1), (37219259,49968667403,1), (37234919,171194273828,0), (37627380,330175081006,0), (38137680,326442236506,1), (38612819,59065747703,1), 
  (38652419,6326975078,0), (38725200,81099550456,0), (38877419,310929061328,1), (38920259,283271448653,0), (39273300,303307488331,1), (39317159,122136994403,0), 
  (39328380,78208077256,1), (39406500,90056402206,1), (40975200,304798651081,0), (41471759,273939337403,1), (41541300,206875672081,1), (41755259,312823134278,1), 
  (43188419,269181441953,1), (43580880,166863134131,0), (43828200,43771105456,0), (44376300,265979043331,0), (44660700,237918520456,1), (44873759,21972333653,0), 
  (45210719,115408986578,0), (46007759,177507521153,1), (46077300,14012039581,1), (46777500,315582424081,0), (46928700,141486704206,0), (47495700,297021891706,0), 
  (47513700,336177257956,1), (47724419,172749625703,0), (47949419,118065428828,1), (48389159,288559645028,1), (48818819,21737302703,1), (49746719,18977170328,1), 
  (49762800,306418192081,0), (49781700,239745441706,0), (49806659,123692346278,1), (50827259,119959501778,0), (50895180,233121124006,1), (51067919,186500911328,1), 
  (51224159,318111330653,1), (51313500,122718791581,1), (52030800,209986375831,1), (52049700,143313625456,0), (52220819,129056582078,0), (52485419,21633612578,1), 
  (52597800,6235280206,1), (52731000,152270477206,0), (53354819,284591769578,0), (54070380,169973837881,1), (54811919,66985698203,1), (55760159,221679514403,1), 
  (56497259,179062873028,1), (57021419,284488079453,0), (57152700,105985180456,0), (57401219,350267119703,0), (57930419,135421180703,1), (58155419,80736983828,0), 
  (58266180,99360862756,0), (58818719,185399820953,0), (59347919,329840165078,1), (59401800,76226114581,0), (59952719,340935008453,0), (60012659,86363901278,0), 
  (60271200,242856145456,0), (60725819,217711638953,0), (61033259,82631056778,1), (61430159,280782885653,0), (61669800,339080581456,0), (61951680,32480732131,1), 
  (62539200,146424329206,0), (63087300,9345983956,1), (63106200,301959516706,1), (63142380,143532856006,0), (64219680,295335199006,1), (64488719,244503192203,0), 
  (64789200,10837146706,0), (65261819,121279822703,0), (65355300,272200450831,1), (65356200,166372334206,1), (65374200,205527700456,1), (65488500,58949364706,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 236011485943, [
  (919019,74623882334,0), (1202519,272153570459,1), (1275300,175658895568,0), (1486019,110396975459,1), (2570519,164562721709,0), (2683800,239329569943,1), 
  (2705220,283549951918,1), (2979119,288432920084,1), (3546119,324206013209,1), (3817800,23135659318,1), (4066020,239689029043,0), (4101300,58908752443,0), 
  (4412700,164356671943,1), (4735199,144647305034,0), (4819500,125581502818,1), (5075399,94253904284,1), (5546700,307449044443,1), (5869199,216193491284,1), 
  (6152699,54436896284,0), (6305519,234825125459,0), (6680700,91255133818,0), (6860819,207697813709,0), (6964200,127028226943,1), (7439519,306371311709,1), 
  (8082119,251104475084,0), (8807519,198780462959,1), (9091019,37023867959,1), (9216119,322650661334,1), (9499619,160894066334,1), (9780300,170992839943,1), 
  (9783119,358423754459,1), (11210220,278883896293,0), (11396819,134596275584,0), (11595899,326001333659,1), (11879399,164244738659,1), (12048300,97891301818,0), 
  (12259019,71513178584,0), (12571020,235022973418,1), (12814319,44385866834,0), (13182300,240983674318,1), (13627019,323208612959,1), (14316300,24789763693,1), 
  (14458500,264007819693,0), (15044519,232998204209,0), (15122520,197694528418,0), (15724800,88460438068,0), (15736619,195111807584,1), (16256520,340786900918,1), 
  (16726500,190906281568,1), (16925699,15553099409,0), (17142300,267325903693,0), (17453700,13487540068,1), (17860500,333998654068,0), (18116399,198462479909,0), 
  (18144000,10485464068,0), (18496019,105730919834,0), (18779519,303260607959,0), (19063019,141504012959,0), (19721700,299672285068,0), (19864019,357426354209,1), 
  (21678300,121122827443,0), (22368899,287117536784,1), (22821300,20123708068,1), (23117220,344208675043,1), (23955300,163216080568,0), (24154319,41275163084,1), 
  (24251220,128014764418,1), (24721319,77048256209,0), (25089300,306308453068,0), (26365500,329332598443,0), (26793119,353757698834,0), (26951519,265660593584,0), 
  (27029520,263019307168,0), (27076619,192001103834,0), (27360119,30244508834,0), (27640800,268980008068,0), (27653220,198005598793,0), (27936720,233778691918,1), 
  (29049300,332650682443,1), (29172899,357108371159,0), (30183300,116456771818,0), (30391319,75492904334,0), (30494700,221904691318,0), (30958319,111265997459,0), 
  (31253519,12409807334,1), (31317300,259549144318,1), (31487519,192559055459,1), (31537019,209939495459,0), (31628700,5710780693,1), (31896119,316429253834,0), 
  (31912200,41483873818,0), (32621519,264105241709,0), (33585300,186447606193,0), (34786199,244189825034,1), (35069699,82433230034,1), (35126399,193796424284,1), 
  (35314200,111474708193,1), (35693399,229569517409,1), (35862300,228540859318,0), (36073019,136837957334,0), (36158220,193339543168,0), (36356519,334367645459,1), 
  (36448200,254567080693,0), (36640019,172611050459,0), (38008019,65020201709,1), (38133119,350646995084,1), (38936520,328344085918,1), (39406500,178463466568,1), 
  (39560220,263330377543,1), (40229399,156467979284,1), (40540500,321555839068,1), (40824000,357328932193,0), (41023199,278407566284,1), (41204520,255242547793,1), 
  (41590199,314180659409,1), (42014819,269911888709,1), (42338520,39048637168,1), (42593519,9299103584,0), (42877019,206828791709,1), (43092000,284227394068,1), 
  (43472520,182141009668,1), (43961519,260994537959,0), (44606520,325233382168,0), (44653619,223108141334,0), (44937119,61351546334,0), (45492300,251772384943,0), 
  (45775800,287545478068,1), (46087200,33707114443,1), (47827199,348398400659,0), (47883899,100475311784,0), (47968319,106599941834,0), (48355200,319891859443,0), 
  (48535319,142373034959,0), (48638700,355664952568,0), (48830519,43516844834,0), (48903300,77671727443,0), (49756619,185779696334,1), (50037300,220764099943,1), 
  (50198519,295212279209,1), (50333220,185562783793,1), (50765519,330985372334,1), (50890619,257325882584,1), (51171300,4570189318,0), (51694020,141701860918,1), 
  (52447500,27594334693,0), (52703399,224903461784,1), (52986899,63146866784,1), (53270399,260676554909,0), (53354819,266801184959,0), (53722800,326528027443,1), 
  (54018720,291326711293,1), (54245520,104373415918,1), (54488819,338347371209,0), (55131300,30912418693,0), (55351019,275264274209,1), (55379520,247465788418,0), 
  (56133000,133358262193,0), (56265300,174004791193,1), (56513520,31271877793,0), (56719019,167673425459,0), (56797020,67044970918,0), (57127619,291543623834,1), 
  (57411119,129787028834,0), (57647520,174364250293,0), (57994200,99031893193,1), (58089899,25818421784,0), (58401000,60256724068,0), (58600199,309514603784,1), 
  (59128200,242124265693,0), (59591819,301018926209,0), (59790899,133137701159,0), (59950800,279768718693,0), (60545700,61703448193,0), (60725819,13278829334,1), 
  (61396200,169022727568,0), (61538519,292101575459,0), (61944300,286088878693,1), (63078300,69894968068,0), (63361800,105668061193,0), (64043399,221792758034,0), 
  (64326899,60036163034,0), (64495800,248760433693,0), (64791720,213559117543,1), (64837199,343732345034,0), (65018520,26605822168,0), (65488500,236011485943,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 16595075806, [
  (925139,193980754853,1), (1945739,190247910353,1), (2268000,279449542681,1), (2342639,29113456103,1), (2835000,75698447056,0), (3079739,345783097853,0), 
  (4025700,186750570931,0), (4497239,180915799103,1), (5103000,338552913931,0), (5443200,216302256556,0), (5461139,97548938603,0), (6878639,291967922978,0), 
  (10546200,178973811556,0), (11414639,195536106728,0), (12151739,152919465353,0), (13324500,78809150806,0), (13569239,347338449728,0), (15082200,345396462181,0), 
  (15592500,341663617681,0), (16687739,56487649103,1), (17084639,254639477978,1), (17860500,245231801431,1), (18767700,278516331556,0), (20695500,304335172681,0), 
  (22641239,154474817228,1), (23038139,352626646103,1), (24058739,348893801603,1), (27839700,252075349681,1), (28917000,44591409556,0), (28991639,91327531103,1), 
  (31185000,307445876431,0), (31713239,320897467853,1), (32110139,159763013603,0), (32847239,117146372228,1), (33130739,156030169103,1), (33527639,354181997978,1), 
  (33793200,88763402806,1), (34360200,244298590306,1), (35228639,228198496103,1), (35721000,114582243931,0), (36061200,351617869681,1), (36646139,63331197353,0), 
  (37383239,20714555978,1), (37666739,59598352853,0), (37989000,18150427681,0), (38063639,257750181728,0), (38800739,215133540353,1), (38896200,51434957806,0), 
  (39406500,47702113306,0), (41164200,314289424681,0), (41182139,326185664228,0), (42316139,122434568603,0), (43432200,217857608431,0), (44509500,10373668306,1), 
  (44754239,313120708478,0), (46777500,273228135181,1), (47117700,150977477806,1), (47872739,22269907853,0), (49385700,54545661556,1), (51653700,317400128431,1), 
  (52220700,113649032806,0), (52408739,285124374728,0), (53826239,120257075978,1), (53921700,220968312181,1), (54223139,318408904853,0), (54999000,13484372056,1), 
  (58174200,309623369056,0), (61480739,92260742228,0), (62370000,239010393931,1), (62710200,116759736556,1), (63295139,125545272353,0), (64032239,82928630978,1), 
  (64978200,20327920306,1), (65488500,16595075806,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 56811578518, [
  (1134000,199903951018,0), (1417500,235677044143,1), (2551500,19483133518,1), (3912300,334908493768,1), (4043639,113954698859,1), (4100339,225317893109,1), 
  (4383839,63561298109,1), (4667339,261090986234,0), (5046300,118714583143,0), (6180300,261806955643,1), (6463800,297580048768,0), (7314300,45613045018,1), 
  (9997139,309929035109,0), (10280639,148172440109,0), (10620839,97779039359,1), (11187839,133552132484,1), (14458500,84807912268,0), (15592500,227900284768,0), 
  (15723839,60450594359,0), (15819300,40946989393,0), (16517639,182390181359,0), (17424839,167769873734,1), (17860500,154798746643,0), (18370800,3618544393,1), 
  (18994500,297891119143,1), (20638800,289803289393,0), (21677339,256424930609,1), (22244339,292198023734,0), (22754639,216607922609,0), (23321639,252381015734,1), 
  (27499500,293225063518,1), (27857639,179279477609,0), (28481339,326415764984,0), (28764839,164659169984,1), (28991639,250825663859,1), (29994300,33170230018,0), 
  (30277800,68943323143,1), (31128300,176262602518,0), (31185000,39702707893,0), (32545800,355128068143,1), (33679800,138934157518,0), (34094639,213497218859,1), 
  (34434839,163103818109,1), (34718339,1347223109,0), (34813800,282026530018,1), (35001839,198876911234,1), (39406500,358549842268,0), (39537839,125775373109,0), 
  (40331639,247714960109,0), (40540500,142355931643,0), (40955339,35564964359,1), (41674500,285448304143,1), (42184800,134268101893,1), (43092000,105027486643,0), 
  (44452800,61166563768,1), (45586800,204258936268,0), (46058339,357522802484,1), (46568639,281932701359,0), (46852139,120176106359,0), (47854800,131157398143,0), 
  (51671639,244604256359,0), (52447500,207680710393,0), (53089139,154393847609,1), (54999000,170352265393,1), (55225800,342685253143,0), (56133000,313444637893,1), 
  (57908639,278821997609,0), (58815839,264201689984,1), (59761800,196482176893,1), (63351839,191100151859,1), (64145639,313039738859,1), (64712639,348812831984,1), 
  (65052839,298419431234,0), (65488500,56811578518,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 782795869199, [
  (119,252562825687,0), (16200,877076855999,0), (22680,67831719299,1), (38880,162112706099,0), (61560,505845470474,1), (68159,238813515112,1), 
  (136080,727798626899,0), (152280,822079613699,0), (158879,926279043862,0), (181440,356567241374,1), (197640,450848228174,0), (204120,700300005749,0), 
  (220320,794580992549,0), (226800,1044032770124,0), (226919,912529733287,1), (243000,79616842649,0), (265680,423349607024,0), (272160,672801384599,0), 
  (288360,767082371399,0), (294840,1016534148974,0), (311040,52118221499,1), (317520,301569999074,1), (317639,541298347762,0), (333720,395850985874,1), 
  (340200,645302763449,1), (356400,739583750249,1), (362880,989035527824,0), (385560,274071377924,1), (385679,527549037187,0), (401760,368352364724,1), 
  (408240,617804142299,0), (424440,712085129099,1), (447120,1055817893474,0), (453600,246572756774,0), (476399,156317651662,1), (492480,684586507949,0), 
  (498960,934038285524,1), (515160,1028319272324,1), (521640,219074135624,1), (544439,142568341087,1), (560520,657087886799,0), (583200,1000820651174,1), 
  (605880,285856501274,1), (612360,535308278849,0), (635040,879041043224,1), (635159,830033869837,0), (680400,507809657699,1), (696600,602090644499,0), 
  (703199,816284559262,0), (725760,136578272174,0), (741960,230859258974,0), (764640,574592023349,1), (771120,824043800924,1), (787320,918324787724,0), 
  (793800,109079651024,0), (793919,445053173737,0), (810000,203360637824,1), (816480,452812415399,1), (855360,890826166574,1), (861840,81581029874,1), 
  (861959,431303863162,0), (878040,175862016674,0), (884520,425313794249,0), (900720,519594781049,0), (923400,863327545424,1), (952679,60072477637,0), 
  (968760,492096159899,0), (1014120,120864774374,0), (1020719,46323167062,0), (1036800,464597538749,1), (1043280,714049316324,0), (1059480,808330303124,1), 
  (1088640,342817930799,0), (1104840,437098917599,1), (1111320,686550695174,1), (1111439,733788695812,1), (1127520,780831681974,1), (1134000,1030283459549,0), 
  (1150200,65867532074,1), (1156680,315319309649,0), (1172880,409600296449,0), (1179360,659052074024,0), (1179479,720039385237,0), (1195560,753333060824,1), 
  (1202040,1002784838399,1), (1218240,38368910924,0), (1240920,382101675299,0), (1263600,725834439674,1), (1270199,348807999712,1), (1286280,10870289774,0), 
  (1308960,354603054149,0), (1338120,947787596099,1), (1338239,335058689137,1), (1354320,1042068582899,1), (1377000,327104432999,0), (1383480,576556210574,0), 
  (1399680,670837197374,0), (1406160,920288974949,1), (1428840,205324825049,0), (1428959,1022524217887,0), (1445040,299605811849,0), (1451520,549057589424,0), 
  (1467720,643338576224,0), (1474200,892790353799,0), (1490400,987071340599,0), (1496880,177826203899,1), (1496999,1008774907312,0), (1513080,272107190699,0), 
  (1542240,865291732649,1), (1558440,959572719449,1), (1587600,494060347124,1), (1587719,637543521787,1), (1649160,217109948399,1), (1655640,466561725974,1), 
  (1655759,623794211212,1), (1701000,95330340449,1), (1717200,189611327249,0), (1746360,782795869199,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 141863867524, [
  (2041319,112206875162,1), (2697419,588544496537,1), (3071639,165613214687,1), (3207719,599743030037,1), (3572219,145802475662,1), (4762800,350903159524,0), 
  (5205179,1043924862362,0), (7314300,462888494524,1), (7654500,477819872524,1), (9120600,131554106524,1), (9195239,299995616687,1), (10308179,78051347987,0), 
  (10351919,756522499037,0), (12636000,1004417578774,1), (14223600,355524776524,1), (14968800,798844499524,0), (15187500,38544064399,1), (15309000,813775877524,0), 
  (15829139,445576552187,1), (16329719,425765813162,0), (16775100,467510111524,0), (16849739,467973619187,0), (17350319,448162880162,0), (17739000,150529399399,0), 
  (17962679,246029350487,0), (19326600,579495446524,1), (20071800,1022815169524,1), (20290500,262514734399,1), (20412000,1037746547524,0), (20932139,557561887187,0), 
  (21068219,991691702537,0), (21952739,579958954187,1), (22453319,560148215162,0), (22842000,374500069399,0), (24429600,803466116524,1), (25174800,168926990149,0), 
  (25393500,486485404399,0), (26035139,669547222187,0), (26981100,915451451524,1), (27055739,691944289187,0), (27726300,280912325149,1), (28066500,295843703149,0), 
  (29532600,1027436786524,0), (29607239,747936956687,1), (30277800,392897660149,1), (30618000,407829038149,1), (30720179,525992687987,1), (31274219,137803523162,1), 
  (32829300,504882995149,1), (34190219,817714485662,1), (35210819,840111552662,0), (35599500,934426744399,0), (35866919,238590324662,0), (37932300,728853665149,1), 
  (38374679,693970690487,0), (38418419,294582992162,1), (38792639,949510559687,0), (40483800,840839000149,0), (40702500,80538565024,0), (41480219,361774193162,0), 
  (41946779,772360424987,1), (42290100,509504612149,1), (43375500,967755713149,1), (43521419,406568327162,1), (43895639,1061495894687,0), (44031719,417766860662,1), 
  (44396219,1041685155662,1), (44916239,6034112312,1), (45927000,1882198774,0), (47049779,884345759987,1), (47393100,733475282149,1), (48478500,113867533774,0), 
  (48624419,518553662162,1), (50908500,528479905024,0), (51030000,225852868774,1), (51132179,973934027987,0), (52496100,957445952149,1), (53071319,154201375787,1), 
  (53727419,630538997162,1), (54237719,641737530662,1), (54602219,187796976287,1), (55047600,1069431287149,1), (56011500,752450575024,0), (57673739,285997449812,1), 
  (59807279,86450248112,0), (60725819,322179378287,0), (60895800,658862830774,1), (61892219,809715533162,0), (62776739,397982784812,0), (63666000,10547730649,1), 
  (63787500,785779543774,0), (64910279,198435583112,1), (66217500,122533065649,0), (66995219,921700868162,1), (68550300,994818835774,0), (68992679,288023851112,1), 
  (70013279,310420918112,0), (70356600,663484447774,0), (71320500,346503735649,1), (71587919,1022487669662,0), (71962139,599556387812,1), (72908100,775469782774,0), 
  (73872000,458489070649,1), (74095679,400009186112,0), (74139419,621487787,1), (75116279,422406253112,0), (76204800,252915991399,0), (76545000,267847369399,1), 
  (79616639,767534390312,1), (80117219,747723651287,0), (80219279,534391588112,1), (83114100,145552273399,0), (83859300,588871996399,1), (84345419,224592157787,1), 
  (84719639,879519725312,1), (86629500,1018415745649,0), (87873779,702369590612,0), (88792319,938098720787,0), (89181000,52542231274,1), (89822639,991505060312,1), 
  (91513800,924828001399,1), (91732500,164527566274,0), (91956179,791957858612,0), (93394739,1069894794812,1), (94284000,276512901274,0), (94405500,1051744714399,0), 
  (95061719,459761361287,0), (95426219,5820806912,1), (95871600,705478948399,0), (96616800,70939822024,1), (97477139,81624213437,1), (98423100,817464283399,1), 
  (100164719,571746696287,1), (101719800,294910492024,1), (102060000,309841870024,1), (102205919,616540830287,0), (104490000,724454241274,1), (105734279,16459413737,0), 
  (106077600,75561439024,1), (106652819,252188543912,0), (106822800,518881162024,1), (107163000,533812540024,0), (107683139,305594883437,1), (107819219,739724698787,1), 
  (108183719,285784144412,1), (108629100,187546774024,0), (109593000,948424911274,1), (109714500,645797875024,0), (109816679,106047681737,0), (111925800,742851832024,0), 
  (112144500,1060410246274,0), (112786139,417580218437,0), (112922219,851710033787,0), (113286719,397769479412,0), (113732100,411517444024,0), (114477300,854837167024,1), 
  (114919679,218033016737,1), (118025219,963695368787,1), (118835100,635488114024,1), (119920500,15880365649,1), (120066419,1008489502787,1), (120440639,585558220937,1), 
  (121461239,607955287937,0), (121961819,588144548912,0), (122350500,430492736899,0), (122472000,127865700649,1), (124902000,542478071899,1), (125023500,239851035649,1), 
  (125679719,53814521912,1), (126489600,971444119024,0), (130272419,154601323412,0), (130646639,809528890937,0), (131147219,789718151912,1), (132556500,878434076899,1), 
  (132780179,609981689237,0), (135108000,990419411899,0), (135229500,687792375649,1), (135885719,277785191912,1), (137659500,24545897524,0), (137883179,721967024237,1), 
  (139247100,453511944649,0), (139321739,999903960437,1), (140332500,911763045649,1), (141798600,565497279649,0), (144350100,677482614649,1), (144925319,14219707037,1), 
  (146091719,501755861912,0), (146558279,912342093737,1), (147865500,472487237524,1), (148132919,546549995912,1), (148507139,123618714062,0), (149453100,901453284649,1), 
  (149527739,146015781062,1), (150417000,584472572524,0), (150538500,281845536274,0), (152004600,1013438619649,0), (152579819,182197709537,1), (153235919,658535330912,1), 
  (154110719,215793310037,0), (154556100,47565105274,0), (154630739,258001116062,0), (155641500,505816206274,0), (155743679,36056847362,1), (157852800,602870163274,1), 
  (158713139,347589384062,0), (163174500,66540398149,0), (164316719,439763980037,0), (164762100,495506445274,1), (165507300,938826168274,1), (165726000,178525733149,1), 
  (165993419,938498668412,0), (166868219,495756647537,0), (167313600,607491780274,0), (167388239,537964453562,1), (168058800,1050811503274,1), (168277500,290511068149,0), 
  (168501179,316020184862,0), (169865100,719477115274,0), (170950500,99869366899,1), (171606719,1061682536912,1), (171971219,607741982537,0), (172416600,831462450274,0), 
  (174968100,943447785274,1), (177594239,761935123562,1), (178264800,420893993899,1), (178483500,738452408149,0), (178605000,435825371899,0), (178707179,539990854862,1), 
  (180646319,798117052037,0), (181035000,850437743149,0), (181156500,547810706899,0), (181302419,196595824037,0), (181676639,851523391562,1), (181812719,207794357537,1), 
  (182622600,201544940899,1), (183708000,659796041899,1), (183810179,651976189862,0), (184228139,907516059062,1), (184728719,887705320037,1), (184830779,674373256862,1), 
  (185174100,313530275899,1), (185248739,929913126062,0), (185749319,910102387037,1), (185919300,756849998899,0), (188956919,364573826537,1), (189331139,1019501394062,0), 
  (190277100,537500945899,1), (190852319,1022087722037,0), (191022300,980820668899,1), (193573800,14947154524,0), (193792500,332505568774,0), (193914000,29878532524,1), 
  (195380100,761471615899,1), (195454739,76024946687,1), (196465500,141863867524,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 935300672776, [
  (2357759,2542199439938,0), (6365520,2136198224476,0), (8958600,67725396901,0), (11777519,1901435943488,1), (13608119,2363419888988,0), (13721400,2471677254901,1), 
  (16880519,3189267295988,0), (17225460,360007121251,1), (20241900,1451366424901,1), (20797560,2162971014751,0), (26819100,2615391768151,0), (27556319,2649915704363,0), 
  (27798120,19675392976,0), (32466539,8803792463,1), (37569539,1296635144963,0), (37762319,1992001861238,1), (40630259,2500204939313,1), (42865319,46256665613,0), 
  (43182839,2713249632713,0), (45658620,2567341764226,0), (49442400,1099856901151,1), (52878539,1926552654338,0), (55323119,3190200507113,0), (60426119,1244455311488,1), 
  (63519120,1881431587351,0), (65529119,2532286663988,0), (66146339,2041337622713,1), (71442000,1425236513401,0), (81137819,4262164988,0), (81379620,1195521410476,0), 
  (91151039,1884558153713,1), (93425519,3105278294738,1), (94211759,3088127948063,0), (98261100,3105327608776,1), (99314759,1142382752438,0), (103023900,2275702918651,0), 
  (104417759,2430214104938,1), (106460039,2514475663088,1), (106527960,164032785001,1), (113528520,1254313711351,1), (114007619,1832378320238,0), (116121600,2419417431901,1), 
  (117100620,3057277604851,0), (119110619,3120209672738,0), (120884400,1589792741776,0), (122788559,599253877688,0), (127960560,1281086501626,1), (133982100,1733507255026,0), 
  (134961120,2371367427976,0), (138744900,903882564901,0), (139822319,1880016526238,1), (144925319,3167847878738,0), (145265400,3117148283026,0), (147007019,459624755363,1), 
  (148837619,921608700863,1), (152896259,1730305761188,1), (154938539,1814567319338,1), (160744500,1229262177151,0), (163125900,2431238106151,0), (163681560,3142842696001,0), 
  (167110020,2430159728851,0), (173309339,3217183640213,1), (176370059,1187176886438,1), (178412339,1271438444588,1), (178605000,543352000276,0), (184970520,1744249551976,1), 
  (186576059,529263043313,1), (187563600,2909353272526,0), (195830460,3201634996876,0), (198506819,522194339363,0), (200588519,1047547764113,1), (210186900,1393818405526,1), 
  (211580759,372483574313,0), (212625119,851617866488,0), (213690960,2515724820001,1), (214326000,2405108194651,0), (216683759,1660314926813,0), (217263060,1085112165376,1), 
  (220691520,372429198226,0), (223284600,1537532918776,0), (224263620,2175393091726,0), (226890839,571530100838,1), (228047400,707908228651,1), (229951559,1775099895188,1), 
  (234567900,2921173946776,1), (235123560,399201988501,1), (240157559,1117186052063,1), (241145100,851622741901,1), (245260559,2405017404563,1), (250363559,459272208938,0), 
  (252428400,2235263769901,1), (254340119,1678398484613,1), (256000619,2097454718363,0), (256412520,2234185392601,1), (257191319,2397948700613,1), (270844560,2260958182876,1), 
  (274273020,1548275215726,0), (280472339,1159453109588,1), (281628900,1883754246151,1), (283533059,2363022903938,0), (290678339,501539266463,1), (292133520,862365038851,1), 
  (293739059,1705109060813,1), (294726600,2027468759401,0), (295705620,2665328932351,1), (295781339,1789370618963,0), (298842059,2992940413313,1), (299489400,1197844069276,0), 
  (300884339,3077201971463,0), (303628500,2209133858401,0), (305987339,1131456775838,0), (306565560,889137829126,1), (309048059,2335026570188,1), (312587100,1341558582526,1), 
  (312854519,277648585988,1), (313566120,1979418755476,1), (314685119,739632531488,1), (317349900,511933892401,0), (320853960,1633840306876,0), (321489000,1523223681526,1), 
  (324426060,203227652251,1), (327854520,2724121233226,1), (328163519,907566095363,0), (331426620,1293508578601,0), (333266519,2195397447863,1), (335097119,2657381393363,0), 
  (338714460,947930130001,1), (338839319,368214503738,0), (341730900,2039289433651,1), (342217559,1005200717063,1), (345715020,2038211056351,0), (348852539,2248510492463,0), 
  (349362839,2377293627713,1), (351913259,218503738688,1), (354465839,431548432088,0), (356574960,262019953126,1), (359568839,1719379784588,1), (362629559,2922949578938,1), 
  (364671839,3007211137088,0), (366168600,2517404600026,1), (368266619,1327555540238,0), (371709119,2196330658988,1), (373369619,2615386892738,1), (374435460,2809686324376,0), 
  (376642019,207657751613,0), (377451900,667469079901,1), (378472619,669641697113,0), (381436020,666390702601,0), (384029100,1831494423151,0), (386848019,2783320456613,0), 
  (388678619,11727853988,1), (388791900,1001869733026,0), (392295960,2123776147501,1), (392931000,2013159522151,1), (395312400,3215135451151,1), (395868060,693163492876,1), 
  (397841339,1677385283963,0), (399296520,3214057073851,1), (405494759,806426747438,1), (406005059,935209882688,0), (406652400,315959556151,1), (410791500,1327249345276,1), 
  (411108059,2223041235188,0), (415084619,208590962738,0), (416211059,277296039563,0), (418253339,361557597713,0), (420187619,1496422315238,1), (420729120,1097534242351,0), 
  (421314059,1565127392063,1), (428016960,751955793751,0), (430223519,795580760363,0), (430393619,838508472113,0), (435017520,1842236720101,1), (435326519,2083412112863,0), 
  (437610600,3007340440651,0), (440899319,256229168738,0), (442260119,599650862738,0), (445532519,1425498269738,1), (445877460,66045616876,0), (451105319,2831891873738,1), 
  (452878020,1156326543226,1), (456525839,319563097088,0), (459076259,1394349756188,1), (459586559,1523132891438,1), (463737960,2613711988126,1), (464179259,2682181108688,1), 
  (466221539,2766442666838,0), (466754400,471494743651,0), (468666119,796513971488,1), (473331600,1635520086901,0), (478094400,805895396776,1), (478872119,138600128363,1), 
  (481598460,1927801811251,0), (483805019,1383503769113,0), (483975119,1426431480863,1), (485170560,497189156626,0), (485635619,1845487714613,0), (488908019,2671335121613,0), 
  (489078119,2714262833363,0), (490738619,3133319067113,1), (492171120,1587470082976,0), (494011019,725589925988,1), (500094000,1131275009026,0), (502475400,2333250938026,0), 
  (509052600,263699733151,0), (509789819,1474069686863,0), (510031620,901559906101,0), (512657759,1982272764938,0), (513815400,2667651591151,0), (514700039,2066534323088,0), 
  (517760759,36527569313,0), (519995819,816155843738,1), (523374059,1453142057063,0), (524320020,1646262383851,1), (527350619,2672268332738,0), (527892120,215649729226,0), 
  (528477059,2740973409563,1), (530009039,2696451832463,0), (531675900,1981741414276,1), (532453619,726523137113,0), (535179960,3103647828751,0), (535815000,2993031203401,0), 
  (537556619,2014354489613,0), (538196400,961430584276,1), (542180520,960352206976,0), (542489519,25681582238,1), (544320119,487665527738,1), (549423119,1775496880238,0), 
  (552695519,2601344287238,1), (553675500,2307121026526,0), (556056900,275520407401,0), (556612560,987124997251,1), (560041020,274442030101,1), (562634100,1439545750651,1), 
  (567396900,609921060526,1), (568281539,2654457331838,0), (571342259,624450578063,1), (573577319,1404078852488,0), (573917400,2823186778651,0), (576445259,1912281930563,1), 
  (577901520,2822108401351,0), (585257400,3157587431776,0), (586035119,1314446145863,1), (586651259,1254368087438,1), (588761460,1045917298126,1), (589396500,935300672776,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 91891440349, [
  (3799019,2486696042762,0), (7064939,2281202953037,1), (12546900,2570989013224,0), (13324619,1617876485387,1), (17649900,2333020176349,1), (17781239,2516372156537,0), 
  (18540900,2137490226349,0), (18840600,1307421149974,0), (19687320,1799679649399,1), (20412000,2373592640974,1), (21659519,2878644715262,1), (22752900,2095051339474,0), 
  (24790320,1561710812524,1), (25004819,591033177512,0), (29046600,831483476224,0), (29893320,1323741975649,0), (30913920,3216294137149,0), (33540059,2756124463562,1), 
  (35641739,2908320829037,1), (43874460,611192324374,1), (44256359,2991293667062,0), (51400559,3148073136062,0), (53059860,1476279037249,0), (53502239,66692953412,1), 
  (55922400,2165042173849,1), (57380519,428965512137,0), (58162860,1238310200374,1), (58684500,2205614638474,1), (61025400,1927073336974,1), (63062820,1393732810024,1), 
  (65488619,2557309017887,1), (66128400,1689104500099,1), (68165820,1155763973149,0), (68890500,1729676964724,1), (69261059,306445260437,0), (71362739,458641625912,1), 
  (72122400,1255605713224,1), (73268820,917795136274,0), (79392420,2572378460899,1), (79977359,541614463937,1), (87121559,698393932937,1), (93101519,1212862857137,1), 
  (96435360,1070332197874,1), (97837859,933563136437,1), (97937100,2469269000599,1), (101209619,107629814762,1), (104400900,1521126497599,1), (109503900,1283157660724,0), 
  (110962019,1604811529637,0), (111541320,749817133774,0), (112266000,1323730125349,0), (114227939,1399318439912,0), (117664920,2404400458399,0), (119070119,499578487262,1), 
  (120487619,735991972262,1), (124944239,1634487643412,0), (127870920,1928462784649,1), (128822519,1996760202137,1), (132167819,2942725212512,0), (132678000,371854777849,1), 
  (134707860,902354195374,0), (136930619,891527159762,0), (138348119,1127940644762,1), (142159320,2555580660649,1), (146115900,2655422400724,0), (151419359,2109409153937,1), 
  (156140460,1843031009374,1), (165325860,2708117722249,0), (167888819,493046009387,0), (169279859,2501357826437,0), (171246420,1522515945274,1), (172651619,1675424504762,0), 
  (175328820,2625571495024,1), (176424059,2658137295437,1), (178525739,2810333660912,0), (179285400,2725413235099,0), (179585100,1895344158724,0), (180431820,2387602658149,0), 
  (184688100,1657375321849,1), (189491400,2249475561349,0), (189791100,1419406484974,1), (191658420,570640597774,0), (196386239,3202282333412,0), (203609819,1276943354387,0), 
  (208372619,2459321849762,1), (209790119,2695735334762,1), (212145059,208458092312,0), (218907360,1826233209124,1), (219429000,2793537647224,1), (223807320,1981655818774,1), 
  (228063600,1251428482474,0), (229635000,2317599973474,1), (232107239,752603130287,0), (232866900,1843528721974,1), (233166600,1013459645599,0), (235985519,1114875689012,1), 
  (239251439,909382599287,1), (239330819,2060840699387,1), (240136920,3160301469649,0), (247866059,992355437312,1), (252076860,1896224043499,1), (257179860,1658255206624,1), 
  (257191319,2452789371887,0), (258381900,653684537599,1), (258582359,1227524640812,1), (262282860,1420286369749,1), (265145400,2109049506349,1), (265726559,1384304109812,0), 
  (273010500,1911653134099,1), (273306420,3230292304024,1), (274972439,1693279944287,1), (275051819,2844738044387,0), (281232119,1029953476637,1), (283512420,2754354630274,1), 
  (283587059,1776252782312,0), (292697820,385864795024,0), (292832939,2085228616787,0), (294303359,2011421985812,1), (295452360,1490277204124,0), (297675119,1185488664137,0), 
  (298525500,721808949724,0), (299092619,1421902149137,0), (301757400,247737698224,0), (302903820,3143503669399,1), (303549239,2320397820287,1), (307427519,2682670379012,1), 
  (312163859,2403370658312,0), (316884960,2430954018124,1), (316953119,1813850821637,0), (325288019,3074619051512,0), (326887920,2348407790899,0), (328932900,751227319474,1), 
  (334035900,513258482599,0), (334813619,2205799494137,1), (336798000,553830947224,1), (339138900,275289645724,1), (339270239,3104295165287,0), (340029900,79759695724,0), 
  (345132900,3075367406974,0), (345432600,2245298330599,1), (346414439,27498086162,0), (349033860,608392690999,1), (350054460,2500944852499,1), (352402920,1158563606524,1), 
  (365844600,1293422983099,0), (372889559,502419596687,0), (374991239,654615962162,0), (378869519,1016888520887,1), (379448820,2807547664399,0), (380173500,147884107849,1), 
  (382514400,3102919354474,0), (386977619,3145232026637,1), (388395119,148068963512,1), (388808100,1839351491224,1), (390750059,894368269187,1), (395778420,752616767149,1), 
  (396730019,1408837193387,0), (399995939,1203344103662,1), (401466359,1129537472687,1), (406255619,540017636012,0), (407718360,2722115889124,0), (408920400,1717545220099,0), 
  (410066820,1379734643149,0), (412821360,2484147052249,0), (417935819,2746750876262,1), (419326859,1521486145187,1), (422698619,695552823512,1), (424116119,931966308512,1), 
  (428572739,1830461979662,1), (432451019,2192734538387,1), (435716939,1987241448662,0), (437187359,1913434817687,0), (439153920,346669927774,0), (441976619,1323914981012,1), 
  (444256920,108701090899,1), (446433239,2222410652162,0), (450311519,2584683210887,0), (451404900,1507128330724,0), (452595600,481529304349,1), (453442320,973787803774,0), 
  (453656819,297071673137,1), (455047859,2305383490187,1), (457398900,1073629543849,0), (457698600,243560467474,1), (462192059,2462162959187,1), (462320460,499206989374,1), 
  (471517319,689020345637,1), (472526460,23269315624,1), (472908359,2697332162687,0), (477697619,2107812326012,1), (480052559,2854111631687,0), (482154239,3006307997162,1), 
  (486814860,650387191624,0), (489298439,3163087466162,0), (489677400,1339150328224,1), (490768859,3089280835187,0), (491714820,805809801274,0), (494140619,2263347513512,0), 
  (494780400,1101181491349,1), (495558119,2499760998512,1), (495971100,75582464974,1), (501074100,3071190176224,1), (501920820,329872127524,1), (505877400,429713867599,1), 
  (506177100,2833221339349,1), (508044420,1984455452149,1), (508629359,247652959562,0), (510798960,3088867861249,1), (512001119,2655296186012,1), (513147420,1746486615274,0), 
  (513418619,2891709671012,1), (515901960,2850899024374,1), (521753519,918901352762,0), (526289400,2711415068224,1), (526489859,639601632062,0), (526589100,1881345991849,1), 
  (529861619,3047244858512,1), (530190360,244440352249,1), (535815000,973775953474,0), (536313960,1899023676874,1), (538155900,695234651974,1), (539614019,1310850025262,0), 
  (545296320,3157501836274,1), (546021000,497838279724,0), (547722119,205616982887,0), (553596239,1340526139037,0), (556522920,1340539775899,1), (558567900,2976935852599,0), 
  (560740439,1497305608037,1), (560819819,2648763708137,0), (562210859,1423498977062,0), (567000119,833979140387,0), (568462860,76462349749,0), (569355059,1580278446062,1), 
  (570811320,1967657651899,0), (574767900,2067499391974,0), (575067600,1237430315599,1), (575335019,2094747370262,0), (578600939,1889254280537,0), (578668860,2834101224124,1), 
  (578680319,3040712380637,0), (579689460,1493076837499,0), (580071359,1815447649562,1), (584792460,1255108000624,0), (584860619,1225927812887,0), (589396500,91891440349,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 12954455616499, [
  (551819,7821792116837,0), (1587600,10803092902999,0), (1979100,12941553602374,0), (2468340,8675454490099,0), (3402000,8344392658999,0), (4592819,2859651808712,1), 
  (4804319,11946585289337,1), (5654819,4364244898712,0), (6458400,6871637374999,0), (6690600,3887998466749,0), (7082100,6026459166124,0), (7281180,774581985574,1), 
  (7576319,8511504264962,1), (7654500,2581813962124,0), (8426819,929163874337,0), (9277319,7358988525587,0), (9412319,6600273068087,1), (9860400,2261574417499,0), 
  (10292940,12084474729724,1), (14663819,10715437871837,1), (15838319,6917046399962,1), (16046100,5222490375499,1), (17947440,1711833075349,0), (18389819,12194355311837,1), 
  (18412319,2726459374337,0), (18507780,13585704309574,1), (19839600,2750888117374,0), (20038680,11511175978699,1), (20113319,1573943634962,0), (22113000,11013376476499,0), 
  (22453319,11776484108087,1), (22664819,6851252546837,1), (22885319,12151027652462,0), (23050440,8808903680974,1), (23515319,13281077198087,1), (23610780,6670609873324,1), 
  (23870819,3809971804337,1), (24154319,10623968368712,1), (24581340,6734375350099,1), (25431840,5581859610724,1), (27863280,908031176449,0), (28571400,4930558234999,0), 
  (29195100,4085380026124,0), (29394180,12845667887449,1), (29684340,13831445955724,1), (33698819,1821713657462,1), (33906600,9043989932374,0), (34497180,5930573451199,0), 
  (35399819,669197918087,0), (35807940,5533332632224,1), (38159100,3281411235499,0), (38550600,5419871934874,1), (38612819,7833667104962,0), (38824319,2908435543712,0), 
  (39674819,9338260194962,1), (39973500,822710991499,1), (41596319,13485519561212,0), (42014819,5528635626212,0), (42226319,603404064962,1), (43432319,11574288364337,1), 
  (44226000,9072297336499,0), (44873280,5882046472699,0), (45163440,6867824540974,1), (45723780,4729530733324,0), (47833319,9259628516837,1), (48683819,1677288126212,1), 
  (49007819,5461237044962,0), (49534319,8107112777462,1), (50684400,2989479094999,1), (51308100,2144300886124,0), (55787400,10086549700624,0), (56684819,11825267843087,1), 
  (57323819,9168159013712,1), (57535319,4242927452462,0), (58385819,10672752103712,0), (60272100,1340332095499,0), (60663600,3478792794874,0), (60725819,6863127534962,0), 
  (60937319,1937895973712,0), (61157819,7237671079337,1), (62008319,13667495730587,0), (62143319,12908780273087,0), (62638319,785380234337,0), (62993819,5326439882462,1), 
  (63441900,13726073088124,1), (63992819,5316811513712,1), (66339000,7131218196499,0), (67394819,3011780034962,0), (69367680,713923262449,1), (71971319,10920522126212,0), 
  (71993819,1452626188712,0), (72089280,11038037938324,0), (72379440,12023816006599,1), (72821819,3338181735587,0), (73647900,13908049257499,1), (73910340,9949287675724,1), 
  (74470680,7810993868074,0), (76246319,5577419361212,0), (76466819,10877194466837,0), (76601819,10118479009337,1), (76631940,6261237309724,1), (77192280,4122943502074,1), 
  (78524100,7300292351749,0), (78723180,2048415171199,0), (79648319,3272387882462,0), (79868819,8572162988087,1), (80854319,231107139962,1), (81853319,221478771212,0), 
  (82776600,1537713654874,0), (84199500,10952717753374,1), (86429819,8130220862462,0), (87280319,547880471837,1), (87488100,6496323561124,0), (87879600,8634784260499,0), 
  (88130819,6977705123087,0), (89302500,4037623317124,0), (89389440,2985666260974,0), (90682319,12255014034962,1), (91480680,12785009164324,0), (91555319,9216942748712,0), 
  (91770840,13770787232599,0), (92383319,11102498295587,0), (93555000,12287209662124,1), (94492440,10082736866599,0), (94957319,6911911269962,1), (95312819,11452970918087,1), 
  (95596319,4254802440587,0), (95760900,11966970117499,1), (96023340,8008208535724,1), (98579819,9906654896837,0), (98744940,4320158169724,0), (99430319,2324314506212,1), 
  (99595440,3167642430349,1), (100013400,6204391420624,1), (100564319,1555970679962,0), (100836180,107336031199,0), (101414819,7985795331212,0), (102265319,403454940587,0), 
  (102589319,4187403859337,0), (103557780,10431450707074,1), (104498100,11470338857374,1), (104889600,13608799556749,0), (105348600,10317823117999,1), (106312500,9011638613374,0), 
  (107692319,729856641212,1), (109204319,9046841567462,1), (109601100,4555244421124,0), (109992600,6693705120499,0), (111094319,12436990204337,0), (111415500,2096544177124,0), 
  (113456819,13171634739962,1), (113668319,8246403178712,0), (116315280,7155879658324,1), (116575319,4052606696837,0), (117873900,10025890977499,1), (118986840,4914613656349,0), 
  (120449819,13104236158712,0), (121300319,5521895768087,1), (121418280,240785222074,0), (121708440,1226563290349,1), (122126400,4263312280624,1), (122949180,12178421933074,1), 
  (123799680,11025906193699,0), (126521280,7337855827699,1), (127002600,11667720416749,1), (127229400,11360382886249,1), (127853100,10515204677374,1), (128052180,5263327496824,1), 
  (129827819,4303586175587,0), (130183319,8844645823712,1), (130773780,1575277130824,0), (132379319,9580895087462,0), (132599819,868505151212,1), (133229819,1998554696837,1), 
  (133585319,6539614344962,0), (134300819,13728154453712,0), (134883900,987741231874,0), (135996840,9888628952599,0), (137781000,8405051382124,0), (138718440,6200578586599,0), 
  (138836819,10654779148712,0), (139687319,3072438758087,1), (140011319,6856387676837,0), (142970940,437999889724,0), (143413319,4551356198087,1), (143435819,9095625302462,0), 
  (143531280,12311871123949,0), (143821440,13297649192224,1), (144471600,13350759274249,0), (145062180,10237342793074,0), (147476819,4133484994337,1), (147688319,13220418474962,1), 
  (147783780,6549292427074,1), (147908819,4508028538712,0), (148538819,5638078084337,1), (148634280,5396776687699,1), (149177819,2980969254962,0), (149342400,9419303746249,0), 
  (149744819,2596797341837,0), (149966100,8574125537374,0), (150455340,4308026425099,0), (151310819,2202997059962,0), (151940819,3333046605587,1), (152161319,8632821711212,1), 
  (153011819,1050481320587,0), (153295319,7864477884962,0), (153827100,673086141124,1), (154145819,282137494337,0), (154218600,2811546840499,1), (154996319,6711962145587,0), 
  (159321600,9908617446124,0), (159572819,608539194962,1), (160423319,7038363846212,0), (162124319,5885848106837,1), (162146819,10430117211212,0), (162922680,46677308074,0), 
  (162997319,2847776820587,1), (163847819,9277601471837,1), (166187819,5467976903087,0), (166352400,381154000624,1), (166399319,542745341837,1), (167202900,13240803303124,1), 
  (167465340,9282041721349,1), (167605319,11513629641212,1), (167888819,4315461163712,1), (169896780,4608213287074,0), (170872319,9967313619962,0), (171037440,4441475615974,0), 
  (171455400,7478224606249,0), (171687600,4494585697999,1), (172079100,6633046397374,0), (172278180,1381169216824,0), (172856819,1616629403087,1), (173707319,8046454054337,1), 
  (174999780,11705283892699,0), (175940100,12744172042999,0), (176790600,11591656303624,1), (178283819,1943031103712,1), (179134319,8372855754962,1), (180102780,4790189456449,0), 
  (181633680,2715661125574,1), (181685819,13650164666837,1), (181708319,4182268729337,0), (182536319,6067824276212,1), (182857500,3370377362749,0), (183409319,3029752989962,0), 
  (185110319,1877237250587,1), (186316319,12848121549962,1), (186811319,724721511212,0), (187757280,8429712843949,1), (188017319,11695605810587,1), (191567819,2951121311837,0), 
  (191891819,6735070230587,1), (192860280,1514618407699,1), (193150440,2500396475974,0), (193568400,5537145466249,1), (194391180,13452255118699,1), (196465500,12954455616499,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 10245356789153, [
  (1395839,6953310235114,0), (1979219,1803429574189,0), (2041319,11060720992564,0), (3182879,8579644419589,1), (3863279,7657631828089,0), (4819500,11195676784778,0), 
  (4893300,6324941790653,0), (5121900,10376110036778,0), (5972400,8071078558028,1), (6288419,9976181536564,1), (6498839,38215798864,1), (7435379,2817065722714,1), 
  (9355500,12914340606653,0), (10751339,8287802143864,0), (11334719,3137921482939,1), (13398300,11298957086903,1), (14477400,13045093854278,0), (16046219,6094793526064,1), 
  (16494419,10158157705939,0), (19561500,13278292945403,1), (20298719,332214829189,0), (20690219,4472413391689,1), (22131900,6311975587403,1), (22680000,4826510856653,0), 
  (22753800,13967940904403,0), (23508839,5012231095114,1), (25976279,5716552688089,1), (27761339,13261817440114,1), (27931439,13031314292239,1), (28066500,4240143199778,1), 
  (28611839,12109301700739,0), (28707300,11844885595028,1), (28917000,1935111721028,0), (29557800,9539854116278,1), (29786400,13591022362403,1), (30398879,13735635885214,1), 
  (30408300,7234822637528,0), (32337900,6675927926153,0), (33034439,6116219855989,0), (33447719,1196842342939,0), (36639000,9031219489778,0), (37212300,2806735849403,0), 
  (37286939,353641159114,0), (37489500,6726188011028,1), (38062800,501704370653,1), (38607419,8217078565939,1), (39584279,1288465899964,1), (40614300,7598774976278,1), 
  (40842900,11649943222403,1), (42411719,12403300731064,0), (42803219,2531334251689,0), (42859919,2454499869064,1), (45076500,176008750403,0), (45144000,14005234786028,1), 
  (45717300,7780751145653,0), (46567800,5475719666903,1), (46845000,9395171828528,1), (47117819,6026046973189,0), (47238779,4927989287464,0), (47408879,4697486139589,1), 
  (47418300,3170688188153,0), (47646900,7221856434278,1), (48268800,865656709403,0), (49347900,2611793476778,0), (49874339,11320738300114,0), (50044439,11090235152239,1), 
  (52341779,12025059893089,0), (53649000,4967085040403,1), (54499500,2662053561653,0), (54977339,4405643863864,0), (55072800,10449734963153,0), (55923300,8144703484403,0), 
  (57002400,9890840251778,1), (57624300,3534640526903,0), (58474800,1229609048153,0), (58703400,5280777294278,0), (59399939,12424727060989,0), (60080339,11502714469489,1), 
  (60663719,6352833808564,0), (60720419,6275999425939,0), (60725819,1597960185064,0), (61867379,13129048653964,1), (62937000,7819007864153,0), (63004500,7636068857903,0), 
  (64127819,11000062269439,0), (64428300,13118718780653,0), (64705500,3026005900403,1), (64916219,590255111689,1), (64972919,513420729064,0), (65099279,8749488844339,1), 
  (65278800,10813687301903,1), (67208400,10254792590528,0), (67734839,1130072815114,0), (68380319,5237483572564,0), (69627719,3547127154814,1), (70019219,7687325717314,0), 
  (70075919,7610491334689,0), (71442000,12793023160403,0), (72082800,6385600513778,1), (72360000,10305052675403,1), (72837839,8227143420739,1), (73783800,1775537556278,0), 
  (74454779,10083980753089,1), (74634300,13482671119403,1), (75484800,11177639640653,1), (77730419,11250014722189,0), (78877379,4090898908339,0), (80014500,3571934408528,1), 
  (80797500,1449841936028,1), (80865000,1266902929778,0), (81438300,9054584331278,1), (81512939,10483647920989,0), (82363439,9331132181614,1), (82566000,10669005014153,0), 
  (82838819,13669046086939,0), (82849500,9900661187903,1), (83139300,4444521373778,1), (83989800,2139489895028,1), (86615939,3568553484739,1), (86637719,8521142451064,0), 
  (87029219,12661341013564,0), (87488219,7368626711689,0), (89370000,6240918226028,0), (91354500,862511442278,0), (91644300,9418536670028,1), (91740719,1606048014814,0), 
  (92132219,5746246577314,0), (92188919,5669412194689,0), (93345300,4808473712528,0), (94950839,6286064280739,0), (95823000,2764114270403,0), (97875000,11214933522278,1), 
  (99859500,5836526738528,0), (100053839,13383134886364,1), (100699319,3478380601939,1), (100710000,3531495259778,0), (100999800,12087520487528,1), (101670779,1227807176839,0), 
  (101850300,9782489008778,0), (103625939,8542568780989,1), (104306339,7620556189489,0), (104951819,11727966946939,1), (105178500,5433098087903,1), (105923279,9477393521839,0), 
  (108364500,10810542034778,1), (109142219,10720261873564,0), (109198919,10643427490939,1), (109992719,9567746134189,0), (110049419,9490911751564,0), (110345879,3484311677089,1), 
  (112833000,12712144862903,1), (113683500,10407113384153,1), (114301919,3728333054689,1), (116586000,2540736115403,1), (116869500,1772392289153,0), (117159300,10328417516903,0), 
  (117720000,13479525852278,1), (118680779,6201822473089,0), (118860300,5718354559403,0), (121316339,12594571485739,1), (121338000,3673995117278,1), (121486439,12364068337864,0), 
  (122166839,11442055746364,0), (122188500,1368963638528,1), (123341400,12256530453653,0), (123783779,13298893078714,1), (125091000,7514751411653,0), (126611219,10401562867939,1), 
  (127064819,9786887806939,0), (127075500,2136344627903,0), (127365300,10692369855653,0), (128036279,7536314381839,1), (128215800,8387338376903,0), (128886779,6383798642464,0), 
  (129843000,8648010413528,0), (130841939,13698560246614,1), (132105719,7626666994189,1), (132458879,1543232537089,1), (133309379,390716797714,1), (133596000,12488766707903,1), 
  (134730000,9415391402903,1), (135580500,7110359924153,0), (135966719,11736054776689,0), (136358219,1864088297314,0), (136414919,1787253914689,1), (136720800,13361353673153,1), 
  (137561879,8640303142714,1), (138650400,12802458961778,1), (139198500,11316994231028,1), (140197439,1020887113489,0), (140351400,8192396004278,1), (140899500,6706931273528,0), 
  (141201900,5887364525528,0), (141461219,8961158902939,0), (142951500,1145585483528,0), (143235000,377241657278,1), (143524800,8933266885028,1), (144085500,12084375220403,1), 
  (144925319,13608387363814,0), (145770419,3121745823439,0), (147155400,3764309216153,1), (147703500,2278844485403,0), (148532339,3738397909489,1), (148554000,13985978048528,0), 
  (148856400,13166411300528,1), (149172419,12523847907814,0), (150028319,6693292927564,0), (150999779,4442719502464,1), (152954939,11757481106614,1), (153635339,10835468515114,1), 
  (153827219,1545389291689,1), (154218719,5685587854189,1), (154280819,930714230689,0), (154291500,12448327559153,1), (156510900,6433293033653,0), (158079719,9794975636689,0), 
  (158930219,8642459897314,1), (159062400,13530363639278,0), (161095500,8020240771028,0), (161946000,5715209292278,1), (162310439,13091973015364,1), (163296000,2056429167278,1), 
  (165015900,11407308329903,1), (167038319,11667308223814,0), (167883419,1180666683439,1), (168009779,9416734798714,0), (170950500,9335475942278,1), (171301500,8384193109778,1), 
  (172141319,4752213787564,1), (172262279,3654156101839,0), (173112779,2501640362464,0), (174371400,64127105528,0), (175067939,9816401966614,1), (175770000,10285795937903,1), 
  (176072400,9466229189903,1), (179455500,297326196653,0), (179806500,13358208406028,1), (180000839,3131810678239,0), (180192719,7853896496689,0), (180584219,11994095059189,1), 
  (181787879,4758144862714,1), (182025900,7343173880528,0), (183424500,3552677671028,1), (184423439,11150893875364,0), (184577400,428079444278,0), (185295719,938802060439,0), 
  (185427900,12135213007403,0), (185687219,5079000622939,1), (187960500,5271341492903,1), (188311500,4320058660403,1), (188811000,2966310014153,0), (189526439,4235799439114,0), 
  (189996419,13251752585314,0), (192758339,13868404671364,1), (194651219,2273293969189,1), (194783400,792031783028,0), (195099419,6336658149064,1), (196465500,10245356789153,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 3217528569487, [
  (840899,6316590094931,0), (2780039,6323869141706,1), (5841839,22264981578956,1), (6327839,21192188732831,1), (7717680,13199874668212,0), (8368920,4607826503512,1), 
  (12310380,10579417829212,1), (13841280,1298633191087,1), (24494400,6056356811737,0), (25743539,24994624119581,0), (28805339,15713839481456,0), (29087219,18622685221256,1), 
  (29927999,6425775796556,0), (30579120,4079229059137,0), (31867139,6433054843331,1), (32110020,20020341496387,1), (35414939,21301374434456,0), (38986920,20767310344012,1), 
  (40517820,11486525705887,1), (42175199,19746431394806,0), (42928380,1517004594337,0), (44459280,17458117031587,1), (45236999,10465646756681,1), (47521080,24118444830712,1), 
  (48298799,1184862118556,0), (55112400,22215840652237,0), (55112519,2790758485631,0), (57892439,15823025183081,0), (58174200,3654271375987,1), (70139639,3921783705956,1), 
  (71262299,19855617096431,0), (73687439,18790103297081,1), (74324099,10574832458306,1), (76608180,24336816233962,0), (76749239,9509318658956,1), (78076019,21461513463506,0), 
  (79669980,5775246957712,1), (93385019,279487348256,1), (94915800,7912513739362,1), (96164939,13311754045706,0), (97161120,21204053150512,1), (99226739,4030969407581,0), 
  (99712739,2958176561456,0), (112596599,8063561320931,1), (119410319,9669457688006,0), (120902220,11394671068012,0), (122190239,22701724385456,0), (122433120,2113886429887,1), 
  (124002900,8130885142612,1), (125494920,8774214229012,1), (125533919,16329785487131,1), (125738039,12348146901206,0), (126374699,4132876062431,0), (129310020,2860855277512,1), 
  (134782380,24773559040462,0), (138621899,17453531660681,0), (141047039,16388017861331,0), (154582020,8992585632262,1), (156112920,24933698069512,0), (157643820,15652913431387,0), 
  (159213600,21669912144112,1), (162989820,458769841762,0), (163524539,10909668609956,1), (164520720,16399882279012,1), (166051620,7119097640887,0), (167072339,556091125706,0), 
  (169113420,13779425440012,0), (173195939,7216418924831,1), (177584519,9887829091256,1), (189549839,20299638949706,1), (189792720,22531612633762,1), (189831719,23208484689506,0), 
  (191323620,13250827995637,0), (192611639,11018854311581,1), (192854520,3970043357512,1), (193097639,9946061465456,0), (195673439,1738069673456,1), (198200520,13997796843262,0), 
  (199731420,4717012205137,0), (203672880,10688603530837,1), (205981499,15051446224931,0), (206734680,17348931329962,1), (209043299,5770661586806,0), (215857019,7376557953881,1), 
  (221980619,14036885753006,1), (232006799,24441416564681,0), (233411220,2314926769387,0), (233945939,24448695611456,0), (235068599,15160631926556,0), (235821780,17567302733212,1), 
  (237352680,8286518095087,1), (237493739,14095118127206,0), (238130399,5879847288431,1), (238883580,24227630532337,1), (244944119,7485743655506,1), (249497820,13687570802137,0), 
  (252598500,10423784876737,0), (255660300,17084112675862,1), (257191319,20806399253756,0), (269642639,4923519190706,0), (271032480,5884432659337,1), (272563380,21825545096587,1), 
  (283216619,4974472518131,1), (284708520,2004700728262,1), (284747400,17302484079112,1), (287119199,8718675530681,0), (287809200,23962811878237,0), (289340100,14682027240112,0), 
  (289340219,11634800317256,1), (289544339,7653161731331,0), (293116320,18692782013137,0), (295526880,8723260901587,0), (313795620,2223072131512,1), (316857420,8883399930637,1), 
  (318388320,24824512367887,0), (318427200,14900398643362,1), (318631439,7762347432956,0), (319919220,15543727729762,1), (319958100,5619614005237,0), (323734320,9630368778262,0), 
  (327330839,6214683440081,1), (327675780,15601960103962,1), (328453499,22148516830556,0), (329857920,22951024376512,1), (330392639,22155795877331,1), (330878639,21083003031206,1), 
  (334577099,3586947554306,1), (349006320,15762099133012,0), (353356139,15604653779831,0), (353637900,3217528569487,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 19821519533047, [
  (4320659,5592220954436,1), (14730779,4303829675261,1), (16567859,18912876552686,1), (19629659,9632091914561,0), (33101579,24284813072636,0), (42593159,3080949817061,0), 
  (48716759,9741277616186,1), (55112400,13597934540422,1), (56065079,17733670975136,1), (70727580,9732760702897,1), (75320280,7112303863897,0), (79028579,11182528877636,0), 
  (82090379,1901744239511,0), (91854000,17856176903797,1), (93384900,8575392265672,1), (94915800,24516504702922,1), (96446700,15235720064797,0), (102876480,16611459905272,1), 
  (104407380,7330675267147,1), (109000080,4710218428147,1), (116076359,7339192180436,0), (120362879,24612370177511,1), (124002900,24734876106172,0), (126486479,6050800901261,0), 
  (135978059,10068834721061,0), (139618080,20869702268647,0), (149449979,24721555879136,0), (175475279,8889629143511,0), (183708000,15890834274547,0), (197792280,21306445075147,0), 
  (215856900,22769533476922,1), (217387800,13488748838797,1), (219871379,13038685805261,1), (222933179,3757901167136,1), (232424759,7775934986936,0), (233002980,9623575001272,1), 
  (248005800,4426335603922,0), (251067600,11086663403047,1), (252598500,1805878764922,1), (254129400,17746991202172,1), (255660300,8466206564047,1), (258143879,10527414667886,1), 
  (263620980,561161766397,1), (283216500,17965362605422,0), (289340100,6064121128297,1), (290292779,1355815731386,1), (297300780,23380973406022,1), (299784359,5373849551186,1), 
  (301893480,20760516567022,0), (310194479,4085458272011,0), (313256279,20026570709261,0), (316318079,10745786071136,0), (328871459,5483035252811,0), (331933259,21424147690061,1), 
  (336219779,13475428611761,0), (353637900,19821519533047,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 10967795413807, [
  (1530900,1687010775682,1), (5892059,4142257944941,0), (21507239,14820619563866,1), (44089920,5988927419707,1), (47226359,17572099244816,1), (58174200,11404538220307,0), 
  (59779739,12309348426491,1), (73251659,1740172509191,0), (76238820,12867626622082,0), (76313459,17681284946441,0), (79300620,19527954421207,0), (80831520,10247169783082,1), 
  (82362420,966385144957,0), (85805039,21699318766241,1), (88866839,12418534128116,0), (90323100,18283237422682,1), (91854000,9002452784557,1), (96215159,20410927487066,1), 
  (109918620,10465541186332,1), (114585959,15170013809066,1), (116042220,23786196784582,0), (125533800,6600367348807,1), (127139339,9907262990741,1), (130201139,626478352616,0), 
  (137549459,8618871711566,0), (140611259,24559984148816,1), (143673059,15279199510691,0), (145129320,24004568187832,1), (156226439,10016448692366,0), (159213600,4198281913057,0), 
  (163574759,18008842051316,1), (166636559,8728057413191,1), (169698359,24669169850441,1), (182251739,19406419032116,0), (192661859,18118027752941,1), (197560739,23446289992241,1), 
  (207970859,22157898713066,0), (218918700,20576137156807,1), (223586039,7614363256616,0), (229709639,14274691055741,0), (233996159,6325971977441,0), (236983320,22039225558582,1), 
  (240045120,3477656282332,1), (240119759,12986299776566,1), (249611339,17004333596366,0), (251067600,2232939283807,0), (252598500,18174051721057,0), (263083259,6435157679066,1), 
  (269132220,3696027685582,0), (272194020,10356355484707,1), (273724920,1075570846582,0), (276786720,7735898645707,1), (278698439,17113519297991,0), (284747400,25052750923432,1), 
  (286278300,15771966285307,1), (289108559,15825128018816,1), (289340100,22432294084432,1), (290871000,13151509446307,1), (290945639,5212277820866,1), (305873820,7954270048957,0), 
  (307404720,23895382486207,1), (307479359,10584214340816,1), (308935620,14614597848082,0), (310466520,5333813209957,1), (316970939,14602248160616,0), (318427200,22650665487682,1), 
  (319958100,13369880849557,0), (321489000,4089096211432,0), (323094539,21262575959741,0), (341084520,21493297050457,0), (342615420,12212512412332,1), (346058039,14711433862241,0), 
  (353406359,22703827221191,0), (353637900,10967795413807,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 19449120745433, [
  (2940419,19658656407079,1), (4592819,29559893127454,0), (7095600,5573871107183,1), (7212240,48034741133,1), (12976319,35903062459954,0), (16643880,17959573586333,1), 
  (19901819,13727966391829,1), (20412119,17403885013204,0), (20630819,6968851529329,1), (22914900,23298350004308,0), (25903919,16929013866454,1), (28066619,30506169208204,1), 
  (35210819,39932534781829,1), (35721119,1571958277579,1), (35939819,33173419919329,0), (37830240,20793318049883,1), (39607380,12500288505083,0), (42865319,10998323851204,0), 
  (45878400,17839064923058,1), (51248819,17341493183704,0), (53139240,31165959704258,0), (56521919,27301655520829,1), (57153600,2124989420933,0), (58174319,37202892241204,1), 
  (58903319,30443777378704,1), (66557819,1509566448079,0), (70225380,33245571813833,0), (71830919,11469728785204,1), (79485419,24572012980204,1), (80117100,38702199465308,1), 
  (81137819,34473249700579,0), (81866819,27714134838079,1), (87139919,37674297175204,0), (88792319,5539038769954,1), (89521319,40816419033079,1), (91805400,6920494760558,0), 
  (96957119,22317241586329,0), (99066240,20247389541758,0), (102374280,34009871725208,0), (104101319,31743607159954,1), (104830319,24984492297454,1), (110735100,17410987648433,1), 
  (111755819,2809396229329,1), (117757919,6010443703954,0), (120139319,9152565561829,1), (122423400,27665778069308,0), (123560640,36843616188758,1), (125412419,19112727898954,1), 
  (126044100,27783629302808,1), (127793819,22254849756829,0), (133698600,11951702567183,0), (137732400,38038419723683,0), (140721419,3280801163329,1), (141353100,38156270957183,1), 
  (143102819,6422923021204,1), (144876600,14854655745308,1), (145435500,12897978647933,0), (148375919,16383085358329,1), (153090000,39102547037933,0), (155955780,7259374827083,1), 
  (156030419,29485369553329,0), (158411819,32627491411204,1), (163610280,33463943217083,0), (163684919,551158622704,0), (168350400,16747207906808,1), (168399000,7438693566683,0), 
  (171264780,17632016481458,1), (171971100,16865059140308,1), (173502119,27230598159454,0), (173720819,16795564675579,0), (175494600,35599939054058,1), (176053500,33643261956683,0), 
  (178993919,26755727012704,0), (180646319,36656963733079,1), (181156619,40332882354454,1), (184796640,36297687680633,0), (186573780,28004658135833,0), (186648419,39858011207704,1), 
  (187280100,27237700794683,1), (188811119,11398671423829,1), (189029819,963637939954,1), (190803600,3936085582808,0), (192451140,20465760945008,0), (194302919,10923800277079,1), 
  (195955319,20825036997454,0), (196465619,24500955618829,1), (199017000,28183976875433,1), (200105640,4633834209383,1), (204338819,27168206329954,1), (206112600,14308727237183,1), 
  (211264319,4993110261829,1), (211774619,8669028883204,1), (211993319,40270490524954,1), (213767100,40513295627183,0), (217191780,6713446318958,1), (217266419,8194157736454,0), 
  (219429119,21771313078204,0), (221980500,22724691794183,0), (224920919,21296441931454,0), (227302319,24438563789329,1), (229076100,8849442155933,1), (230723640,25379117518133,1), 
  (236847240,29528174179883,0), (238624380,21235144635083,0), (240155280,1254161237708,0), (240229919,5464515195829,0), (241882319,15365751916204,1), (242611319,8606637053704,0), 
  (244385100,19222083810308,1), (244501740,13696247444258,1), (252039600,3390157074683,0), (252598500,1433479977308,0), (253933380,31607786289458,0), (255464280,11626802892083,0), 
  (257191319,41570320306204,1), (257920319,34811205443704,1), (259810740,24068889098633,1), (261587880,15775859553833,0), (264845819,12636109375579,1), (265574819,5876994513079,0), 
  (267348600,13762798729058,1), (267465240,8236962363008,1), (270773280,21999444546458,1), (272500319,25738393570579,0), (275003100,39967367119058,0), (275119740,34441530753008,1), 
  (278502419,28939441045204,1), (280883819,32081562903079,0), (282657600,24135440383433,1), (282774240,18609604017383,1), (284551380,10316574472583,0), (287809319,9906466834954,1), 
  (288319619,13582385456329,1), (290822400,15655350890558,0), (292205880,36521142862583,0), (296192819,16249636167454,0), (297966600,34508082037808,0), (299860380,20689216126958,0), 
  (303118319,36111035224954,0), (303628619,39786953846329,0), (303847319,29351920362454,1), (309120419,39312082699579,0), (313275600,2844228566558,0), (315169380,31061857781333,1), 
  (322823880,15229931045708,1), (324429419,23480155963954,1), (326810819,26622277821829,0), (330478380,41434499435708,0), (333736319,4447181753704,1), (339738419,7648229228329,0), 
  (342119819,10790351086204,0), (344403900,30941349118058,0), (349555619,34327668765079,0), (352058400,15109422382433,0), (353441880,35975214354458,0), (355047419,33852797618329,1), 
  (355679100,15227273615933,1), (357210119,5393457834454,0), (357428819,36994919476204,1), (361096380,20143287618833,1), (364354319,14819823408079,0), (367367400,25482064036808,1), 
  (372737819,21162992740579,1), (379663319,41024391798079,1), (382676400,35854705691183,0), (383813640,2996048685008,1), (385665419,2188944147079,1), (390330900,20022778955558,1), 
  (393319919,15291228342079,0), (395482619,28868383683829,0), (401606100,4308703453433,1), (403137119,41970667878829,1), (403355819,31535634394954,1), (405639900,30395420609933,1), 
  (405688500,21086906269808,0), (408628919,41495796732079,1), (411010319,2601423464329,1), (414431640,23741331993758,0), (418446119,26138741143204,0), (420948900,40768062264308,0), 
  (423863280,41652870838958,1), (424569600,40885913497808,1), (426100619,39241025338204,0), (436257900,9104208793058,0), (439172280,9989017367708,0), (439246919,9831943260829,1), 
  (440899319,19733179981204,1), (443912400,35308777183058,0), (446826780,36193585757708,0), (447533100,35426628416558,1), (449064119,36511382797579,0), (452704140,28654688566883,0), 
  (456718619,7577171866954,1), (459221400,3644923711808,1), (460358640,12822761831258,0), (462210419,7102300720204,0), (464373119,20679456061954,0), (466924500,20540977761683,0), 
  (472027619,33781740256954,1), (474530400,14017565366183,0), (477444780,14902373940833,0), (478151100,14135416599683,1), (479682119,4847529326329,0), (479900819,36448990968079,0), 
  (482233500,30913619416058,1), (485173919,4372658179579,1), (489445740,11512533411758,1), (492753780,25275015595208,1), (492828419,17474942374579,1), (493460100,24508058254058,0), 
  (494991119,31052097716329,1), (502135319,40478463289954,1), (502645619,2117886785704,1), (506285640,1904191668758,1), (508062780,35647657249583,1), (508137419,1643015638954,0), 
  (508769100,34880699908433,0), (510518819,4785137496829,1), (512292600,11579084696558,0), (515791919,14745299833954,0), (517444319,24646536554329,0), (519947100,37783653086558,0), 
  (521594640,12276833323133,1), (523371780,3983803778333,0), (525827819,30989705886829,1), (529495380,8132860440083,1), (531100919,40949868223954,1), (537149880,34337428830083,0), 
  (538755419,12015657293329,1), (543027240,26798531639258,0), (543469500,30367690907933,0), (548062319,35019178208704,1), (550565100,16492441269683,1), (550681740,10966604903633,1), 
  (552458880,2673575358833,0), (553989780,24729087087083,1), (555716819,6084967278079,1), (556227119,9760885899454,0), (556445819,41362347541204,1), (558778500,40740332562308,0), 
  (560113380,28878143748833,0), (561718919,9286014752704,1), (563371319,19187251473079,1), (565990740,21339246558008,0), (573645240,5507319822383,1), (574087500,9076479091058,1), 
  (575422380,39250785403208,0), (577027919,35490583142704,0), (578680319,3355324737454,0), (579190619,7031243358829,1), (581183100,37237724578433,1), (581299740,31711888212383,0), 
  (583076880,23418858667583,1), (588954240,15879961476758,0), (589396500,19449120745433,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 46649581253641, [
  (10708319,33288246368483,1), (12428640,52488807690916,0), (12712680,49655895710941,0), (16869719,48673372355483,1), (21972719,31063678426733,0), (25855319,20283060569108,0), 
  (26717040,8845323008041,0), (27001080,6012411028066,0), (27556319,14413162592858,1), (36806400,17741278041391,0), (37281719,33205397958608,0), (40143600,44444403365266,0), 
  (42384719,15595704029858,0), (46040519,5597739235733,0), (51143519,42958846625108,1), (56133000,44031924048016,0), (57693719,17737423561733,1), (58355640,10368323564041,0), 
  (65140319,10363915082858,0), (68561640,49871150485291,1), (71555519,27490872228233,0), (82733400,30591595232641,0), (83134080,3394753822441,0), (88792319,22980040720358,0), 
  (91173600,22075332699016,1), (96681600,44266871058391,0), (103620719,24162582157358,1), (105964319,34398767607233,1), (106887600,28798896661516,0), (109204319,7512066323483,0), 
  (109385640,42970054215916,1), (111067319,16789073678483,0), (112606319,50743071689108,0), (119875680,24669167839066,0), (122472000,25946292445516,0), (124032719,8694607760483,0), 
  (124694640,47253493279666,1), (126376319,18930793210358,0), (131479319,1321099281608,0), (132791519,36057750355733,1), (137894519,18448056426983,0), (138866400,27973938027016,0), 
  (139267080,777096616816,1), (147306600,19457675493391,1), (152814600,41649213852766,1), (153203519,20589775958858,0), (155131319,13937224919108,0), (158695319,17344334297858,1), 
  (168399000,38796609636766,1), (169959719,15119766356108,1), (180091080,48846801665566,1), (189896400,5604867360766,1), (190371719,54622593277358,1), (193233600,32307992684641,0), 
  (199130519,27014934554483,0), (204622319,23769492893483,1), (205680719,1793511491108,0), (211729680,50369802221566,1), (213127319,49390804330358,0), (221935680,34901827824691,0), 
  (231195719,23686644483608,0), (231857640,22266765407791,1), (236224080,46229144459941,0), (236779319,7036128649733,0), (240181319,50267134015358,1), (245284319,32657440086608,1), 
  (246029400,2987210155141,0), (246146040,33594082043041,0), (246430080,30761170063066,0), (251607719,8218670086733,1), (256235400,42490037076391,1), (257191319,46538955570983,1), 
  (259572600,14222361082141,0), (260366519,35581812681983,1), (265696319,17189465689733,0), (267862680,47752145015941,0), (272019719,47721497007983,0), (275562000,13809881764891,0), 
  (277784640,35117082599041,0), (279466319,40347988529108,0), (280778519,20113838285108,0), (300396600,7321264812766,1), (302279040,30976424837416,1), (312368400,39872379870766,1), 
  (316110600,14044828775266,0), (323711640,47967399790291,1), (338358719,38678681206733,0), (352220519,48432129873233,1), (352609319,7825580822858,0), (356529600,4703607607141,1), 
  (362037600,26895145966516,0), (367529519,50573849405108,0), (377622000,24042541750516,1), (384285719,45103839802358,1), (384947640,10130354727166,0), (399520080,18624759382441,1), 
  (404697719,29635865405483,1), (407041319,39872050855358,1), (409325400,30353626395766,0), (412662600,2085950401516,1), (413683319,1245553619108,1), (439360319,38285591942858,0), 
  (441364680,4679785541566,0), (451105319,37020202095983,1), (454507319,25280406143483,0), (455653080,16007102176816,0), (465458400,27735969190141,0), (474303600,21659831555266,0), 
  (480022319,47173539135983,0), (484785000,54026615196766,1), (486345719,22734769136108,0), (487291680,17530102732816,0), (493792319,15361260657233,0), (500207519,32488217802608,1), 
  (500596319,46852470070358,1), (511786080,13389444971191,1), (514722600,12318610387141,0), (521008319,31384495673483,1), (525333600,54261562207141,1), (526111319,13774801744733,0), 
  (543140640,17745357507166,1), (552684719,13691953334858,0), (555028319,23928138784733,1), (557713080,26239762162441,1), (557787719,51053060724233,0), (561443519,41055095930108,1), 
  (561670319,40272442866608,1), (567518400,37968629175766,1), (567919080,10771787765566,1), (587347319,22341679872233,0), (594454680,47514176179066,1), (602267519,10119147136358,1), 
  (604195319,3466596096608,1), (607597319,46697601462233,0), (613562040,26455016936791,0), (624607319,42969423017858,0), (632091600,26834709436516,1), (633857400,19882997573266,1), 
  (634332719,6790857065483,0), (637599600,49026247795891,1), (641779319,54388149904733,0), (642978000,6670816658641,0), (643091519,34153999660733,1), (650587680,44896518973441,1), 
  (653184000,46173643579891,1), (660509640,32261456556541,0), (665431319,12033474224108,1), (669695040,23837359731166,0), (674098319,52801690992233,0), (679901040,8369385334291,0), 
  (680259719,13216015661108,1), (696514680,2776034846566,1), (699111000,4053159453016,0), (706436640,45111773747791,0), (709317000,43555986374266,0), (721083719,37250868185483,0), 
  (728530319,29877359706608,0), (730814400,10364244098266,0), (730931040,40971115986166,0), (734945519,47004316851983,0), (735334319,6397767801608,1), (740437319,43758875190983,0), 
  (746598719,4173199859858,0), (749865600,43790933384641,1), (752363640,2991289620916,0), (752647680,158377640941,1), (761907719,6314919391733,0), (767010719,43676026781108,1), 
  (772113719,26066332852358,1), (772594319,27025510947233,0), (775769519,16068368058233,0), (775996319,15285714994733,0), (780872519,53429475447608,1), (785181600,14698298755891,0), 
  (787422719,28208052384233,0), (790689600,36889837115266,0), (800895600,21421862718391,0), (801673319,52325753318483,0), (803677680,32760108292816,0), (808496640,373632415291,1), 
  (813883680,17292133895941,0), (816593519,40103220582608,1), (822085319,36857778921608,0), (823069080,8868037070566,0), (833349719,34633210979858,0), (838933319,17982695145983,0), 
  (842335319,6242899193483,0), (857028600,18804205512766,0), (859810680,30142451087191,1), (861208319,11791728104108,0), (862520519,46528379178233,1), (869732640,17507388670291,1), 
  (870016680,14674476690316,0), (877829519,48670098710108,1), (884305080,26001793325566,1), (888424319,27814963120358,1), (889124040,48586118766166,1), (894110400,37730660338891,1), 
  (902955600,31654522704016,0), (915943680,27524793881566,1), (935409719,12264140313608,0), (940037400,50580977530141,0), (940438080,23384136119941,1), (942856319,4890631834733,0), 
  (943374600,22313301535891,1), (959088600,29036865498391,1), (964580519,24159308511983,0), (969570000,6432847821766,1), (971792640,27740048655916,0), (972076680,24907136675941,1), 
  (981336719,18689298909233,0), (981998640,12272074259041,0), (986439719,1079604980483,1), (986920319,2038783075358,0), (995425319,27660094512233,1), (996287040,23599390894291,1), 
  (996571080,20766478914316,1), (1001748719,3221324512358,0), (1010118600,6667794832141,0), (1015999319,27339025446608,0), (1023106680,2538066009691,1), (1025703000,3815190616141,1), 
  (1036411319,11871051049733,1), (1042214040,36449708085541,0), (1047675719,9646483107983,1), (1050537600,52297374982141,1), (1052303400,45345663118891,1), (1052420040,20981733688666,1), 
  (1060743600,36829400585266,0), (1062509400,29877688722016,1), (1062984719,11788202639858,0), (1066251600,4050137626516,1), (1069033680,15388383200941,1), (1070431319,4414694160983,0), 
  (1075534319,41775801550358,1), (1076846519,21541651306358,0), (1077073319,20758998242858,1), (1083396719,51291029561108,1), (1090843319,43917521082233,1), (1092155519,23683370838233,1), 
  (1093528080,11247725439316,1), (1102361519,43434784298858,1), (1102750319,2828235248483,0), (1103333400,22976592452641,0), (1114495319,1562845401608,0), (1116876600,34211743379641,1), 
  (1117670519,45576503830733,1), (1122384600,1432480420891,0), (1125166680,12770725995316,0), (1127763000,14047850601766,1), (1134426719,40106494227983,0), (1143412319,11716182441608,0), 
  (1149661080,8630068233691,0), (1157182319,34874705280983,0), (1159466400,20358935247016,1), (1163597519,52001662426358,1), (1168311600,14282797612141,1), (1178793000,46649581253641,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 40043043393979, [
  (1428840,26472473856454,1), (2284319,42515885801702,1), (3207600,67914860116729,0), (3985319,70358239716077,0), (5443319,26164027153577,1), (5686319,18798325059827,1), 
  (6123600,49942547007979,0), (6531840,34722060201454,1), (6632280,6400444604179,1), (6804000,24575068997104,0), (7144319,54006381067952,1), (8845319,2446466411702,0), 
  (9013680,36717674422054,1), (9671400,25429490439979,0), (10034280,38367591691054,0), (10546319,30288820326077,1), (10714680,13000113680179,0), (11372400,1711929698104,1), 
  (11634840,42971646546454,1), (11735280,14650030949179,1), (12415680,68684821508929,1), (14191319,78607826061077,0), (15137280,46617178036054,1), (15649319,34413613498577,0), 
  (15892319,27047911404827,0), (17350319,62255967412952,0), (17518680,76934407853929,1), (17593319,54890265319202,1), (18030600,42724158956104,1), (18176400,65646223871854,0), 
  (18539280,78584325122929,0), (18711000,17356680945229,1), (19051319,10696052756702,1), (19219680,53216847112054,0), (19294319,3330350662952,0), (19877400,41928663129979,1), 
  (20995319,31172704577327,1), (21432600,74691306042979,1), (21918600,45228497667979,0), (22113000,49323828032104,1), (22696319,59015058491702,1), (23279400,73895810216854,0), 
  (23619600,21510936926104,0), (24397319,7455143835452,0), (26098319,35297497749827,1), (27216000,57573414377104,1), (27556319,70505553757952,0), (27799319,63139851664202,1), 
  (27964440,69370322850454,0), (28722600,29760523271104,0), (29425680,69716019802054,0), (30423600,6042962529229,0), (30958319,46787993016077,0), (31201319,39422290922327,0), 
  (32124600,61727670357979,0), (34768440,53902348453579,0), (36304319,43547084094827,0), (36469440,30184787711704,0), (36887400,42959861423104,1), (37149840,4817309700829,1), 
  (37762319,78755140102952,1), (38005319,71389438009202,0), (38850840,60502017529579,0), (39706319,19829523352952,1), (41164319,55037579361077,1), (41407319,47671877267327,0), 
  (42330600,78226843047979,1), (43953840,68751603874579,0), (45927000,34887051928354,1), (46267319,59162372533577,1), (47456280,72397135364179,0), (47968319,7602457877327,1), 
  (48136680,47029657353304,0), (48211319,236755783577,0), (48376440,22966399659829,0), (49157280,48679574622304,1), (49669319,35444811791702,0), (49837680,23312096611429,1), 
  (50757840,53283629477704,0), (50858280,24962013880429,0), (51613319,55921463612327,0), (52050600,44786555542354,1), (52559280,1244453138554,0), (53071319,11727251049827,1), 
  (53314319,4361548956077,1), (53751600,21068994800479,1), (54260280,56929160967304,0), (54432000,75103785360229,1), (55015319,32203902870452,1), (55598400,20273498974354,1), 
  (56641680,7844122214554,1), (56716319,60046256784827,0), (57662280,9494039483554,1), (57834000,27668663876479,1), (58417319,8486342128577,1), (58854600,29318581145479,0), 
  (59000400,52240646061229,0), (59363280,65178747312304,1), (59535000,3951103134604,0), (59875319,43694398136702,0), (60118319,36328696042952,0), (60555600,5601020403604,1), 
  (61064280,41461186570429,0), (61236000,59635810963354,1), (61819319,64171049957327,1), (62256600,61285728232354,0), (64638000,12200689479604,0), (65146680,48060855646429,0), 
  (65658600,13850606748604,0), (65804400,36772671664354,1), (66679319,75661545223577,0), (66847680,24343294904554,0), (67845600,40072506202354,1), (68380319,24101630567327,0), 
  (68623319,16735928473577,1), (69206400,68739818751229,0), (69546600,16354945460479,0), (70081319,51943984481702,1), (71247600,72039653289229,0), (71782319,384069825452,1), 
  (72462600,77784900922354,0), (72608400,21304697267479,0), (73483319,28226423739827,1), (73726319,20860721646077,1), (74649600,24604531805479,0), (77128319,76545429474827,1), 
  (77293440,16779209901079,0), (77973840,70814000460829,0), (78051600,56571678892354,0), (78829319,24985514818577,1), (78994440,72463917729829,1), (79752600,32854118150479,1), 
  (80530319,52827868732952,0), (80695440,48746356987954,1), (81453600,9136557408604,0), (81988319,8633656170452,0), (82396440,25028796246079,0), (83689319,36476010084827,0), 
  (83932319,29110307991077,0), (84097440,1311235504204,0), (84777840,55346026063954,0), (85390319,64318363999202,0), (85798440,56995943332954,0), (86579280,3306849724804,1), 
  (87091319,12758449342952,0), (87334319,5392747249202,1), (88280280,58991557553554,0), (89035319,33235101163577,1), (90736319,61077455077952,1), (91682280,11556436069804,0), 
  (91854000,29731060462729,1), (92437319,9517540421702,0), (93555000,6013499720854,1), (93895319,44725596429827,1), (94063680,41873665887679,1), (94138319,37359894336077,1), 
  (95596319,72567950344202,0), (95839319,65202248250452,1), (97297319,21008035687952,0), (97540319,13642333594202,1), (97977600,39630564076729,1), (98486280,75490730243554,1), 
  (98998319,48850389602327,1), (99241319,41484687508577,1), (99678600,15913003334854,0), (100699319,76692743516702,0), (100942319,69327041422952,1), (101525400,15117507508729,1), 
  (101888280,28055608759804,0), (102400319,25132828860452,0), (102568680,2688130748929,0), (102643319,17767126766702,1), (103226400,70802215337479,1), (104269680,58372838577679,1), 
  (104927400,47084654595604,1), (105290280,60022755846679,1), (105462000,78197380239604,1), (106045319,73451834595452,0), (106210440,10592020142329,0), (106482600,445028937979,1), 
  (107503319,29257622032952,0), (107671680,10937717093929,0), (107746319,21891919939202,0), (109204319,57099975947327,0), (109372680,66622424922679,0), (109447319,49734273853577,1), 
  (110030400,55334240940604,0), (110905319,5540061291077,0), (112606319,33382415205452,1), (112774680,19187303438929,1), (112849319,26016713111702,1), (113014440,74526314316079,0), 
  (113286600,64379323111729,0), (113772600,34916514736729,0), (114307319,61224769119827,0), (114550319,53859067026077,0), (115133400,63583827285604,0), (116008319,9664854463577,0), 
  (116251319,2299152369827,0), (116688600,16944201627979,1), (116834400,39866266543729,0), (117709319,37507208377952,1), (119410319,65349562292327,0), (119653319,57983860198577,0), 
  (119818440,59058339919204,1), (120236400,71833413630604,1), (121111319,13789647636077,1), (122199840,9973301166454,0), (122277600,75133248168604,1), (123055319,34266299456702,0), 
  (123220440,11623218435454,0), (123978600,51415687426729,0), (124756319,62108653371077,1), (124921440,67307926264204,0), (126214319,17914440808577,0), (126457319,10548738714827,1), 
  (126622440,43590365522329,1), (127302840,18222887511454,1), (127380600,3980565942979,1), (127915319,45756794722952,1), (128158319,38391092629202,0), (128323440,19872804780454,1), 
  (129616319,73599148637327,0), (129859319,66233446543577,0), (130805280,21868419001054,1), (130977000,40043043393979,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 12592742671627, [
  (12538919,81135937149326,0), (13961160,57062981309452,1), (17884800,960132682627,0), (23221199,66604533437501,1), (40848300,94313907572002,0), (46184699,50226678193751,0), 
  (55010459,22500095785226,0), (55622700,90187381293127,0), (67894200,75351990723127,0), (73483319,80506819535201,0), (91752059,21517424470601,0), (113469660,125304044825077,1), 
  (123900959,99476015430851,1), (150504480,67129787458852,0), (159396660,59792623850077,0), (170187599,62673848179001,0), (171460919,119922857821826,0), (177767460,58809952535452,1), 
  (178629300,23889130023877,0), (183606059,82115488872476,1), (194424419,103545002578076,0), (201592800,117242904913252,0), (205675200,4927213175002,0), (208678680,42999747399727,1), 
  (211264319,108349173449576,0), (216039960,46253596848577,0), (216114599,29918137691501,1), (216367200,113116378634377,0), (221980500,116319159215377,1), (228638700,98280988064377,0), 
  (229533059,49359778384976,0), (229892699,45313321620626,1), (229926719,85830922319201,1), (235941660,34679912476327,1), (252856199,28935466376876,1), (257191319,75593462962076,0), 
  (265137419,27089014844951,1), (274214160,22123556789452,1), (275819699,12557611133126,1), (275853719,53075211831701,1), (297177660,115477331678827,1), (298783199,122289241266251,1), 
  (311064419,120442789734326,1), (311248980,90058784800102,1), (321746699,105911386022501,1), (324064800,26618772564502,1), (328147200,40412566203127,0), (338511960,81738949876702,1), 
  (338839200,22492246285627,1), (351110700,7656855715627,1), (376499459,45429093126476,0), (422426459,12673382638976,0), (436204559,28068566568101,1), (438347700,90733309801252,1), 
  (445749599,118358556007751,1), (448845419,22175658271826,1), (459168059,11690711324351,1), (459561719,48161855258576,0), (461845800,82303480393252,0), (468713099,101980700764001,1), 
  (468931680,8060322879727,0), (476620200,78176954114377,1), (494772419,115529433161201,0), (505197000,48624024207877,0), (509789819,21546540657701,0), (517735919,99151577917451,1), 
  (519158160,93094262845702,0), (528160500,15868313720377,1), (528452219,125137774904201,1), (533229480,67675715966977,0), (537603599,52847135032751,1), (538876919,110096144675576,0), 
  (543469500,36067668521002,1), (548538480,87875070767602,0), (551415719,108759919660451,1), (561354300,24435058532002,1), (571501980,55119360280102,1), (574345199,51864463718126,0), 
  (576128700,20308532253127,0), (586626419,50018012186201,0), (588400200,5473141683127,1), (597308699,35486608474376,0), (598764960,46799525356702,1), (606134459,7760026065851,0), 
  (611363700,98826916572502,1), (614367180,10789965420352,0), (627669000,84109377236002,1), (643235699,2730897986876,1), (652061459,101113800955226,1), (656939160,22669485297577,1), 
  (665941500,71553021549127,1), (679902660,116023260186952,1), (697988459,68358090467726,1), (706789800,27164701072627,1), (721236960,82284878384827,0), (721311599,47933778459626,0), 
  (721564200,23038174793752,1), (722098800,47364055873252,1), (734730059,67375419153101,0), (739424819,109986958973951,0), (757693559,50997563909351,0), (759509460,69728522697952,1), 
  (772108200,121755913913752,1), (775111680,33718962761602,1), (780657059,34619708665601,1), (790202099,124909698105251,1), (791475419,56049222371201,0), (802374660,25399127838202,1), 
  (816261419,12348945125576,0), (831278819,44475537998951,0), (836129099,92153987617751,0), (837402419,23293511883701,0), (881981460,105213875726077,1), (882308700,45967172135002,0), 
  (882843300,70293053214502,0), (885151919,89324864771201,0), (889929180,122159381077852,0), (897617700,66166526935627,0), (904659959,47066878650851,1), (909889200,51331136365627,0), 
  (912892680,89403670590352,0), (931263480,88420999275727,0), (935856180,56647960102852,0), (940155660,81083835666952,1), (941761199,42037750571876,0), (963119160,48328125179452,1), 
  (973550459,124042798296476,0), (973910099,119996341532126,1), (987722219,49799640782951,1), (992023319,55940036669576,1), (994088700,99372845080627,0), (1005315300,105778406242627,0), 
  (1014986819,39562181425826,0), (1019762460,34789098177952,1), (1025703000,104854660544752,1), (1032361200,86816489393752,1), (1035364680,124889023618477,1), (1042800599,70862775800876,0), 
  (1048666500,72098950057252,1), (1056219059,90304416494351,1), (1068859919,84411508198076,1), (1073637180,112332667931602,0), (1079576219,110397705184826,1), (1086939000,59542594370377,1), 
  (1088727599,38107065313376,0), (1100900160,104012833008202,0), (1102539719,94019849941076,1), (1104823800,47909984381377,0), (1111691099,21729210069626,0), (1114971480,78594286129477,1), 
  (1119270960,103030161693577,1), (1125469199,37124393998751,0), (1131869700,28948067532502,0), (1137750419,35277942466826,1), (1142234460,70274451206077,0), (1143096300,35353628694502,0), 
  (1158891419,46222509224951,1), (1160713919,18900087223076,1), (1170142200,16391711845627,0), (1171396199,4368683511251,1), (1171430219,44886284209826,0), (1173145680,54464246070352,0), 
  (1186447500,1674172509127,0), (1194359699,114100313644376,0), (1206640919,112253862112451,0), (1211418180,41907890383477,0), (1214479980,20725864268227,0), (1252752480,8169508581352,0), 
  (1265568300,70838981722627,1), (1280015460,125959159034827,1), (1292614200,51877064873752,1), (1295399099,16815853496501,0), (1296672419,74064863139326,1), (1303306200,33956744956252,0), 
  (1309211219,72728638124201,0), (1313512319,78869034010826,0), (1315577700,19121354386252,0), (1318362599,437998252751,1), (1319635919,57687007895576,1), (1331781059,19879638946226,1), 
  (1332174719,56350782880451,0), (1347192000,24603169850377,1), (1352260980,76410572096977,1), (1354744559,3501783702476,0), (1361153160,69073408488202,1), (1364289599,93791773142126,0), 
  (1365076800,12970559861377,0), (1365562919,24931297408076,0), (1377708059,113233413835601,0), (1378101719,23595072392951,0), (1379523960,68090737173577,0), (1379851200,8844033582502,0), 
  (1384116660,36317698000702,1), (1401031199,92809101827501,0), (1405366319,13357613035826,1), (1411489919,118285072297451,1), (1413312419,90962650295576,0), (1423635059,80477703348101,0), 
  (1423994699,76431246583751,0), (1424028719,116948847282326,0), (1426312800,93767979063877,0), (1433398680,19524821550352,1), (1440759960,22778670999202,1), (1441087200,89641452785002,1), 
  (1446700500,92844233366002,1), (1446958199,60053391340001,0), (1453358700,74806062215002,1), (1456362180,112878596439727,0), (1460661660,11204986626952,1), (1469562059,47721992860601,0), 
  (1483625160,104558761516327,0), (1510512300,15700202402002,1), (1524959460,70820379714202,1), (1535968980,66583858950727,1), (1540595700,31773030923752,0), (1563231960,58264024027327,0), 
  (1563559200,125126805813127,0), (1570601459,76547018089601,1), (1589074319,8444256462701,1), (1595197919,113371715724326,1), (1607343059,75564346774976,0), (1612037819,118175886595826,1), 
  (1616888099,39744850837751,0), (1617106680,9698108404102,0), (1621406160,34133983968202,0), (1630306559,59186491531226,0), (1630408500,83017520219752,0), (1630700219,95657635465451,0), 
  (1635001319,101798031352076,1), (1641124919,80616005236826,1), (1653270059,42808636287476,0), (1653663719,79279780221701,0), (1657964819,85420176108326,0), (1664088419,64238149993076,0), 
  (1671256800,38629199743252,1), (1675339200,52422993381877,1), (1676627219,62901924977951,0), (1685703960,93749377055452,0), (1687051919,47860294749326,1), (1688874419,20537872747451,1), 
  (1693651680,110694882407227,0), (1699556699,6006469035626,1), (1701012960,113948731856077,1), (1701340200,54702028265002,1), (1711837919,4160017503701,0), (1713611700,39866637695002,1), 
  (1716615180,77939171919727,1), (1722520199,115738099168751,0), (1722554219,30146214490451,0), (1731705599,83965059995876,1), (1732978919,15104584261826,0), (1734801419,113891647636826,1), 
  (1739578680,45183461432227,0), (1743878160,69619336996327,0), (1745483699,99360243925001,1), (1745517719,13768359246701,1), (1754309459,71633661516476,0), (1757764919,97513792393076,0), 
  (1766841660,36863626508827,1), (1768189500,12592742671627,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 15142113497989, [
  (4592819,66988539335957,1), (7246260,87430327020514,0), (13413600,15994801834489,0), (16431660,104463296474014,1), (34274459,47401086626132,0), (39395160,20936234730889,1), 
  (45927000,100306960765489,1), (47457900,103145789007739,0), (59340600,101159649101989,0), (62358660,63518658364639,1), (70421400,19618727264614,1), (81137819,11849760015332,0), 
  (83592119,36144445180082,1), (84794159,94241752623257,0), (90867539,65709853452482,0), (91854000,59362322656114,0), (93384900,62201150898364,0), (99100260,5541050801764,0), 
  (108285660,22574020255264,1), (122063760,48123474435514,1), (131249160,65156443889014,1), (137781000,18417684546739,0), (139311900,21256512788989,1), (145027260,90705898069264,0), 
  (151194600,19270372883239,1), (160137119,107115151236332,0), (170950619,53085559995707,0), (172991819,97014607282832,0), (182721539,24765215343107,1), (231165900,65476721947114,1), 
  (236682119,51976371915707,0), (251612039,88638850793732,0), (256073519,27919122324332,1), (257191319,48972898567832,0), (259266539,95735921399357,0), (288975600,22545943931989,1), 
  (291993660,111014438571514,1), (300056400,67114507471489,0), (302131739,9370031413982,1), (320881619,3934663200707,1), (321489000,106858102862989,1), (326081819,112846534018457,0), 
  (328536119,11031733806332,1), (328735260,53036831008639,0), (331194420,78415054279039,1), (331695119,76014557336957,0), (333736319,119943604624082,1), (340273019,105986898986207,1), 
  (357866100,24183729456364,0), (367416000,65913464753614,0), (386331239,87437808075857,0), (389772119,67808298651332,0), (390974159,125905606094507,1), (406283159,13990261928882,1), 
  (410281319,64804825303457,0), (412356539,111567848134982,1), (416818019,50848119665582,0), (423048420,122635263437164,1), (429818400,31499171465239,1), (436826520,22075232240539,1), 
  (475173659,77863897379507,1), (475745400,116664018732739,0), (481626119,26863660541957,0), (482753520,107240079508039,1), (486826319,9666045982832,0), (489280619,33960731147582,1), 
  (490482659,92058038590757,0), (491938920,124273048961539,0), (492439619,98943554678207,0), (493363019,121818825721832,0), (521672400,75719380623364,1), (528680520,66295441398664,1), 
  (544635900,118301804257114,0), (547075739,110366805417107,0), (551124000,28244397692989,1), (551718659,22725118058882,1), (555716819,73539681433457,0), (558171119,97834366598207,1), 
  (559373159,29822188664507,1), (560829420,125910834485914,0), (561330119,36707704751957,1), (565825619,104931437203832,0), (567599400,34774742513989,0), (583792920,42383772742789,0), 
  (597571020,67933226923039,1), (613526400,119939589781489,0), (615966239,48130955490857,1), (616016459,82340511146132,1), (629719920,1439134633414,0), (634716119,42695587277582,0), 
  (635918159,100792894720757,1), (636489900,36412528038364,0), (643572659,107889965326382,1), (652683420,44021558267164,0), (661762019,25735408291832,1), (682416900,121577375305864,0), 
  (689425020,112153436081164,1), (692561459,27201731825507,0), (698610420,3076920157789,0), (700215959,34298802431132,0), (712463159,45654115400132,1), (713399400,76941220617739,1), 
  (718915619,120763363939457,0), (720117659,52751186005757,1), (721573920,45659343791539,1), (726570119,1750949168207,0), (727772159,59848256611382,1), (728343900,80632737196489,0), 
  (735352020,71208797971789,0), (738307019,96706114348082,0), (751307400,123215160830239,1), (758315520,113791221605539,0), (759326400,35996582508364,0), (769056239,63962882226482,1), 
  (771209100,34010442602614,0), (776760959,105269508487382,0), (781279020,30264159862414,0), (796662659,123721892062007,0), (797234400,82270522720864,1), (799543019,27373193816207,1), 
  (803115119,72721655224457,0), (804317159,4709477290757,0), (805253400,121161429775864,0), (806274119,11594993378207,0), (813928619,18692063983832,1), (814852019,41567335027457,1), 
  (817136100,119175289870114,1), (822506519,48664405633082,0), (843161400,41325884611489,0), (863063100,78230651760739,1), (872005619,10485805298207,1), (873207659,68583112741382,0), 
  (875164619,75468628828832,0), (879660119,17582875903832,0), (880862159,75680183347007,0), (886026600,120813075394489,1), (890473619,89662770040082,1), (891397019,112538041083707,0), 
  (897107400,39272153557114,1), (902822760,108721538837389,1), (912008160,125754508290889,0), (917553539,75536566598732,0), (929850959,121101435223007,0), (931953600,79868437285114,0), 
  (934971660,42227446547764,0), (935015400,85546093769614,1), (937505459,2089020451757,0), (942023520,76122154544914,0), (945109739,101086020778982,0), (948749760,67776900728014,1), 
  (956205119,88553581960082,1), (957935160,84809870181514,1), (960287519,50302191157457,0), (965997900,40909939081489,0), (974673119,41621061325082,0), (975596519,64496332368707,0), 
  (977880600,38923799175739,1), (980898660,1282808438389,1), (994098539,20397787278107,1), (1006395959,65962655902382,0), (1010394000,123235958106739,1), (1014000239,38850170852732,0), 
  (1021704959,80156797113632,0), (1023807600,124088646443239,1), (1026825660,86447655705889,1), (1032750119,33414802639457,1), (1034888400,42547724605864,1), (1043563619,105494696775707,0), 
  (1046771100,40561584700114,0), (1049789160,2920593962764,0), (1051218119,112591767381332,0), (1052141519,9357553048082,1), (1059796019,16454623653707,0), (1078298039,98465563939982,0), 
  (1086530760,71052471776764,0), (1090595459,17920947187382,0), (1092698100,125726431967614,0), (1098199739,116917947514607,1), (1102248000,41346681887989,0), (1109494260,113634895410514,0), 
  (1120108619,50355917455082,0), (1121032019,73231188498707,1), (1127763119,57452988060707,0), (1136341019,87425329709957,1), (1138625100,84781793858239,0), (1154843039,43326784619357,1), 
  (1161588600,1254732115114,0), (1167140459,88891653243632,0), (1171138500,42984467412364,0), (1172669400,45823295654614,1), (1174744739,61779168193982,0), (1174794959,95988723849257,1), 
  (1196653619,121326623511332,1), (1205231519,25189479783707,0), (1212886019,32286550389332,0), (1224311760,74328042825514,0), (1226770920,99706266095914,0), (1231388039,114297490675607,0), 
  (1240029000,44622252936739,0), (1249734420,16179204352789,1), (1258944239,13737459478982,1), (1258994459,47947015134257,0), (1262992500,87204676570489,0), (1280853119,73284914796332,0), 
  (1298203319,5298617917832,0), (1308919500,46260038461114,0), (1316165760,118548251983639,1), (1318624920,17816989877164,0), (1320230459,104723579979257,1), (1322333100,47112726797614,0), 
  (1327884959,111820650584882,1), (1331883000,88842462094864,0), (1335489239,84708165535232,1), (1341588420,60399413510914,1), (1348358400,95372806915864,1), (1355366520,85948867691164,1), 
  (1364551920,102981837144664,1), (1382402819,83366394579707,0), (1392132539,11117002639982,1), (1394285400,54428168806489,1), (1410478920,62037199035289,0), (1412084459,63778941869882,0), 
  (1433442420,104619622669039,0), (1447220520,4059591472414,1), (1456405920,21092560925914,1), (1458947819,28227615259082,0), (1463132160,12747307109014,1), (1468677539,82087708696232,0), 
  (1480974959,1543091943632,0), (1486139400,98648377964614,0), (1493147520,89224438739914,0), (1525296420,22730346450289,0), (1537568039,19851858769982,1), (1539074520,48279800630539,0), 
  (1548259920,65312770084039,1), (1572828959,86707939211132,1), (1577993400,16759101745864,1), (1585001520,7335162521164,1), (1594186920,24368131974664,1), (1600913160,16022878157764,0), 
  (1600956900,59341525379614,1), (1615694159,342049225757,0), (1619692319,51156612600332,0), (1621767539,97919635431857,1), (1629422039,105016706037482,0), (1641719459,24472089284882,1), 
  (1646840160,101187725425264,0), (1676855520,51555371679289,1), (1677866400,99870217958989,1), (1689749100,97884078053239,1), (1699819020,94137795313039,1), (1705967039,49877926716857,1), 
  (1721276039,64072067928107,0), (1723793400,58925579849614,0), (1725918959,102539865946757,1), (1738694160,19298449206514,0), (1745746020,53193157203664,1), (1761657660,61880872840264,1), 
  (1765127819,59891468730332,0), (1768189500,15142113497989,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 94686942240692, [
  (3071639,68493623168371,1), (5759219,116634812189296,1), (14900879,19727822609896,1), (15309000,25354021708817,1), (26035139,111076046802121,1), (28678979,95721070940896,0), 
  (30618000,82130586553817,1), (37864379,62310246243646,0), (39973500,18742220888192,1), (45927000,12797666021942,0), (60827879,104892669877396,0), (64233000,88028925250067,0), 
  (71962139,70131408692746,1), (83791379,21365608134271,0), (85900500,62962430046317,1), (94551419,3845982410671,0), (116518500,50406074359442,0), (120532979,13831794722146,0), 
  (129718379,106530455401771,1), (140778000,119692778721317,0), (143496479,56414218355896,1), (147136500,37849718672567,0), (152681879,23003393658646,0), (158071500,6341844775067,1), 
  (162445500,94626283517567,1), (166459979,98996641989646,1), (166868219,103116582464296,0), (171396000,107136423034442,1), (173380500,63118409620067,0), (186405419,48066191568796,0), 
  (186705000,37803502502567,0), (188689500,119894974465067,1), (193063500,82069927830692,0), (212795219,62171944354921,0), (217323000,25247146815692,0), (227083500,12069761344442,0), 
  (232332419,7121553459421,0), (240286500,110411994083192,1), (249925500,94782263091317,0), (255595500,41079073551317,0), (257191319,68832272154046,0), (270904500,97855638396317,1), 
  (273010500,56289970502567,0), (303118319,27887634044671,1), (304649219,106392153513046,1), (306058500,92780525228192,1), (313426379,68861388341146,0), (321367500,23447604696317,1), 
  (324186419,51341762617546,1), (327612719,22865091769921,0), (336676500,80224169541317,1), (336798000,82676515061942,0), (349045319,113052481312171,1), (350167979,61327574929021,0), 
  (350576219,65447515403671,1), (351985500,10891249009442,1), (367294500,67667813854442,1), (367416000,70120159375067,1), (376771500,6731793709442,0), (394972319,72107843202796,0), 
  (396503219,24502877294296,0), (413343000,114340368533192,1), (425600039,44909511617371,1), (446958000,120238707229442,0), (453316500,38395647180692,0), (461967419,54617333666296,1), 
  (462267000,50905786697567,1), (468625500,95172212025692,1), (488357219,68723086452421,0), (492885000,38349431010692,1), (494869500,120440902973192,0), (499243500,82615856338817,0), 
  (508194000,95125995855692,1), (517454039,89129720775496,1), (530857919,56255119190671,0), (531232139,39013483729621,0), (546466500,110957922591317,1), (548572500,69392254697567,0), 
  (557247719,70360871976796,0), (568134000,85891427387567,1), (577084500,98401566904442,1), (577159139,124178330997121,1), (578680319,34438776142171,0), (583443000,16558506855692,0), 
  (586344539,90767506299871,0), (592393500,29068646372567,0), (602810219,88792458274921,1), (607702500,85845211217567,0), (612238500,93326453736317,0), (623011500,16512290685692,0), 
  (623086139,83233692887746,1), (624607319,119603623409671,0), (627547500,23993533204442,0), (648737219,47847820165546,1), (655235039,92405291824246,0), (655614000,86047406961317,1), 
  (658165500,11437177517567,1), (670923000,16714486429442,0), (678198539,8878230081121,0), (686232000,73491051274442,1), (688783500,124990307207567,1), (691976639,84871478412121,0), 
  (694664219,6903182056171,1), (709317000,34998758685692,0), (717627719,49485605689921,1), (724125539,94043077348621,0), (724626000,91775323530692,0), (739935000,22442402998817,1), 
  (740591219,92068029323671,0), (744187500,108274496220692,0), (747089039,10516015605496,1), (759496500,38941575688817,1), (770553000,9886047311942,0), (774805500,95718140533817,1), 
  (783756000,108228280050692,1), (783830639,2982202193371,1), (786518219,51123391214296,0), (793016039,95680862872996,1), (799065000,38895359518817,0), (808315319,81934556349046,1), 
  (809481719,93705814848046,1), (815979539,12153801129871,1), (829757639,88147049460871,1), (836041500,70605429160067,1), (852721139,4619987717746,0), (855408719,52761176738671,1), 
  (859005000,29660791050692,1), (875684639,47202411351496,0), (883264500,98947495412567,0), (889623000,17104435363817,1), (901335719,11816538629296,1), (904932000,73881000208817,1), 
  (913882500,86391139725692,0), (924255479,117012282757771,1), (924299219,54398962263046,1), (929191500,17058219193817,1), (933440879,83601458060521,0), (933727500,24539461712567,1), 
  (944200919,66081832336921,1), (944500500,73834784038817,0), (956404379,74396317396,0), (961794000,86593335469442,1), (964345500,11983106025692,0), (970182479,76067644648396,1), 
  (970226219,13454324153671,1), (970590719,80187585123046,1), (975118500,61278428351942,0), (979367879,42656819951146,1), (979654500,68759670870692,0), (979776000,71212016391317,1), 
  (990127919,25137194227546,0), (992412000,74036979782567,1), (994963500,125536235715692,1), (1002331379,85239243584896,0), (1005736500,48722072665067,0), (1007721000,4704059250692,1), 
  (1010394000,58655660704442,0), (1016153219,98619171421171,0), (1016517719,39242947013671,1), (1021045500,105498637510067,1), (1025703000,115432225549442,0), (1030806000,92321252038817,0), 
  (1036054919,110302041495046,0), (1036429139,93060406033996,0), (1038339000,118257188940692,1), (1046115000,22988331506942,1), (1048258379,44294605475521,1), (1059018419,26774979751921,0), 
  (1062444719,124407794281171,0), (1065676500,39487504196942,0), (1071221879,86877029109271,0), (1076733000,10431975820067,1), (1080985500,96264069041942,1), (1092042000,67208540665067,1), 
  (1104945419,111939827019421,1), (1107351000,123985105510067,0), (1107963479,79343215697146,1), (1108007219,16729895202421,0), (1130926979,121925639330896,1), (1150872419,70995188910046,1), 
  (1154298719,42518518062421,1), (1196799419,30050550800671,0), (1219762919,72632974434421,1), (1223189219,44156303586796,1), (1226421000,5094008185067,1), (1245744479,82618786745896,0), 
  (1250680500,74380712546942,0), (1265689919,31688336325046,0), (1265989500,5047792015067,1), (1267585319,50816631385921,0), (1272348000,49314217343192,1), (1283283000,17806343445692,1), 
  (1285834500,69305599378817,1), (1285956000,71757944899442,0), (1287657000,106090782188192,1), (1292079719,45794089111171,0), (1296607500,118600921705067,0), (1298592000,74582908290692,0), 
  (1301265000,2425024367567,1), (1311616919,116853183592546,1), (1313901000,5249987758817,0), (1318275000,93534426501317,1), (1321176539,66200723434246,1), (1329210000,62026552603817,0), 
  (1334580419,33326121849421,0), (1337598479,729510527146,1), (1342534500,36711645486317,0), (1344140039,108783147067996,1), (1359439319,95036840544046,0), (1362501000,103421798370692,0), 
  (1375137000,106246761761942,1), (1382913000,10977904328192,1), (1413030539,110420932592371,0), (1428329819,96674626068421,0), (1429860719,49069660159921,1), (1435994039,26893870849246,0), 
  (1449772139,102887119180246,0), (1458957539,69476294482996,1), (1484564879,96703742255521,1), (1486674000,87529212911942,1), (1495324919,79184116531921,0), (1497220319,98312411592796,0), 
  (1504884539,28531656373621,0), (1520183819,14785349849671,0), (1521350219,26556608348671,0), (1526242500,87482996741942,1), (1527848039,71114080007371,0), (1541626139,20997842961496,1), 
  (1550811539,113696503641121,0), (1566110819,99950197117171,1), (1567277219,111721455616171,1), (1572169500,5593720523192,1), (1587478500,62370285368192,1), (1587553139,106162690228996,0), 
  (1589074319,16423135374046,0), (1592014500,69851527886942,0), (1602787500,119146850213192,0), (1607323500,518607355067,1), (1619702039,115334289165496,1), (1622345879,99979313304271,1), 
  (1622632500,57295172200067,1), (1622754000,59747517720692,1), (1633405500,106590494526317,0), (1633480139,65218052119621,0), (1639764000,24747434477567,0), (1642665539,31807227422371,1), 
  (1653250500,44738816513192,1), (1659131219,29832179397421,0), (1664023500,94034138839442,1), (1668272879,59034675194896,1), (1673784000,80856753368192,1), (1679407139,24273414010246,0), 
  (1688592539,116972074689871,1), (1696626000,37459769738192,0), (1750329000,112520606839442,0), (1750985219,74052388555546,0), (1760126879,103254884353021,1), (1768189500,94686942240692,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 135175893453308, [
  (4071719,21209347384579,1), (4596480,214078603739708,0), (6229559,109580094824554,0), (6577200,135244640006183,0), (7603200,84797764777433,1), (8380919,58194992831329,0), 
  (13331160,57751343175233,0), (14277719,33583726902079,1), (16102919,14622772890079,1), (16843680,148494392296958,1), (18204480,8870143407833,0), (29716200,138420076019933,0), 
  (30169800,171280928294183,1), (31812480,41868488787833,1), (32659319,18816312615454,0), (32797199,1691437172779,0), (32988719,56270089350829,0), (35272800,183655307811683,0), 
  (35721000,221796550075808,1), (38674800,191904894156683,1), (38956680,202116703539458,1), (40206960,218205797585483,1), (40317480,62492454650333,1), (41950559,152890423135804,1), 
  (43003199,14065816690279,1), (43949160,131997620280233,0), (45309960,230580177102983,1), (48754559,161140009480804,1), (49669319,39440278477954,1), (51370319,41502675064204,1), 
  (51823919,57933101201329,1), (52282800,224903239536683,1), (52454160,152621586142733,0), (53814960,12997337253608,0), (60013199,34689782552779,0), (60787800,7320399687308,0), 
  (61009200,29031215814308,0), (61111919,122129287005079,1), (62319960,33621303116108,1), (62812919,124191683591329,1), (66062160,185619931522733,0), (67465559,183826371929554,0), 
  (67497599,186688410959404,1), (68518199,45001765484029,1), (68709719,99580417662079,0), (69514200,49655181676808,0), (71275680,42280968105083,1), (74395800,40318745067308,0), 
  (78019200,70279147539308,0), (79039919,90931446581329,0), (79780680,62904933967583,1), (79822919,144815649453829,1), (81648000,94959160021433,0), (84475559,204450337792054,1), 
  (85719719,120204383524579,0), (87091319,84813003375454,1), (96790680,104152865692583,0), (98533919,167502011902579,1), (101517599,227936342684404,0), (101893680,116527245210083,1), 
  (104101319,105436969237954,1), (106886160,46408161950858,1), (106996680,128901624727583,0), (109663200,94078549415558,0), (111759480,235733767895333,0), (112266000,169205437126433,0), 
  (113740200,156899804161808,0), (114307319,117811348755454,1), (114445199,100686473312779,0), (115391160,67032127813358,1), (115543919,188125977765079,1), (119175959,151240505866804,0), 
  (119739719,161452315249579,1), (120196559,9553860391429,1), (120228599,12415899421279,1), (120264480,18150928045958,1), (120494160,79406507330858,0), (120771000,189829402988933,1), 
  (121249199,108936059657779,1), (121440719,163514711835829,0), (124006680,170149556452583,0), (128827800,172312126587308,1), (128999160,100030473193358,0), (129381959,163614885384304,1), 
  (130402559,21928239908929,1), (130434599,24790278938779,0), (132511680,190773522315083,0), (133471919,156928137341329,0), (137238599,33039865283779,1), (137332800,192936092449808,1), 
  (137504160,120654439055858,0), (138864960,219236995878608,1), (138939599,35102261870029,0), (139822319,148747297549204,1), (142377480,71773239288458,0), (142435800,205310471967308,0), 
  (146009160,141278404918358,1), (147369960,1654156029233,1), (148465199,141934405037779,1), (148656719,196513057215829,1), (151112160,153652784435858,0), (151264919,231436306076329,1), 
  (152472960,14028535546733,0), (154896959,194550834178054,0), (155460719,204762643560829,0), (155874960,22278121891733,0), (155949599,55726227732529,1), (155985480,104771584668458,0), 
  (157161719,206825040147079,1), (159617160,174276750298358,0), (160687919,189926482721329,0), (166123559,65238568220179,1), (167176199,164620767486529,1), (167491919,198176069066329,1), 
  (168172200,50686379969933,1), (168274919,13853466226954,0), (169192919,200238465652579,0), (172959599,76350193595029,0), (176329559,77612947737679,0), (177703200,20863470603683,1), 
  (178438680,63936132260708,1), (178480919,26227845744454,1), (181558800,61973909222933,0), (181780200,83684725349933,0), (183133559,85862534082679,0), (183708000,104239944659558,0), 
  (184186199,185244733349029,0), (184377719,1616579815204,1), (185182200,91934311694933,0), (186202919,220862431515079,0), (186208200,41487436466183,1), (190617959,237861162489304,0), 
  (191181719,9866166160204,0), (191595960,108898778514233,1), (191670599,99036556043779,1), (192213000,124863910522058,1), (194713200,62111402328683,1), (196408919,233236811032579,1), 
  (196809480,203766620808458,1), (197191919,48914208193204,1), (199816200,74485781846183,1), (200551680,117558443503208,1), (203995919,57163794538204,1), (208321200,95109747708683,0), 
  (208680599,119660521906279,0), (209056680,138182409365708,1), (210924000,170236635419558,0), (212050559,120923276048929,0), (213424200,107484127226183,0), (214201919,69538174055704,1), 
  (216826200,115733713571183,0), (217833959,32652702157429,0), (219907199,228555061660279,1), (220903200,178554968317433,0), (221929200,128108093088683,0), (222554160,88687291968983,0), 
  (227657160,101061671486483,0), (227934000,211484567144558,0), (230113199,2722635465904,0), (230434200,148732058951183,1), (230887800,181592911225433,0), (231059160,109311257831483,1), 
  (232129919,38340333631954,0), (232419960,207893814654233,0), (232912919,92224536504454,0), (236162160,121685637348983,0), (236917199,10972221810904,1), (237565559,151859224842679,1), 
  (238933919,46589919976954,0), (239674680,212428686470708,0), (240924960,228517780516733,0), (244495800,214591256605433,1), (246027960,2685354322358,1), (249540480,93428403444083,0), 
  (249598800,226965636122933,0), (249922919,112848502366954,1), (253000800,235215222467933,0), (255490319,50783459702329,0), (255819719,88237236437704,0), (257191319,52845856288579,1), 
  (259635960,35683699702358,1), (264781559,184857570222679,0), (265834199,46032963777154,1), (266608800,30006762136058,1), (266780160,195931914453983,1), (270232200,59967164608058,1), 
  (270564959,96586996331179,0), (272265959,98649392917429,0), (272638199,54282550122154,1), (273318599,198031592183779,1), (275113800,50630727998558,0), (276645960,76931631427358,0), 
  (280498680,73216916898833,0), (283840200,92965509988058,0), (284866200,42518634759308,1), (285601680,85591296416333,1), (290871000,125895108815183,1), (293371200,63142600621808,0), 
  (294106680,106215262278833,0), (297448200,125963855368058,1), (299099160,36096179019608,0), (299376000,146519074677683,1), (300502559,228167898533929,0), (301417319,106468167531079,0), 
  (301555199,89343292088404,1), (301876200,83766566484308,1), (302653919,176782796540704,0), (303571919,124960990254454,1), (303972480,225421784964083,1), (304479000,158893454195183,0), 
  (307338599,1072718196904,1), (308359199,97592878433404,0), (308550719,152171530611454,0), (309922319,116780150462329,1), (315484200,116764911864308,1), (318565199,109967257950904,0), 
  (320581919,145584956116954,0), (321364919,199469158989454,0), (324724680,180461539383833,0), (324996959,162583687091179,1), (326049599,23759080645654,1), (327261719,174857893060204,1), 
  (331077960,208925012947358,0), (335097000,233139731300183,0), (335202959,174958066608679,1), (337138319,149778495842329,0), (338050800,203248075381058,1), (339292919,168271318565704,0), 
  (339582960,229548978809858,0), (343059599,44383046508154,1), (343325160,143340801504608,0), (344080199,140903206744654,1), (344271719,195481858922704,0), (346555800,223872041243558,0), 
  (348580919,232467504369454,0), (353190960,24340518477983,1), (354286199,153277586262154,0), (354477719,207856238440204,0), (354934559,55957783582054,0), (360335160,184588733229608,0), 
  (360385200,40374397038683,0), (360717959,205894015402429,1), (361770599,67069408956904,1), (368890200,60998362901183,1), (370243559,74519352858304,0), (370923959,218268394919929,1), 
  (372859319,193088824153579,1), (372997199,175963948710904,1), (374095919,25196647451329,1), (377395200,81622328763683,0), (378421200,31175453534933,0), (378780599,87693374819404,0), 
  (379663319,201338410498579,0), (379992719,585381522079,1), (384426000,114551927590808,1), (386926200,51799419397433,1), (388954559,97205715307054,0), (388986599,100067754336904,1), 
  (392023919,232205612739454,1), (392931000,135175893453308,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1803354309190781, [
  (3680640,1594372645199681,0), (24018120,749139670163231,1), (29597519,674069036145178,0), (30618000,1710546462809531,0), (36265320,1140788781892106,1), (49523519,201485589810178,1), 
  (61236000,1617738616428281,1), (90833519,581261189763928,1), (91854000,1524930770047031,1), (92547479,61641351951853,0), (97501320,955173089129606,1), (110759519,108677743428928,1), 
  (128119320,862365242748356,0), (152069519,488453343382678,0), (154888200,1320252640265906,0), (171995519,15869897047678,0), (174998999,515635730389453,1), (185506200,1227444793884656,0), 
  (215019479,2019886910596228,1), (216124200,1134636947503406,1), (233231519,2066923302073303,1), (233390279,705727805837728,1), (257191319,829367499089803,0), (274541519,302837650620178,1), 
  (294626279,612919959456478,0), (303895800,725663704450031,1), (318427319,736559652708553,1), (334513800,632855858068781,0), (351086519,1258758468347053,1), (352800479,739138630534978,0), 
  (355862279,520112113075228,0), (371012519,786175022012053,1), (379663319,643751806327303,1), (395749800,447240165306281,0), (398727479,1741463371452478,0), (411301800,1557104156792531,1), 
  (414036479,646330784153728,1), (440899319,550943959946053,1), (441919800,1464296310411281,1), (443475119,604890362080678,1), (450703440,1954467089158931,1), (456985800,261624472543781,1), 
  (503155800,1278680617648781,1), (504711119,512082515699428,1), (511939440,1768851396396431,1), (513906120,1408075379470106,1), (533773800,1185872771267531,1), (536508479,460715091391228,0), 
  (542557440,1676043550015181,1), (544524120,1315267533088856,1), (554804640,2067692661744056,1), (564391800,1093064924886281,0), (565947119,419274669318178,1), (575142120,1222459686707606,1), 
  (597744479,367907245009978,0), (603793440,1490427857252681,1), (616040640,1882076968981556,0), (639916319,1321249084910428,1), (646658640,1789269122600306,1), (657266519,794719236440803,1), 
  (673596000,1905442940210156,1), (677276640,1696461276219056,0), (697614120,851228301182606,1), (707894640,1603653429837806,1), (734832000,1719827247447656,0), (738587279,1011993698895853,0), 
  (762388319,1135633392147928,0), (767248200,1607956964047781,0), (771097320,1057261720148981,1), (799823279,919185852514603,0), (823624319,1042825545766678,1), (826686000,1441403708303906,1), 
  (828484200,1422341271285281,0), (859102200,1329533424904031,0), (920338200,1143917732141531,0), (946873800,920560181850656,1), (955757999,404266314731953,0), (974128799,1233968461380328,1), 
  (1008109800,734944489088156,1), (1016993999,311458468350703,0), (1038727800,642136642706906,1), (1063063440,98310161533931,0), (1069345800,549328796325656,0), (1071144119,725540562376303,1), 
  (1093538999,1267379286077578,0), (1093681440,5502315152681,1), (1096600799,1048352768617828,0), (1115515800,1566384941430656,0), (1139465999,125842775588203,0), (1154774999,1174571439696328,1), 
  (1154917440,1963747873797056,1), (1156884120,1602971856870731,1), (1157836799,955544922236578,1), (1185535440,1870940027415806,0), (1187502120,1510164010489481,0), (1213007519,581997759973303,1), 
  (1228400640,25920041356556,1), (1234381799,1911465739963453,0), (1274243519,489189913592053,1), (1289636640,1984165600000931,1), (1291603320,1623389583074606,0), (1315553519,868965513545803,1), 
  (1317267479,349345675733728,1), (1320254640,1891357753619681,0), (1350872640,1798549907238431,0), (1376789519,776157667164553,1), (1396715519,303574220829553,0), (1410226200,1802853441448406,1), 
  (1418089799,1633042200819703,1), (1439739479,163729982971228,0), (1440844200,1710045595067156,1), (1458110279,993432129619603,1), (1471462200,1617237748685906,0), (1478373120,628489469867606,0), 
  (1499261519,590541974402053,1), (1502080200,1524429902304656,1), (1519187519,117958528067053,0), (1540561799,1447426508057203,0), (1560497519,497734128020803,1), (1562211479,2121975541615603,0), 
  (1570227120,350065930723856,1), (1580582279,807816436857103,0), (1593934200,1246006363160906,0), (1595732519,1073879345793928,1), (1600845120,257258084342606,1), (1604383319,931456130109178,0), 
  (1621733519,404926281639553,0), (1637042519,1453654945747678,0), (1641818279,715008590475853,1), (1651087800,929840966488781,0), (1656968519,981071499412678,1), (1662081120,71642391580106,0), 
  (1668195119,892594685862553,1), (1684683479,1936359848853103,1), (1697257800,1946897111593781,1), (1699992479,841227261554353,1), (1703054279,622200744094603,1), (1718204519,888263653031428,0), 
  (1726855319,745840437346678,0), (1736516999,292896899074453,0), (1736659440,200398792553306,1), (1761228479,748419415173103,0), (1764290279,529392897713353,0), (1767277440,107590946172056,1), 
  (1790667119,706978993100053,1), (1820750519,1175231406603928,1), (1840676519,702647960268928,0), (1840835279,1485313715440228,1), (1850347800,1482857879687531,0), (1851903119,614171146718803,1), 
  (1864636319,1608953408692303,0), (1910563319,467416898202928,1), (1920224999,14473359930703,0), (1925872319,1516145562311053,0), (1934581320,1818286060475231,0), (1959552000,151374643604531,1), 
  (1963232640,2086254231020306,1), (1974375119,428555453956303,0), (1981460999,2065526764956328,0), (1989684119,1477284118064428,0), (1993850640,1993446384639056,1), (2020788000,2109620202248906,0), 
  (2026435320,1539862521331481,0), (2050920119,1384476271683178,0), (2051406000,2016812355867656,1), (2085779279,1114082329915228,1), (2087671320,1354246828568981,1), (2103932999,1879911072193828,1), 
  (2112156119,1291668425301928,0), (2119384440,1184161964194556,0), (2170816319,1144914176786053,1), (2180477999,691970638513828,0), (2180620440,998546271432056,1), (2211238440,905738425050806,0), 
  (2236912200,1440902840561531,1), (2241713999,599162792132578,0), (2263447800,1217545290270656,0), (2294065800,1124737443889406,0), (2305059120,266538868980731,1), (2324683800,1031929597508156,1), 
  (2340235800,2141793588994406,0), (2357100119,920437039776928,1), (2364185999,413547099370078,1), (2385919800,846313904745656,1), (2432089800,1863370049850656,0), (2443792799,1150441399637203,0), 
  (2465442479,1824990433195603,1), (2498963519,776894237373928,1), (2514356640,415712996157806,1), (2571912000,439078967386406,0), (2581573799,2013554370982828,0), (2587914479,1639374740433103,0), 
  (2602530000,346271121005156,0), (2608177320,1920374691494606,0), (2621435519,591278544611428,1), (2636828640,44481610632806,1), (2649150479,1546566894051853,0), (2664459479,451434306753103,1), 
  (2682671519,498470698230178,0), (2696182200,48785144842781,1), (2701126440,1564674134357681,1), (2723981519,878246298183928,1), (2725002000,2118900986887031,0), (2726800200,2099838549868406,1), 
  (2743907519,405662851848928,1), (2757418200,2007030703487156,0), (2762362440,1379058441595181,1), (2786931479,265818613990603,0), (2805302279,1095520760638978,0), (2848167479,173010767609353,1), 
  (2854216440,1100634902451431,0), (2856183120,739858885525106,1), (2879890200,1635799317962156,1), (2886801120,647051039143856,1), (2922998519,1648551423148303,0), (2927774279,909905067876478,1), 
  (2948037120,461435346381356,1), (2954151119,1087491163263178,0), (2970639479,2131256326253728,1), (2983213800,192828814988156,1), (2989010279,817097221495228,1), (2990902320,760276611728981,1), 
  (3015387119,994683316881928,1), (3021520320,667468765347731,0), (3050246279,724289375113978,0), (3065555279,1773018039222103,1), (3076623119,901875470500678,1), (3126716640,703417319939681,1), 
  (3137859119,809067624119428,0), (3211828319,1711042039711678,0), (3227914800,437959380668156,0), (3245508000,541167598405781,0), (3258532800,345151534286906,0), (3289150800,252343687905656,1), 
  (3304702800,1362207679391906,0), (3313486440,1852378458139556,1), (3319768800,159535841524406,1), (3321567119,530644084975678,1), (3335320800,1269399833010656,1), (3336876119,1579372749083803,1), 
  (3343961999,1072482808676953,0), (3347023799,853456291217203,1), (3350386800,66727995143156,0), (3365938800,1176591986629406,1), (3369778200,150873775862156,1), (3374722440,1666762765377056,1), 
  (3389888999,2074807549594453,1), (3405197999,979674962295703,0), (3408259799,760648444835953,1), (3427174800,990976293866906,1), (3435958440,1481147072614556,0), (3466433999,886867115914453,0), 
  (3468543120,1027563209306981,0), (3478823640,1779988337962181,0), (3484804799,1716569262562828,1), (3497194440,1295531379852056,1), (3499161120,934755362925731,0), (3509441640,1687180491580931,0), 
  (3524666519,294293436191428,1), (3536379000,1803354309190781,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (257191319,46511744817038,1), (258143879,1358525957125838,0), (261273719,462909615580913,0), (287809319,2097565149842663,1), (288586919,543460933678163,0), (290945639,1546308148397513,0), 
  (291891719,370101769199663,0), (296751719,1376256675205913,1), (318427319,2004757303461413,1), (319204919,450653087296913,1), (321563639,1453500302016263,1), (322509719,277293922818413,1), 
  (327369719,1283448828824663,1), (346058039,1808026275192638,0), (349045319,1911949457080163,1), (349822919,357845240915663,1), (349997879,1080102417982088,0), (352181639,1360692455635013,1), 
  (356121479,632768598424463,0), (357987719,1190640982443413,1), (380615879,987294571600838,0), (383745719,91678230055913,1), (386739479,539960752043213,1), (388605719,1097833136062163,1), 
  (407294039,1622410582430138,0), (419223719,1005025289680913,0), (437912039,1529602736048888,1), (441851879,801678878838338,1), (900946919,831165257460038,0), (903305639,1834012472179388,1), 
  (904251719,657806092981538,0), (909111719,1663960998987788,0), (927800039,44677193948888,1), (930787319,148600375836413,0), (934869719,564998246600288,0), (937863479,1013280768587588,0), 
  (939729719,1571153152606538,1), (962182919,645549564697538,1), (964541639,1648396779416888,0), (989036039,2002922752593263,0), (992023319,2106845934480788,1), (992800919,552741718316288,0), 
  (995159639,1555588933035638,0), (996105719,379382553837788,1), (999099479,827665075825088,1), (1000965719,1385537459844038,0), (1025777639,1462781086654388,1), (1026723719,286574707456538,1), 
  (1029717479,734857229443838,0), (1054036919,367126025553788,0), (1056395639,1369973240273138,0), (1057341719,193766861075288,1), (1062201719,1199921767081538,0), (1080890039,1724499213449513,1), 
  (1083877319,1828422395337038,0), (1084829879,996575356238963,0), (1540160039,332381517730763,0), (1543924919,1026061734860663,0), (1552089719,1858857476388413,1), (1574542919,933253888479413,0), 
  (1576901639,1936101103198763,1), (1601396039,146765824968263,1), (1605160919,840446042098163,0), (1608465719,667086877619663,1), (1613325719,1673241783625913,0), (1635778919,747638195716913,1), 
  (1635953879,1469895372783338,1), (1638137639,1750485410436263,0), (1643943719,1580433937244663,1), (1662632039,2105011383612638,1), (1666571879,1377087526402088,1), (1668755639,1657677564055013,1), 
  (1672695479,929753706844463,0), (1674561719,1487626090863413,0), (1699373639,1564869717673763,0), (1723868039,1919395690850138,0), (1727632919,469214656573163,1), (1727807879,1191471833639588,1), 
  (2190207719,1047599047782788,1), (2193201479,1495881569770088,1), (2213756039,434470148750138,0), (2216743319,538393330637663,0), (2248313879,1757599696565213,1), (2256303719,1868138261026538,1), 
  (2274992039,248854455987638,1), (2277979319,352777637875163,1), (2278931879,1664791850183963,1), (2305610039,156046609606388,1), (2308597319,259969791493913,0), (2311733639,1852574041455638,0), 
  (2340167879,1479176157421463,1), (2342351639,1759766195074388,1), (2343297719,583559815876538,0), (2366846039,2114292168250763,0), (2370610919,664111133973788,1), (2826116039,722174472532013,0), 
  (2829103319,826097654419538,0), (2829880919,1415854689661913,1), (2830055879,2138111866728338,0), (2833185719,1242495525183413,1), (2836179479,1690778047170713,0), (2856734039,629366626150763,1), 
  (2859721319,733289808038288,1), (2860498919,1323046843280663,0), (2860673879,2045304020347088,1), (2862857639,182032806593138,1), (2868663719,11981333401538,1), (2891116919,1230238996899413,0), 
  (2891291879,1952496173965838,0), (2899281719,2063034738427163,1), (2917970039,443750933388263,0), (2925039719,964071986039663,0), (2928033479,1412354508026963,1), (2929899719,1970226892045913,0), 
  (2948588039,350943087007013,1), (2982193319,362058422513288,0), (2985329639,1954662672475013,0), (2989269479,1226738815264463,0), (2991135719,1784611199283413,1), (3013588919,859007611374413,0), 
  (3013763879,1581264788440838,0), (3473033879,189147092722088,1), (3475217639,469737130375013,0), (3476163719,1437392002584038,0), (3499712039,824263103551388,1), (3502699319,928186285438913,0), 
  (3503476919,1517943320681288,0), (3503651879,96339246340838,0), (3509775479,1792866678190088,0), (3530330039,731455257170138,1), (3536379000,1,1)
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

private def list22_0 : List ℕ := [79380, 79674, 80640, 88830, 89070, 89798, 90090, 91590, 98280, 98520, 99248, 99540, 101040, 106808, 107730, 107970, 108024, 108698, 109914, 110490, 117474, 118440, 119364, 119940, 125708, 129390, 135158, 136374, 278070, 278798, 279090, 280590, 286358, 287280, 288540, 289464, 290040, 296970, 297698, 305258]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,0,35),(18,0,215),(8,0,86),(16,0,115),(19,0,36),(13,0,99),(3,0,170),(4,0,174),(9,0,95),(10,0,103),(20,0,34),(21,0,41),(11,0,78),(12,0,81),(17,0,72),(22,0,180),(23,0,23),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,45,23),(18,179,170),(8,209,47),(16,38,158),(19,166,210),(14,0,42),(3,71,66),(4,144,130),(9,144,19),(10,142,6),(20,227,253),(21,185,219),(11,19,90),(12,232,47),(17,31,92),(22,57,239),(23,114,140),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,104,56),(18,7,5),(8,160,239),(16,217,74),(19,118,157),(13,87,57),(3,12,9),(4,46,44),(9,129,5),(10,94,198),(20,102,155),(21,104,146),(11,22,107),(12,175,255),(17,82,127),(22,49,228),(23,235,3),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,102,76),(18,69,120),(8,18,140),(16,246,124),(19,73,110),(13,61,38),(3,116,182),(4,145,39),(9,203,70),(10,109,230),(20,7,47),(21,4,44),(11,30,151),(12,249,115),(17,110,170),(22,136,56),(23,4,27),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,64,93),(18,14,57),(8,226,105),(16,200,70),(19,115,161),(13,101,81),(3,139,27),(4,83,162),(9,114,4),(10,95,213),(20,115,173),(21,96,139),(11,9,130),(12,68,200),(17,244,59),(22,20,222),(23,15,40),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,110,61),(18,73,126),(8,253,124),(16,123,242),(19,203,250),(15,0,59),(5,0,30),(6,0,35),(9,207,73),(10,71,185),(20,60,107),(21,38,76),(11,241,105),(12,55,190),(17,241,57),(22,171,93),(23,254,22),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,82,100),(18,82,136),(8,177,50),(16,210,85),(19,204,251),(13,18,126),(3,125,24),(4,6,92),(9,91,227),(10,204,85),(20,113,171),(21,107,159),(11,51,175),(12,161,21),(17,174,237),(22,186,117),(23,239,8),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,26,15),(18,39,92),(8,37,169),(16,143,9),(19,120,165),(13,14,121),(3,169,82),(4,177,85),(9,161,41),(10,48,160),(20,59,106),(21,46,87),(11,52,181),(12,155,22),(17,119,183),(22,137,58),(23,231,259),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,80,1),(18,151,26),(8,46,197),(16,240,132),(19,144,195),(13,116,103),(3,32,7),(4,108,82),(9,162,51),(10,224,112),(20,16,55),(21,7,53),(11,61,219),(12,236,142),(17,208,30),(22,255,214),(23,7,33),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,43,15),(18,90,191),(8,251,161),(16,194,81),(19,201,256),(13,34,20),(3,67,38),(4,52,28),(9,80,226),(10,205,96),(20,127,184),(21,98,151),(11,42,202),(12,54,225),(17,99,157),(22,161,109),(23,18,44),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,88,107),(18,155,41),(8,15,182),(16,114,248),(19,26,71),(15,30,23),(5,49,36),(6,62,58),(9,168,56),(10,175,74),(20,64,122),(21,40,82),(11,12,172),(12,42,221),(17,96,156),(22,22,243),(23,258,25),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,63,23),(18,161,47),(8,195,110),(16,202,91),(19,28,72),(13,78,66),(3,47,33),(4,154,139),(9,59,197),(10,80,209),(20,123,183),(21,108,169),(11,76,248),(12,151,50),(17,25,101),(22,46,259),(23,244,14),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,5,61),(18,113,2),(8,59,220),(16,137,15),(19,207,1),(13,71,63),(3,92,90),(4,136,135),(9,118,23),(10,151,55),(20,62,121),(21,48,94),(11,77,252),(12,145,51),(17,219,48),(22,256,218),(23,233,6),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,95,115),(18,225,139),(8,185,131),(16,160,44),(19,41,88),(15,28,25),(5,10,27),(6,20,43),(9,40,184),(10,38,166),(20,197,236),(21,147,203),(11,140,72),(12,37,238),(17,221,53),(22,70,44),(23,170,187),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,60,46),(18,10,154),(8,69,1),(16,231,139),(19,227,25),(13,49,45),(3,152,23),(4,70,131),(9,120,29),(10,92,241),(20,22,65),(21,10,60),(11,87,31),(12,227,169),(17,78,136),(22,126,94),(23,9,38),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,21,61),(18,168,95),(8,14,211),(16,188,89),(19,22,75),(13,90,86),(3,176,50),(4,13,71),(9,48,194),(10,81,222),(20,130,195),(21,100,163),(11,69,13),(12,41,253),(17,198,19),(22,13,254),(23,20,53),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,106,35),(18,192,118),(8,16,217),(16,21,172),(19,142,198),(14,23,22),(3,36,104),(4,38,96),(9,39,182),(10,240,137),(20,240,29),(21,191,240),(11,101,46),(12,205,144),(17,95,160),(22,193,168),(23,121,153),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,67,29),(18,13,164),(8,43,242),(16,105,1),(19,102,149),(15,66,65),(5,16,46),(6,47,71),(9,124,33),(10,57,191),(20,72,135),(21,42,91),(11,44,247),(12,32,244),(17,195,17),(22,164,135),(23,1,31),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,73,66),(18,208,142),(8,130,85),(16,223,133),(19,214,13),(14,47,48),(3,63,145),(4,101,184),(9,121,31),(10,20,158),(20,140,201),(21,80,134),(11,4,214),(12,201,150),(17,68,132),(22,2,242),(23,222,242),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,108,107),(18,194,130),(8,83,31),(16,129,20),(19,30,80),(13,128,129),(3,21,109),(4,99,1),(9,83,243),(10,32,168),(20,71,134),(21,51,103),(11,109,65),(12,133,88),(17,85,149),(22,131,102),(23,234,12),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,85,76),(18,49,24),(8,45,25),(16,16,179),(19,224,31),(14,44,50),(3,154,120),(4,185,146),(9,8,157),(10,106,24),(20,247,35),(21,195,250),(11,131,111),(12,191,172),(17,192,21),(22,51,42),(23,125,159),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,20,112),(18,96,77),(8,231,221),(16,190,107),(19,174,239),(13,62,76),(3,85,64),(4,79,60),(9,239,141),(10,65,217),(20,139,204),(21,113,181),(11,141,126),(12,131,120),(17,229,75),(22,37,31),(23,250,24),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,55,112),(18,60,53),(8,150,138),(16,214,140),(19,44,93),(14,18,25),(3,174,156),(4,64,50),(9,86,14),(10,128,52),(20,150,213),(21,84,144),(11,39,24),(12,188,178),(17,159,247),(22,139,132),(23,224,249),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,86,29),(18,50,44),(8,99,94),(16,121,26),(19,103,158),(13,58,70),(3,133,121),(4,63,56),(9,50,215),(10,136,63),(20,83,151),(21,56,109),(11,142,135),(12,124,121),(17,177,1),(22,251,249),(23,237,16),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,54,83),(18,150,178),(8,223,246),(16,148,58),(19,193,4),(15,19,31),(5,23,35),(6,65,6),(9,214,130),(10,16,172),(20,208,255),(21,155,213),(11,193,215),(12,16,28),(17,181,13),(22,62,79),(23,173,192),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,65,69),(18,125,167),(8,116,153),(16,111,32),(19,177,252),(13,113,10),(3,58,134),(4,30,100),(9,21,189),(10,12,174),(20,86,166),(21,57,117),(11,165,206),(12,116,146),(17,29,120),(22,120,143),(23,243,21),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,36,6),(18,9,81),(8,247,57),(16,144,64),(19,15,82),(15,49,73),(5,67,44),(6,53,27),(9,173,100),(10,124,66),(20,217,5),(21,160,218),(11,226,25),(12,7,65),(17,34,125),(22,201,232),(23,174,197),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,44,46),(18,205,61),(8,87,149),(16,4,191),(19,123,189),(14,37,55),(3,2,142),(4,107,62),(9,170,98),(10,88,36),(20,256,56),(21,202,257),(11,184,253),(12,165,230),(17,146,242),(22,47,74),(23,132,168),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,16,6),(18,18,216),(8,122,13),(16,65,204),(19,156,40),(13,102,44),(3,147,98),(4,89,47),(9,104,7),(10,154,49),(20,250,128),(21,142,16),(11,71,227),(12,108,257),(17,52,239),(22,234,45),(23,68,133),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,64,93),(18,78,57),(8,146,44),(16,236,127),(19,243,111),(15,1,36),(5,3,65),(6,1,63),(9,201,77),(10,131,22),(20,216,67),(21,77,217),(11,48,203),(12,99,252),(17,51,238),(22,106,190),(23,51,112),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,39,9),(18,86,65),(8,72,212),(16,79,212),(19,244,112),(13,19,92),(3,131,93),(4,10,160),(9,85,228),(10,37,152),(20,249,125),(21,162,27),(11,113,17),(12,202,95),(17,226,172),(22,129,208),(23,36,102),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,101,49),(18,43,25),(8,176,88),(16,3,147),(19,159,43),(13,16,88),(3,175,155),(4,178,155),(9,152,44),(10,107,245),(20,215,66),(21,89,225),(11,114,20),(12,196,96),(17,176,118),(22,64,165),(23,26,96),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,68,107),(18,144,160),(8,62,238),(16,27,176),(19,2,125),(15,70,37),(5,37,55),(6,36,51),(9,66,213),(10,223,118),(20,45,202),(21,189,63),(11,171,98),(12,91,14),(17,179,122),(22,162,248),(23,201,10),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,37,35),(18,153,181),(8,183,118),(16,112,2),(19,182,65),(13,119,72),(3,41,81),(4,111,153),(9,154,52),(10,51,181),(20,161,28),(21,52,190),(11,123,58),(12,13,213),(17,16,214),(22,202,30),(23,61,126),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,14,56),(18,165,202),(8,91,20),(16,68,221),(19,62,196),(13,79,32),(3,56,111),(4,158,26),(9,53,200),(10,139,46),(20,254,137),(21,166,34),(11,147,82),(12,189,126),(17,90,33),(22,250,88),(23,39,106),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,50,56),(18,128,163),(8,249,188),(16,102,250),(19,168,52),(14,26,3),(3,143,17),(4,140,18),(9,156,57),(10,212,111),(20,2,149),(21,127,6),(11,45,242),(12,242,187),(17,7,207),(22,76,188),(23,5,78),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,79,93),(18,117,152),(8,194,144),(16,251,151),(19,246,116),(13,73,30),(3,101,165),(4,138,24),(9,108,24),(10,221,122),(20,220,82),(21,93,231),(11,148,88),(12,181,127),(17,26,223),(22,206,40),(23,28,99),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,97,93),(18,173,28),(8,165,136),(16,52,218),(19,59,200),(13,91,56),(3,183,127),(4,17,142),(9,42,198),(10,140,58),(20,3,156),(21,152,30),(11,134,106),(12,84,52),(17,255,204),(22,227,80),(23,73,145),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,21,61),(18,17,95),(8,181,163),(16,224,142),(19,134,27),(15,67,39),(5,19,71),(6,50,29),(9,116,35),(10,114,35),(20,224,93),(21,81,228),(11,104,79),(12,71,43),(17,253,201),(22,98,221),(23,57,122),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,32,69),(18,71,204),(8,102,109),(16,17,186),(19,146,45),(15,60,41),(5,57,63),(6,4,15),(9,2,160),(10,203,127),(20,58,222),(21,197,74),(11,235,243),(12,63,70),(17,131,97),(22,156,16),(23,207,19),(24,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [306180, 306420, 307148, 307440, 308364, 308940, 316598, 316890, 317814, 325320, 326048, 326340, 327840, 333608, 334530, 334824, 475358, 476520, 479040, 485970, 486698, 494258, 495420, 496440, 497940, 504870, 504924, 505598, 507390, 513158, 514374, 515048, 516264, 516840, 524498, 532058, 533220, 533274, 675990, 676914]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,114,1),(18,88,223),(8,219,229),(16,98,13),(19,91,233),(13,105,84),(3,79,108),(4,43,66),(9,76,12),(10,34,187),(20,179,42),(21,58,209),(11,179,191),(12,251,3),(17,222,186),(22,197,61),(23,65,139),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,74,15),(18,30,156),(8,179,190),(16,46,225),(19,132,33),(13,21,123),(3,113,138),(4,165,8),(9,11,171),(10,15,170),(20,9,172),(21,156,37),(11,161,173),(12,69,89),(17,107,80),(22,90,233),(23,74,150),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,2,107),(18,91,4),(8,200,214),(16,215,146),(19,216,106),(15,22,7),(5,66,4),(6,31,49),(9,81,17),(10,227,146),(20,231,104),(21,86,234),(11,136,152),(12,56,77),(17,106,77),(22,229,107),(23,59,129),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,96,23),(18,102,12),(8,126,145),(16,54,232),(19,217,107),(13,64,43),(3,91,135),(4,81,122),(9,231,143),(10,123,54),(20,8,168),(21,172,45),(11,207,224),(12,164,183),(17,44,252),(22,244,130),(23,43,115),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,7,23),(18,63,207),(8,36,61),(16,88,8),(19,77,218),(14,19,6),(3,179,40),(4,67,113),(9,78,15),(10,188,117),(20,18,178),(21,130,18),(11,96,118),(12,223,241),(17,216,182),(22,65,220),(23,11,87),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,41,61),(18,52,196),(8,230,4),(16,233,163),(19,136,37),(13,59,40),(3,140,5),(4,65,118),(9,45,220),(10,199,129),(20,230,103),(21,97,248),(11,209,233),(12,157,184),(17,232,196),(22,198,71),(23,34,107),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,103,29),(18,171,133),(8,218,22),(16,208,150),(19,48,186),(15,54,45),(5,29,12),(6,17,67),(9,49,237),(10,99,41),(20,234,118),(21,88,244),(11,162,221),(12,45,112),(17,203,175),(22,92,252),(23,62,137),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,73,66),(18,180,142),(8,148,199),(16,49,243),(19,49,188),(13,120,110),(3,20,150),(4,51,176),(9,188,117),(10,236,167),(20,17,181),(21,174,55),(11,236,37),(12,152,216),(17,137,109),(22,115,9),(23,47,119),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,111,66),(18,141,111),(8,58,117),(16,76,14),(19,150,51),(14,43,35),(3,107,52),(4,32,168),(9,47,236),(10,67,2),(20,24,191),(21,132,26),(11,129,185),(12,215,12),(17,83,46),(22,209,104),(23,13,93),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,38,107),(18,187,199),(8,216,64),(16,36,239),(19,46,190),(13,5,1),(3,151,164),(4,91,106),(9,175,115),(10,237,177),(20,25,194),(21,165,49),(11,220,57),(12,44,147),(17,71,39),(22,82,1),(23,75,158),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,81,69),(18,27,45),(8,241,89),(16,201,156),(19,113,16),(15,16,14),(5,5,14),(6,2,13),(9,20,208),(10,210,155),(20,238,132),(21,90,252),(11,190,32),(12,34,140),(17,69,36),(22,223,145),(23,64,143),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,55,112),(18,38,53),(8,168,5),(16,42,249),(19,114,17),(13,54,52),(3,132,158),(4,12,41),(9,146,93),(10,104,62),(20,23,193),(21,176,61),(11,2,100),(12,143,239),(17,246,215),(22,241,169),(23,52,127),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,117,29),(18,209,6),(8,17,127),(16,222,173),(19,50,197),(13,46,47),(3,177,30),(4,179,37),(9,219,164),(10,178,134),(20,237,131),(21,101,256),(11,3,108),(12,136,240),(17,188,162),(22,195,116),(23,42,117),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,90,83),(18,87,146),(8,159,30),(16,253,206),(19,126,39),(15,9,18),(5,38,2),(6,37,70),(9,122,84),(10,64,21),(20,80,246),(21,207,95),(11,62,186),(12,25,160),(17,193,169),(22,7,212),(23,211,35),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,53,9),(18,104,159),(8,29,164),(16,72,31),(19,68,222),(13,26,36),(3,42,149),(4,112,33),(9,222,176),(10,121,84),(20,199,77),(21,62,222),(11,14,146),(12,222,94),(17,35,9),(22,53,253),(23,72,152),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,98,1),(18,58,123),(8,244,123),(16,126,75),(19,253,140),(14,8,12),(3,122,37),(4,73,180),(9,119,82),(10,27,226),(20,145,32),(21,245,141),(11,23,157),(12,193,59),(17,62,41),(22,121,54),(23,179,247),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,26,15),(18,147,92),(8,196,162),(16,155,48),(19,38,6),(15,71,20),(5,41,8),(6,38,73),(9,61,217),(10,50,189),(20,200,163),(21,232,208),(11,240,195),(12,125,78),(17,233,70),(22,97,69),(23,236,103),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,70,83),(18,97,54),(8,28,245),(16,184,93),(19,19,249),(13,37,83),(3,74,1),(4,59,163),(9,68,229),(10,91,1),(20,136,95),(21,192,168),(11,166,132),(12,132,97),(17,202,38),(22,36,17),(23,108,218),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,36,6),(18,119,81),(8,90,66),(16,125,25),(19,23,258),(13,75,125),(3,110,48),(4,143,88),(9,99,26),(10,47,190),(20,73,43),(21,138,105),(11,211,182),(12,219,194),(17,91,161),(22,151,140),(23,76,188),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,51,6),(18,175,183),(8,52,56),(16,180,100),(19,98,69),(13,94,23),(3,3,11),(4,21,29),(9,34,202),(10,202,126),(20,144,110),(21,198,175),(11,198,204),(12,123,128),(17,67,141),(22,177,179),(23,111,223),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,97,93),(18,21,28),(8,77,84),(16,95,11),(19,170,145),(15,68,24),(5,22,26),(6,52,59),(9,105,37),(10,173,100),(20,85,54),(21,129,102),(11,168,174),(12,111,119),(17,63,139),(22,39,43),(23,97,209),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,108,107),(18,76,130),(8,235,19),(16,145,61),(19,185,164),(15,61,26),(5,59,17),(6,9,44),(9,241,163),(10,33,196),(20,214,192),(21,237,216),(11,41,74),(12,104,141),(17,189,27),(22,91,113),(23,246,110),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,33,49),(18,36,85),(8,74,114),(16,174,108),(19,169,147),(13,22,89),(3,119,25),(4,169,74),(9,3,174),(10,79,11),(20,157,126),(21,201,180),(11,229,15),(12,110,153),(17,158,254),(22,32,55),(23,113,227),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,50,56),(18,106,163),(8,9,67),(16,182,119),(19,8,234),(13,65,4),(3,100,19),(4,86,5),(9,224,147),(10,183,120),(20,154,124),(21,212,184),(11,10,60),(12,204,246),(17,100,187),(22,194,217),(23,88,202),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,113,93),(18,55,124),(8,125,178),(16,109,35),(19,171,154),(13,60,2),(3,148,73),(4,69,2),(9,36,223),(10,29,200),(20,92,63),(21,143,121),(11,11,66),(12,198,248),(17,45,130),(22,144,176),(23,79,195),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,8,93),(18,110,224),(8,93,171),(16,168,116),(19,5,237),(13,80,31),(3,39,34),(4,128,124),(9,205,145),(10,184,130),(20,164,138),(21,204,182),(11,256,80),(12,100,185),(17,10,113),(22,172,213),(23,116,229),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,92,66),(18,127,16),(8,95,175),(16,254,193),(19,121,105),(14,14,51),(3,86,84),(4,152,147),(9,193,133),(10,102,56),(20,258,245),(21,22,3),(11,34,112),(12,245,67),(17,154,256),(22,60,112),(23,212,77),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,57,61),(18,174,64),(8,112,193),(16,77,22),(19,83,60),(15,55,29),(5,31,33),(6,18,21),(9,43,240),(10,156,108),(20,97,79),(21,133,116),(11,232,59),(12,86,176),(17,8,111),(22,34,75),(23,100,216),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,94,15),(18,129,35),(8,147,234),(16,101,41),(19,9,245),(13,114,74),(3,69,88),(4,36,57),(9,6,192),(10,133,86),(20,96,78),(21,149,126),(11,43,137),(12,182,15),(17,140,243),(22,5,52),(23,81,199),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,29,1),(7,65,69),(18,15,167),(8,21,143),(16,135,78),(19,92,78),(15,50,32),(5,70,25),(6,55,7),(9,158,103),(10,13,207),(20,223,211),(21,243,227),(11,92,217),(12,74,203),(17,144,251),(22,83,153),(23,251,120),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,71,112),(18,211,145),(8,113,228),(16,245,199),(19,208,184),(14,38,27),(3,18,96),(4,114,16),(9,153,101),(10,218,169),(20,6,252),(21,25,11),(11,63,183),(12,235,103),(17,2,114),(22,199,257),(23,214,80),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,38,107),(18,34,199),(8,132,254),(16,67,28),(19,155,138),(15,17,72),(5,9,42),(6,3,42),(9,13,211),(10,39,234),(20,109,91),(21,136,123),(11,257,125),(12,72,209),(17,116,218),(22,173,230),(23,104,221),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,45,23),(18,1,170),(8,209,97),(16,192,158),(19,14,7),(14,10,53),(3,35,141),(4,183,94),(9,10,210),(10,244,194),(20,180,162),(21,185,179),(11,223,90),(12,232,107),(17,228,92),(22,11,72),(23,69,186),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,72,61),(18,212,158),(8,167,48),(16,94,45),(19,85,66),(13,48,11),(3,185,105),(4,182,102),(9,209,167),(10,5,211),(20,108,90),(21,153,131),(11,70,208),(12,170,40),(17,248,102),(22,141,207),(23,83,205),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,13,29),(18,108,105),(8,155,68),(16,60,33),(19,238,223),(15,46,34),(5,54,51),(6,64,61),(9,216,183),(10,144,115),(20,117,101),(21,140,128),(11,28,192),(12,61,233),(17,217,87),(22,27,118),(23,105,225),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,24,40),(18,169,210),(8,71,3),(16,118,96),(19,259,248),(15,42,35),(5,13,32),(6,24,48),(9,79,63),(10,235,215),(20,232,229),(21,249,239),(11,153,91),(12,48,254),(17,103,213),(22,77,189),(23,256,134),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,68,107),(18,122,160),(8,151,100),(16,152,141),(19,235,228),(13,122,106),(3,4,72),(4,23,90),(9,88,71),(10,45,26),(20,187,182),(21,211,205),(11,85,33),(12,57,10),(17,84,190),(22,18,133),(23,123,238),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,34,76),(18,140,184),(8,156,104),(16,230,213),(19,104,99),(14,31,28),(3,49,126),(4,45,110),(9,75,62),(10,193,176),(20,21,15),(21,33,23),(11,117,67),(12,218,158),(17,212,88),(22,196,28),(23,217,89),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,27,46),(18,29,189),(8,135,173),(16,51,237),(19,215,21),(13,6,35),(3,181,77),(4,126,27),(9,9,177),(10,138,72),(20,11,69),(21,251,50),(11,47,84),(12,243,18),(17,54,6),(22,4,163),(23,135,29),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,60,46),(18,218,154),(8,49,92),(16,83,12),(19,74,127),(14,49,4),(3,80,172),(4,109,19),(9,96,38),(10,208,141),(20,20,74),(21,220,21),(11,201,244),(12,35,82),(17,224,194),(22,95,246),(23,101,255),(24,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [683258, 684180, 693924, 696390, 702158, 703080, 703374, 711608, 712530, 713498, 722274, 722948, 723240, 730508, 731670, 872258, 873180, 873420, 873474, 874440, 875364, 881708, 882630, 882870, 882924, 883598, 885390, 892320, 892374, 894840, 900608, 902790, 903714, 904290, 910058, 920430, 921398, 922614, 923190, 930120]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,59,15),(18,80,62),(8,129,191),(16,6,196),(19,225,42),(15,63,5),(5,60,47),(6,10,68),(9,233,165),(10,90,40),(20,68,147),(21,20,85),(11,102,169),(12,137,210),(17,249,211),(22,33,205),(23,41,198),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,24,4),(7,25,66),(18,94,72),(8,252,78),(16,87,24),(19,163,229),(13,107,12),(3,89,65),(4,49,22),(9,65,16),(10,150,98),(20,189,243),(21,150,214),(11,56,127),(12,53,135),(17,93,64),(22,78,247),(23,156,58),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,47,100),(18,131,166),(8,225,96),(16,130,69),(19,162,231),(14,15,33),(3,94,157),(4,156,34),(9,185,135),(10,164,125),(20,141,219),(21,65,137),(11,93,212),(12,17,138),(17,209,191),(22,10,203),(23,253,172),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,48,49),(18,132,186),(8,34,158),(16,219,177),(19,47,109),(13,115,42),(3,76,161),(4,40,119),(9,242,195),(10,195,153),(20,241,40),(21,193,2),(11,103,234),(12,220,79),(17,199,178),(22,215,150),(23,130,32),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,17,107),(18,20,101),(8,170,65),(16,247,209),(19,124,206),(15,51,8),(5,73,58),(6,56,33),(9,148,107),(10,78,44),(20,84,176),(21,28,99),(11,159,54),(12,118,1),(17,200,185),(22,26,237),(23,45,208),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,25),(7,106,35),(18,32,118),(8,42,186),(16,66,34),(19,64,133),(13,97,27),(3,130,87),(4,157,116),(9,0,206),(10,135,103),(20,203,1),(21,157,224),(11,110,6),(12,30,199),(17,49,24),(22,66,15),(23,162,67),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,28,23),(18,214,70),(8,250,157),(16,122,80),(19,247,57),(14,39,9),(3,22,171),(4,117,80),(9,144,106),(10,43,6),(20,152,228),(21,68,148),(11,124,21),(12,9,166),(17,79,55),(22,146,85),(23,257,176),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,8,7),(7,117,29),(18,93,6),(8,184,120),(16,241,216),(19,211,35),(15,11,48),(5,48,62),(6,40,57),(9,102,87),(10,180,159),(20,89,188),(21,31,106),(11,187,120),(12,105,26),(17,60,50),(22,166,127),(23,49,210),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,85,76),(18,107,24),(8,63,248),(16,59,40),(19,139,219),(13,29,95),(3,54,103),(4,120,170),(9,203,180),(10,10,230),(20,206,12),(21,161,230),(11,144,73),(12,20,224),(17,145,133),(22,210,178),(23,165,71),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,91,61),(18,112,37),(8,39,224),(16,185,169),(19,18,96),(15,47,15),(5,56,1),(6,66,14),(9,207,186),(10,206,185),(20,251,61),(21,187,5),(11,89,35),(12,102,29),(17,23,11),(22,236,211),(23,157,66),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,109,112),(18,143,114),(8,41,12),(16,103,97),(19,137,221),(14,32,13),(3,60,10),(4,48,181),(9,69,64),(10,23,19),(20,170,244),(21,72,171),(11,180,158),(12,247,226),(17,20,15),(22,142,125),(23,2,183),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,68,107),(18,190,160),(8,62,40),(16,181,176),(19,95,172),(15,6,53),(5,24,11),(6,54,32),(9,168,159),(10,82,74),(20,257,76),(21,189,13),(11,119,98),(12,91,66),(17,129,122),(22,103,89),(23,161,70),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,45,23),(18,200,170),(8,227,207),(16,23,18),(19,97,173),(13,41,117),(3,184,144),(4,127,87),(9,59,55),(10,214,209),(20,38,133),(21,255,79),(11,189,170),(12,192,168),(17,73,66),(22,124,114),(23,149,60),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,77,115),(18,31,48),(8,222,233),(16,226,229),(19,108,194),(15,4,56),(5,61,68),(6,11,19),(9,40,46),(10,163,166),(20,105,209),(21,35,122),(11,250,1),(12,75,93),(17,3,5),(22,157,167),(23,56,219),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,5,61),(18,206,2),(8,59,79),(16,10,15),(19,94,175),(13,55,13),(3,124,160),(4,173,25),(9,48,54),(10,216,222),(20,49,153),(21,254,75),(11,177,194),(12,87,106),(17,230,235),(22,96,105),(23,175,84),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,11,49),(18,83,221),(8,10,115),(16,138,73),(19,12,160),(15,64,62),(5,64,72),(6,12,22),(9,225,169),(10,149,105),(20,221,100),(21,64,223),(11,164,8),(12,171,11),(17,58,151),(22,240,25),(23,82,30),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,99,100),(18,99,11),(8,142,243),(16,205,161),(19,205,100),(13,108,109),(3,95,137),(4,53,84),(9,58,18),(10,219,165),(20,41,218),(21,194,83),(11,116,225),(12,98,207),(17,142,245),(22,19,68),(23,190,151),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,62,115),(18,42,172),(8,103,198),(16,165,120),(19,3,143),(13,24,25),(3,129,167),(4,175,31),(9,234,178),(10,201,148),(20,169,48),(21,24,183),(11,95,205),(12,180,19),(17,22,123),(22,191,238),(23,200,160),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,22,89),(18,56,195),(8,107,203),(16,252,197),(19,117,20),(14,45,46),(3,178,29),(4,11,54),(9,221,166),(10,119,75),(20,4,174),(21,110,8),(11,133,239),(12,64,174),(17,165,14),(22,87,148),(23,46,241),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,80,1),(18,109,26),(8,46,154),(16,171,132),(19,79,230),(13,67,68),(3,117,162),(4,93,141),(9,204,151),(10,76,31),(20,167,46),(21,36,196),(11,143,251),(12,6,122),(17,205,65),(22,67,138),(23,181,128),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,114,1),(18,68,223),(8,204,70),(16,195,153),(19,183,89),(14,20,21),(3,13,68),(4,77,129),(9,60,22),(10,143,97),(20,175,51),(21,9,177),(11,40,149),(12,62,179),(17,135,240),(22,174,225),(23,155,98),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,113,93),(18,162,124),(8,35,172),(16,131,84),(19,90,255),(15,21,27),(5,28,6),(6,69,46),(9,181,138),(10,30,231),(20,225,116),(21,67,229),(11,196,75),(12,159,31),(17,152,4),(22,110,183),(23,86,37),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,3,10),(7,78,23),(18,177,138),(8,166,51),(16,198,164),(19,29,176),(13,39,51),(3,26,153),(4,15,133),(9,28,238),(10,89,59),(20,50,226),(21,199,92),(11,150,38),(12,83,229),(17,250,104),(22,158,226),(23,193,154),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,42,40),(18,116,74),(8,119,2),(16,162,128),(19,76,232),(13,82,93),(3,51,180),(4,132,75),(9,190,150),(10,77,42),(20,177,57),(21,29,188),(11,128,16),(12,167,46),(17,128,234),(22,48,128),(23,204,164),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,3,9),(18,134,100),(8,121,7),(16,244,203),(19,202,101),(14,16,24),(3,102,43),(4,159,98),(9,179,137),(10,233,192),(20,10,186),(21,112,14),(11,160,49),(12,49,208),(17,18,126),(22,219,24),(23,50,248),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,87,6),(18,182,148),(8,139,32),(16,63,29),(19,151,55),(15,57,69),(5,40,21),(6,23,72),(9,30,244),(10,53,18),(20,112,14),(21,226,125),(11,97,249),(12,156,39),(17,124,231),(22,192,258),(23,189,148),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,4,83),(18,135,115),(8,174,80),(16,90,50),(19,81,240),(13,118,3),(3,83,46),(4,42,4),(9,235,199),(10,25,232),(20,111,13),(21,236,135),(11,167,68),(12,250,148),(17,257,115),(22,160,235),(23,177,124),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,26,16),(7,19,83),(18,197,213),(8,137,73),(16,154,136),(19,148,58),(13,7,33),(3,166,6),(4,97,125),(9,149,123),(10,179,157),(20,185,70),(21,32,200),(11,155,81),(12,154,80),(17,227,98),(22,184,8),(23,206,169),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,27,22),(7,104,56),(18,217,5),(8,141,76),(16,234,211),(19,24,180),(14,40,52),(3,28,55),(4,121,148),(9,136,109),(10,101,83),(20,19,198),(21,114,19),(11,188,115),(12,38,231),(17,121,236),(22,81,182),(23,54,252),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,14,10),(7,105,6),(18,219,22),(8,189,133),(16,82,55),(19,153,63),(13,50,77),(3,8,61),(4,3,58),(9,191,172),(10,132,113),(20,119,26),(21,238,145),(11,200,138),(12,237,177),(17,108,220),(22,12,122),(23,178,131),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,72,61),(18,98,158),(8,82,38),(16,113,99),(19,254,152),(15,12,33),(5,50,15),(6,41,8),(9,97,89),(10,9,243),(20,235,143),(21,70,246),(11,254,218),(12,139,101),(17,112,225),(22,101,216),(23,91,48),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,18,9),(18,121,198),(8,108,81),(16,157,149),(19,54,220),(13,111,17),(3,75,16),(4,172,105),(9,85,74),(10,162,152),(20,190,81),(21,43,215),(11,230,199),(12,234,211),(17,12,134),(22,200,50),(23,185,146),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,6,28),(7,53,9),(18,79,159),(8,8,240),(16,178,170),(19,167,84),(14,36,54),(3,163,114),(4,151,95),(9,196,187),(10,242,229),(20,196,87),(21,15,186),(11,121,94),(12,23,4),(17,197,81),(22,23,152),(23,163,109),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,84,49),(18,67,149),(8,206,187),(16,71,62),(19,236,141),(13,104,15),(3,123,70),(4,150,104),(9,152,142),(10,3,245),(20,129,31),(21,241,158),(11,231,210),(12,228,212),(17,206,89),(22,155,6),(23,180,138),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,20,13),(7,52,107),(18,176,66),(8,98,101),(16,104,106),(19,67,242),(15,43,2),(5,18,20),(6,26,28),(9,66,67),(10,116,118),(20,239,160),(21,73,253),(11,26,29),(12,129,130),(17,210,94),(22,231,99),(23,94,55),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,116,76),(18,46,220),(8,236,33),(16,175,187),(19,87,10),(13,9,69),(3,99,14),(4,55,149),(9,110,128),(10,60,69),(20,75,259),(21,210,120),(11,5,53),(12,33,85),(17,155,47),(22,147,29),(23,203,171),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,32,19),(7,5,61),(18,51,2),(8,213,11),(16,39,53),(19,213,128),(15,38,3),(5,69,39),(6,39,5),(9,116,134),(10,17,35),(20,148,53),(21,233,164),(11,216,7),(12,117,162),(17,43,168),(22,181,59),(23,196,166),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,10,100),(18,19,203),(8,54,111),(16,166,183),(19,70,257),(14,30,1),(3,15,136),(4,78,14),(9,112,132),(10,220,239),(20,207,114),(21,17,206),(11,178,238),(12,8,60),(17,150,40),(22,14,187),(23,167,118),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,43,15),(18,3,191),(8,251,60),(16,56,81),(19,131,56),(13,96,28),(3,159,97),(4,76,20),(9,72,92),(10,228,4),(20,146,52),(21,247,178),(11,27,86),(12,214,2),(17,164,56),(22,149,38),(23,184,147),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,11,25),(7,59,15),(18,59,62),(8,210,53),(16,134,159),(19,212,129),(13,112,53),(3,53,59),(4,134,137),(9,11,32),(10,145,170),(20,210,120),(21,39,221),(11,18,99),(12,114,206),(17,138,32),(22,175,73),(23,213,182),(24,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [930174, 1071924, 1072598, 1072890, 1080158, 1081080, 1081320, 1081374, 1083264, 1089608]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,10,4),(2,12,31),(7,20,112),(18,75,77),(8,215,55),(16,207,238),(19,86,11),(14,29,2),(3,106,112),(4,161,166),(9,245,27),(10,68,93),(20,37,233),(21,124,47),(11,50,139),(12,256,90),(17,37,173),(22,63,245),(23,63,17),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,30,7),(7,75,46),(18,137,33),(8,6,180),(16,117,86),(19,241,226),(14,17,5),(3,115,118),(4,164,171),(9,170,139),(10,61,36),(20,158,142),(21,170,154),(11,228,145),(12,92,5),(17,86,74),(22,170,119),(23,92,85),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,5,22),(7,42,40),(18,185,74),(8,26,201),(16,189,167),(19,191,178),(15,58,40),(5,45,52),(6,25,30),(9,25,1),(10,110,87),(20,248,242),(21,12,1),(11,163,83),(12,197,113),(17,184,167),(22,134,86),(23,228,226),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,21,19),(7,12,76),(18,193,84),(8,202,128),(16,30,7),(19,192,179),(13,124,100),(3,44,62),(4,61,72),(9,155,126),(10,7,225),(20,30,27),(21,78,69),(11,237,154),(12,24,217),(17,117,105),(22,154,111),(23,220,215),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,2,4),(7,48,49),(18,23,186),(8,192,152),(16,235,220),(19,209,199),(15,52,44),(5,7,34),(6,60,16),(9,131,113),(10,197,182),(20,94,88),(21,115,111),(11,36,246),(12,186,134),(17,76,61),(22,185,159),(23,141,136),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,15,16),(7,10,100),(18,40,203),(8,75,23),(16,57,43),(19,135,130),(13,98,85),(3,146,45),(4,167,68),(9,230,212),(10,28,14),(20,212,205),(21,242,235),(11,245,197),(12,109,58),(17,153,147),(22,224,204),(23,232,230),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,17,28),(7,95,115),(18,201,139),(8,24,232),(16,19,5),(19,187,181),(13,8,127),(3,173,78),(4,103,9),(9,140,125),(10,8,238),(20,36,33),(21,71,66),(11,222,176),(12,195,149),(17,42,28),(22,123,100),(23,245,240),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,18,1),(7,58,89),(18,222,157),(8,27,237),(16,110,92),(19,61,53),(14,41,34),(3,31,128),(4,123,35),(9,127,111),(10,161,147),(20,165,159),(21,173,167),(11,255,213),(12,76,27),(17,180,171),(22,21,3),(23,95,90),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,9,13),(7,31,1),(18,8,188),(8,134,106),(16,47,37),(19,122,119),(14,11,7),(3,57,168),(4,7,115),(9,232,218),(10,186,171),(20,44,39),(21,59,54),(11,156,122),(12,73,36),(17,148,143),(22,108,84),(23,194,191),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,23,31),(7,30,93),(18,103,89),(8,208,205),(16,228,227),(19,34,32),(15,13,10),(5,53,43),(6,45,34),(9,94,90),(10,73,70),(20,99,98),(21,119,118),(11,64,55),(12,173,163),(17,166,163),(22,41,35),(23,144,142),(24,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22Def : List ℕ := [1090824, 1091790, 1093290, 1099058, 1100220, 1100948, 1102740, 1108508, 1110690, 1111614, 1112190, 1118880, 1119120, 1119174, 1128330, 1128570, 1128624, 1269158, 1270080, 1270374, 1271048, 1271340, 1272264, 1272840, 1278608, 1279824, 1280498, 1280790, 1281714, 1288980, 1289220, 1289274, 1289948, 1290240, 1291740, 1297508, 1298430, 1298670, 1300614, 1301190, 1306958, 1307880, 1308120, 1308174, 1308848, 1310064, 1310640, 1317570, 1317624, 1318590, 1320090, 1468824, 1469790, 1470714, 1471290, 1477058, 1478274, 1479240, 1480164, 1480740, 1487430, 1488398, 1488690, 1497120, 1497848, 1498140, 1499064, 1506330, 1506624, 1507298, 1508514, 1516748, 1517040, 1517964, 1524308, 1525230, 1525524, 1666058, 1667274, 1667948, 1668240, 1669164, 1676724, 1678614, 1679190, 1686120, 1686848, 1688064, 1688640, 1694408, 1695570, 1695624, 1697514, 1698090, 1703858, 1705020, 1706040, 1714524, 1715490, 1722758, 1864508, 1866398, 1874880, 1877640, 1883408, 1884330, 1885590, 1886514, 1892858, 1893780, 1895040, 1895964, 1896540, 1903470, 1904198, 1904490, 1905414, 1911758, 1912920, 1912974, 1913940, 1914864, 1921208, 1922130, 1922424, 2062958, 2066064, 2066640, 2072408, 2073570, 2073624, 2074298, 2074590, 2082780, 2083074, 2083748, 2085540, 2092230, 2092470, 2092524, 2093490, 2094990, 2100758, 2101920, 2101974, 2102648, 2104440, 2111130, 2111424, 2112390, 2113890, 2119658, 2120820, 2120874]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [78458, 79620, 89124, 91014, 98574, 108990, 117420, 118148, 126924, 136320, 276908, 278124, 280014, 287574, 295808, 296730, 297990, 298914, 315924, 334770, 477248, 477540, 485730, 486024, 486990, 488490, 495180, 495474, 497364, 503708, 504630, 515340, 522608, 523770, 532980, 673808, 674970, 684420, 684474, 685440, 693630, 694598, 695814, 705264, 705840, 712770, 715290, 722220, 884814, 894264, 902498, 910980, 911948, 913164, 913740, 919508, 920670, 920724, 928958, 929880, 1070708, 1071870, 1073814, 1074390, 1082340, 1090530, 1092714, 1099980, 1101240, 1119848, 1121064, 1282290, 1298724, 1299398, 1299690, 1309140, 1317330, 1318298, 1319514, 1325858, 1326780, 1468530, 1468770, 1477980, 1487724, 1495958, 1497174, 1499640, 1505408, 1516020, 1518540, 1525470, 1675508, 1676430, 1677398, 1677690, 1684958, 1685880, 1687140, 1695330, 1696298, 1696590, 1704780, 1706964, 1707540, 1713308, 1714470, 1715198, 1716414, 1723680, 1723920, 1865430, 1865724, 1866690, 1867614, 1873958, 1876140, 1884570, 1885298, 1887090, 1894074, 1894748, 1903230, 2063880, 2065140, 2075514, 2081858, 2084964, 2093198, 2094414, 2102940, 2103864, 2111370]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [80348, 81564, 82140, 87908, 97358, 100464, 116258, 117180, 126630, 126870, 127598, 127890, 128814, 136080, 277830, 287520, 288248, 297024, 299490, 306474, 314708, 315630, 315870, 318390, 324158, 325080, 325374, 327264, 476280, 476574, 478464, 484808, 487914, 496148, 505890, 506814, 514080, 514320, 523530, 523824, 524790, 525714, 526290, 674730, 675024, 675698, 677490, 685148, 686364, 686940, 692708, 693870, 694890, 703320, 704048, 704340, 712824, 713790, 714714, 721058, 721980, 724164, 724740, 731430, 731724, 874148, 875940, 883890, 891158, 892080, 893048, 893340, 901530, 901770, 901824, 911220, 911274, 912240, 921690, 1071630, 1082048, 1083840, 1090770, 1091498, 1100274, 1102164, 1109430, 1109670, 1109724, 1110398, 1117958, 1120140, 1121640, 1127408, 1270320, 1279530, 1279770, 1288058, 1291164, 1316408, 1327020, 1327074, 1467608, 1469498, 1478220, 1478948, 1486508, 1487670, 1489614, 1490190, 1496880, 1506570, 1507590, 1509090, 1514858, 1515780, 1516074, 1666980, 1667220, 1669740, 1676670, 1686174, 1705074, 1705748, 1714230, 1716990, 1723974, 1865670, 1868190, 1875120, 1875174, 1875848, 1877064, 1884624, 1894020, 1902308, 1903524, 1905990, 1912680, 1913648, 1915440, 1922370, 2064120, 2064174, 2064848, 2073330, 2076090, 2083020, 2084040, 2091308, 2101680, 2110208, 2112098, 2113314, 2120580]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([78458, 79380, 79620, 79674, 80348, 80640, 81564, 82140, 87908, 88830, 89070, 89124, 89798, 90090, 91014, 91590, 97358, 98280, 98520, 98574, 99248, 99540, 100464, 101040, 106808, 107730, 107970, 108024, 108698, 108990, 109914, 110490, 116258, 117180, 117420, 117474, 118148, 118440, 119364, 119940, 125708, 126630, 126870, 126924, 127598, 127890, 128814, 129390, 135158, 136080, 136320, 136374] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22Def ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([78458, 79380, 79620, 79674, 80348, 80640, 81564, 82140, 87908, 88830, 89070, 89124, 89798, 90090, 91014, 91590, 97358, 98280, 98520, 98574, 99248, 99540, 100464, 101040, 106808, 107730, 107970, 108024, 108698, 108990, 109914, 110490, 116258, 117180, 117420, 117474, 118148, 118440, 119364, 119940, 125708, 126630, 126870, 126924, 127598, 127890, 128814, 129390, 135158, 136080, 136320, 136374] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22Def ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([1090824, 1091790, 1093290, 1099058, 1100220, 1100948, 1102740, 1108508, 1110690, 1111614, 1112190, 1118880, 1119120, 1119174, 1128330, 1128570, 1128624, 1269158, 1270080, 1270374, 1271048, 1271340, 1272264, 1272840, 1278608, 1279824, 1280498, 1280790, 1281714, 1288980, 1289220, 1289274, 1289948, 1290240, 1291740, 1297508, 1298430, 1298670, 1300614, 1301190, 1306958, 1307880, 1308120, 1308174, 1308848, 1310064, 1310640, 1317570, 1317624, 1318590, 1320090, 1468824, 1469790, 1470714, 1471290, 1477058, 1478274, 1479240, 1480164, 1480740, 1487430, 1488398, 1488690, 1497120, 1497848, 1498140, 1499064, 1506330, 1506624, 1507298, 1508514, 1516748, 1517040, 1517964, 1524308, 1525230, 1525524, 1666058, 1667274, 1667948, 1668240, 1669164, 1676724, 1678614, 1679190, 1686120, 1686848, 1688064, 1688640, 1694408, 1695570, 1695624, 1697514, 1698090, 1703858, 1705020, 1706040, 1714524, 1715490, 1722758, 1864508, 1866398, 1874880, 1877640, 1883408, 1884330, 1885590, 1886514, 1892858, 1893780, 1895040, 1895964, 1896540, 1903470, 1904198, 1904490, 1905414, 1911758, 1912920, 1912974, 1913940, 1914864, 1921208, 1922130, 1922424, 2062958, 2066064, 2066640, 2072408, 2073570, 2073624, 2074298, 2074590, 2082780, 2083074, 2083748, 2085540, 2092230, 2092470, 2092524, 2093490, 2094990, 2100758, 2101920, 2101974, 2102648, 2104440, 2111130, 2111424, 2112390, 2113890, 2119658, 2120820, 2120874] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([78458, 79620, 89124, 91014, 98574, 108990, 117420, 118148, 126924, 136320, 276908, 278124, 280014, 287574, 295808, 296730, 297990, 298914, 315924, 334770, 477248, 477540, 485730, 486024, 486990, 488490, 495180, 495474, 497364, 503708, 504630, 515340, 522608, 523770, 532980, 673808, 674970, 684420, 684474, 685440, 693630, 694598, 695814, 705264, 705840, 712770, 715290, 722220, 884814, 894264, 902498, 910980, 911948, 913164, 913740, 919508, 920670, 920724, 928958, 929880, 1070708, 1071870, 1073814, 1074390, 1082340, 1090530, 1092714, 1099980, 1101240, 1119848, 1121064, 1282290, 1298724, 1299398, 1299690, 1309140, 1317330, 1318298, 1319514, 1325858, 1326780, 1468530, 1468770, 1477980, 1487724, 1495958, 1497174, 1499640, 1505408, 1516020, 1518540, 1525470, 1675508, 1676430, 1677398, 1677690, 1684958, 1685880, 1687140, 1695330, 1696298, 1696590, 1704780, 1706964, 1707540, 1713308, 1714470, 1715198, 1716414, 1723680, 1723920, 1865430, 1865724, 1866690, 1867614, 1873958, 1876140, 1884570, 1885298, 1887090, 1894074, 1894748, 1903230, 2063880, 2065140, 2075514, 2081858, 2084964, 2093198, 2094414, 2102940, 2103864, 2111370] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([80348, 81564, 82140, 87908, 97358, 100464, 116258, 117180, 126630, 126870, 127598, 127890, 128814, 136080, 277830, 287520, 288248, 297024, 299490, 306474, 314708, 315630, 315870, 318390, 324158, 325080, 325374, 327264, 476280, 476574, 478464, 484808, 487914, 496148, 505890, 506814, 514080, 514320, 523530, 523824, 524790, 525714, 526290, 674730, 675024, 675698, 677490, 685148, 686364, 686940, 692708, 693870, 694890, 703320, 704048, 704340, 712824, 713790, 714714, 721058, 721980, 724164, 724740, 731430, 731724, 874148, 875940, 883890, 891158, 892080, 893048, 893340, 901530, 901770, 901824, 911220, 911274, 912240, 921690, 1071630, 1082048, 1083840, 1090770, 1091498, 1100274, 1102164, 1109430, 1109670, 1109724, 1110398, 1117958, 1120140, 1121640, 1127408, 1270320, 1279530, 1279770, 1288058, 1291164, 1316408, 1327020, 1327074, 1467608, 1469498, 1478220, 1478948, 1486508, 1487670, 1489614, 1490190, 1496880, 1506570, 1507590, 1509090, 1514858, 1515780, 1516074, 1666980, 1667220, 1669740, 1676670, 1686174, 1705074, 1705748, 1714230, 1716990, 1723974, 1865670, 1868190, 1875120, 1875174, 1875848, 1877064, 1884624, 1894020, 1902308, 1903524, 1905990, 1912680, 1913648, 1915440, 1922370, 2064120, 2064174, 2064848, 2073330, 2076090, 2083020, 2084040, 2091308, 2101680, 2110208, 2112098, 2113314, 2120580] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h22d h23 hrem q hq
  have hq' : q % 198450 ∈ ([78458, 79380, 79620, 79674, 80348, 80640, 81564, 82140, 87908, 88830, 89070, 89124, 89798, 90090, 91014, 91590, 97358, 98280, 98520, 98574, 99248, 99540, 100464, 101040, 106808, 107730, 107970, 108024, 108698, 108990, 109914, 110490, 116258, 117180, 117420, 117474, 118148, 118440, 119364, 119940, 125708, 126630, 126870, 126924, 127598, 127890, 128814, 129390, 135158, 136080, 136320, 136374] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22d _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
