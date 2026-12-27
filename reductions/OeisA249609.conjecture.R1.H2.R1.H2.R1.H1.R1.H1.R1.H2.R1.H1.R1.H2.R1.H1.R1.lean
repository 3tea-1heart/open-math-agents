import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 55 classes mod 198450.
   Unconditionally proves 130/605 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (169 col-22 checks), H2 (141 col-23 checks), and H3 (165 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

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
private def orb2 : Orbit := (10082827755, 2462814236, [
  (1199,6610140478,1), (7560,6129297056,0), (8759,8443381888,0), (15120,9795779876,1), (16319,193795543,0), (22680,3379434941,0), 
  (23879,2027036953,1), (30240,7045917761,0), (31439,3860278363,1), (37800,629572826,1), (38999,5693519773,0), (45360,4296055646,1), 
  (46559,7526761183,1), (52920,7962538466,0), (54119,9360002593,1), (60480,1546193531,0), (61679,1110416248,0), (68040,5212676351,0), 
  (69239,2943657658,1), (75600,8879159171,1), (76799,4776899068,1), (83160,2462814236,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 249410019706, [
  (119700,66673456081,0), (567000,45658924081,0), (667800,288881393956,1), (917219,112207759703,0), (1005419,315924291953,1), (1383419,8483071328,0), 
  (1461600,3629860081,0), (1698419,171449384453,0), (2334719,306626744078,1), (2366219,71422977203,1), (2422919,151056993203,0), (2702700,56650077331,0), 
  (2765700,73931764831,1), (2998800,209731265206,1), (3061800,227012952706,1), (3248219,312156884078,0), (3405719,213996899078,1), (3985319,269540242703,0), 
  (4699800,317050544581,1), (4762800,334332232081,0), (5220119,247281429203,0), (5254200,37985854831,0), (5298300,121940292706,0), (5411700,81190073581,1), 
  (5453219,15775943453,1), (5821200,193521042331,1), (5919419,271337538203,0), (6073200,262647792331,0), (6234419,75017568203,0), (6335219,256509850328,1), 
  (6820319,299091928328,0), (7371000,115649758456,0), (7387319,17573238953,0), (7437719,287962521578,0), (7774200,10680788581,0), (8341200,166215976081,1), 
  (8470919,262005426953,0), (8656200,252624413581,0), (8719200,269906101081,1), (9989219,278630410328,1), (10514700,43861628581,1), (10653300,153738597706,1), 
  (10684800,162379441456,1), (10716300,171020285206,0), (11081700,199396816081,1), (11157300,291992097706,0), (11438219,237845627828,1), (11589419,330440909453,1), 
  (12782700,306716095456,0), (13192200,59760781081,1), (13349700,102964999831,1), (13391219,26663406578,1), (13454219,274828439078,0), (14424419,706311953,1), 
  (14739419,163672625078,1), (14871719,109961140328,0), (14956200,184361747956,0), (15029219,11801155328,1), (15126300,302879560831,1), (15145200,236206810456,1), 
  (15306419,241440218828,0), (15460200,322615247956,0), (15756300,116410152706,0), (15787800,125050996456,0), (16156919,358091609453,1), (16459319,183995889578,0), 
  (17146019,230276248703,0), (17161200,70648244206,0), (17164919,17296731953,0), (17457300,223729432081,0), (17520300,241011119581,1), (17593319,339531077078,1), 
  (17990219,178396622828,1), (18024300,19978336456,0), (18427500,274295649706,1), (18471600,358250087581,0), (18736200,143404148581,1), (18771419,237638247578,0), 
  (18828119,317272263578,0), (19061219,85766777828,1), (19208700,273016804831,0), (19407719,13529324078,1), (19565219,274655622203,1), (19788300,144579303331,0), 
  (21079800,139567613956,1), (21259919,339427386953,0), (23080619,181956650453,1), (23099519,328263416828,0), (23118419,115283900078,0), (23410800,60417485206,0), 
  (23473800,77699172706,0), (23546819,78231962078,0), (23597219,348621244703,1), (23685419,193051493828,0), (23933700,131998234831,0), (24273900,9747577456,1), 
  (24510719,354151384703,1), (25361219,111516492203,1), (25634700,239317514206,0), (25710300,331912795831,0), (25741800,340553639581,0), (25858919,131874320078,0), 
  (26182800,102239168956,1), (26201700,35566418581,0), (26236919,183719382578,1), (26516700,121974856081,0), (26579700,139256543581,1), (26875800,292337731456,1), 
  (26929919,39244475078,1), (27062219,344819273453,1), (27216000,170087074081,1), (28133219,252189428453,1), (28513800,23089040206,0), (28545300,31729883956,1), 
  (29112300,187265071456,1), (29260919,239193599453,1), (29484000,73655257831,0), (29500319,176219130203,0), (29550719,87322129703,0), (30464219,92852269703,1), 
  (30621719,353978567828,1), (30772919,87287566328,0), (30781800,285943507081,0), (30968219,281741114078,0), (31348800,82192411456,1), (31465919,302098941953,0), 
  (31588200,76005567331,0), (32133719,202072534703,0), (32155200,231540754831,1), (32379419,307629081953,1), (32470200,317949192331,0), (33015719,83520158453,1), 
  (34017419,292766830703,0), (34137119,261279596078,0), (34328700,109186407331,0), (35065800,23953124581,0), (35686919,42700812578,1), (36288000,143646092206,1), 
  (36332100,227600530081,0), (36575219,92679452828,0), (36587819,70455202703,1), (36596700,12754591081,1), (36726419,185274734453,1), (36899100,23849434456,0), 
  (37104419,237119796953,0), (37205219,59325795953,1), (37419419,40799826953,1), (37765919,327848656328,0), (38055719,175977186578,1), (38087219,300059702828,1), 
  (38238419,33368701328,0), (38332919,46329966953,1), (38685719,142623529703,0), (38836919,235218811328,1), (38940300,8918056456,1), (38959200,301531589206,1), 
  (39274200,28653743581,1), (39337200,45935431081,0), (39570300,181734931456,0), (39601800,190375775206,1), (39706319,138890685203,1), (39970919,31467715703,1), 
  (41174219,244412669078,1), (41205719,9208902203,1), (41208300,271772523331,1), (41334300,306335898331,0), (41542200,291508210456,1), (41640419,140687980703,1), 
  (41674500,184085240956,1), (41690819,51790980203,1), (41838300,85303115206,0), (42134400,238384303081,1), (42241500,339620428456,1), (42285600,64288583206,0), 
  (42642119,349934652953,1), (42808500,135869332831,0), (43372919,138786995078,1), (44043300,330875894581,1), (44191919,131355869453,0), (44673300,144406486456,0), 
  (44723700,86374579831,1), (45073919,12803493203,1), (45076500,39437516581,0), (45227700,224628079831,1), (45659819,236877853328,1), (45710219,147980852828,1), 
  (47086200,15865294831,1), (47159219,107196070328,1), (47161800,108460576456,1), (47287800,143023951456,0), (47310419,199791351953,1), (47644319,149778148328,1), 
  (47747700,197323013581,0), (47791800,281277451456,0), (48295800,60244668331,1), (48595619,88635537953,0), (48916919,60846584453,1), (49045500,50324979706,0), 
  (49175219,144178881578,1), (49332719,46018896578,0), (49448700,304642292956,1), (50330700,187299634831,1), (50626800,340380822706,0), (50689800,357662510206,0), 
  (50750219,240437880953,0), (51027419,110790661328,0), (51663719,245968020953,0), (52189200,337823132956,0), (52390800,105695506456,0), (52491600,348917976331,0), 
  (52926300,252589850206,0), (53074919,271855988828,0), (53112719,205183238453,0), (54246719,1432142828,0), (54457200,241391316706,1), (54492419,106988690078,0), 
  (54595800,351268285831,1), (54782219,314403503453,0), (54870419,158833752578,1), (54929700,11717689831,0), (54999000,246299315956,0), (55043100,330253753831,1), 
  (55128719,242166049703,0), (55286219,144006064703,0), (56004419,314368940078,1), (56703719,338425049078,0), (56800800,237554782081,1), (56863800,254836469581,1), 
  (56926800,272118157081,0), (56980919,208777829453,1), (57270719,56906359703,0), (57430800,51085373956,0), (57462300,59726217706,1), (58839419,343920625703,0), 
  (59267819,306868687703,0), (59318219,217971687203,1), (60200219,99419310953,1), (60231719,223501827203,0), (60883200,207692026081,0), (60918419,269782186328,0), 
  (60977700,233614557331,0), (61239719,241993232828,0), (61869719,208639575953,0), (61957919,53069825078,1), (62146919,78992356328,0), (62521200,297729617956,1), 
  (62940719,116009730953,1), (63088200,93978522331,1), (63151200,111260209831,0), (63384300,247059710206,0), (64789200,201297801706,0), (64946700,244502020456,0), 
  (64981919,108544041953,0), (65022300,337097302081,0), (65085300,354378989581,1), (65148300,12374393956,1), (65271719,315958855328,1), (65322119,227061854828,1), 
  (65454419,173350370078,1), (65488500,249410019706,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 159066829693, [
  (283500,194839922818,1), (340200,58280028193,1), (1014300,231166029943,1), (1112519,267923671709,1), (2089019,109969047959,0), (2242800,146658578068,1), 
  (2450700,5225247568,0), (2967300,198158006818,1), (3046619,154417548209,1), (3143700,132591284443,0), (3204119,24632075084,1), (3412019,313201692959,1), 
  (3525419,176641798334,1), (3565800,193837584943,1), (3603600,102797655193,1), (3685500,264830757193,0), (4718700,291409992568,0), (4869900,286536556693,1), 
  (4888800,241016591818,1), (5402819,311058763709,1), (5518800,160829561818,0), (5695200,95262839443,1), (6076919,157977575834,0), (6215519,230595226709,0), 
  (6480119,271241755709,0), (6545700,202582118818,1), (6820319,220848354959,1), (6829200,238355211943,1), (7440300,203688146818,1), (7582619,81316010084,1), 
  (7723800,239461239943,1), (7866119,278845698209,1), (8042519,305943384209,1), (8498700,169574095693,1), (8574300,346780519318,1), (8857800,23267329318,1), 
  (9065700,241120281943,0), (9743519,53976380459,1), (9762419,210859539584,0), (9882119,126594031334,0), (10546200,268252531318,1), (11583119,233913310709,0), 
  (11787300,153398436193,1), (11803619,267785418209,1), (12206819,21763314959,0), (12247200,123604806943,1), (12685619,43987565084,0), (12736019,103056372959,1), 
  (13097700,230924086318,0), (13608000,79743884068,0), (14074200,34776933193,1), (14149800,211983356818,0), (14544119,21521371334,0), (14742000,222836256568,0), 
  (15000300,319302636193,1), (15283800,355075729318,0), (15365700,157822548193,1), (15472800,259162363693,1), (15724800,11515781818,0), (15961619,290597245709,0), 
  (16008300,47288874943,0), (16625700,356734771318,0), (16776900,351861335443,0), (16906619,230456973209,0), (17425800,226154340568,0), (17536619,70601363834,0), 
  (17587019,129670171709,0), (17602200,160587618193,1), (17983919,190639965209,1), (18144000,292827090943,1), (18160319,217737651209,0), (18639119,239961901334,0), 
  (18736200,303679990693,0), (18973019,137274114209,1), (19256519,334803802334,0), (19271700,91806501943,1), (19347300,269012925568,1), (19693800,153052802443,1), 
  (20153700,123259173193,1), (20327519,242692407959,1), (20481300,52819014943,1), (20623619,185524585709,1), (20674019,244593393584,0), (20827800,296145174943,1), 
  (21159119,319112030084,1), (21272519,182552135459,1), (21678300,44178171193,1), (21745019,152481999209,0), (21823200,54478056943,1), (21879900,277204445443,0), 
  (22028519,350011687334,0), (24076019,99945669209,0), (24340619,140592198209,0), (24544800,326042494318,0), (25004700,296248865068,0), (25443119,309952735709,0), 
  (25903019,175293826709,0), (26056800,277308135568,0), (26243219,124900425959,0), (26264700,135874805068,1), (26564519,276910149209,1), (26627519,81281446709,0), 
  (26907300,25341131818,1), (27018119,89956853834,0), (27417600,233447212693,0), (27499500,36194031568,1), (27604019,282613106084,0), (27679619,191573176334,1), 
  (27793019,55013281709,1), (27799319,107307668084,0), (27982019,186699740459,0), (28406700,6953416318,0), (28532700,62773266943,0), (29216819,17097259334,1), 
  (29332800,291479119318,0), (29509200,225912396943,0), (29540700,150045788818,1), (29647800,251385604318,1), (29664119,137135860709,1), (30029519,295920005459,0), 
  (30294119,336566534459,1), (30359700,333231676318,1), (31396619,146640788834,0), (31680119,344170476959,0), (32060700,188583951943,1), (32140019,209511567959,1), 
  (32312700,300223653193,0), (32671800,153916886818,0), (32734800,2183670568,1), (32879700,12483556318,0), (32911200,295903231318,0), (33097619,253960068209,1), 
  (33557519,119301159209,1), (33696119,191918810084,0), (33746519,250987617959,0), (33868800,145276043068,0), (34030019,89231022959,1), (34036319,141525409334,1), 
  (34502519,59160886709,1), (34656300,45042255568,1), (34956119,231493874459,0), (34993919,185973909584,0), (35901119,171353601959,1), (36020819,87088093709,1), 
  (36499619,109312343834,1), (36833519,6624556709,1), (37132200,189793670068,1), (37633619,180858530084,1), (37963800,342632914318,0), (38200619,216631623209,1), 
  (38358119,86846150084,1), (38534519,113943836084,0), (38814300,90665910568,0), (38944019,279502402334,1), (39019619,188462472584,1), (39097800,126439003693,1), 
  (39286800,30525638068,1), (39605519,21832441709,1), (40313700,72278195068,1), (41854619,8041655084,1), (41917619,171699235709,1), (41958000,64190365318,1), 
  (42266700,39270171943,1), (42405300,64743379318,0), (42499800,196429838068,1), (43020119,341059773209,1), (44103719,353537151584,0), (44125200,233861973193,0), 
  (44154119,53319676334,1), (44295300,183468572443,0), (44311619,282820486334,0), (44358300,31735356193,0), (44425019,146260591709,0), (44437619,250849364459,1), 
  (44641800,67508449318,0), (44818200,1941726943,0), (44878619,318593579459,1), (45492300,174827728693,1), (45842519,56050182959,1), (45952200,145034099443,0), 
  (46235700,180807192568,0), (46544400,155886999193,0), (46827900,191660092318,0), (47054700,4706796943,0), (47077319,245733984959,1), (47193300,30180004318,1), 
  (47890019,165270447959,1), (48154619,205916976959,0), (48438119,44160381959,0), (48494819,155523576209,1), (49024019,236816634209,1), (49039200,255118448818,0), 
  (49257119,15991231334,1), (49717019,240618605459,0), (50000519,78862010459,1), (50721300,155990689318,1), (50958119,123310510709,0), (51004800,191763782443,1), 
  (51418019,347937884834,0), (51896819,10875851834,1), (52220700,137602973818,0), (52363019,287797612334,1), (52854419,55324352084,1), (53308019,227657339834,1), 
  (53478119,202460639459,1), (53581500,93742050943,0), (53843519,1958501084,0), (53865000,129515144068,1), (53921700,352241532568,1), (54108119,42605030084,1), 
  (54148500,165288237193,0), (54331200,84548193193,0), (54391619,240134718209,0), (54406800,261754616818,0), (54457200,140368043818,0), (54595800,165841251193,1), 
  (54772200,100274528818,0), (55282500,308380609693,1), (55748700,263413658818,1), (55874700,319233509443,1), (55899900,258540222943,0), (55954019,274836346709,1), 
  (56032200,299186751943,0), (56911619,319284846959,1), (57267000,199505978443,0), (57510119,257243588834,0), (57560519,316312396709,1), (57844019,154555801709,0), 
  (57859200,210358878193,1), (58133819,45093593084,0), (58316519,124485665459,0), (58470300,175691813068,0), (58807919,251298688334,1), (58993200,353451250693,1), 
  (59100300,95504783068,1), (59211119,5276585084,1), (59276700,29938060693,0), (59431619,39148692584,0), (59715119,236678380709,0), (60647519,71949335459,1), 
  (60946200,320443227568,1), (61021800,138363368068,0), (61853400,291202612318,1), (62014619,281956401959,1), (62065019,341025209834,0), (62080200,104249316943,1), 
  (62155800,281455740568,0), (62172119,152170928834,0), (62758019,344827181084,0), (62947019,117227356709,1), (63419519,87157220459,0), (63497700,283114782568,0), 
  (63589619,61960520084,0), (63703019,284686908584,0), (64127700,202927752568,0), (64534619,1820247584,0), (64937819,115084427459,1), (65261700,346020125068,1), 
  (65368800,88073657443,1), (65488500,159066829693,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1058696914275, 826007988149, [
  (22680,111043838249,0), (45360,454776602624,1), (68040,798509366999,1), (90720,83545217099,1), (113400,427277981474,1), (136080,771010745849,1), 
  (152399,747538006387,1), (158760,56046595949,1), (181440,399779360324,1), (204120,743512124699,1), (226800,28547974799,0), (249480,372280739174,0), 
  (272160,716013503549,1), (294840,1049353649,1), (311159,362557310287,1), (317520,344782118024,0), (340200,688514882399,0), (362880,1032247646774,1), 
  (385560,317283496874,0), (408240,661016261249,1), (430920,1004749025624,1), (453600,289784875724,1), (469919,1036273528462,0), (476280,633517640099,0), 
  (544320,606019018949,0), (567000,949751783324,1), (628679,651292832362,1), (680400,551021776649,0), (703080,894754541024,0), (725760,179790391124,0), 
  (771120,867255919874,1), (787439,266312136262,1), (793800,152291769974,0), (816480,496024534349,0), (839160,839757298724,1), (861840,124793148824,0), 
  (884520,468525913199,1), (907200,812258677574,0), (929880,97294527674,1), (946199,940028354437,0), (952560,441027292049,0), (975240,784760056424,1), 
  (997920,69795906524,1), (1020600,413528670899,0), (1043280,757261435274,0), (1065960,42297285374,0), (1088640,386030049749,0), (1104959,555047658337,1), 
  (1111320,729762814124,0), (1134000,14798664224,1), (1156680,358531428599,1), (1179360,702264192974,1), (1202040,1045996957349,1), (1224720,331032807449,1), 
  (1247400,674765571824,0), (1263719,170066962237,0), (1270080,1018498336199,0), (1292760,303534186299,0), (1338120,990999715049,1), (1360800,276035565149,0), 
  (1383480,619768329524,0), (1406160,963501093899,0), (1422479,843783180412,0), (1428840,248536943999,1), (1451520,592269708374,1), (1474200,936002472749,0), 
  (1496880,221038322849,1), (1519560,564771087224,1), (1542240,908503851599,0), (1564920,193539701699,0), (1581239,458802484312,1), (1587600,537272466074,0), 
  (1632960,166041080549,1), (1678320,853506609299,1), (1701000,138542459399,1), (1723680,482275223774,0), (1739999,73821788212,0), (1746360,826007988149,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 857992309399, [
  (850500,895320754399,1), (2737919,613874512787,1), (3248219,625073046287,1), (4268819,647470113287,0), (5103000,4104130024,0), (5289419,669867180287,0), 
  (5799719,681065713787,0), (5953500,41432575024,1), (6820319,703462780787,0), (7654500,116089465024,0), (10392419,781852515287,1), (10902719,793051048787,0), 
  (11056500,265403245024,0), (11907000,302731690024,1), (12757500,340060135024,1), (13454219,849043716287,0), (13608000,377388580024,0), (14458500,414717025024,0), 
  (15309000,452045470024,1), (15495419,893837850287,1), (16005719,905036383787,1), (16159500,489373915024,1), (17010000,526702360024,0), (18557219,961029051287,0), 
  (18711000,601359250024,0), (20412000,676016140024,0), (22129319,1039418785787,1), (22963500,788001475024,1), (23660219,1073014386287,1), (25515000,899986810024,1), 
  (27232319,73545271412,0), (28763219,107140871912,0), (28917000,1049300590024,1), (29767500,8770185649,1), (30804419,151935005912,0), (33866219,219126206912,1), 
  (34020000,195412410649,1), (35907419,263920340912,0), (36417719,275118874412,0), (36571500,307397745649,1), (37422000,344726190649,0), (38458919,319913008412,1), 
  (39123000,419383080649,1), (39989819,353508608912,0), (41010419,375905675912,0), (41520719,387104209412,0), (41674500,531368415649,0), (43375500,606025305649,0), 
  (43561919,431898343412,0), (44226000,643353750649,0), (45076500,680682195649,1), (45092819,465493943912,1), (46113419,487891010912,1), (48664919,543883678412,1), 
  (51030000,941981310649,1), (51216419,599876345912,0), (51726719,611074879412,1), (51880500,979309755649,1), (53581500,1053966645649,0), (53767919,655869013412,0), 
  (54278219,667067546912,1), (54432000,13436241274,1), (55298819,689464613912,0), (58870919,767854348412,0), (61236000,312063801274,0), (62086500,349392246274,0), 
  (62937000,386720691274,1), (63973919,879839683412,0), (64994519,902236750412,1), (66525419,935832350912,0), (67035719,947030884412,1), (67189500,573362916274,0), 
  (68890500,648019806274,0), (69076919,991825018412,0), (69587219,1003023551912,1), (69741000,685348251274,0), (71442000,760005141274,1), (72292500,797333586274,0), 
  (75694500,946647366274,0), (76545000,983975811274,1), (76731419,81944171537,1), (77241719,93142705037,1), (77395500,1021304256274,0), (79096500,18102296899,0), 
  (79282919,137936839037,0), (79793219,149135372537,1), (79947000,55430741899,0), (80813819,171532439537,1), (81648000,130087631899,1), (81834419,193929506537,1), 
  (82344719,205128040037,0), (82498500,167416076899,1), (84896219,261120707537,1), (86937419,305914841537,1), (87601500,391386746899,1), (87958019,328311908537,1), 
  (89488919,361907509037,0), (89999219,373106042537,0), (90153000,503372081899,0), (91003500,540700526899,1), (91854000,578028971899,1), (92550719,429098710037,0), 
  (94591919,473892844037,0), (95256000,727342751899,1), (96633119,518686978037,0), (96957000,801999641899,1), (97143419,529885511537,1), (97653719,541084045037,1), 
  (98164019,552282578537,0), (99694919,585878179037,1), (100205219,597076712537,1), (100715519,608275246037,0), (101209500,988641866899,1), (102060000,1025970311899,1), 
  (102246419,641870846537,0), (104797919,697863514037,0), (105308219,709062047537,0), (106312500,134753687524,0), (107163000,172082132524,0), (107349419,753856181537,0), 
  (108864000,246739022524,0), (114817500,508038137524,0), (115003919,921834184037,0), (115514219,933032717537,1), (115668000,545366582524,1), (116518500,582695027524,1), 
  (117369000,620023472524,1), (117555419,977826851537,1), (118065719,989025385037,0), (118576019,1000223918537,0), (119920500,732008807524,1), (120106919,1033819519037,1), 
  (120771000,769337252524,1), (122472000,843994142524,0), (122658419,11953337162,1), (123168719,23151870662,0), (123322500,881322587524,1), (125023500,955979477524,0), 
  (125209919,67946004662,0), (125874000,993307922524,0), (126230519,90343071662,0), (130126500,102091298149,1), (130823219,191129873162,0), (130977000,139419743149,1), 
  (132354119,224725473662,1), (133374719,247122540662,0), (133528500,251405078149,1), (135229500,326061968149,1), (135415919,291916674662,1), (136080000,363390413149,1), 
  (136930500,400718858149,1), (137781000,438047303149,1), (138477719,359107875662,1), (138631500,475375748149,1), (140518919,403902009662,1), (141029219,415100543162,0), 
  (141183000,587361083149,1), (142033500,624689528149,0), (143070419,459894677162,0), (143734500,699346418149,1), (146286000,811331753149,0), (147136500,848660198149,0), 
  (148173419,571880012162,1), (148837500,923317088149,0), (150538500,997973978149,0), (151235219,639071213162,0), (151389000,1035302423149,1), (153276419,683865347162,0), 
  (153940500,69428908774,0), (154791000,106757353774,0), (155641500,144085798774,0), (155827919,739858014662,1), (156338219,751056548162,1), (158379419,795850682162,0), 
  (158889719,807049215662,0), (159043500,293399578774,0), (159910319,829446282662,1), (161595000,405384913774,1), (162445500,442713358774,1), (163296000,480041803774,0), 
  (163992719,919034550662,0), (164146500,517370248774,0), (164997000,554698693774,1), (165013319,941431617662,1), (166544219,975027218162,1), (166698000,629355583774,0), 
  (168399000,704012473774,0), (168585419,1019821352162,0), (169095719,1031019885662,0), (169249500,741340918774,0), (171136919,1075814019662,0), (171801000,853326253774,0), 
  (174198719,65146371287,1), (176239919,109940505287,1), (176750219,121139038787,0), (176904000,1077296923774,0), (177260519,132337572287,1), (181342919,221925840287,0), 
  (181853219,233124373787,0), (183708000,298065634399,1), (185425319,311514108287,1), (186259500,410050969399,1), (186956219,345109708787,0), (187110000,447379414399,0), 
  (187976819,367506775787,0), (188811000,522036304399,1), (189661500,559364749399,0), (191362500,634021639399,0), (192213000,671350084399,1), (193914000,746006974399,0), 
  (194610719,513087711287,1), (194764500,783335419399,0), (195615000,820663864399,0), (196465500,857992309399,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (3233576548125, 2018862479026, [
  (526619,1348960144613,0), (1587600,1742320915651,1), (2794619,1921329634613,0), (3572100,588249824401,0), (6820319,2937285479363,0), (11413019,862757148488,0), 
  (12303900,684059499901,1), (13494600,1285047464401,1), (13681019,1435126638488,1), (17463600,2210481830026,0), (17933519,2508319432238,1), (18257400,455422774276,1), 
  (20241900,2534928231151,1), (21432600,3135916195651,0), (23887019,777212795363,0), (24210900,226786048651,0), (30164400,3231725871151,0), (31355100,599137287526,0), 
  (35721000,647042125276,0), (38102400,1849018054276,0), (47020619,148228497113,0), (51670019,1321585951613,0), (53978400,2317178968651,0), (55962900,1163107877401,0), 
  (59211119,3224714505863,1), (64994519,1450680157238,1), (68056319,2223378968738,1), (70648200,1030280827276,1), (71045100,152751299401,0), (71515019,3096242440988,1), 
  (71838900,1631268791776,1), (72649019,148850637863,1), (73029600,2232256756276,1), (73159319,277633773113,1), (73823400,477197700526,0), (76618019,1150497245363,1), 
  (84726119,3196718172113,0), (88468319,907551282488,0), (89302500,1822888142776,0), (97597019,3211338479738,1), (101452619,950790064613,1), (105251519,1909508960363,0), 
  (108750600,860436402526,1), (118576019,2038603165988,0), (119466900,3035751534901,1), (120163619,2439261808988,0), (123679019,92857970363,1), (124586219,321805766363,1), 
  (124626600,1328597316901,1), (125420400,2807114809276,1), (126230519,736773646613,1), (127404900,1653043718026,1), (128595600,2254031682526,0), (130199519,1738420254113,1), 
  (131373900,2578478083651,0), (132751019,2382335930363,1), (137327400,2349841358026,1), (138518100,2950829322526,0), (142884000,2998734160276,0), (146359019,2582976322238,1), 
  (149234400,1892567906776,0), (151178519,565684940363,1), (155187900,1663931181151,0), (157569300,2865907110151,1), (160347600,3190353511276,0), (160744500,2312823983401,1), 
  (166941119,1310076347738,1), (169039019,1839518125988,0), (172157519,2626526174738,1), (173048400,978021004276,1), (173745119,3027184817738,0), (177811200,148396314151,1), 
  (178208100,2504443334401,0), (178605000,1626913806526,0), (178678019,1038511910363,0), (179001900,749384278651,1), (179812019,1324696655363,1), (180192600,1350372243151,1), 
  (180986400,2828889735526,1), (182177100,196301151901,1), (186786119,3084732837113,1), (190908900,292110827401,1), (191889119,1138987641488,0), (193476719,1539646284488,1), 
  (195631319,2083397299988,0), (199543619,3070734670238,0), (200037600,2743967523151,1), (202815900,3068413924276,1), (212414519,3085354977863,0), (214722900,2611140473026,1), 
  (220522619,1897999356488,0), (227326619,381531278363,1), (227723519,481695939113,1), (227820600,2754854986276,0), (229027619,810808395863,1), (231749219,1497651783863,1), 
  (231789600,446712803776,1), (232583400,1925230296151,1), (234130619,2098639748363,1), (235758600,1372147169401,0), (237362519,2914266271613,1), (238536900,1696593570526,1), 
  (239914019,324605399738,0), (245681100,2068944809401,0), (245697419,1784147599238,0), (249212819,2671320308738,1), (249650100,2994379175026,0), (253125119,425081130863,1), 
  (253522019,525245791613,1), (256397400,1010683393651,0), (261346619,2499920532113,1), (264521819,67661269988,1), (267510600,2308468998151,0), (268304400,553409942401,0), 
  (271479600,326815651,1), (280908119,969454287113,0), (281305019,1069618947863,1), (282609119,1398731404613,0), (284310119,1828008522113,0), (285330719,2085574792613,1), 
  (286164900,3101076313651,1), (286408019,2357450300363,0), (287355600,468487730026,1), (287712119,2686562757113,0), (288149400,1947005222401,0), (289340100,2547993186901,1), 
  (299262600,11214278776,1), (302794319,25666769363,0), (303231600,936648644401,0), (303628500,59119116526,0), (303701519,254614565363,0), (306706619,1013004139613,1), 
  (308294219,1413662782613,0), (318103319,655584278738,0), (321092100,250738467526,0), (321885900,1729255959901,1), (323076600,2330243924401,1), (327685619,3073845373988,1), 
  (333792900,1271982508651,1), (334886519,1657541956613,1), (336190619,1986654413363,1), (338952600,2798404838776,0), (339989519,2945373309113,1), (341293619,40909217738,1), 
  (341730900,3122851239901,0), (342921600,490262656276,0), (345699900,814709057401,0), (352633619,2902756667738,0), (352860419,2959993616738,1), (357210000,1234965134026,0), 
  (357453119,885465285863,0), (360288119,1600927148363,0), (363560400,128798880526,1), (369513900,3133738703026,0), (370494119,943013305238,0), (371174519,1114724152238,1), 
  (375070500,549054957151,0), (375467400,2905101977401,1), (375597119,2230844657738,1), (377695019,2760286435988,0), (388468019,2245464965363,0), (388751519,2317011151613,1), 
  (392137200,1618203836026,0), (392534100,740674308151,1), (395312400,1065120709276,0), (396503100,1666108673776,0), (396576119,1058109343988,1), (403777019,2875382474738,0), 
  (405081119,3204494931488,1), (405234900,1761918349276,0), (406425600,2362906313776,0), (411034619,1473388294613,1), (413869619,2188850157113,0), (416137619,2761219647113,1), 
  (417141900,1304644898026,1), (420560219,643763604488,1), (425266319,1831430296238,1), (429178619,2818767666488,1), (434281619,873022470863,0), (434678519,973187131613,0), 
  (442333019,2904934160363,1), (445054619,358201000238,0), (445718700,2794049853526,0), (446115600,1916520325651,1), (448100100,762449234401,1), (448456619,1216755235238,0), 
  (450157619,1646032352738,0), (457358519,229728935363,0), (461384219,1245684780113,0), (462461519,1517560287863,0), (464616119,2061311303363,1), (478337519,2290570169738,0), 
  (481836600,544699971901,1), (482233500,2900746992151,0), (482760119,173114127113,1), (483821100,2624205428776,1), (484614900,869146373026,0), (484858019,702555905363,1), 
  (488543519,1632656326613,0), (494537400,1565944013026,1), (495728100,2166931977526,1), (495914519,259280620988,0), (498636119,946124008988,1), (499300200,736319322901,1), 
  (499697100,3092366343151,0), (500490900,1337307287401,0), (500734019,1475565787238,0), (502475400,183236196151,1), (503666100,784224160651,1), (506120519,2834943325988,0), 
  (512244119,1146764400863,0), (512397900,880033836151,1), (513588600,1481021800651,0), (516043019,2105483296613,0), (517954500,1528926638401,0), (518197619,2649234312113,1), 
  (521146019,159738100988,1), (523300619,703489116488,1), (531919019,2878493178488,1), (532639800,1396099588276,1), (538609619,1333406625863,0), (542635319,2349362470613,1), 
  (545186819,2993278146863,0), (547228019,274834139738,1), (550289819,1047532951238,1), (552331019,1562665492238,1), (553278600,1034635812526,0), (553748519,1920396423488,0), 
  (554072400,2513153304901,0), (556056900,1359082213651,0), (559702019,189289786613,0), (560025900,2284516579276,0), (564521519,1405574952863,0), (565825619,1734687409613,1), 
  (571536000,2704772655901,1), (573917400,673172036776,1), (576882119,1291412125238,0), (578583119,1720689242738,0), (579830519,2035492462238,0), (583686119,3008520595238,1), 
  (585030600,1970957641276,1), (588602700,540344986651,1), (588999600,2896392006901,1), (589396500,2018862479026,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 2080593973474, [
  (73019,513991414637,0), (2664900,555104854474,0), (6123600,501600749974,0), (6820319,1380633479387,1), (7614119,3194484836012,1), (8618400,1894262818849,1), 
  (10886400,2866357740724,0), (13721400,1656293981974,0), (14912100,630694955599,1), (17933519,905940087137,0), (18540900,892616211349,1), (19521119,1300066252262,1), 
  (25474619,352856960387,1), (25515000,890749789099,0), (29443619,2954960647262,0), (31428119,2639224216637,1), (31922100,3071042047474,0), (39763019,666415898387,0), 
  (42144419,2874393420137,1), (49158900,2698379738224,1), (49288619,3031172889137,1), (49685519,2321310293387,0), (51670019,2005573862762,1), (53654519,1689837432137,0), 
  (57437100,1881197863099,1), (57720600,2406906796849,1), (61195619,1136754305387,1), (63787500,722771786599,1), (69530519,2397522535262,1), (79056119,1528702977887,1), 
  (80684100,2952835304974,1), (83025119,897230116637,1), (83462400,1637629759474,0), (85009619,581493686012,0), (90963119,2867860942262,0), (99508500,2290566476599,1), 
  (100812600,1475251023724,0), (102740400,1816495225099,0), (102870119,973442358512,0), (105632100,711573253099,1), (106766100,2814408988099,1), (107236019,2865683449637,1), 
  (108977400,447785575099,1), (111018600,999313349974,1), (114760800,1471518179224,0), (114777119,2312600322887,0), (121127519,655528435262,1), (126684119,418181739137,1), 
  (129065519,2626159260887,0), (131843819,890697638762,1), (132678000,2360557310974,0), (138591119,1757339703512,0), (142957019,416004246512,1), (143507700,3041179291474,0), 
  (143847900,438453463849,0), (144471600,1595013118099,1), (146926019,3018107933387,0), (154467119,2465024806637,0), (155244600,2170493311849,0), (156848519,1439425780262,1), 
  (158833019,1123689349637,0), (160817519,807952919012,0), (162405119,1202079084137,1), (164786519,176480057762,0), (166868100,1089523758724,0), (167564819,1674594983762,1), 
  (171630900,220704201349,1), (171930719,333259526762,1), (174465900,2244216990724,0), (176693519,1515638022137,1), (178678019,1199901591512,0), (180192600,3162807808099,0), 
  (180265619,1594027756637,1), (184388400,1242570383224,0), (185425319,2066543656262,1), (186219119,646818464762,1), (186259500,1478672797849,0), (187847100,1189066278724,0), 
  (190188119,15345603512,0), (192172619,2933185721012,1), (195728400,2869468444474,1), (196538519,1591850264012,1), (198126119,1985976429137,1), (206274600,3024381491224,1), 
  (207635400,2314207825099,0), (209846700,3181160960224,0), (209903400,52726198849,1), (211774500,288828613474,0), (214399019,1983798936512,0), (218181600,2469120871849,0), 
  (218465100,2994829805599,1), (221940119,1430715809762,0), (225512219,1509105544262,1), (232866900,598654706974,0), (235758600,2727309283099,0), (239006819,8813125637,1), 
  (243769619,1191191621012,1), (245754119,875455190387,0), (246151019,165592594637,0), (254089019,2136223420262,1), (255150000,3116458322224,1), (255773700,1039441428349,1), 
  (257814900,1590969203224,0), (261557100,2063174032474,0), (262407600,406724285599,1), (264011519,557541267137,1), (266376600,1299496261849,0), (267980519,3159644954012,0), 
  (274031100,2559331280599,0), (275521619,2606561827262,1), (278737200,1585369936474,0), (278793900,1690511723224,1), (279093719,2684951561762,1), (279417600,2847071377474,1), 
  (279490619,1975088966012,1), (281628900,480447964474,0), (285841019,318017078387,0), (287355600,1399038781849,1), (287582400,1819605928849,0), (292588319,1184659143137,1), 
  (293382119,2998510499762,0), (296087400,1422991200724,0), (297351119,2367037638512,1), (299335619,2051301207887,0), (301190400,1185022363849,0), (304592400,1026376472599,0), 
  (305216100,2182936126849,1), (305289119,1104091916012,1), (310319100,1944967289974,1), (319577519,1417650854012,0), (321562019,1101914423387,0), (322509600,1915415604349,1), 
  (327612600,1677446767474,1), (330107400,3070108836349,1), (330731100,993091942474,1), (332375400,808627210099,0), (333072119,3150934983512,1), (336401100,1806540973099,1), 
  (340029900,2068462228849,0), (346169819,2360505160637,1), (351369900,461783741974,1), (352917119,3227147225387,1), (353411100,1013311516849,1), (356472900,223814905099,0), 
  (358870619,2279937933512,0), (361252019,1254338907137,0), (364977900,3060776725099,1), (365544900,878618044474,0), (367416000,1114720459099,0), (368379900,2902130833849,0), 
  (370647900,640649207599,0), (370777619,385519349762,1), (371174519,2909233302137,1), (374106600,587145103099,1), (374673600,1638562970599,0), (378926100,3057043880599,1), 
  (379209600,349176266224,1), (381890819,3144402505637,1), (385276500,1898617804099,0), (391019519,2985445544012,1), (394591619,3063835278512,1), (396503100,81655743724,0), 
  (400545119,2116625986637,1), (404514119,1485153125387,0), (404951400,2813475776974,0), (406498619,1169416694762,0), (408353400,2654829885724,0), (410394600,3206357660599,1), 
  (411755400,2496183994474,1), (417214919,1404585898262,1), (417482100,181198263724,1), (419126400,3230310079474,0), (422301600,2651097041224,1), (423152100,994647294349,0), 
  (424756019,851502771512,1), (427688100,2938837138099,0), (428255100,756678457474,1), (428652000,1492670964724,1), (428725019,220029910262,1), (429672600,151646578099,0), 
  (430466400,1623631592599,0), (432694019,2822133597137,1), (434775600,3147254289349,1), (436249800,2647364196724,1), (439481700,2173292945224,0), (439538400,2278434731974,0), 
  (439838219,2978913066137,1), (442373400,1068370973224,1), (442616519,1243451444012,0), (446585519,611978582762,0), (448100100,1986961790599,0), (448326900,2407528937599,0), 
  (454167000,302826780349,0), (456831900,2010914209474,0), (458095619,2660999142887,1), (460857600,3008827972474,1), (461934900,1772945372599,0), (468415019,372454394012,1), 
  (478337519,2027348789012,0), (482306519,1395875927762,1), (482913900,1872487892599,0), (489053819,2262517992512,0), (490851900,424455296974,1), (492439500,134848777849,0), 
  (501754619,2181950765387,1), (503666100,1551463265599,1), (506914319,2654466665012,1), (509336100,2364912296224,0), (511677119,603268612262,0), (512114400,1049706750724,0), 
  (517217400,811737913849,1), (519615119,2573899437887,1), (525722400,415123185724,0), (527763600,966650960599,1), (531522119,679480854137,0), (531919019,3203194806512,1), 
  (533903519,2887458375887,1), (534284100,123650244349,0), (534851100,1175068111849,0), (535418100,2226485979349,1), (535888019,2571721945262,1), (537475619,2965848110387,0), 
  (538479900,1436989367599,1), (539857019,1940249084012,0), (539954100,937099274974,0), (542732400,2855470277599,0), (546644700,409523918974,1), (547001219,2097028553012,0), 
  (547041600,1145516426224,0), (551764019,45830500262,1), (553748519,2963670617762,0), (555489900,643759911349,1), (560495819,596736134387,0), (564861719,2488977225512,1), 
  (565258619,1779114629762,1), (572499900,3084107003224,0), (575578019,2724146429012,1), (578226600,769121272474,1), (578356319,988684806887,0), (583119119,2171063302262,1), 
  (584917200,241545916474,1), (585103619,1855326871637,0), (585500519,1145464275887,0), (589396500,2080593973474,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (14012165041875, 5844226240249, [
  (1717319,6702012831212,0), (2551500,2386679022124,1), (2567819,13131837482462,0), (3402000,1234163282749,0), (3985319,5165325178712,0), (3987900,5110929676249,0), 
  (4835819,11595149829962,1), (5651100,7527842799874,0), (6820319,3244465613087,0), (7068600,5606983234249,0), (7481819,5131625888087,1), (8048819,4747453974962,0), 
  (8332319,11561450539337,1), (8826300,3225117372874,0), (9088319,1707777960587,0), (9903600,1765264102999,1), (10883819,2826594409337,0), (11037600,228576450499,0), 
  (12301319,8872247147462,0), (13151819,1289906756837,1), (15230819,9222719769962,0), (15703319,6567215668712,1), (16046100,12124426041124,0), (17274600,5788959403624,1), 
  (18597600,8666878822999,0), (18918900,3560762307499,0), (19294319,8804848566212,0), (19391400,7591197466249,1), (19448100,7514363083624,1), (19955819,10692008841212,1), 
  (21470400,103215089374,0), (21942900,4133650248124,1), (22790819,8771149275587,1), (22979819,13313813651837,0), (24775319,420465058712,0), (26759819,6081945883712,0), 
  (26948819,10624610259962,1), (27043319,12895942448087,1), (29878319,10975082882462,0), (30445319,10590910969337,1), (30599100,1745044528624,0), (31012319,10206739056212,1), 
  (31789800,131522493499,0), (33906600,1933760556124,1), (34792319,2974871288087,1), (35264819,319367186837,1), (35928900,8534777603749,0), (36458100,12488378379874,0), 
  (37154819,3709515823712,1), (37251900,11412697023124,0), (40084319,4059988446212,0), (40840319,8218480909337,0), (41561100,5573283943624,1), (43486319,1754956967462,1), 
  (44774100,10560778956124,1), (44903819,7800609705587,0), (45092819,12343274081837,1), (47738819,5879750139962,1), (48213900,1228771396249,0), (48305819,5495578226837,0), 
  (48400319,7766910414962,0), (48686400,5259206554999,1), (49156319,11925402878087,0), (49250819,184570024337,1), (50573819,3958890574337,0), (51880500,5601591347749,1), 
  (52466400,9478357741249,0), (55298819,5428179645587,1), (56624400,8514558029374,0), (56983500,12698661953374,1), (57566819,3891491993087,1), (59232600,4980176428624,0), 
  (59364900,9471617883124,0), (60401819,1970632427462,0), (61063319,3857792702462,1), (61500600,1906801123624,0), (62086500,5783567517124,0), (62669819,433944774962,1), 
  (63709319,11406433802462,1), (63898319,1936933136837,1), (65223900,6202786692499,1), (65809800,10079553085999,1), (65882819,7598413961837,0), (67510800,7774521607249,0), 
  (68588100,6314668337374,1), (68720400,10806109791874,0), (69284819,5293382483087,1), (69722100,4777980684874,1), (69757319,2637878381837,0), (70326900,13299857298124,1), 
  (70856100,3241293032374,1), (71442000,7118059425874,1), (73537319,9418175655587,0), (73974600,13027567029874,1), (74009819,6762671554337,1), (75051900,11567713759999,1), 
  (75521819,1067491438712,0), (76372319,7497316089962,0), (78262319,10887464726837,1), (78510600,6880816419874,1), (80341319,4808112698087,0), (81345600,3039097288624,1), 
  (81569819,6311101059962,0), (83176319,2887253132462,0), (84593819,8932905870587,1), (85730400,1767960046249,0), (86448600,10136167894249,0), (86580900,615444306874,0), 
  (87523319,9283378493087,0), (88092900,7907970798124,1), (88468319,3972370290587,0), (89129819,5859530565587,1), (90039600,9940712008624,1), (90736319,2435682638087,0), 
  (90833400,8865030651874,1), (92439900,11358778158124,0), (92912400,1377048274999,0), (93384900,5407483433749,0), (94138319,130651159337,1), (94232819,2401983347462,1), 
  (94421819,6944647723712,1), (95142600,3025617572374,0), (96106500,1719433067749,0), (96217319,8063464172462,1), (97067819,481123781837,0), (98355600,8013112584874,0), 
  (98674319,11069440896212,0), (101320319,4605916954337,1), (101981819,6493077229337,0), (103590900,5589459603124,1), (104155319,2685057388712,1), (106706819,7962366300587,0), 
  (106898400,5778175630624,1), (106990319,764197823087,0), (107900100,13762211565499,1), (108596819,11352514937462,0), (108691319,13623847125587,1), (109979100,6274229188624,0), 
  (110205900,5966891658124,1), (110565000,10150995582124,1), (112757400,2509344439999,1), (112814100,2432510057374,0), (114644819,2583959516837,0), (114928319,9397956081212,1), 
  (115668000,3235901145874,1), (116253900,7112667539374,1), (116534819,5974108153712,0), (118805400,3655120321249,1), (118897319,6708752689337,0), (119747819,13138577340587,0), 
  (119842319,1397744486837,1), (120128400,6533039740624,0), (120598319,5556236949962,0), (120692819,7827569138087,1), (122015819,11601889688087,0), (122963400,2691320609374,1), 
  (123908400,10752190926874,0), (124945319,11952362310587,1), (126611100,2419030341124,1), (126740819,13071178759337,1), (127591319,5488838368712,0), (127839600,10095728745499,0), 
  (129008819,11534491106837,0), (129011400,3837096490624,1), (130520819,5839310991212,0), (130561200,6407678379499,1), (130674600,6254009614249,1), (131843819,9613631541212,1), 
  (132092100,4333150048624,1), (132942600,3180634309249,0), (133261319,1647119237462,0), (133355819,3918451425587,1), (133528500,7057400702749,1), (133849800,1951284187249,1), 
  (134114400,10934167096249,0), (135151319,5037267874337,0), (135340319,9579932250587,1), (135907319,9195760337462,0), (136061100,12966908306749,1), (136665900,7476619878124,1), 
  (137324819,1229248033712,0), (137762100,10661876827999,0), (138175319,7659072684962,1), (138553319,2732236395587,0), (140030100,7588501522999,1), (140254319,1579720656212,1), 
  (140726819,12936381596837,1), (141674400,5360304426874,1), (142049819,2698537104962,1), (142298100,4515126217999,0), (142711319,4585697379962,0), (144414900,6317364280624,1), 
  (145416600,289235173624,0), (145435500,4934345393374,1), (146869319,6439158364337,0), (148724100,477951201124,0), (149798819,6789630986837,1), (149952600,8154649605499,0), 
  (151216319,12835283724962,1), (151405319,3365783059337,0), (151710300,5772783744124,1), (152787600,4312930474249,0), (153767819,4100427594962,0), (154712819,12801584434337,0), 
  (155376900,10145603695624,1), (156227400,8993087956249,1), (157172400,3041793231874,1), (158114819,10496552955587,0), (158587319,7841048854337,0), (158965319,2914212564962,0), 
  (159364800,9412307131624,1), (159534900,9181803983749,0), (160288319,6688533114962,0), (160760819,4033029013712,0), (161481600,11214545194249,0), (162178319,10078681751837,1), 
  (162275400,10138863837499,0), (163277100,4110734730499,1), (163787400,3419225286874,0), (164354400,2650881460624,0), (164826900,6681316619374,0), (166338900,13973843110624,0), 
  (166584600,4299450757999,1), (167659319,1694298244337,0), (169927319,157610591837,1), (170116319,4700274968087,1), (170966819,11130099619337,0), (172762319,12248916068087,1), 
  (173237400,13967103252499,1), (173423819,123911301212,0), (173709900,3985373369374,1), (176544900,143654238124,0), (176790600,4481426927374,1), (178340400,7052008816249,1), 
  (178526819,10678529124962,1), (178812900,11082443974999,0), (181043100,12731013272374,0), (181172819,4215005183087,1), (181421100,7548062374249,1), (181647900,7240724843749,1), 
  (181739819,3830833269962,1), (182007000,11424828767749,0), (182592900,1289430119374,0), (182968319,5333821631837,0), (184142700,3860012008249,0), (186086819,10226958630587,1), 
  (187695900,8386500724999,0), (187976819,13617107267462,0), (188697600,2358371617999,1), (188827319,6034766876837,1), (189642600,10419241935499,1), (191910600,7345866630499,0), 
  (193554900,5117669534374,1), (194745600,3504147499249,1), (195350400,12026024112499,0), (195879600,1967459846749,0), (196292819,3311864194337,1), (196387319,5583196382462,1), 
  (196465500,5844226240249,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (14012165041875, 2951546515403, [
  (661500,1158744254153,0), (850500,646515036653,1), (1698419,4097420523439,0), (2208719,3405911079814,0), (4914000,3645751902278,0), (5194919,8700743622814,1), 
  (6744719,11271325511689,1), (6820319,1827436306939,0), (7465500,10742822507903,1), (7654500,10230593290403,0), (7746419,5243196404689,0), (9069419,8121115824064,0), 
  (9371819,12382054130689,0), (9579719,7429606380439,0), (10222319,11229538391314,1), (10867500,1522696592903,1), (11718000,13229830156028,1), (11904419,4279396692814,0), 
  (12568500,10924798677278,0), (12849419,12340267010314,0), (14269500,6314735719778,1), (14682719,514511944189,1), (17860500,10594545629153,0), (17952419,5425172574064,0), 
  (18273719,319056058564,0), (18522000,8801743367903,1), (19372500,6496711889153,0), (21073500,1886648931653,0), (22680000,11544865624778,0), (22774500,11288751016028,1), 
  (23055419,12522243179689,0), (23376719,7416126664189,1), (24759000,5910344232278,0), (25515000,3861427362278,0), (25606919,9064695961564,1), (26589719,12403621676689,1), 
  (27877500,11470727185403,0), (28917000,8653466489153,0), (30615419,6948380510314,0), (33264000,10884359528528,1), (33337019,3260330144314,0), (33355919,7905440364064,0), 
  (33790619,2645655083314,0), (34020000,8835442658528,1), (34965000,6274296571028,0), (35038019,955298665564,0), (35721000,4225379701028,1), (36134219,4140555615439,0), 
  (36571500,1920348222278,0), (38213219,10664738280439,0), (41048219,6823019149189,1), (42619500,13553343346028,1), (43375500,11504426476028,1), (44317919,11733679779064,0), 
  (44982000,7150478127278,1), (45168419,10581164039689,1), (46113419,4629869315314,1), (47439000,491498299778,0), (48289500,12198631862903,0), (48475919,10769880067189,1), 
  (51124500,4515193600403,0), (51216419,11726939920939,0), (52728419,5007301370314,0), (52731000,161245251653,0), (53295419,4238957544064,1), (53298000,12636722641028,1), 
  (53767919,8269392702814,1), (54432000,9563347336028,1), (54845219,6809539432939,1), (55279919,1549754152189,0), (56073719,474072795439,0), (56794500,3160482117278,0), 
  (58495500,12562584201653,1), (58700819,1584801414439,0), (58908719,10644518706064,0), (60326219,8723659140439,1), (60480000,7184177417903,1), (61141500,5391375156653,0), 
  (61176719,7571143401064,0), (61236000,5135260547903,1), (62178419,1543014294064,0), (62650919,5573449452814,0), (63803819,8681872020064,1), (64295219,3345252356689,0), 
  (65485919,1731730321564,1), (65996219,1040220877939,1), (66150000,5829465934778,1), (67281419,8640084899689,1), (67753919,12670520058439,0), (68264219,11979010614814,0), 
  (68906819,1766777583814,0), (70497000,8060358974153,0), (70532219,8905635309814,0), (70588919,8828800927189,1), (70686000,7548129756653,1), (71158500,6267556712903,1), 
  (71533919,2877506202814,0), (73650719,4679744265439,1), (74655000,10803481231028,0), (75789000,7730105926028,1), (76636919,9974576808439,1), (76923000,4656730621028,0), 
  (76958219,4868460292939,0), (78186719,12545158697314,1), (78262319,3101269492564,0), (78340500,815011489778,1), (78813000,13546603487903,0), (78907500,13290488879153,0), 
  (80703000,8424311312903,0), (81021719,8703439566064,1), (82495919,6705745617814,1), (84010500,13472465048528,0), (84291419,13614100195939,1), (86845500,5789026786028,0), 
  (87318000,4508453742278,1), (87601500,3740109916028,0), (88357500,1691193046028,0), (89019000,13910555826653,1), (89394419,6699005759689,0), (89715719,1592889244189,1), 
  (91511219,8501243822314,1), (93649500,1360939997903,1), (94818719,8689959849814,1), (96012000,8970239821028,0), (98185500,3079603819778,0), (98563500,2055145384778,0), 
  (101377019,9144226287439,0), (102926819,11714808176314,0), (104325419,5148838390939,1), (104797919,9179273549689,1), (105024719,8871936019189,1), (106218000,9334192159778,1), 
  (106876919,1691291172814,1), (106879500,7541389898528,0), (107349419,5721726331564,1), (107541000,5748587637278,0), (108675000,2675212332278,1), (109277219,3109357322314,1), 
  (109655219,11938571466064,0), (111510000,9003939111653,1), (112360500,6698907632903,1), (112644000,5930563806653,0), (114534000,808271631653,0), (114723000,296042414153,0), 
  (115573500,12003175977278,0), (116931719,6748880709814,1), (117385319,6134205648814,1), (117876719,797585985439,0), (119237519,12965725844314,0), (119920500,221903974778,1), 
  (120144719,11736375722314,0), (121335419,10122853687189,0), (121527000,9880120667903,1), (122488319,13231276254439,1), (122658419,13000773106564,1), (122850000,6294516145403,0), 
  (122979719,7894656591064,1), (123889500,3477255449153,0), (124078500,2965026231653,0), (124113719,6357968938564,0), (124740000,1172223970403,0), (126892019,2593084189939,1), 
  (127575000,7500950749778,0), (129276000,2890887792278,0), (129370500,2634773183528,0), (129654000,1866429357278,0), (129843000,1354200139778,1), (130221000,329741704778,1), 
  (130350719,11918351891689,1), (130504500,13573562920403,0), (131733000,10244073006653,1), (131768219,9997492326064,1), (132205500,8963499962903,0), (132394500,8451270745403,1), 
  (132489000,8195156136653,0), (132583500,7939041527903,0), (133620419,2816847479689,0), (133906500,4353437005403,0), (134092919,6847282638439,0), (134603219,6155773194814,1), 
  (135737219,4619085542314,0), (137308500,9145476132278,0), (137872919,11066433824689,0), (139387500,3510954739778,0), (139860000,2230381696028,0), (140238000,1205923261028,0), 
  (140348819,3040610769439,0), (140745719,2502770091064,1), (141974219,10179468495439,0), (142030919,10102634112814,1), (143297219,13057387914814,1), (144147719,11904872175439,0), 
  (144771419,11059693966564,0), (145435500,1131784821653,1), (146286000,12838918384778,1), (147514500,9509428471028,1), (148365000,7204396992278,1), (149593500,3874907078528,1), 
  (150066000,2594334034778,1), (150255000,2082104817278,1), (150630419,7790862775939,0), (152255819,917555460064,0), (152901000,8923060814153,1), (153751500,6618029335403,0), 
  (153940500,6105800117903,0), (154126919,12394185875314,1), (155298719,6135553620439,0), (155641500,1495737160403,0), (155733419,875768339689,0), (157059000,11666183071028,0), 
  (157720500,9873380809778,0), (158098500,8848922374778,0), (158571000,7568349331028,1), (158606219,6324269647939,1), (158760000,7056120113528,1), (160458419,13155789843439,0), 
  (161157719,2866722429814,0), (163296000,8774783935403,1), (165375000,3140262542903,0), (166260719,9963793035439,0), (166603500,13822937671028,0), (167359500,11774020801028,0), 
  (167926500,10237333148528,1), (168210000,9468989322278,0), (169473719,939123006064,0), (170761500,2553894886028,1), (171136919,3356036129689,1), (171801000,13748799231653,1), 
  (171987419,2203520390314,0), (172819019,10418059473064,1), (173029500,10419309317903,0), (173499419,9496046881564,1), (175108500,4784787925403,1), (176239919,10453106735314,1), 
  (176431500,1199183402903,1), (176674619,5193321454564,0), (177846419,12946854241564,1), (178318919,2965124358439,0), (178605000,9320712443528,0), (178791419,6995559517189,0), 
  (183424500,10271032439153,1), (183932219,9370685520439,1), (186200219,6297310215439,0), (186259500,2587594176653,0), (188827319,7408038834439,0), (188997419,7177535686564,1), 
  (189189000,8660206347278,0), (189472500,7891862521028,0), (189661500,7379633303528,0), (190323000,5586831042278,1), (192304919,7366251714064,0), (193287719,10705177429189,0), 
  (193441500,11147213995403,1), (194292000,8842182516653,0), (194421719,9168489776689,0), (195555719,7631802124189,1), (195612419,7554967741564,0), (195782519,7324464593689,0), 
  (196465500,2951546515403,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (25221897075375, 10131467601487, [
  (476280,8365085584087,0), (900839,9204869639081,1), (1649279,3012827182481,1), (3384299,7001744815181,0), (4813139,4352171789081,0), (5579280,11058332890837,0), 
  (6820319,19846836024131,1), (6838020,20802550173637,0), (7296599,2149046965181,1), (8368920,11521765535512,0), (9559620,7105810492012,1), (11600820,3138729999637,1), 
  (16652099,414207483806,1), (18370800,24871537320862,1), (18591239,421486530581,0), (19271639,3963955961081,1), (19901700,15590752682737,0), (22435499,5303300567681,0), 
  (23864339,2653727541581,0), (24494400,12970295843737,1), (24612779,21683582160356,1), (25497299,21244413004931,1), (26739720,1039938179512,0), (29461320,12565095573262,1), 
  (29563380,8583456987337,0), (31264380,9481206089587,0), (32625180,15243784786462,1), (32795280,200421451462,0), (36451739,17745617855081,0), (37728180,17937032093212,0), 
  (38578680,18385906644337,1), (45280620,736644563887,1), (47168039,23095717234706,1), (47270099,8493949404056,0), (48630899,15578888265056,1), (49873320,23338084800262,1), 
  (54584399,21353598706556,1), (56643300,19848995046112,0), (57629880,23396317174462,0), (58888620,7918637381887,0), (59177099,20043370287056,1), (61950420,14578965181012,0), 
  (62477039,1913691119456,1), (62987339,4570543192331,0), (63413280,16359905291962,0), (63481320,5298180542887,1), (64672020,882225499387,0), (64994519,20065207427381,0), 
  (66202920,16823337936637,1), (67001699,10337974587056,0), (67273859,21843721189406,1), (68005980,13739448452962,1), (68090339,5917166845706,0), (69366780,19502027149837,1), 
  (70727580,42708771337,0), (71594399,9027746167556,1), (73789380,6703036570462,0), (74878020,6268720112887,1), (76357199,8603135105681,1), (76408920,22209832550137,0), 
  (77547899,14802456609056,1), (82889039,7300185732956,1), (85084020,11655214726387,1), (87958019,13514065329881,0), (88792200,1505797173112,0), (88910579,3340384287356,0), 
  (91564139,2022876821081,1), (93026999,19727944926806,1), (93384900,24107237409487,0), (94285739,16192754543081,0), (94625939,17963989258331,1), (95630220,12176879745262,0), 
  (97093080,13957819856212,1), (100239239,21967464984581,0), (101259839,2059272054956,0), (101515680,1158829276837,1), (101685780,11337363017212,0), (103216680,2056578379087,1), 
  (103267019,17553936290006,1), (107469180,4300951134712,0), (107893739,11376451926956,0), (109986660,23789385700312,1), (111619620,10526962476262,1), (117232920,18533913928762,0), 
  (118882199,3010400833556,0), (120311039,360827807456,1), (122794499,23379600058931,1), (125533800,5764039536487,0), (125839980,19041020854087,1), (127779120,19055578947637,1), 
  (129292319,1722009554381,0), (131299499,17216673789431,0), (131469599,18102291147056,1), (132558239,13681483405706,1), (132643980,22632017263087,0), (132898439,15452718120956,1), 
  (139618080,11179650337087,1), (140008619,7072108934006,1), (141148980,1898865698962,1), (142135560,5446187827312,0), (143768520,17405661678637,0), (145077599,13285988530931,1), 
  (146166239,8865180789581,0), (148819799,7547673323306,0), (149228039,24806293226831,0), (155267280,14394562662712,1), (155623799,17750470552931,1), (157988880,697822981087,1), 
  (158056920,14857995307387,1), (158158980,10876356721462,0), (160744500,19303066537987,1), (161645339,13790669107331,1), (163670220,22864946759887,0), (164128799,11587544283431,0), 
  (164707139,4509884469206,0), (164792880,4288819390087,0), (165099060,17565800707687,0), (165201120,13584162121762,0), (166323780,20229931827337,1), (169045380,6533192145712,0), 
  (172345320,12310328936137,0), (172803899,6310235371556,0), (173876220,3029544298012,0), (177396599,5000006952056,0), (178315139,24915478928456,1), (179335739,5007285998831,1), 
  (180016139,8549755429331,1), (182397539,20948398436081,0), (183163680,19028889109462,1), (184608839,7239527009831,1), (185357279,1047484553231,0), (186411899,1493932755431,1), 
  (187416180,21273261865087,1), (187484220,10211537116012,1), (188010839,24951874162331,1), (192008880,18652805026087,1), (193267620,3175125233512,1), (193369680,24415383722962,1), 
  (193471740,20433745137037,1), (196941780,11167518592462,0), (197350020,20462861324137,1), (197706539,24988269396206,1), (198778860,15163715271937,1), (199135379,22338696370106,1), 
  (204340439,9083552192831,0), (204494220,19189028138512,0), (206025120,9908243500387,0), (207368219,4670023498256,0), (208524899,15736600945181,1), (209375399,20164687733306,1), 
  (210617820,7287786661387,1), (211026060,16583129393062,1), (212437199,10883903095181,0), (215312580,685691236462,1), (215328899,717501099431,0), (216757739,23289825148706,0), 
  (219241199,21086700324806,1), (219633120,17090236318387,0), (224157780,309607153087,0), (225620640,2090547264037,1), (225688680,16250719590337,1), (226691579,14477325853106,0), 
  (226947420,773039797762,1), (227746199,14923774055306,1), (233393519,14059993838006,1), (233411220,9228865801387,0), (235622520,15440319049387,0), (237101699,13188934573931,0), 
  (237153420,6159534411262,1), (240061439,18509917766456,0), (240163499,3908149935806,0), (242612939,6572281055456,0), (244313939,15428454631706,1), (244415999,826686801056,1), 
  (245266499,5254773589181,0), (245674739,22513393492706,1), (246695339,2605200563081,0), (247817999,18539033953556,1), (248702519,18099864798131,1), (249536700,10677396109612,1), 
  (251782020,23968935520762,1), (252070499,15457570818806,0), (254129400,8056939270612,1), (255370439,22549788726581,1), (256374720,21348478681762,0), (256646880,2323476760837,0), 
  (256833299,15032959756931,1), (257565420,16932523638262,0), (257905620,12067694043637,0), (258092039,11497769373206,0), (260167259,17257921721156,1), (260899380,4567849516462,1), 
  (262430280,20508961953712,0), (263620980,16093006910212,1), (264487799,4441946699306,0), (266494979,19936610934356,1), (267771420,22319018251762,0), (268213680,13472550071212,1), 
  (268638239,15962251395206,1), (269250599,4017335637431,0), (269302320,13038233613637,0), (269744580,4191765433087,0), (270441299,10216657140806,0), (273401039,15537640333331,0), 
  (275782439,2714386264706,0), (276734999,17762602297556,0), (277977420,2483615789887,1), (280851419,8928265861631,0), (281055539,4946627275706,0), (282858599,24422930096681,0), 
  (288795780,9202175963212,1), (292214099,22688090615306,1), (293048280,11446548718837,0), (294153239,22695369662081,1), (297640980,8826091879837,1), (298899720,18570309162637,1), 
  (300362580,20351249273587,1), (300753119,11657908402256,1), (301451220,19916932816012,0), (305822099,17871787999181,1), (307472760,11997329924812,1), (308883899,8591003361056,0), 
  (309564299,12133472791556,1), (310126320,9362314992262,1), (311775599,23646498440681,1), (314837399,14365713802556,1), (315687899,18793800590681,0), (316011780,23566161599212,0), 
  (318733380,9869421917587,0), (318903480,20047955657962,1), (320178539,6863442926456,0), (322185719,22358107161506,0), (322203420,603195373012,1), (322389839,18376468575581,0), 
  (325537380,13460418326587,1), (325791839,10866918652706,1), (329789880,15704791082212,0), (329857920,4643066333137,0), (332511480,2008051400587,0), (332681580,12186585140962,0), 
  (333089820,21481927872637,1), (333446339,275905595081,1), (334739099,17095356343181,0), (334909199,17980973700806,1), (335028960,21496485966187,1), (336610199,1615250201681,1), 
  (336661920,8234062742137,1), (338328900,2051725681237,1), (339859800,17992838118487,1), (341713199,2961873855056,1), (343142039,312300828956,0), (345149219,15806965064006,0), 
  (347156399,6079732223681,0), (348755339,4315776555206,0), (350218199,22020844660931,1), (350950320,5686396370887,1), (351052380,1704757784962,1), (351222480,11883291525337,1), 
  (351817139,20256888992456,0), (353637900,10131467601487,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (42036495125625, 12522472266683, [
  (680400,8312756881808,1), (1717319,38745356914954,1), (4268819,15088454896204,0), (6820319,33468048003079,0), (9371819,9811145984329,1), (14474819,4533837072454,1), 
  (15989400,18685398536183,1), (17026319,22913430179329,0), (22129319,17636121267454,0), (24680819,36015714374329,1), (26535600,16489552759058,1), (27386100,718284746558,0), 
  (29783819,30738405462454,1), (37592100,21645544224683,1), (39803400,39491340568058,1), (39989819,20183787638704,0), (41844600,26862194413433,1), (42541319,38563380745579,1), 
  (46607400,39430681844933,1), (47287800,35220966460058,0), (47644319,33286071833704,1), (49499100,11030267677808,1), (50195819,9629169814954,0), (50349600,37295494790933,1), 
  (54261900,23598755109308,0), (57850319,22731454009954,0), (60401819,41111047116829,0), (61916400,7766828373683,1), (62953319,17454145098079,0), (65658600,5631641319683,0), 
  (68056319,12176836186204,1), (70607819,30556429293079,1), (70761600,37113518621558,0), (75710819,25279120381204,0), (77225400,18139470028058,0), (78075900,2368202015558,1), 
  (78262319,1622218362454,0), (80117100,31775550986558,0), (83365319,38381404576204,0), (85730400,28572770405558,1), (85916819,14724502557454,1), (88468319,33104095664329,0), 
  (91683900,2246884569308,1), (92534400,28512111682433,0), (96122819,4169884733704,0), (96786900,33728761871183,0), (98674319,22549477840579,0), (101225819,40929070947454,0), 
  (103777319,17272168928704,0), (108880319,11994860016829,0), (113983319,6717551104954,1), (114817500,27262541986058,1), (116534819,25097144211829,0), (121637819,19819835299954,0), 
  (123152400,7220899865558,1), (124189319,38199428406829,1), (124343100,10363021723433,1), (127404900,12437550054308,1), (129292319,32922119494954,1), (131657400,17654200243058,1), 
  (131997600,36567590113433,1), (133698600,5025054088433,0), (136946819,3987908564329,0), (139498319,22367501671204,0), (144601319,17090192759329,0), (145265400,17532882796808,0), 
  (145435500,5971330169183,1), (146115900,1761614784308,1), (147306600,4903736642183,0), (149704319,11812883847454,0), (150368400,6978264973058,0), (154807319,6535574935579,0), 
  (157512600,25830996120308,0), (160574400,27905524451183,0), (162461819,19637859130579,0), (169759800,34129109443808,0), (175219319,27462834413704,0), (177924600,25649019950933,1), 
  (180986400,27723548281808,0), (183708000,10884686742308,1), (185579100,9817093215308,1), (190528319,11630907678079,1), (191362500,37089255132308,1), (193079819,30010500784954,0), 
  (198182819,24733191873079,0), (203949900,22264263200558,0), (208388819,14178574049329,0), (213645600,35839685435933,1), (216043319,27280858244329,1), (221300100,20007758700308,0), 
  (223697819,40383142439329,0), (228800819,35105833527454,1), (231352319,11448931508704,0), (231506100,40935018178433,0), (237289500,26170684969808,1), (239006819,24551215703704,1), 
  (249366600,3993855795308,1), (261783900,730416491183,0), (261970319,21821573163079,0), (263825100,30137765462183,0), (267227100,9089188537808,1), (267907500,4879473152933,0), 
  (269624819,34923857358079,1), (274727819,29646548446204,0), (276242400,26874326158058,1), (279830819,24369239534329,0), (282382319,712337515579,1), (282536100,19461830192183,1), 
  (284933819,19091930622454,1), (288149400,16259049611183,1), (295293600,35111780758433,1), (300056400,5643773064308,1), (302794319,21639596993704,1), (302948100,19279854022808,1), 
  (305345819,40019190100579,0), (305499600,14002545110933,1), (307897319,16362288081829,0), (309752100,19219195299683,1), (317406600,3387268564058,1), (320654819,24187263364954,0), 
  (322169400,15955755995558,1), (323206319,530361346204,1), (325061100,29591836954058,0), (328309319,37289547559954,0), (328973400,15895097272433,1), (329823900,123829259933,0), 
  (330674400,26389056373058,0), (330860819,13632645541204,0), (333412319,32012238648079,1), (333566100,40025137331558,1), (337478400,26328397649933,0), (338515319,26734929736204,1), 
  (345983400,36761698027433,0), (346169819,39837213931204,1), (348721319,16180311912454,1), (349895700,23064958345808,1), (353637900,20929771291808,0), (358927319,5625694088704,1), 
  (359081100,29288543338433,0), (363333600,34505193527183,0), (364030319,348385176829,1), (366581819,18727978283704,1), (367245900,20808453845558,0), (368096400,5037185833058,0), 
  (368776800,827470448183,1), (370988100,18673266791558,1), (371684819,13450669371829,0), (375750900,31241754223058,1), (376941600,34383876080933,1), (379339319,26552953566829,0), 
  (382554900,31181095499933,0), (383405400,15409827487433,0), (384442319,21275644654954,0), (389545319,15998335743079,0), (392096819,34377928849954,1), (397199819,29100619938079,0), 
  (398034000,29992184526683,0), (399564900,10011201129308,0), (399751319,5443717919329,1), (403477200,38350956573308,1), (404854319,166409007454,1), (405688500,14160257791058,1), 
  (407405819,18546002114329,1), (409957319,36925595221204,1), (412508819,13268693202454,0), (413172900,9889883683058,1), (414703800,31945395411308,1), (414873900,20383842783683,1), 
  (415060319,31648286309329,0), (415214100,39297232654058,1), (416915100,7754696629058,0), (418275900,41371760984933,1), (420163319,26370977397454,1), (420827400,36094452073058,1), 
  (421677900,20323184060558,1), (422714819,2714075378704,0), (425266319,21093668485579,0), (430369319,15816359573704,1), (432224100,18127338283433,0), (438023819,28918643768704,1), 
  (439878600,2295411547808,1), (440575319,5261741749954,0), (443126819,23641334856829,1), (445678319,42020927963704,0), (448893900,20080549168058,1), (450781319,36743619051829,0), 
  (451615500,3241687628558,1), (453146400,25297199356808,0), (453486600,2174094101558,0), (459270000,29446256018558,0), (460987319,26189001228079,0), (466754400,25175881910558,1), 
  (467604900,9404613898058,0), (468795600,12546735755933,0), (471193319,15634383404329,1), (476296319,10357074492454,1), (481399319,5079765580579,0), (481553100,28196686322183,0), 
  (482063400,35548523564933,0), (483950819,23459358687454,1), (494820900,9161979005558,1), (496708319,31284333970579,0), (496862100,38569327976558,0), (499259819,7627431951829,0), 
  (506557800,10108255086308,1), (506914319,20729716146829,0), (508769100,27954051429683,0), (512851500,2695759120433,1), (517274100,38387351807183,1), (519671819,28554691429954,0), 
  (520335900,40461880138058,1), (522377100,27832733983433,1), (529691400,35123912503058,0), (534980819,12722764694329,1), (535134600,1446189424058,0), (535644900,8798026666808,0), 
  (537532319,31102357801204,1), (542789100,27650757814058,0), (544149900,19231327044308,0), (545186819,2168146870579,0), (547738319,20547739977454,0), (547892100,17096139990308,1), 
  (548402400,24447977233058,0), (550289819,38927333084329,0), (550443600,11818831078433,0), (552841319,15270431065579,1), (552995100,6541522166558,0), (560495819,28372715260579,1), 
  (573407100,6359545997183,0), (574767900,39976610353058,0), (575448300,35766894968183,0), (583102800,19934968232558,0), (583272900,8373415604933,0), (585314100,37780764575933,0), 
  (588562319,20365763808079,0), (589396500,12522472266683,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (54970801318125, 30098785694266, [
  (1150319,32255788980983,0), (6820319,12689462393483,0), (10789319,53963835100358,1), (25628400,54778798176391,0), (31865400,48380080562641,1), (35607600,22552529467141,0), 
  (35834400,39310823779516,1), (50349600,12425633409016,1), (51613319,23027886306608,0), (55015319,11288090354108,0), (65885400,33467366785141,0), (66339000,12013154091766,0), 
  (67926600,19379611642141,1), (68056319,21256340520983,0), (70324319,13429809885983,0), (73159319,3646646592233,1), (75524400,3589057266391,0), (76561319,46877651957858,1), 
  (85730400,43091884187641,0), (87901319,7744998782858,1), (91967400,36693166573891,1), (110451600,738719420266,0), (114550319,25724866457858,0), (128822400,38861327087641,0), 
  (134265600,1293980039641,0), (142997400,14324095907641,0), (147873600,17317215055891,0), (149137319,16311876910358,1), (158079600,1849240659016,0), (175089600,49363685088391,1), 
  (182687400,33573130712641,0), (184955400,36243669882016,0), (191095319,36433464117233,1), (192893400,18105156315766,1), (193233600,15757197125266,1), (196198319,18823770188483,0), 
  (199130400,11706438702016,1), (199600319,7083974235983,1), (204136319,46401714284108,0), (209239319,28792020355358,0), (221146319,42673535839733,1), (226249319,25063841910983,1), 
  (231222600,46746027882766,1), (234754319,50685153347858,0), (238723319,36988724736608,0), (238820400,30955473507016,0), (240748200,35973971866891,0), (240991319,29162194101608,1), 
  (243826319,19379030807858,0), (245057400,24556755893266,1), (245527319,13509132831608,1), (255733319,33260546292233,0), (257434319,27390648315983,0), (261500400,2690063882641,1), 
  (263541600,43573110057766,0), (265242600,31833314105266,1), (265939319,53011959752858,1), (269341319,41272163800358,1), (269778600,37174392444016,0), (274444319,23662469871608,1), 
  (277149600,4625543755891,1), (285314400,3245324502016,1), (289753319,25804189403483,1), (292118400,11256942010141,1), (294953400,28337816301391,0), (295990319,4281230157233,0), 
  (297124319,367964839733,1), (300396600,45741270571516,1), (302227319,37729072229108,1), (302794319,35772439570358,1), (311299319,6422949689108,1), (315365400,52372668825766,1), 
  (315705600,50024709635266,1), (317536319,39870791760983,1), (322639319,22261097832233,0), (332278319,43969143951608,1), (345983400,5968745635141,0), (347587319,46110863483483,1), 
  (358927319,6978210308483,0), (366735600,27655638969016,1), (367529400,3853467085141,1), (378205319,50394302547233,1), (384312600,34609617202141,1), (387828000,46994573112391,1), 
  (389545319,11261649372233,1), (398147400,12420345212641,1), (405421319,11446736245358,0), (426837600,15968724980266,0), (433755000,4874088985516,1), (435472319,17686807967858,1), 
  (437740319,9860277332858,1), (440575319,77114039108,0), (449080319,25698425475983,0), (459853319,43493206277858,1), (464259600,32547220615891,0), (464956319,25883512349108,1), 
  (471760319,2403920444108,1), (474692400,33837540531391,1), (494537400,43462057933891,0), (496578600,29374302790891,0), (497275319,24297053436608,1), (501811319,8643992166608,1), 
  (510316319,34265303603483,0), (510413400,7185030801391,1), (514722600,50738616145891,1), (516553319,12742344357233,0), (518691600,41669359362766,0), (520619400,46687857722641,1), 
  (527326319,30537125159108,1), (530598600,14461589013391,1), (530728319,18797329206608,0), (531862319,14884063889108,1), (540918000,34858162431766,0), (543202319,30722212032233,1), 
  (552711600,26756645585266,1), (576525600,27311906204641,0), (576752400,44070200517016,1), (582325319,5656161214733,0), (583459319,1742895897233,0), (586731600,11843931807766,0), 
  (591267600,17185010146516,1), (598201319,5841248087858,0), (603871319,41245722818483,0), (606803400,38226743522641,0), (613607400,46238361030766,1), (618046319,47300707667858,0), 
  (624850319,23821115762858,0), (637421400,46793621650141,0), (647627400,31325647253266,0), (652066319,39844350779108,1), (654901319,30061187485358,0), (660004319,12451493556608,0), 
  (663406319,711697604108,1), (667375319,41986070310983,0), (667472400,40950164655766,0), (669076319,36116172334733,0), (669643319,34159539675983,0), (672478319,24376376382233,1), 
  (684385319,38257891866608,1), (684952319,36301259207858,1), (694234800,39480046063516,1), (694591319,3038504009108,1), (698430600,47169083592766,1), (709317000,27005190814891,1), 
  (711601319,54281126882858,1), (716137319,38628065612858,1), (718405319,30801534977858,0), (719636400,47401764233266,1), (723508319,13191841049108,1), (724642319,9278575731608,1), 
  (735415319,27073356533483,0), (741652319,5550397287233,0), (744017400,7396558656391,1), (744357600,5048599465891,0), (749023319,35084974041608,0), (750141000,20104094545516,1), 
  (755827319,11605382136608,0), (760930319,48966489525983,1), (785748600,12557838318391,1), (785975400,29316132630766,0), (791548319,53249928589733,1), (796181400,13848158233891,1), 
  (796651319,35640234660983,0), (807991319,51478382804108,1), (812527319,35825321534108,1), (816026400,23472675636391,0), (816480000,2018462943016,1), (818067600,9384920493391,0), 
  (818197319,16258994946608,0), (820465319,8432464311608,1), (826686000,41521289864266,0), (826799400,22415036361391,0), (847324800,27343635382891,1), (851520600,35032672912141,0), 
  (852087600,49443008034016,0), (860592600,45714829589641,1), (862407000,14868780134266,1), (862990319,26597418859733,1), (877732319,30695771050358,0), (878963400,28866635938891,1), 
  (882819000,38903632658641,0), (883402319,11129444462858,1), (883969319,9172811804108,1), (886804319,54360449828483,1), (889169400,13398661542016,1), (892911600,42541911764641,0), 
  (899375400,52901488463266,0), (914020319,15412883526608,1), (925927319,29294399010983,0), (932731319,5814807105983,1), (935096400,26248978733266,0), (939065400,17179721950141,1), 
  (941236319,31436118542858,0), (943034400,8110465167016,1), (945772319,15783057272858,0), (949271400,1711747553266,0), (954277319,41404368709733,1), (955978319,35534470733483,1), 
  (959250600,24456280162141,0), (960514319,19881409463483,0), (965617319,2271715534733,0), (967755600,20728101717766,1), (969116400,11336264955766,0), (971287319,37676190265358,1), 
  (975256319,23979761654108,1), (981363600,36751336734016,1), (986126400,3879908067016,0), (988961400,20960782358266,1), (991569600,21283362337141,1), (995198400,14562064744516,0), 
  (995668319,8511787257233,0), (1009713600,42647675692141,1), (1013682600,33578418909016,1), (1015383600,21838622956516,1), (1015723800,19490663766016,0), (1019482319,36274818225983,0), 
  (1019919600,27179701295266,1), (1025719319,14751858979733,0), (1031956319,48199701051608,0), (1032523319,46243068392858,0), (1034791319,38416537757858,1), (1035455400,48221434671391,0), 
  (1046131319,54254685900983,1), (1047702600,18665705131516,0), (1052368319,32731726654733,1), (1054506600,26677322639641,0), (1061650800,32340980957266,1), (1065506400,42377977677016,1), 
  (1069815600,30960761703391,0), (1080718319,44841696353483,0), (1082062800,1405032163516,1), (1083553319,35058533059733,1), (1092042000,24149564772391,0), (1092058319,5709043178483,1), 
  (1096124400,50944855804516,0), (1098052200,992552846266,1), (1101130319,29373721956608,0), (1102361400,44546138190766,0), (1106670600,33128922217141,1), (1109068319,1980864734108,1), 
  (1113037319,43255237440983,0), (1113604319,41298604782233,1), (1118804400,22679446180141,1), (1122886800,49474737212266,0), (1127082600,2192973423391,1), (1128346319,45396956972858,1), 
  (1134453600,24614926053391,0), (1138195800,53758176276016,0), (1140253319,4307671139108,1), (1142618400,23234706799516,0), (1147057319,35798880552233,0), (1148175000,21531907566766,0), 
  (1152160319,18189186623483,0), (1155562319,6449390670983,0), (1160665319,43810498060358,0), (1164067319,32070702107858,0), (1173009600,15043290614641,1), (1176978600,5974033831516,1), 
  (1178793000,30098785694266,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (79402268570625, 11415014589604, [
  (16319,23217746316077,0), (1717319,51060100230452,0), (2381400,41732244407479,1), (3418319,78902454144827,0), (4082400,18014683665604,1), (4422600,45032078945479,0), 
  (5119319,27342539488577,0), (6123600,21314518203604,1), (6820319,55184893402952,1), (7484400,49981830752479,1), (7824600,76999226032354,1), (8505000,51631748021479,1), 
  (8521319,3624978746702,1), (9185400,26264270010604,1), (9525600,53281665290479,0), (10886400,2546709268729,1), (13267800,32863939086604,1), (13624319,7749771919202,0), 
  (14288400,34513856355604,0), (15309000,36163773624604,0), (15325319,35592125833577,0), (15989400,10796295613729,0), (16329600,37813690893604,0), (17026319,63434479747952,0), 
  (17690400,66481003442479,1), (18030600,14096130151729,0), (18727319,11874565091702,0), (19391400,42763442700604,0), (19731600,69780837980479,0), (20071800,17395964689729,0), 
  (20412000,44413359969604,1), (20428319,39716919006077,1), (20752200,71430755249479,0), (21092400,19045881958729,1), (22113000,20695799227729,0), (22129319,67559272920452,1), 
  (23133600,22345716496729,0), (23830319,15999358264202,1), (24834600,78030424325479,0), (25531319,43841712178577,1), (26195400,27295468303729,0), (26535600,54312863583604,1), 
  (27216000,28945385572729,1), (27232319,71684066092952,1), (28933319,20124151436702,0), (29597400,59262615390604,1), (29937600,6877742099854,0), (30634319,47966505351077,0), 
  (31298400,35545054648729,0), (31638600,62562449928604,0), (31978800,10177576637854,0), (32335319,75808859265452,1), (33339600,38844889186729,0), (34036319,24248944609202,0), 
  (34700400,67512201735604,0), (35040600,15127328444854,1), (35737319,52091298523577,0), (37438319,531383867327,0), (38442600,47094475531729,1), (39139319,28373737781702,1), 
  (39803400,75761788080604,1), (40143600,23376914789854,1), (40840319,56216091696077,0), (41844600,79061622618604,0), (42541319,4656177039827,1), (45943319,60340884868577,0), 
  (46607400,60293813683729,0), (47628000,61943730952729,0), (48308400,36576252941854,0), (50009400,12858692199979,1), (51046319,64465678041077,0), (52050600,16158526737979,0), 
  (54448319,40748117299202,0), (55112400,21108278544979,0), (56149319,68590471213577,1), (56813400,76792986373729,0), (57153600,24408113082979,1), (57850319,17030556557327,1), 
  (58854600,690552341104,1), (59551319,44872910471702,1), (60555600,56375260169854,0), (61252319,72715264386077,0), (61916400,5640304148104,0), (62256600,32657699427979,0), 
  (62937000,7290221417104,0), (62953319,21155349729827,1), (63957600,8940138686104,1), (64654319,48997703644202,0), (66355319,76840057558577,0), (67019400,13889890493104,0), 
  (67699800,67924681052854,1), (68056319,25280142902327,0), (69757319,53122496816702,0), (70421400,45857037579979,1), (71458319,1562582160452,0), (73159319,29404936074827,0), 
  (74163600,25439311376104,1), (74860319,57247289989202,1), (75864600,1721750634229,1), (76561319,5687375332952,1), (77225400,30389063183104,0), (77565600,57406458462979,0), 
  (78262319,33529729247327,0), (79266600,33688897721104,0), (79963319,61372083161702,1), (81664319,9812168505452,1), (82328400,38638649528104,0), (82668600,65656044807979,1), 
  (83365319,37654522419827,0), (84029400,14921088786229,0), (85066319,65496876334202,1), (85730400,70605796614979,0), (86070600,18220923324229,1), (86767319,13936961677952,1), 
  (87431400,46888235873104,0), (87771600,73905631152979,0), (89132400,23170675131229,1), (90169319,69621669506702,1), (90833400,78855382959979,1), (91173600,26470509669229,1), 
  (91870319,18061754850452,1), (93214800,29770344207229,1), (93571319,45904108764827,0), (94235400,31420261476229,1), (95272319,73746462679202,0), (95936400,7702700734354,1), 
  (96276600,34720096014229,1), (96973319,22186548022952,0), (97637400,63387408563104,0), (98658000,65037325832104,1), (98674319,50028901937327,1), (99338400,39669847821229,0), 
  (99678600,66687243101104,1), (100375319,77871255851702,0), (102076319,26311341195452,1), (102740400,71636994908104,1), (103761000,73286912177104,1), (103777319,54153695109827,1), 
  (104441400,47919434166229,0), (104781600,74936829446104,1), (105478319,2593780453577,0), (106482600,51219268704229,0), (107179319,30436134367952,0), (108183600,27501707962354,0), 
  (108880319,58278488282327,1), (109544400,56169020511229,0), (109884600,3784147220479,0), (110581319,6718573626077,1), (111585600,59468855049229,0), (112282319,34560927540452,0), 
  (113286600,35751294307354,1), (113967000,10383816296479,1), (114647400,64418606856229,0), (114987600,12033733565479,1), (115668000,66068524125229,0), (116008200,13683650834479,1), 
  (116348400,40701046114354,1), (117385319,38685720712952,1), (120430800,47300715190354,0), (120787319,14968159971077,1), (121451400,48950632459354,1), (121791600,75968027739229,1), 
  (122488319,42810513885452,0), (123152400,25233071717479,0), (123492600,52250466997354,1), (124189319,70652867799827,1), (124853400,1515510975604,0), (125890319,19092953143577,0), 
  (126554400,57200218804354,1), (127591319,46935307057952,0), (128255400,33482658062479,0), (129292319,74777660972327,0), (130636800,63799887880354,1), (130977000,11415014589604,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (126109485376875, 13800140112877, [
  (186419,62747678510576,1), (3248219,52156665452951,1), (6820319,18782235989576,0), (21108719,11394003512951,1), (23149919,46369823266826,1), (29273519,25187797151576,1), 
  (30804419,82947033311201,0), (38458919,119524243355576,0), (40313700,71195423933752,0), (41334300,106171243687627,1), (58360619,113737401169451,0), (62596800,99195490528252,1), 
  (67035719,104747778402326,1), (71782200,35649412182502,0), (78586200,58639068246877,1), (84896219,63985116462326,1), (94065300,63649478777002,1), (99694919,33813467579951,0), 
  (110054700,23093056495627,1), (112962719,71992067914826,1), (121637819,63002445147701,0), (122472000,49285493141002,0), (122658419,17435612336201,0), (127761419,41820419032451,0), 
  (132337800,51093123090127,0), (162785700,106680776961877,1), (163992719,63621164123576,1), (173688419,9064708544951,0), (176239919,21257111893076,1), (190528319,13868879416451,1), 
  (222166919,114610886782451,1), (232883219,14487598392326,1), (242068619,108824044596326,1), (242578919,86040628190576,0), (252784919,8700756206201,0), (268604219,59071759889201,1), 
  (277773300,53822765630752,1), (291211200,114991022030002,0), (294119219,54886307993576,1), (300566700,36255999413752,0), (301587300,71231819167627,0), (316215900,26077465673377,1), 
  (319634219,50700856097951,1), (323530200,3500288926252,0), (337494719,9938194157951,1), (344638919,69298820608076,0), (357550200,118448569248127,1), (360458219,119669824291076,0), 
  (361972800,101864474345752,1), (364184100,30517684206127,1), (370307700,114263117352502,0), (375256919,89498175408701,0), (387147600,123871459095502,1), (388524719,1567290366701,0), 
  (406385219,86914113803576,0), (411488219,111298920499826,1), (426286919,81127271617451,1), (428992200,44566244481877,1), (431713800,53762106907627,0), (436646700,117720664570627,0), 
  (439554719,119305871952326,1), (449250419,64749416373701,0), (451955700,11810533994377,0), (457415219,78543210012326,0), (461311200,59184996755002,0), (466090319,69553587245201,1), 
  (476960400,49006463014627,1), (480378719,62165354768576,0), (484274700,26429286267502,0), (485481719,86550161464826,0), (499753800,31439696797627,1), (518294700,15268081212502,1), 
  (534624300,70443255767002,1), (546531300,16093039847002,0), (547892100,20690971059877,0), (551464200,80051597510002,1), (554372219,37416595733576,1), (589736700,67495241823127,1), 
  (590093219,82000757230451,0), (592644719,94193160578576,0), (597237419,15251898303701,1), (606066300,122670416377627,0), (615608219,77815305334826,1), (622055700,82113994096252,1), 
  (627669000,85316774677252,1), (633112200,103708499528752,0), (636020219,49245046742951,1), (637534800,87124404626377,1), (643164419,108605673193076,1), (655411619,66241620962576,1), 
  (657096300,105928608795127,0), (660498300,54368694138877,1), (664086719,57251998195451,0), (672251519,71045791834076,1), (672405300,18478218877,0), (681947219,16489336255451,0), 
  (684312300,71777747675752,1), (696899700,82781240050627,0), (707275800,39022037188252,0), (710013719,24496287707951,0), (712208700,102980594851252,0), (724812419,120434124202451,0), 
  (727874219,109843111144826,0), (741652319,125238295073951,0), (750327419,116248672306826,1), (753032700,114809045860627,0), (753389219,105657659249201,1), (755584200,13084367180002,0), 
  (755940719,117850062597326,1), (765450000,14891997129127,0), (770739419,87678413714951,0), (775315800,16699627078252,1), (787579319,92482584586451,0), (788413500,108245772018502,0), 
  (793856700,528011493127,0), (801867719,85094352109826,0), (803722500,2335641442252,1), (806970719,109479158806076,0), (816666419,54922703227451,0), (817840800,2748120759502,0), 
  (819217919,67115106575576,0), (833149800,22947475560127,0), (833506319,59726874098951,0), (839629919,38544847983701,1), (842181419,50737251331826,0), (845056800,94706745017002,1), 
  (857644200,105710237391877,1), (872953200,125909592192502,0), (897617700,67373924376877,1), (908520419,115520767629326,1), (914133719,117122157919826,1), (915308100,1037544767377,1), 
  (918726419,38180895644951,0), (920751300,19429269618877,1), (933849000,110975414559127,1), (936060300,39628624419502,0), (939292200,3257654033752,0), (939648719,112936706024201,0), 
  (944565300,36838323155752,1), (949158000,5065283982877,1), (960060719,84366447432326,1), (978585300,25677118100752,1), (985575719,80180995536701,1), (987616919,115156815290576,1), 
  (990678719,104565802232951,1), (994250819,71191372769576,0), (995271419,25624539958076,0), (1005801300,117635742358252,1), (1027063800,110659989198877,1), (1028594700,100068976141252,1), 
  (1034718300,57704923910752,0), (1036249200,47113910853127,0), (1043223300,54914622647002,0), (1049363219,6662623109201,1), (1058532300,75113977447627,1), (1069264919,875780923076,1), 
  (1071816419,13068184271201,1), (1074521700,34557555166252,0), (1082532719,39054381257951,1), (1109068319,115411581927701,0), (1125397919,16889683828076,0), (1127252700,118145275632502,0), 
  (1128459719,6298670770451,1), (1140706919,90044103916826,0), (1157190300,93190276938877,0), (1163670419,73666248673076,1), (1174030200,102798618681877,1), (1178979419,20711183384951,1), 
  (1187808300,7479501163252,0), (1194102000,76035990039127,1), (1196993700,70042908194377,1), (1197350219,83274590416076,0), (1227781800,95252673525127,0), (1231183800,43692758868877,0), 
  (1235436300,42297608237002,0), (1235622719,13941669884201,0), (1240215419,61109892986201,0), (1252972919,122071909726826,0), (1255678200,346035323752,0), (1258586219,123673300017326,1), 
  (1261137719,9756217988576,0), (1265033700,47720498084377,0), (1272007800,55521209878252,1), (1280342700,67919852885002,0), (1286142419,28354182498701,1), (1287997200,14964787596877,1), 
  (1298389619,112099615645076,1), (1298899919,89316199239326,1), (1307064719,103109992877951,1), (1316760419,48553537299326,0), (1317934800,116119274280127,1), (1318785300,40174552927627,0), 
  (1322017200,3803582541877,1), (1326439800,113328973016377,0), (1336305600,115136602965502,0), (1338346800,58978757096377,0), (1350083700,19817485446877,1), (1354846500,98964987380377,0), 
  (1379851200,10051431023752,1), (1393305419,35997181612451,0), (1396180800,65226605578252,0), (1408614419,109151601701201,1), (1409788800,111205917707002,0), (1432752300,78450207219502,0), 
  (1453520819,121962724025201,1), (1464220800,42904195468252,0), (1467809219,114574491548576,0), (1469850419,23440825925576,0), (1482761700,26732579883127,0), (1485159419,96595246014326,1), 
  (1485669719,73811829608576,0), (1487184300,10148484980752,1), (1499091300,81907754437627,1), (1500468419,43640180726201,1), (1512359100,32155469730502,0), (1513736219,81818781061076,0), 
  (1515931200,91516096180627,0), (1525286700,12781073564377,1), (1531596719,41056119121076,0), (1540595700,32980428365002,0), (1546395419,10884470238701,1), (1554203700,78959740493752,0), 
  (1559663219,49063070573576,1), (1570533300,8025429671377,0), (1574461919,18891421691201,0), (1582270200,94973643398752,0), (1591301819,23695592562701,0), (1597579200,115172998199377,0), 
  (1600487219,118032038766701,0), (1602001800,98588903297002,1), (1603038719,4114956737951,0), (1605590219,16307360086076,1), (1607631419,51283179839951,1), (1615099500,64025562860377,1), 
  (1619878619,8919127609451,0), (1620388919,112245196580576,1), (1621563300,117393107465752,1), (1624965300,65833192809502,0), (1633656719,24314311538576,0), (1637228819,117049367452076,0), 
  (1648779300,83242246346377,0), (1650140100,87840177559252,1), (1665805619,102272902498826,0), (1668867419,91681889441201,0), (1671742800,50486535858877,0), (1712242919,46733775605576,0), 
  (1714794419,58926178953701,0), (1715304719,36142762547951,1), (1720051200,24548865850627,1), (1724473800,7964770948252,1), (1729917000,26356495799752,0), (1731277800,30954427012627,0), 
  (1740819719,31957310652326,0), (1743014700,117902640740002,0), (1752880500,119710270689127,1), (1757659619,36761481523826,0), (1758323700,11992510163752,1), (1762746300,121517900638252,1), 
  (1768189500,13800140112877,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (126109485376875, 27343182377989, [
  (4082400,76949886149614,1), (6820319,102511443002207,0), (11736900,91144027360864,0), (21789119,88365828769457,1), (26892119,9024218921957,0), (27045900,119532309783364,1), 
  (28423019,10443633043082,1), (37778519,33129995491832,0), (39293100,16133450344489,0), (46947600,30327591555739,0), (68056319,33178522470332,0), (70421400,31819796144614,1), 
  (87771600,21956687764489,1), (89659019,67220197888082,1), (92874600,115492438823239,0), (97313519,74317268493707,1), (98334119,33227049448832,1), (110735100,64539111398239,1), 
  (114323519,104100701548082,0), (116194619,7750385736332,0), (123849119,14847456341957,0), (126554400,51837174775864,0), (133698600,107121535031989,0), (168245219,56010465854582,1), 
  (198523019,56058992833082,1), (203099400,67669101511489,0), (206177519,63156063438707,1), (228800819,56107519811582,0), (229635000,74838962584864,0), (230655600,118768009871989,1), 
  (231165900,77677790827114,0), (242068619,26372613735707,1), (250403519,90149195229332,1), (253619100,35240948128864,0), (267413519,119932628283707,1), (271479600,110397106080739,0), 
  (275068019,920213512457,0), (279320519,102948185808707,1), (290360700,103372825942864,0), (291891600,106211654185114,1), (294953400,111889310669614,0), (312303600,102026202289489,0), 
  (323019900,121897999985239,0), (339706019,88875362043707,1), (343958519,64793848963082,0), (345473100,79461157286989,0), (345983400,38370938242114,1), (347360519,95972432649332,1), 
  (360782100,107849439709489,0), (366922019,86085060779957,1), (374236319,64842375941582,0), (389545319,79036517152832,1), (390379500,120696957267364,0), (391400100,38516519177614,0), 
  (391910400,123535785509614,1), (392266919,53535589951082,0), (413343000,37169895524239,0), (420503519,9655069642457,0), (428158019,16752140248082,1), (450084600,105301773338239,1), 
  (451105200,23121335248489,0), (452636100,25960163490739,0), (458435819,16800667226582,0), (464049119,106078175921957,1), (473048100,21774711595114,1), (474068700,65703758882239,1), 
  (479358119,120272317133207,0), (483764400,41646509290864,0), (504703019,87722846304332,1), (506217600,125319151969489,0), (516610019,70738403829332,1), (518464800,21920292530614,0), 
  (521526600,27597949015114,1), (540594119,50939396601332,1), (551124000,40445466572989,1), (555206400,90052170344614,0), (562860900,104246311555864,0), (571892519,9897704534957,1), 
  (573593519,25486996378082,0), (574087500,83027890206739,0), (587865600,108577344386989,1), (593155019,15599624508707,0), (596557019,46778208194957,1), (611525819,32632593962207,1), 
  (613380600,71818158173239,1), (661195019,8623871349332,1), (661859100,77641395593239,1), (665447519,110651843645582,0), (677354519,93667401170582,1), (679209300,67778287213114,1), 
  (680740200,70617115455364,1), (695725319,110700370624082,1), (700641900,107521882604614,1), (701338619,73868393942582,0), (713399400,89142289497739,0), (713755919,99393584633582,1), 
  (715950900,9800679650239,1), (719369219,62561607952082,0), (723605400,23994820861489,0), (724302119,95159605759457,0), (725646600,111852915435739,1), (730749600,79279181117614,0), 
  (734338019,48415993719332,1), (746245019,31431551244332,0), (761554019,45625692455582,1), (770229119,11632544016332,1), (777883619,18729614621957,0), (784841400,11438465174614,1), 
  (789790619,1745172146957,1), (807804900,54020888808364,1), (815459400,68215030019614,1), (822603600,123499390275739,1), (826192019,7471355609957,1), (830768400,96603312442114,0), 
  (838099019,116596398511832,0), (846077400,124991594864614,1), (861386400,27270391910239,0), (862083119,96797391283832,0), (868530600,82554752166364,1), (884349900,69852815543989,1), 
  (886391100,31601424741364,0), (910391519,85539132271832,0), (914457600,41610114056989,0), (917365619,35956691989457,1), (920070900,94055646070864,0), (925020119,43053762595082,1), 
  (930123119,89821638124457,1), (930973619,34561541357582,0), (937421100,84192537690739,1), (937777619,96918708730082,0), (937931400,43102318645864,0), (943034400,10528584327739,0), 
  (945585900,57296459857114,0), (956302200,77168257552864,1), (960384600,665475947614,0), (960894900,85684742279614,1), (964467000,50272179719239,1), (971967719,44545967183957,0), 
  (988961400,95693431595239,0), (991512900,16351821747739,1), (998843519,13415910476207,1), (1011414600,53256588896989,1), (1017894719,87128390817707,1), (1026723600,81644871319489,0), 
  (1040858219,108419602634582,0), (1045094400,115710810226489,1), (1052238600,44885685105739,0), (1055827019,94273988401832,0), (1056321000,94492388877364,0), (1057341600,12311950787614,1), 
  (1067734019,77289545926832,0), (1078110119,58885689330707,0), (1085764619,65982759936332,0), (1090867619,112750635465707,1), (1091718119,57490538698832,0), (1094083200,80443828601614,0), 
  (1097501519,34828439739332,1), (1098165600,3941046996364,1), (1098675900,88960313328364,1), (1102094219,39086682102707,0), (1107027119,71684679910082,0), (1116026100,79097204948239,0), 
  (1126742400,98969002643989,1), (1144092600,89105894263864,1), (1149705900,15441940900864,0), (1159588019,36344907817457,0), (1167412619,57611856145082,1), (1181701019,112896216401207,0), 
  (1183572119,16545900589457,0), (1187468100,1393380625114,0), (1194102000,97767959926114,0), (1201602719,5239114598957,0), (1217065500,14240898182989,0), (1218086100,58169945470114,1), 
  (1228478519,100218543268082,1), (1230843600,39790352363239,1), (1235946600,7216618045114,1), (1246509119,88911757277582,1), (1249060619,49240952353832,0), (1251612119,9570147430082,1), 
  (1252462619,80419536040082,0), (1258246019,57757437080582,1), (1259266619,16667218035707,1), (1264523400,102244573692739,0), (1276770600,124955199630739,1), (1285121819,26627380372832,0), 
  (1287486900,18717511949614,1), (1307745119,19578836745707,0), (1310450400,61299935583364,1), (1325249100,4668951673864,1), (1327136519,121631072531207,1), (1328157119,80540853486332,0), 
  (1329688019,81960267607457,1), (1331883000,101043530974864,0), (1333260119,1199243638832,1), (1342445519,9715728365582,1), (1358928900,67123173003364,1), (1366259519,101856328792457,0), 
  (1366583400,81317314214614,0), (1374237900,95511455425864,1), (1384290119,90549542801957,1), (1402150619,65072879089457,1), (1407253619,111840754618832,0), (1413207119,103348533381332,0), 
  (1414551600,2121285302614,1), (1417103100,48889160831989,0), (1418990519,80686434421832,0), (1420011119,39596215376957,0), (1423737000,19154254756114,1), (1432768619,93461161511957,1), 
  (1437515100,44703708936364,0), (1445866319,49556377714082,1), (1448231400,64575506632114,0), (1458437400,125537523372739,1), (1465581600,54712398251989,1), (1473592619,89275709616332,0), 
  (1475123519,90695123737457,1), (1483442100,3759070826989,1), (1488901619,103469850827582,1), (1494004619,24128240980082,1), (1514756819,113430013164707,0), (1519673400,112981167685864,0), 
  (1527004019,124785326133707,0), (1544014019,28459273811207,1), (1545034619,113478540143207,1), (1562895119,88001876430707,1), (1573101119,55428142112582,0), (1575296100,47979279985114,1), 
  (1588563900,114618953210239,1), (1603362600,57987969300739,1), (1614265319,79582445660957,0), (1619181900,45286032678364,0), (1629234119,65436831428207,1), (1634490900,73674315100864,0), 
  (1648625519,41379581836832,1), (1649799900,102062597523364,0), (1652878019,17298068756207,1), (1654392600,110579082250114,1), (1663934519,55573723048082,1), (1665108900,4341394568989,0), 
  (1687748519,21604838098082,1), (1688769119,106624104430082,1), (1690113600,8672427400114,0), (1691134200,52601474687239,0), (1695726900,61117959413989,0), (1697104019,44291200546832,1), 
  (1700319600,69634444140739,0), (1704758519,51388271152457,1), (1705779119,10298052107582,1), (1710882119,57065927636957,1), (1718180100,18681116715739,0), (1729423019,88268774812457,1), 
  (1731294119,118027944377582,0), (1740479519,434943727457,0), (1741143600,61263540349489,0), (1764107100,103845963983239,0), (1764617400,62755744938364,1), (1767355319,95414372396582,1), 
  (1768189500,27343182377989,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (126109485376875, 56113771354442, [
  (5953500,50169216488192,1), (6820319,26986418729671,0), (12757500,61391080266317,0), (15495419,51480411127546,0), (43375500,48834724579442,1), (46113419,108256975972546,0), 
  (51880500,94389425646317,1), (76545000,87777624825692,1), (77241719,107128723722421,0), (79282919,1618940718796,0), (91854000,18444704293817,1), (95256000,87110378871317,1), 
  (125874000,74554023184442,0), (136080000,28332076163192,1), (137781000,62664913451942,1), (138631500,79831332096317,0), (141183000,5221102652567,0), (143734500,56720358585692,0), 
  (148173419,3256726243171,0), (153276419,54755982176296,1), (171801000,118774232342567,1), (186956219,16322615204296,0), (194610719,30516756415546,1), (202265219,44710897626796,1), 
  (213475500,77162348278817,0), (215176500,111495185567567,1), (230485500,42162265035692,1), (235588500,19051291525067,0), (236455319,74482198936546,0), (237986219,26877233028046,1), 
  (240027419,47476935401296,0), (245130419,98976191334421,0), (259402500,121382557436942,1), (275562000,69216055549442,1), (285954419,6532297291921,1), (286464719,74736965573671,0), 
  (303628500,5160443929442,1), (305329500,39493281218192,0), (318937500,61937008774442,0), (319123919,26003747415046,1), (321489000,113436264707567,0), (329840219,71097442186171,0), 
  (331881419,91697144559421,0), (347700719,62180609886796,0), (351256500,83713490376317,1), (352107000,100879909020692,1), (352803719,113679865819921,0), (354844919,8170082816296,0), 
  (364864500,106157217932567,0), (377808419,50752506450046,1), (397199819,120340193619046,1), (398034000,18990632801942,1), (398730719,72735227710546,0), (413343000,75767197646942,1), 
  (416591219,63818395411171,0), (420163319,36813131875921,0), (443961000,63210841960067,0), (447209219,120594960256171,0), (456904919,29279318463796,0), (460120500,11044340072567,1), 
  (462518219,22873757301796,0), (462672000,62543596005692,1), (469662419,94972715608171,1), (472878000,16321648984442,0), (474579000,50654486273192,1), (477827219,51262039724296,0), 
  (479868419,71861742097546,0), (482419919,34556627375671,1), (488187000,73098213829442,1), (490584719,116955436868671,1), (493136219,79650322146796,0), (508599000,106763805163817,0), 
  (515589419,54028077498796,1), (519161519,27022813963546,1), (523754219,10317401614921,1), (528346919,119721474643171,1), (534964500,8375356255067,0), (536665500,42708193543817,1), 
  (548572500,30819083811317,1), (551974500,99484758388817,0), (557077500,76373784878192,0), (557944319,40088702924671,0), (561516419,13083439389421,0), (569835000,81651093790067,0), 
  (580907819,82671126558421,1), (587695500,63817429191317,1), (592644719,11955187139296,1), (594685919,32554889512546,0), (597051000,429063525692,0), (600299219,26149328350546,0), 
  (607953719,40343469561796,1), (608107500,97483020525692,0), (612360000,57205628370692,0), (623262719,68731751984296,1), (625968000,79649355926942,1), (626818500,96815774571317,1), 
  (635509919,66220480846921,0), (642978000,44649272683817,0), (643164419,80414622058171,1), (653370419,57303648547546,1), (689091419,39469983948796,1), (709317000,122535073176317,1), 
  (719523000,76313126155067,0), (720219719,38341731698671,1), (722771219,1036616976796,1), (732466919,35830460561296,0), (779058000,16867577492567,0), (780759000,51200414781317,0), 
  (781609500,68366833425692,1), (785862000,28089441270692,0), (799316219,16868543712421,1), (801171000,84866006115692,0), (814779000,107309733671942,1), (826872419,42745554997546,1), 
  (830088000,37976813140067,0), (847098000,2976729896942,1), (849835919,85327978631296,1), (853051500,123141660407567,1), (855603000,48531430963817,1), (863257500,76919713386317,1), 
  (873463500,30697766365067,1), (883005419,104799428754421,1), (886577519,77794165219171,0), (887071500,53141493921317,0), (888108419,30189199310671,0), (891170219,61088752870546,0), 
  (893211419,81688455243796,1), (902380500,109918058766317,0), (903231000,974992033817,1), (906633000,69640666611317,0), (916839000,23418719590067,1), (919390500,74917975523192,1), 
  (926891219,43255088271796,1), (932998500,97361703079442,1), (941689919,3438702412546,1), (948307500,28028782547567,0), (949854719,85837511905546,1), (956998919,31826984835046,1), 
  (971287319,49915416070921,1), (987616919,88603549680046,1), (994234500,72248991705692,1), (995085000,89415410350067,0), (995781719,44892873796171,0), (1020786419,108074999803171,1), 
  (1047322019,123652159901671,0), (1048852919,76047193993171,1), (1063141319,94135625229046,0), (1070285519,40125098158546,1), (1079284500,23358060866942,1), (1102434419,49296697095046,0), 
  (1103098500,125689326778817,0), (1105650000,51079097335067,1), (1113304500,79467379757567,0), (1114681619,46785425957671,1), (1115856000,4857150313817,1), (1117743419,77684979517546,1), 
  (1122846419,3074750073796,1), (1131165000,61633715158817,0), (1133562719,48168444844921,0), (1133716500,113132971091942,1), (1135603919,68768147218171,0), (1136268000,38522741648192,0), 
  (1151423219,39251612545546,1), (1151577000,95299306493192,1), (1156526219,90750868478671,0), (1158567419,111350570851921,1), (1159077719,53445753756796,0), (1168587000,60299223250067,1), 
  (1177092000,105853924316942,0), (1177942500,123020342961317,0), (1179643500,31243694873192,1), (1181530919,27823509108796,0), (1184746500,8132721362567,1), (1192401000,36521003785067,1), 
  (1193251500,53687422429442,0), (1194952500,88020259718192,1), (1200922319,97411196277796,0), (1208560500,110463987274442,1), (1209597419,121905188675671,0), (1212813000,70186595119442,0), 
  (1220467500,98574877541942,1), (1223869500,41131066742567,1), (1223885819,13884134534671,1), (1230673500,52352930520692,1), (1237663919,89877382865671,1), (1251085500,86018521855067,1), 
  (1254487500,28574711055692,0), (1268946000,68184857256317,1), (1269796500,85351275900692,1), (1271343719,51444015893671,0), (1273384919,72043718266921,1), (1275426119,92643420640171,1), 
  (1276957019,45038454731671,0), (1283590919,48932744756296,1), (1285105500,16018355368817,0), (1294307219,94026439527421,1), (1296348419,114626141900671,1), (1296858719,56721324805546,1), 
  (1312167719,85109607228046,1), (1315723500,3461999681942,0), (1316574000,20628418326317,1), (1317270719,10499377784296,1), (1319311919,31099080157546,1), (1319822219,99303748439296,1), 
  (1338703319,100686767326546,1), (1362501000,64848627484442,1), (1367604000,41737653973817,0), (1376109000,87292355040692,0), (1381058219,86747392752421,1), (1400773500,80680554220067,0), 
  (1404021719,3220331009296,0), (1411676219,17414472220546,1), (1421371919,52208315805046,0), (1426985219,45802754643046,0), (1429690500,33791361244442,1), (1430557319,18797491107796,1), 
  (1437345000,62179643666942,0), (1442294219,74191037065546,1), (1444149000,73401507445067,1), (1444335419,94790739438796,1), (1446700500,124900763378192,1), (1452654000,118956208511942,1), 
  (1455051719,13774948833046,0), (1455205500,44345979068192,0), (1457092919,34374651206296,1), (1457603219,102579319488046,0), (1457757000,95845235001317,0), (1480566719,19052257744921,1), 
  (1490076000,117621716603192,1), (1490262419,53846101329421,0), (1496029500,111677161736942,1), (1521544500,122231779560692,1), (1534148219,118411246223671,0), (1536853500,52898859028817,1), 
  (1538554500,87231696317567,1), (1541802719,6495902058046,1), (1541956500,29787885518192,1), (1552162500,109675423873817,0), (1552519019,51589596829171,0), (1557111719,34884184480546,1), 
  (1562368500,63453476852567,0), (1572574500,17231529831317,1), (1582116419,98066310487546,1), (1582780500,97119068186942,1), (1587729719,91660749325546,1), (1607631419,103343619399421,0), 
  (1622940419,5622416445046,1), (1641311219,64910252427421,1), (1653558419,62398981290046,0), (1673784000,42283582481942,0), (1690300019,54865167877921,1), (1694892719,38159755529296,1), 
  (1696933919,58759457902546,0), (1706953500,81226482728192,1), (1722262500,11893562196317,0), (1736721000,51503708396942,1), (1765638000,4614515421317,1), (1768189500,56113771354442,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (238206805711875, 228322016523308, [
  (1225919,141465619020079,1), (2797200,113354864598683,1), (3061800,92822560806683,0), (5194919,225680146291954,1), (6102119,20334192854329,1), (6577200,228390763076183,0), 
  (6820319,105900735666079,1), (7333200,203756581629308,1), (9487800,2535421364183,0), (11377800,60053370602933,0), (15816719,74460645484579,1), (19882800,80677336465433,0), 
  (19936919,164151981468829,1), (22582919,140892731079454,0), (23473800,142320078876683,1), (23830319,126524701528579,0), (24132719,137478318953329,0), (24283919,142955127665704,1), 
  (24910200,166977175841183,0), (26022719,86835025002079,0), (26173919,92311833714454,1), (27216000,56111901571433,1), (28668719,63575774612704,0), (31617119,51270141648079,0), 
  (33415200,187601141703683,1), (34549200,31546466677433,0), (39214919,28721272305079,0), (39819719,50628507154579,0), (41239800,158933829154808,1), (43183919,112935799576954,0), 
  (44641800,167183415499808,1), (47644319,155398253736079,0), (49744800,179557795017308,0), (51121919,43158048408829,1), (52012800,105655250676683,1), (52504200,101553373021808,0), 
  (55657919,207462309780079,0), (57607200,113927752539308,1), (58303919,184203059390704,0), (58530719,73314869603329,1), (61554719,182851043850829,1), (61743719,130145353313329,0), 
  (63579600,228986566534433,1), (64638000,146857351366433,0), (65507400,11334980132183,0), (65620800,138653596056683,1), (65809800,192046752122933,0), (66981600,237236152879433,0), 
  (67338119,94580469959329,0), (68131919,63782014271329,1), (70723800,151027975574183,1), (70912800,204421131640433,1), (73143000,167481317228933,0), (78019200,163425270609308,1), 
  (82647119,113142039235579,0), (87922800,7462257653558,1), (88225200,188174029644308,0), (88921919,221326197943204,1), (88981200,163539848197433,0), (89110919,168620507405704,1), 
  (90660719,165206095279579,0), (91324800,15711843998558,1), (91627200,196423615989308,0), (92550719,114562801328329,0), (94024919,227513387701954,0), (95574719,224098975575829,1), 
  (96352200,102011683374308,1), (96427800,28086223516058,0), (96919200,23984345861183,0), (97464719,173455681624579,0), (98658000,229353214816433,0), (103852919,107092342582579,0), 
  (104230919,1680961507579,1), (104857200,122635649236808,1), (106687919,31127401655704,0), (107163000,11770374967058,0), (109960200,135010028754308,1), (110656919,115341928927579,0), 
  (111094200,217162159439933,1), (112681800,93968336687933,0), (114496200,225411745784933,0), (118027919,203681249371954,0), (122563919,129778705031329,1), (124831919,211930835716954,1), 
  (125155800,44814551382308,1), (129745919,32616910301329,0), (130636800,163975243032308,1), (132073200,188632339996808,0), (133185719,216766009935829,0), (135739800,176349622549808,1), 
  (139573919,150402670893829,1), (139951919,44991289818829,0), (141501719,41576877692704,1), (142408919,74437729966954,1), (143391719,229140389453329,1), (144244800,196973588412308,0), 
  (148402800,180588993310433,1), (156907800,201212959172933,1), (158193000,135514170142058,0), (158284919,173089033342579,1), (159364800,180703570898558,0), (163992719,201183457950829,0), 
  (164770200,135582916694933,0), (168814800,230086511380433,1), (169041600,8310131805683,1), (172783800,160308760212308,0), (172972800,213701916278558,0), (173275200,156206882557433,1), 
  (175203000,176762101867058,1), (175672919,88301618130079,0), (176866200,217849624968683,1), (177222719,84887206003954,1), (178075800,226076295796058,0), (178129919,117748058278204,0), 
  (179112719,34243912052704,0), (181666800,49512232495433,0), (182023319,80120778337954,1), (182536200,152196666973058,1), (184707119,236885834410579,0), (186580800,8493455946683,0), 
  (189356519,226642598032204,0), (192229319,92495157855454,1), (195085800,29117421809183,0), (196122719,54867877915204,1), (196144200,185195012353058,1), (197067719,29546230939579,0), 
  (198487800,37367008154183,0), (198979200,33265130499308,1), (199713719,6286980550204,0), (200113200,115417261184933,1), (202381200,41514716844308,1), (203590800,49741387671683,1), 
  (204082200,45639510016808,0), (207181800,111384130082933,0), (209919719,18661360067704,1), (210924000,25175952777683,1), (211015919,237023327516329,0), (212020200,144290813392433,0), 
  (212095800,70365353534183,0), (212587200,66263475879308,1), (212943719,128197534315204,1), (213850919,161058386589454,0), (217123200,156665192909933,1), (220903200,33494285675558,0), 
  (221659200,8860104228683,0), (223813800,45845749675433,1), (231843719,98178206226454,1), (232788719,72856559250829,0), (234754319,144055072511704,0), (236212200,70617424228058,1), 
  (236757719,157071086522704,0), (237799800,185630407187933,1), (238102200,128135373466808,0), (240310919,166672688407579,1), (244225800,95343267745433,1), (245640719,61971688378954,0), 
  (247114919,174922274752579,1), (248853719,118802172088954,0), (249328800,107717647262933,1), (249517800,161110803329183,0), (249798719,93480525113329,1), (250554719,120864568675204,0), 
  (253222200,111865355953058,0), (253767719,177695052385204,0), (258967800,210493743811058,0), (259912800,1045912718558,1), (260760719,133238948192704,1), (260798519,75056448942829,1), 
  (260911919,138715756905079,0), (263671319,179115814477954,1), (266338800,148965578987933,1), (266830200,144863701333058,1), (268509719,116166887562079,0), (271933200,157238080850558,1), 
  (274330919,207920620132579,0), (275032800,222982700916683,1), (275524200,218880823261808,0), (276220919,157277326181329,1), (276787919,237367060280704,1), (279833400,54645308443433,1), 
  (279946800,181963924367933,0), (280135800,235357080434183,0), (280416719,130603663665829,1), (281307600,42339675478808,0), (281361719,105282016690204,1), (282366000,198417266022683,0), 
  (284029200,1297983412433,1), (284385719,214818190937704,0), (285163200,83450114098058,1), (285519719,136790853424579,1), (286464719,111469206448954,1), (288468119,124485220459954,1), 
  (288829800,71167396651058,1), (288943200,198486012575558,0), (289699200,173851831128683,1), (297145800,38398206447308,0), (297766919,103998747703204,0), (299392319,222426142789204,0), 
  (301584719,182736466262704,0), (303247919,4774556386954,1), (303307200,206850176508683,1), (306142200,54920294654933,0), (309241800,120664914721058,1), (309598319,234800522306704,1), 
  (310678200,145322011685558,1), (311925600,116585952583808,1), (312984000,34456737415808,0), (313491719,197173242366454,0), (314344800,133039294238558,1), (317082719,148592345001454,1), 
  (320317200,9891302521808,1), (321240719,180101181735829,1), (322185719,154779534760204,0), (325209719,26108903295829,1), (326683919,139059489669454,1), (327007800,137278664999183,1), 
  (328822200,30515268384308,0), (328951919,221211620355079,1), (331354800,174287225963558,1), (332202719,219859604815204,1), (335113319,27529665388579,1), (335512800,157902630861683,1), 
  (337305719,226046794573954,0), (339006719,228109191160204,1), (341425919,77531324846329,1), (343375200,92272588383683,1), (344298719,181590690381454,1), (344962800,207285571343558,0), 
  (345319319,39904044906079,1), (347322719,52920058917079,1), (348229919,85780911191329,0), (349212719,2276764965829,1), (350157719,215161923702079,1), (352749600,215580988723808,0), 
  (352803719,191902673312704,0), (353106119,202856290737454,0), (357906719,198089863071454,1), (358435919,98155290708829,1), (362404919,182369817980704,0), (362782919,76958436905704,1), 
  (362955600,2122942046933,1), (364030319,62590407354829,0), (364672919,26315142954454,1), (367923719,24963127414579,0), (369133319,68777597113579,0), (372519000,178824498453308,1), 
  (373501800,170620743143558,0), (373993200,166518865488683,0), (374689919,91395213009454,1), (374749200,141884684041808,0), (377146919,120841653157579,1), (378718200,72106932873683,0), 
  (379792919,97582402768204,0), (383043719,96230387228329,0), (383383919,49001505403204,1), (383950919,129091239502579,0), (387298800,18805438877933,1), (389529000,220072430178308,0), 
  (392682719,28515032646454,1), (392931000,228322016523308,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (2143861251406875, 2085853536826406, [
  (6820319,544707665506678,0), (12263519,1346361218582053,0), (43885800,809436289596281,1), (47304119,745378853348803,0), (75184200,1810317352903406,1), (85406519,2069231222062678,0), 
  (87431400,58105213225406,1), (100715519,974098634763928,1), (103096919,1994778705299053,0), (108540119,652571006967553,1), (109220519,1556725670379553,1), (116008200,971953140592781,1), 
  (119410200,8813934814031,0), (146642519,1976423375681428,1), (153090000,1621814304920156,0), (154467119,1654895747885053,0), (162955800,1401344109850031,1), (175559519,1813494045367678,0), 
  (179285400,1923542925488531,1), (224191800,1215728417087531,0), (231012119,466955314205053,1), (249706800,423768127967531,0), (258892200,1253470274615906,1), (275562000,1250582919395156,0), 
  (281005200,1424649191274656,1), (286804919,1716355166155303,1), (292248119,374147467823803,1), (292928519,1278302131235803,0), (310942800,238152435205031,0), (311623200,1331841344893406,1), 
  (313000319,80668433600428,0), (316045800,937304877943781,1), (330350519,1697999836537678,1), (344979119,1842573837233803,1), (346663800,844497031562531,0), (353484119,281339621442553,1), 
  (372859200,1146225652130906,1), (396009119,1050613548113803,1), (403477200,1053417805749656,0), (411318119,2099342212221928,0), (450781319,943781404946053,1), (452142119,608229480363178,1), 
  (468131519,417251556476428,1), (469152119,1773483551594428,0), (475956119,95723928680053,0), (486826200,1038981029645906,1), (495331200,774994266605906,0), (502815600,2086266016143656,0), 
  (517444200,946173183264656,1), (528687119,1564150298090053,1), (529367519,324443710095178,1), (530388119,1680675705213178,1), (557944319,1853298299482303,0), (578680200,760557490502156,0), 
  (595026119,1820918673078178,1), (595690200,232583964422156,1), (596710800,801186703251281,0), (605896200,1630888849899656,0), (608293919,157183346950303,0), (626308200,139776118040906,0), 
  (642978000,136888762820156,0), (650138519,22302610209553,1), (651839519,138828017332678,1), (657946800,615571010488781,0), (686863800,1004332766996906,1), (698106719,1593230089956178,0), 
  (704214000,2095134321464531,1), (714096119,1402252166069428,0), (717498119,1635302980315678,1), (772610519,1980548168853928,0), (790641119,214311732389428,0), (796068000,1816710782320781,1), 
  (822263400,2118439402889156,1), (854258519,1142183956543303,1), (862066800,711472451749406,0), (862747200,1805161361437781,0), (867169800,1410624894488156,0), (887922000,1538287243177031,1), 
  (889299119,541201591310053,1), (893365200,1712353515056531,0), (914473919,1837005366450928,1), (923983200,1619545668675281,1), (949158000,1352671550414531,0), (954601200,1526737822294031,0), 
  (971627519,606992042411428,1), (1015837200,1341122129531531,0), (1046455200,1248314283150281,0), (1077073200,1155506436769031,1), (1081512119,845405087781928,0), (1084897800,1941692015447531,1), 
  (1088996519,71800128279553,1), (1094099519,421376349648928,0), (1099186200,1326685353427781,1), (1126402200,53155461418406,0), (1134923519,1074124869197053,0), (1138309200,969890744006531,1), 
  (1155335519,328568503267678,1), (1221674519,585336878255803,1), (1237987800,1477652783541281,0), (1239688800,996083180651906,1), (1248210119,1545588728813803,1), (1256715119,2128215764429428,1), 
  (1257395519,888509176434553,1), (1269286200,334672595441531,0), (1292776319,739604142907303,0), (1309446119,1452780882432553,1), (1329841800,1199229244397531,1), (1331542800,717659641508156,0), 
  (1340728200,1547361788156531,1), (1361140200,56249056297781,0), (1375785119,1709549257420678,0), (1400279519,2101198369149553,1), (1401964200,1361746095394031,0), (1415248319,553988450144803,0), 
  (1439046000,2011607259721406,0), (1451293200,259395120043406,1), (1454014800,346428255983156,0), (1456412519,1658814301398928,1), (1493154119,1174357343288803,0), (1494855119,1290882750411928,1), 
  (1505044800,906368929150031,1), (1561518000,1640375874196406,0), (1572760919,1911251643555928,0), (1578884519,1473198608636428,0), (1596898800,627945390006281,0), (1598956319,275564911001053,0), 
  (1616306519,1892896313938303,1), (1692851519,704955880258303,0), (1697257800,85535087822531,1), (1736737319,1138677882346678,1), (1754087519,612148033877053,0), (1770400800,816654677648156,0), 
  (1782664319,2141002623264178,1), (1788771600,332197719538031,1), (1816344119,1875572182613803,0), (1818725519,752391001742053,1), (1860570119,617510265001303,0), (1880965800,1672549260941906,0), 
  (1880982119,2015815150478803,0), (1891852200,2020681804700906,0), (1905136319,1955386930501678,0), (1911583800,1579741414560656,0), (1920445319,860254343202928,1), (1923490800,352615445741906,0), 
  (1936094519,217199087610178,0), (1937795519,333724494733303,0), (1943902800,1005363965290031,1), (1954108800,259807599360656,0), (1972819800,1394125721798156,0), (1974520800,912556118908781,1), 
  (1980304200,561536219929031,1), (1983706200,1742258265557156,1), (1990170000,341066024858906,0), (1994932800,1565304638456906,0), (2003454119,1830199457716303,0), (2044942200,1556642572794656,1), 
  (2094271200,454291597444031,0), (2108219400,364371106283531,0), (2119802519,2082636799873303,1), (2124905519,288351769835803,0), (2127610800,448516887002531,0), (2140214519,1337080433943928,1), 
  (2159946119,1831230656009428,0), (2178640800,1008457560169406,1), (2186125200,175868058300281,0), (2186141519,195543923454553,1), (2203135200,1791755783627156,0), (2212677119,1155795774012553,1), 
  (2233753200,1698947937245906,1), (2239876800,822841867406906,1), (2261309400,2044193125784156,1), (2261665919,1939093997470303,1), (2262686519,1151464741181428,1), (2273913119,1062987927631303,0), 
  (2297727119,550482375948178,0), (2358963119,457674529566928,1), (2359643519,1361829192978928,1), (2364746519,1711405414348303,0), (2367468119,1040301565182553,1), (2369833200,1762882231419656,1), 
  (2380055519,616272827049553,0), (2412374519,686394310982053,0), (2413378800,1011551155048781,1), (2416797119,131815868939428,1), (2446394519,873041202037678,1), (2470192200,1220471929235906,1), 
  (2481435119,272058836804428,0), (2493325800,1960253584723781,0), (2507630519,780233355656428,0), (2509315200,863677319814656,1), (2523943800,1867445738342531,0), (2525644800,1385876135453156,0), 
  (2534166119,1740485206214428,0), (2542671119,179250990423178,1), (2562046200,942048390092156,1), (2566468800,547511923142531,0), (2586880800,1200260442690656,1), (2595402119,1647677359833178,1), 
  (2597086800,454704076761281,1), (2615797800,1589022199198781,0), (2617498800,1107452596309406,1), (2626684200,1937154742957781,0), (2633148000,535962502259531,0), (2653900200,663624850948406,0), 
  (2672627519,1363891589565178,0), (2687920200,1751539050195281,1), (2706631200,741995921225906,1), (2718554519,222355079075803,1), (2725002000,257538963115781,1), (2726379119,2044688702686303,1), 
  (2737249200,649188074844656,0), (2739970800,736221210784406,0), (2745754200,385201311804656,0), (2780811119,1485779227812553,0), (2825037119,227717310200053,0), (2829103200,370764535700906,1), 
  (2845449119,1626022195677553,1), (2884912319,470461388401678,0), (2902262519,2087792791338928,1), (2934905400,2420505396656,0), (2959399800,785718728854406,0), (2964519119,1207355688668803,1), 
  (2967921119,1440406502915053,1), (2983213800,475328042623781,1), (2996497919,825399840895303,1), (3012811200,1957778708820281,0), (3017930519,1436075470083928,0), (3056356800,1206447632449406,0), 
  (3091057200,1244189489977781,1), (3102300119,2070468660014428,0), (3104681519,947287479142678,0), (3113170200,1415368406636531,0), (3129856319,99230002876678,0), (3139722119,346305113909428,1), 
  (3143107800,228871650566906,0), (3163536119,1977660813633178,1), (3229858800,1395156920091281,1), (3240064800,649600554161906,1), (3270018719,1983023044757428,1), (3286008119,1792045120870678,1), 
  (3296878200,858521328349031,0), (3302321400,1032587600228531,0), (3304702800,1644706907027531,0), (3315605519,389409202562053,1), (3323430119,67881574765678,1), (3331935119,650508610381303,0), 
  (3344522519,226479872248303,0), (3380227200,844084552245281,0), (3385346519,879228391796428,1), (3405758519,133672025867053,1), (3410861519,483248247236428,1), (3457792800,1180667675121281,1), 
  (3461211119,930994546111303,1), (3472097519,390440400855178,1), (3488410800,1087859828740031,1), (3489091200,37687487021531,0), (3507138119,1933319287028803,1), (3519709200,2088740892047156,1), 
  (3522447119,838186699730053,1), (3536379000,2085853536826406,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (2143861251406875, 1, [
  (6820319,1349897282646413,1), (9541919,198255028884413,0), (10902719,1766295153410288,0), (15665519,1894782460733663,1), (40159919,105447182503163,0), (43561919,809755616707538,1), 
  (48324719,938242924030913,1), (53427719,922774949634038,1), (58530719,907306975237163,1), (107519519,1616358921589913,0), (114663719,737159256871538,1), (159910319,885858050740163,1), 
  (163992719,1302255921504038,0), (179641919,1111896716593163,1), (194610719,1209448075122788,0), (195291119,921537511682288,1), (201414719,474203692124663,0), (232032719,381395845743413,1), 
  (242238719,350459896949663,1), (280000919,1522313637256913,0), (282382319,514626665215163,1), (286464719,931024535979038,1), (315721919,1414037816478788,0), (649798319,1544793760047038,1), 
  (669529919,1770832425900038,0), (686539919,1004652094108163,1), (691302719,1133139401431538,0), (696405719,1117671427034663,1), (711034319,1359178067284538,0), (750497519,1811255398990538,1), 
  (761383919,1492408886756288,0), (769888919,37388095156913,1), (778393919,726228554964413,1), (788259719,839247887890913,0), (802888319,1080754528140788,1), (844392719,669100169525288,0), 
  (853237919,1213985347612538,1), (875010719,576292323144038,0), (885216719,545356374350288,0), (894742319,802330988997038,1), (897463919,1794549986641913,1), (910731719,468016502365913,0), 
  (929442719,1125921013379663,1), (945091919,935561808468788,0), (946452719,359740681587788,0), (955978319,616715296234538,0), (962101919,169381476676913,1), (1290394919,603515958082538,1), 
  (1295497919,588047983685663,1), (1298899919,1292356417890038,1), (1312507919,1965728903300663,1), (1326115919,495240137304413,1), (1327476719,2063280261830288,0), (1329517919,1199548571508788,1), 
  (1334280719,1328035878832163,0), (1400619719,1126952211672788,0), (1417969919,216816598160663,0), (1421371919,921125032365038,0), (1431237719,1034144365291538,0), (1445866319,1275651005541413,0), 
  (1480566719,1599241029924038,1), (1481247119,1311330466483538,1), (1496215919,1408881825013163,0), (1497576719,833060698132163,1), (1504720919,2097722284820663,0), (1517988719,771188800544663,1), 
  (1565956919,1912106592058163,1), (1568338319,904419620016413,1), (1572420719,1320817490780288,0), (1584327719,570105133385288,1), (1601677919,1803830771280038,1), (1605079919,364277954077538,0), 
  (1938475919,782944461086288,0), (1939836719,207123334205288,1), (1969093919,690136614705038,1), (1972495919,1394445048909413,0), (1977258719,1522932356232788,1), (1982361719,1507464381835913,0), 
  (1996990319,1748971022085788,0), (2016721919,1975009687938788,0), (2036453519,57187102384913,1), (2038494719,1337316663470288,1), (2043597719,1321848689073413,0), (2047339919,1882201841557538,0), 
  (2055844919,427181049958163,0), (2074215719,1229040842692163,0), (2108575919,1696586148795038,0), (2123544719,1794137507324663,1), (2130348719,1058893124326538,0), (2139193919,1603778302413788,1), 
  (2140554719,1027957175532788,0), (2147698919,148757510814413,1), (2154162719,1701329660943413,0), (2160966719,966085277945288,0), (2189543519,1737009121885538,0), (2196687719,857809457167163,1), 
  (2208934919,2107003069458788,0), (2215398719,1515713968180913,0), (2231047919,1325354763270038,1), (2232408719,749533636389038,0), (2248057919,559174431478163,1), (2598463919,211660606695038,1), 
  (2612071919,885033092105663,0), (2615473919,1589341526310038,0), (2629081919,118852760313788,0), (2630442719,1686892884839663,1), (2639968319,1943867499486413,0), (2646091919,1496533679928788,1), 
  (2659699919,26044913932538,1), (2681472719,1532213140870913,1), (2686575719,1516745166474038,1), (2690317919,2077098318958163,0), (2703925919,606609552961913,1), (2707327919,1310917987166288,0), 
  (2731822319,1665443960342663,0), (2735904719,2081841831106538,0), (2751553919,1891482626195663,1), (2766522719,1989033984725288,0), (2782171919,1798674779814413,1), (2790676919,343653988215038,0), 
  (2812789919,1705866933433163,1), (2814150719,1130045806552163,1), (2851912919,158038295452538,1), (2858376719,1710610445581538,0), (2863139519,1839097752904913,1), (2874025919,1520251240670663,0), 
  (2875386719,944430113789663,0), (3225792719,596916289006538,0), (3227833919,1877045850091913,1), (3230555519,725403596329913,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [2105, 2945, 3365, 4835, 12395, 13445, 14915, 16490, 18065, 33185, 35390, 49355, 50615, 55445, 60065, 60275, 62165, 71615, 74765, 86420, 87155, 88415, 97445, 200555, 206645, 211895, 213365, 214940, 219455, 231635, 234995, 237620, 240245, 243290, 247805, 260615, 263345, 270065, 273215, 276155]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,71),(14,0,9),(6,0,9),(12,0,4),(15,0,3),(11,0,7),(3,0,31),(4,0,27),(7,0,5),(8,0,4),(16,0,2),(17,0,2),(9,0,9),(10,0,8),(13,0,2),(18,0,7),(19,0,1),(20,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,70,27),(14,5,18),(6,87,97),(12,216,220),(15,169,172),(11,30,34),(3,189,226),(4,127,160),(7,94,101),(8,59,64),(16,238,239),(17,64,68),(9,188,199),(10,28,39),(13,207,211),(18,35,41),(19,167,168),(20,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,66,7),(14,8,24),(6,131,143),(12,207,210),(15,129,130),(11,166,173),(3,22,65),(4,59,102),(7,145,148),(8,94,97),(16,95,100),(17,102,104),(9,23,37),(10,167,188),(13,68,71),(18,54,58),(19,243,244),(20,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,51,48),(14,17,45),(6,178,197),(12,167,178),(15,242,243),(11,152,162),(3,222,21),(4,221,23),(7,183,189),(8,86,93),(16,134,138),(17,234,239),(9,84,104),(10,27,46),(13,173,178),(18,105,119),(19,7,9),(20,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,57,56),(14,70,118),(6,104,149),(12,211,228),(15,252,2),(11,140,168),(3,85,242),(4,76,238),(7,58,75),(8,177,198),(16,247,254),(17,69,76),(9,219,11),(10,19,63),(13,64,76),(18,155,188),(19,169,174),(20,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,45,40),(14,74,131),(6,106,155),(12,188,202),(15,148,154),(11,239,18),(3,190,98),(4,41,210),(7,53,69),(8,133,153),(16,162,166),(17,149,157),(9,192,248),(10,244,42),(13,77,85),(18,203,235),(19,116,120),(20,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,30,7),(14,84,148),(6,154,203),(12,139,163),(15,257,8),(11,224,5),(3,127,54),(4,196,133),(7,98,116),(8,126,142),(16,197,203),(17,16,22),(9,256,58),(10,100,160),(13,186,193),(18,8,37),(19,132,136),(20,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,19,63),(14,6,78),(6,157,211),(12,227,8),(15,222,233),(11,247,29),(3,24,234),(4,19,231),(7,212,234),(8,192,205),(16,199,208),(17,17,23),(9,85,155),(10,185,252),(13,83,91),(18,74,100),(19,57,62),(20,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,2,40),(14,102,7),(6,160,7),(12,73,89),(15,197,202),(11,11,53),(3,181,148),(4,94,67),(7,88,111),(8,2,27),(16,200,210),(17,18,24),(9,182,257),(10,9,86),(13,226,241),(18,131,169),(19,221,227),(20,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,13,56),(14,30,170),(6,13,130),(12,145,196),(15,215,235),(11,245,66),(3,174,79),(4,63,233),(7,72,120),(8,185,228),(16,156,172),(17,244,251),(9,174,56),(10,250,127),(13,244,9),(18,234,49),(19,19,26),(20,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,69,40),(14,127,105),(6,192,98),(12,212,21),(15,128,144),(11,219,43),(3,77,11),(4,170,111),(7,139,186),(8,165,212),(16,214,227),(17,21,36),(9,142,42),(10,156,51),(13,30,63),(18,67,137),(19,64,70),(20,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,13,56),(14,130,170),(6,80,44),(12,208,39),(15,140,160),(11,65,179),(3,2,118),(4,1,114),(7,59,128),(8,77,140),(16,29,52),(17,8,29),(9,140,95),(10,205,147),(13,12,42),(18,109,221),(19,15,31),(20,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,71),(14,140,9),(6,0,181),(12,179,4),(15,15,34),(11,233,94),(3,26,154),(4,61,191),(7,197,25),(8,172,240),(16,132,161),(17,110,137),(9,159,119),(10,115,69),(13,80,111),(18,163,18),(19,252,6),(20,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,29,23),(14,171,66),(6,183,163),(12,55,113),(15,37,64),(11,73,206),(3,194,124),(4,215,148),(7,135,207),(8,176,10),(16,102,122),(17,256,19),(9,205,184),(10,78,54),(13,26,75),(18,101,224),(19,151,163),(20,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,65,23),(14,29,109),(6,19,16),(12,171,9),(15,84,119),(11,90,234),(3,184,177),(4,8,4),(7,165,1),(8,38,123),(16,139,169),(17,112,143),(9,196,195),(10,107,103),(13,174,223),(18,36,157),(19,255,14),(20,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,62,48),(14,33,111),(6,147,145),(12,160,5),(15,67,94),(11,160,51),(3,96,88),(4,105,99),(7,64,149),(8,184,19),(16,72,96),(17,132,154),(9,245,244),(10,45,43),(13,236,23),(18,45,168),(19,48,66),(20,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,43,71),(14,47,134),(6,25,29),(12,108,200),(15,137,164),(11,32,177),(3,129,145),(4,198,222),(7,158,237),(8,203,39),(16,229,4),(17,26,55),(9,138,144),(10,40,50),(13,199,255),(18,118,256),(19,144,160),(20,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,29,23),(14,99,66),(6,37,75),(12,101,204),(15,209,247),(11,146,62),(3,28,168),(4,149,33),(7,121,216),(8,69,166),(16,234,17),(17,27,61),(9,169,224),(10,33,76),(13,56,101),(18,250,142),(19,148,166),(20,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,1,56),(14,120,95),(6,43,93),(12,30,117),(15,158,190),(11,188,103),(3,81,253),(4,43,227),(7,110,203),(8,197,46),(16,236,21),(17,28,66),(9,94,150),(10,203,4),(13,88,136),(18,111,21),(19,235,249),(20,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,43,71),(14,107,134),(6,25,115),(12,86,200),(15,142,180),(11,25,223),(3,136,213),(4,100,171),(7,137,9),(8,44,160),(16,40,78),(17,92,125),(9,96,209),(10,102,216),(13,250,49),(18,80,259),(19,12,38),(20,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,35,15),(14,31,63),(6,152,31),(12,187,65),(15,198,240),(11,14,218),(3,111,192),(4,50,138),(7,157,27),(8,36,158),(16,57,92),(17,15,56),(9,2,111),(10,150,13),(13,171,240),(18,99,32),(19,24,53),(20,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,26,27),(14,42,71),(6,65,166),(12,146,31),(15,69,111),(11,181,130),(3,131,230),(4,115,207),(7,52,173),(8,136,15),(16,163,204),(17,116,159),(9,25,136),(10,66,191),(13,245,44),(18,150,86),(19,3,33),(20,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,18,77),(14,94,166),(6,40,172),(12,151,50),(15,191,239),(11,154,124),(3,195,140),(4,130,85),(7,213,103),(8,214,100),(16,46,86),(17,95,135),(9,222,112),(10,175,70),(13,243,52),(18,9,214),(19,190,215),(20,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,33,40),(14,68,65),(6,138,201),(12,102,124),(15,117,205),(11,111,79),(3,169,141),(4,206,190),(7,194,222),(8,178,202),(16,137,231),(17,41,139),(9,92,168),(10,23,105),(13,156,41),(18,76,242),(19,61,105),(20,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,54,7),(14,101,121),(6,23,107),(12,193,221),(15,25,116),(11,120,92),(3,90,149),(4,163,224),(7,29,62),(8,31,62),(16,215,50),(17,25,122),(9,146,258),(10,153,6),(13,172,74),(18,62,244),(19,186,234),(20,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,4,15),(14,136,4),(6,30,135),(12,60,92),(15,10,103),(11,97,85),(3,91,223),(4,255,121),(7,14,44),(8,65,106),(16,42,141),(17,210,40),(9,28,147),(10,10,130),(13,235,123),(18,15,210),(19,157,214),(20,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,68,56),(14,147,21),(6,72,189),(12,14,64),(15,115,210),(11,84,75),(3,35,179),(4,153,38),(7,50,92),(8,55,98),(16,76,178),(17,60,163),(9,91,228),(10,122,256),(13,95,254),(18,81,13),(19,183,231),(20,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,52,32),(14,72,123),(6,76,195),(12,94,132),(15,78,185),(11,101,96),(3,187,89),(4,232,139),(7,170,211),(8,119,161),(16,77,183),(17,62,167),(9,185,65),(10,211,90),(13,247,130),(18,138,83),(19,100,145),(20,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,10,23),(14,12,88),(6,171,88),(12,95,138),(15,22,123),(11,88,91),(3,221,185),(4,106,71),(7,130,177),(8,159,207),(16,149,258),(17,46,147),(9,145,52),(10,2,154),(13,113,16),(18,71,16),(19,67,114),(20,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,46,27),(14,91,52),(6,150,112),(12,20,87),(15,75,187),(11,100,131),(3,76,196),(4,18,142),(7,28,96),(8,111,187),(16,39,145),(17,14,123),(9,14,225),(10,17,230),(13,141,57),(18,48,24),(19,73,123),(20,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,17,15),(14,110,80),(6,67,42),(12,175,3),(15,258,109),(11,213,253),(3,42,207),(4,10,169),(7,164,233),(8,129,200),(16,230,83),(17,33,144),(9,243,208),(10,124,97),(13,238,140),(18,176,162),(19,195,245),(20,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,68,56),(14,49,21),(6,72,56),(12,223,64),(15,122,231),(11,76,114),(3,43,237),(4,51,253),(7,33,109),(8,143,217),(16,144,7),(17,118,247),(9,47,30),(10,182,152),(13,129,45),(18,31,23),(19,58,111),(20,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,41,23),(14,146,135),(6,77,68),(12,40,104),(15,245,96),(11,194,243),(3,44,16),(4,95,66),(7,146,219),(8,162,243),(16,60,175),(17,221,59),(9,106,99),(10,239,227),(13,34,204),(18,134,129),(19,165,222),(20,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,14,40),(14,79,82),(6,125,129),(12,81,153),(15,63,177),(11,197,254),(3,135,143),(4,77,88),(7,57,141),(8,211,48),(16,93,219),(17,72,198),(9,16,19),(10,173,180),(13,43,216),(18,2,4),(19,108,159),(20,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,46,27),(14,20,52),(6,5,27),(12,83,161),(15,255,113),(11,180,252),(3,173,235),(4,208,20),(7,19,106),(8,14,96),(16,171,28),(17,52,177),(9,242,3),(10,228,245),(13,167,92),(18,186,198),(19,72,126),(20,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,2,40),(14,102,7),(6,160,7),(12,225,89),(15,254,121),(11,147,251),(3,36,6),(4,156,126),(7,114,218),(8,134,242),(16,108,233),(17,78,209),(9,239,54),(10,61,139),(13,110,36),(18,195,231),(19,196,251),(20,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,53,23),(14,119,44),(6,121,194),(12,148,23),(15,238,100),(11,45,150),(3,250,257),(4,116,123),(7,49,161),(8,225,89),(16,255,113),(17,38,166),(9,67,151),(10,92,183),(13,37,225),(18,47,89),(19,204,257),(20,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,67,71),(14,165,106),(6,176,57),(12,215,93),(15,72,200),(11,12,126),(3,193,27),(4,98,194),(7,76,191),(8,8,124),(16,114,249),(17,80,214),(9,10,124),(10,52,172),(13,214,145),(18,59,114),(19,199,254),(20,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,34,27),(14,11,143),(6,182,71),(12,130,16),(15,19,147),(11,47,172),(3,239,116),(4,259,135),(7,61,182),(8,125,5),(16,116,253),(17,81,218),(9,193,60),(10,226,98),(13,258,182),(18,187,255),(19,22,95),(20,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,9,32),(14,35,1),(6,55,177),(12,67,186),(15,234,104),(11,17,148),(3,117,33),(4,54,230),(7,150,34),(8,101,233),(16,194,63),(17,57,205),(9,66,214),(10,195,74),(13,233,164),(18,53,117),(19,78,133),(20,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [276995, 281090, 286865, 291695, 292115, 295055, 296945, 398270, 399845, 400895, 405095, 409295, 409715, 410345, 411815, 432290, 437645, 438695, 441740, 446255, 456965, 457175, 461795, 462215, 464420, 468515, 483320, 484055, 485315, 488990, 494345, 495395, 598295, 598715, 607745, 608795, 610265, 611840, 616355, 622445]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,71),(14,41,9),(6,144,53),(12,43,159),(15,151,27),(11,39,178),(3,46,231),(4,184,108),(7,241,131),(8,168,49),(16,174,48),(17,131,6),(9,253,137),(10,222,111),(13,187,126),(18,85,151),(19,229,42),(20,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,36,77),(14,149,141),(6,196,117),(12,57,184),(15,127,1),(11,141,33),(3,241,219),(4,128,101),(7,154,41),(8,181,63),(16,120,5),(17,84,228),(9,126,36),(10,125,36),(13,209,149),(18,252,78),(19,117,178),(20,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,60,77),(14,97,114),(6,202,146),(12,22,154),(15,186,62),(11,40,209),(3,38,86),(4,65,120),(7,13,152),(8,67,209),(16,43,181),(17,168,42),(9,113,49),(10,96,25),(13,143,93),(18,226,65),(19,65,127),(20,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,16,27),(14,129,168),(6,170,128),(12,126,45),(15,212,93),(11,133,56),(3,203,52),(4,220,72),(7,184,89),(8,72,221),(16,18,148),(17,45,197),(9,148,103),(10,55,11),(13,98,48),(18,160,11),(19,213,16),(20,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,11,7),(14,133,172),(6,212,175),(12,114,32),(15,171,52),(11,24,199),(3,39,152),(4,157,12),(7,232,138),(8,103,13),(16,131,20),(17,86,233),(9,251,203),(10,204,148),(13,202,151),(18,177,30),(19,29,103),(20,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,59,15),(14,152,36),(6,89,63),(12,52,197),(15,135,21),(11,248,165),(3,176,66),(4,211,110),(7,74,223),(8,88,239),(16,209,84),(17,65,216),(9,123,89),(10,164,128),(13,181,132),(18,44,149),(19,83,141),(20,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,39,32),(14,164,58),(6,180,159),(12,233,142),(15,201,79),(11,108,41),(3,204,120),(4,46,226),(7,166,77),(8,107,22),(16,101,241),(17,235,106),(9,32,1),(10,163,135),(13,153,109),(18,116,237),(19,180,246),(20,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,71),(14,41,9),(6,144,53),(12,110,159),(15,174,107),(11,240,149),(3,100,30),(4,212,141),(7,137,180),(8,114,160),(16,9,193),(17,153,97),(9,26,165),(10,247,129),(13,128,155),(18,104,183),(19,94,184),(20,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,62,48),(14,132,111),(6,147,60),(12,199,5),(15,149,77),(11,6,171),(3,254,205),(4,34,239),(7,8,54),(8,174,224),(16,10,196),(17,155,99),(9,110,13),(10,72,232),(13,24,51),(18,171,254),(19,256,101),(20,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,52,32),(14,139,123),(6,148,64),(12,168,214),(15,41,229),(11,99,22),(3,101,56),(4,258,213),(7,4,47),(8,132,189),(16,176,105),(17,254,185),(9,86,250),(10,44,206),(13,31,70),(18,219,40),(19,207,44),(20,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,13,56),(14,167,170),(6,158,85),(12,68,106),(15,136,68),(11,237,164),(3,255,9),(4,122,132),(7,227,40),(8,208,24),(16,87,27),(17,77,10),(9,247,158),(10,184,101),(13,86,112),(18,127,220),(19,232,79),(20,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,49,77),(14,19,48),(6,164,110),(12,192,10),(15,224,163),(11,116,59),(3,155,224),(4,241,44),(7,213,30),(8,41,100),(16,15,207),(17,158,101),(9,139,75),(10,59,257),(13,125,158),(18,46,141),(19,258,106),(20,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,44,56),(14,23,54),(6,206,156),(12,181,235),(15,184,124),(11,8,204),(3,246,55),(4,172,245),(7,20,81),(8,74,137),(16,125,67),(17,207,133),(9,237,171),(10,210,138),(13,239,18),(18,63,154),(19,90,182),(20,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,37,63),(14,28,60),(6,165,116),(12,158,224),(15,126,55),(11,217,155),(3,256,82),(4,201,25),(7,209,26),(8,3,60),(16,185,115),(17,255,194),(9,115,57),(10,34,234),(13,135,169),(18,87,185),(19,211,52),(20,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,26,27),(14,42,71),(6,209,166),(12,116,191),(15,228,166),(11,207,142),(3,201,37),(4,103,199),(7,12,71),(8,236,52),(16,222,153),(17,109,44),(9,190,128),(10,140,93),(13,6,33),(18,145,251),(19,228,74),(20,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,61,63),(14,81,32),(6,33,61),(12,194,48),(15,101,46),(11,201,184),(3,142,244),(4,81,179),(7,45,144),(8,33,128),(16,232,180),(17,113,58),(9,72,105),(10,213,242),(13,100,147),(18,205,91),(19,147,247),(20,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,11,7),(14,34,172),(6,212,45),(12,174,32),(15,204,159),(11,211,212),(3,103,17),(4,89,256),(7,104,198),(8,138,237),(16,30,235),(17,169,114),(9,232,33),(10,30,85),(13,185,246),(18,159,66),(19,5,119),(20,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,0,71),(14,41,9),(6,0,53),(12,137,4),(15,99,48),(11,55,61),(3,209,132),(4,49,236),(7,100,192),(8,95,199),(16,205,151),(17,0,213),(9,207,9),(10,0,57),(13,194,2),(18,209,102),(19,216,68),(20,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,47,15),(14,142,128),(6,50,111),(12,189,53),(15,179,133),(11,58,67),(3,41,5),(4,29,251),(7,17,118),(8,144,12),(16,240,192),(17,115,71),(9,102,181),(10,199,14),(13,206,10),(18,77,239),(19,150,250),(20,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,5,77),(14,85,92),(6,142,4),(12,190,63),(15,114,66),(11,38,64),(3,75,92),(4,162,185),(7,215,85),(8,193,50),(16,53,11),(17,103,51),(9,70,161),(10,249,83),(13,84,131),(18,258,170),(19,115,218),(20,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,58,40),(14,154,38),(6,73,193),(12,140,34),(15,65,28),(11,72,112),(3,248,147),(4,175,74),(7,79,195),(8,151,32),(16,165,118),(17,219,165),(9,122,5),(10,143,32),(13,257,66),(18,172,110),(19,99,208),(20,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,55,71),(14,156,40),(6,204,105),(12,136,29),(15,42,6),(11,139,191),(3,172,67),(4,15,167),(7,220,105),(8,45,170),(16,90,56),(17,241,192),(9,166,51),(10,95,236),(13,47,114),(18,180,121),(19,134,239),(20,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,12,71),(14,10,86),(6,41,174),(12,25,147),(15,92,54),(11,159,220),(3,159,119),(4,68,30),(7,10,140),(8,157,42),(16,129,88),(17,96,48),(9,157,61),(10,117,20),(13,196,20),(18,107,70),(19,241,102),(20,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,8,48),(14,15,89),(6,83,3),(12,12,134),(15,51,18),(11,49,105),(3,249,216),(4,3,228),(7,55,187),(8,194,76),(16,257,220),(17,120,87),(9,254,153),(10,1,157),(13,55,118),(18,128,84),(19,75,177),(20,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,64,32),(14,112,27),(6,47,191),(12,79,206),(15,213,176),(11,27,87),(3,160,150),(4,113,104),(7,123,15),(8,173,61),(16,49,16),(17,181,138),(9,231,132),(10,166,82),(13,99,170),(18,222,173),(19,109,217),(20,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,25,40),(14,62,158),(6,95,36),(12,88,226),(15,193,157),(11,121,205),(3,95,137),(4,52,97),(7,31,172),(8,188,80),(16,6,225),(17,121,94),(9,100,35),(10,77,7),(13,120,189),(18,125,94),(19,238,98),(20,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,35,15),(14,67,63),(6,78,70),(12,71,217),(15,120,83),(11,257,104),(3,211,188),(4,7,248),(7,43,202),(8,156,70),(16,62,33),(17,186,146),(9,31,22),(10,142,133),(13,62,138),(18,216,212),(19,113,223),(20,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,28,32),(14,155,150),(6,208,205),(12,157,85),(15,170,146),(11,249,98),(3,183,170),(4,218,200),(7,66,225),(8,149,66),(16,80,51),(17,108,85),(9,194,189),(10,208,202),(13,252,79),(18,246,245),(19,122,233),(20,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,20,48),(14,162,163),(6,122,124),(12,119,54),(15,44,24),(11,158,19),(3,202,206),(4,21,24),(7,208,132),(8,7,164),(16,187,155),(17,229,196),(9,215,216),(10,118,120),(13,59,133),(18,38,39),(19,107,219),(20,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,60,77),(14,97,114),(6,133,146),(12,149,84),(15,60,35),(11,113,242),(3,45,94),(4,31,80),(7,70,238),(8,226,145),(16,22,250),(17,130,105),(9,252,12),(10,136,151),(13,224,60),(18,189,197),(19,161,18),(20,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,10,23),(14,55,88),(6,99,132),(12,125,75),(15,165,145),(11,129,13),(3,3,121),(4,37,155),(7,127,56),(8,84,18),(16,70,44),(17,188,150),(9,141,191),(10,224,3),(13,54,139),(18,146,164),(19,23,137),(20,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,76,7),(14,61,96),(6,101,139),(12,98,47),(15,59,36),(11,229,107),(3,108,238),(4,2,134),(7,126,51),(8,40,216),(16,243,223),(17,11,253),(9,118,160),(10,194,240),(13,72,152),(18,193,213),(19,226,89),(20,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,22,23),(14,22,160),(6,66,38),(12,74,128),(15,12,32),(11,119,246),(3,165,58),(4,246,143),(7,201,36),(8,105,182),(16,142,168),(17,217,246),(9,212,172),(10,99,60),(13,180,94),(18,247,230),(19,56,193),(20,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,18,77),(14,26,166),(6,114,82),(12,62,115),(15,220,246),(11,10,127),(3,251,162),(4,178,83),(7,13,83),(8,139,209),(16,12,32),(17,250,9),(9,44,15),(10,241,214),(13,35,197),(18,6,249),(19,129,8),(20,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,8,48),(14,83,89),(6,83,90),(12,66,134),(15,82,118),(11,235,122),(3,59,83),(4,192,205),(7,171,11),(8,220,57),(16,150,182),(17,222,249),(9,240,246),(10,87,94),(13,32,205),(18,106,112),(19,60,198),(20,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,74,32),(14,90,98),(6,84,94),(12,36,107),(15,241,16),(11,80,225),(3,166,199),(4,159,188),(7,166,6),(8,183,22),(16,65,89),(17,34,67),(9,217,226),(10,53,62),(13,46,220),(18,152,156),(19,248,135),(20,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,60,77),(14,97,114),(6,133,146),(12,229,84),(15,86,125),(11,63,214),(3,99,151),(4,55,107),(7,206,46),(8,169,16),(16,97,126),(17,151,199),(9,24,39),(10,165,189),(13,159,87),(18,217,225),(19,17,162),(20,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,44,56),(14,23,54),(6,137,156),(12,78,155),(15,58,89),(11,83,236),(3,252,69),(4,140,202),(7,82,169),(8,232,73),(16,99,130),(17,152,204),(9,107,131),(10,253,22),(13,61,230),(18,25,34),(19,192,85),(20,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,2,40),(14,137,7),(6,15,52),(12,80,165),(15,251,30),(11,69,232),(3,32,161),(4,16,144),(7,39,134),(8,28,120),(16,173,212),(17,142,183),(9,77,121),(10,49,91),(13,177,102),(18,207,229),(19,153,41),(20,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,24,7),(14,3,73),(6,113,168),(12,152,18),(15,155,189),(11,77,255),(3,217,163),(4,229,174),(7,113,214),(8,127,231),(16,251,25),(17,124,161),(9,133,210),(10,186,251),(13,192,122),(18,196,232),(19,25,175),(20,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [628535, 629165, 630740, 631895, 634520, 640190, 650795, 655415, 657515, 660245, 660665, 662870, 664865, 666965, 675785, 677990, 681770, 683765, 688595, 689015, 693845, 801995, 806195, 807245, 811445, 811865, 814805, 816695, 820895, 827615, 829190, 830345, 834545, 835595, 843155, 844415, 849245, 853865, 858695, 861320]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,38,48),(14,51,138),(6,207,69),(12,232,99),(15,53,90),(11,82,21),(3,139,175),(4,182,203),(7,183,48),(8,227,93),(16,61,98),(17,107,145),(9,201,38),(10,58,149),(13,215,142),(18,184,236),(19,158,59),(20,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,31,56),(14,56,145),(6,167,32),(12,218,91),(15,249,31),(11,36,231),(3,156,191),(4,214,249),(7,136,3),(8,150,21),(16,110,152),(17,160,211),(9,76,177),(10,141,243),(13,116,53),(18,211,1),(19,20,173),(20,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,21,32),(14,144,75),(6,169,39),(12,69,176),(15,217,5),(11,60,259),(3,49,105),(4,35,91),(7,7,124),(8,210,83),(16,111,154),(17,162,212),(9,167,20),(10,235,75),(13,13,190),(18,19,72),(19,197,92),(20,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,9,32),(14,69,1),(6,126,2),(12,144,26),(15,230,20),(11,192,132),(3,113,186),(4,176,244),(7,73,188),(8,238,108),(16,256,37),(17,128,172),(9,164,21),(10,171,24),(13,50,242),(18,68,115),(19,30,176),(20,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,60,77),(14,169,114),(6,133,20),(12,201,84),(15,95,141),(11,54,4),(3,114,214),(4,219,60),(7,185,60),(8,17,130),(16,170,217),(17,231,4),(9,236,93),(10,231,89),(13,203,134),(18,165,233),(19,140,40),(20,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,6,63),(14,37,2),(6,190,91),(12,61,180),(15,38,81),(11,167,135),(3,208,122),(4,242,158),(7,212,95),(8,81,205),(16,117,167),(17,164,226),(9,202,83),(10,223,110),(13,115,58),(18,143,215),(19,201,97),(20,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,59,15),(14,14,36),(6,162,103),(12,131,42),(15,134,181),(11,161,153),(3,171,218),(4,73,124),(7,243,143),(8,219,117),(16,13,59),(17,134,191),(9,229,154),(10,144,81),(13,7,201),(18,56,147),(19,37,187),(20,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,17,15),(14,50,80),(6,210,173),(12,17,156),(15,182,236),(11,185,190),(3,157,8),(4,129,240),(7,35,178),(8,87,235),(16,47,94),(17,257,47),(9,223,163),(10,174,123),(13,154,103),(18,248,92),(19,138,43),(20,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,73,63),(14,64,100),(6,1,185),(12,203,103),(15,226,29),(11,123,128),(3,104,240),(4,56,195),(7,23,174),(8,6,152),(16,133,188),(17,171,236),(9,162,125),(10,114,71),(13,175,127),(18,79,179),(19,32,185),(20,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,45,40),(14,74,131),(6,179,155),(12,121,49),(15,206,13),(11,26,35),(3,63,236),(4,22,193),(7,205,117),(8,91,1),(16,23,69),(17,136,203),(9,255,230),(10,132,113),(13,108,69),(18,182,42),(19,39,194),(20,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,41,23),(14,77,135),(6,8,199),(12,111,37),(15,167,221),(11,163,176),(3,158,78),(4,216,137),(7,16,167),(8,122,30),(16,136,195),(17,173,240),(9,88,63),(10,26,255),(13,213,163),(18,202,60),(19,121,11),(20,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,24,7),(14,3,73),(6,186,168),(12,185,96),(15,73,131),(11,138,157),(3,64,10),(4,62,11),(7,78,231),(8,104,23),(16,190,248),(17,237,20),(9,62,46),(10,196,179),(13,11,221),(18,33,148),(19,152,55),(20,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,2,40),(14,102,7),(6,15,7),(12,11,165),(15,9,57),(11,42,70),(3,50,29),(4,78,48),(7,236,155),(8,201,115),(16,55,107),(17,3,53),(9,249,241),(10,158,146),(13,8,218),(18,108,240),(19,142,51),(20,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,59,15),(14,116,36),(6,22,21),(12,198,109),(15,47,105),(11,241,15),(3,1,259),(4,6,5),(7,229,151),(8,116,34),(16,140,201),(17,176,245),(9,198,197),(10,106,104),(13,29,249),(18,201,75),(19,35,189),(20,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,52,32),(14,173,123),(6,76,109),(12,205,132),(15,195,256),(11,143,196),(3,144,258),(4,183,39),(7,242,176),(8,54,234),(16,91,160),(17,119,193),(9,82,120),(10,5,41),(13,231,188),(18,43,192),(19,171,81),(20,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,29,23),(14,99,66),(6,37,75),(12,33,204),(15,98,161),(11,118,170),(3,51,197),(4,36,173),(7,63,240),(8,43,222),(16,146,216),(17,180,248),(9,55,101),(10,178,225),(13,25,253),(18,130,27),(19,212,112),(20,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,73,63),(14,124,100),(6,1,54),(12,172,103),(15,237,39),(11,110,175),(3,115,47),(4,223,151),(7,2,181),(8,90,29),(16,206,14),(17,242,32),(9,117,187),(10,170,238),(13,222,184),(18,29,190),(19,156,69),(20,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,53,23),(14,59,44),(6,48,108),(12,234,183),(15,162,225),(11,23,86),(3,106,61),(4,235,187),(7,165,108),(8,186,123),(16,68,128),(17,5,70),(9,48,114),(10,134,217),(13,217,179),(18,103,14),(19,149,63),(20,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,4),(2,6,15),(5,8,48),(14,83,89),(6,14,90),(12,105,70),(15,194,4),(11,106,195),(3,14,34),(4,125,145),(7,97,42),(8,191,131),(16,36,103),(17,141,225),(9,81,176),(10,109,201),(13,162,137),(18,52,223),(19,47,210),(20,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,3,27),(14,87,93),(6,58,136),(12,97,56),(15,152,214),(11,256,81),(3,107,130),(4,58,86),(7,147,91),(8,213,163),(16,159,226),(17,184,252),(9,179,17),(10,248,84),(13,22,256),(18,69,243),(19,125,28),(20,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,31,56),(14,115,145),(6,26,120),(12,213,173),(15,175,248),(11,89,182),(3,15,97),(4,209,40),(7,80,32),(8,218,175),(16,121,198),(17,54,127),(9,221,68),(10,218,67),(13,228,198),(18,3,191),(19,13,179),(20,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,5,77),(14,117,92),(6,213,49),(12,44,129),(15,112,232),(11,215,50),(3,70,243),(4,26,197),(7,142,239),(8,78,179),(16,112,237),(17,170,31),(9,175,235),(10,233,31),(13,148,200),(18,12,167),(19,76,253),(20,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,41,23),(14,146,135),(6,8,68),(12,166,37),(15,203,70),(11,95,200),(3,227,200),(4,147,119),(7,127,228),(8,155,18),(16,34,157),(17,1,117),(9,69,143),(10,112,190),(13,191,3),(18,181,93),(19,104,34),(20,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,30,7),(14,153,148),(6,10,74),(12,133,6),(15,97,219),(11,198,37),(3,71,53),(4,112,93),(7,126,224),(8,109,216),(16,211,71),(17,89,220),(9,50,127),(10,80,155),(13,208,14),(18,228,135),(19,46,230),(20,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,70,27),(14,5,18),(6,18,97),(12,35,135),(15,192,56),(11,78,187),(3,228,4),(4,234,9),(7,107,217),(8,196,53),(16,119,252),(17,175,35),(9,206,45),(10,221,56),(13,4,67),(18,139,61),(19,80,259),(20,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,66,7),(14,8,24),(6,62,143),(12,24,122),(15,150,23),(11,216,74),(3,57,102),(4,164,204),(7,153,21),(8,223,92),(16,245,109),(17,215,75),(9,41,134),(10,108,207),(13,107,161),(18,153,82),(19,154,91),(20,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,35,15),(14,31,63),(6,152,31),(12,187,65),(15,110,240),(11,183,48),(3,198,18),(4,225,45),(7,235,112),(8,204,75),(16,57,186),(17,201,56),(9,173,34),(10,68,187),(13,89,146),(18,22,204),(19,203,130),(20,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,21,32),(14,46,75),(6,28,123),(12,127,13),(15,173,45),(11,57,174),(3,229,73),(4,57,161),(7,87,199),(8,229,99),(16,218,82),(17,93,230),(9,73,200),(10,64,193),(13,65,119),(18,96,28),(19,49,236),(20,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,57,56),(14,70,118),(6,34,149),(12,28,141),(15,17,143),(11,193,68),(3,123,25),(4,180,82),(7,65,190),(8,56,190),(16,123,8),(17,178,43),(9,234,109),(10,212,88),(13,104,165),(18,10,208),(19,82,4),(20,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,70,27),(14,108,18),(6,87,12),(12,90,220),(15,108,244),(11,151,44),(3,60,48),(4,165,154),(7,90,221),(8,85,215),(16,1,124),(17,224,90),(9,170,80),(10,168,79),(13,27,97),(18,26,238),(19,77,2),(20,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,54,7),(14,39,121),(6,92,24),(12,170,72),(15,76,208),(11,169,71),(3,215,225),(4,247,254),(7,200,99),(8,141,35),(16,3,127),(17,227,91),(9,8,183),(10,254,169),(13,168,251),(18,88,50),(19,237,181),(20,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,4),(2,18,21),(5,42,7),(14,126,57),(6,51,198),(12,19,150),(15,88,223),(11,52,210),(3,19,40),(4,131,150),(7,29,168),(8,171,62),(16,135,19),(17,182,50),(9,6,186),(10,198,119),(13,210,28),(18,132,95),(19,84,10),(20,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,3,27),(14,157,93),(6,58,6),(12,143,56),(15,183,61),(11,186,93),(3,178,247),(4,252,64),(7,18,160),(8,9,146),(16,54,191),(17,7,140),(9,156,98),(10,73,18),(13,5,82),(18,51,17),(19,110,50),(20,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,72,15),(14,161,103),(6,59,11),(12,112,27),(15,74,211),(11,31,203),(3,20,110),(4,217,42),(7,14,156),(8,206,106),(16,228,104),(17,98,243),(9,130,74),(10,47,246),(13,19,90),(18,90,64),(19,54,240),(20,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,75,23),(14,43,13),(6,200,184),(12,162,82),(15,85,227),(11,20,208),(3,138,72),(4,70,257),(7,130,38),(8,51,207),(16,75,221),(17,206,82),(9,4,238),(10,38,15),(13,144,232),(18,136,122),(19,209,143),(20,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,64,32),(14,53,27),(6,119,102),(12,123,51),(15,218,102),(11,189,115),(3,167,109),(4,136,75),(7,24,179),(8,148,58),(16,184,64),(17,37,190),(9,29,7),(10,215,192),(13,212,40),(18,194,175),(19,188,128),(20,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,19,63),(14,76,78),(6,79,81),(12,7,164),(15,250,138),(11,28,222),(3,74,80),(4,28,32),(7,193,122),(8,154,71),(16,147,35),(17,187,63),(9,59,64),(10,176,177),(13,160,1),(18,123,124),(19,86,21),(20,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,50,63),(14,104,125),(6,134,153),(12,118,59),(15,40,188),(11,46,2),(3,62,126),(4,84,146),(7,230,159),(8,20,195),(16,189,74),(17,39,202),(9,53,71),(10,200,220),(13,73,150),(18,57,73),(19,191,131),(20,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,4),(2,16,9),(5,4,15),(14,136,4),(6,100,135),(12,1,177),(15,71,216),(11,136,102),(3,232,93),(4,237,96),(7,164,93),(8,26,200),(16,158,45),(17,189,73),(9,90,129),(10,159,209),(13,21,106),(18,257,20),(19,87,27),(20,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,4),(2,4,3),(5,57,56),(14,70,118),(6,104,149),(12,58,228),(15,196,80),(11,1,227),(3,233,128),(4,17,177),(7,33,210),(8,37,217),(16,73,224),(17,12,156),(9,152,213),(10,219,12),(13,166,15),(18,98,126),(19,202,139),(20,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [868145, 868565, 880220, 882215, 883685, 887045, 887465, 995615, 996245, 997085]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,10,4),(2,8,5),(5,69,40),(14,25,105),(6,118,188),(12,230,182),(15,153,43),(11,258,244),(3,125,112),(4,181,166),(7,129,68),(8,135,82),(16,164,58),(17,195,83),(9,116,204),(10,145,237),(13,117,219),(18,120,158),(19,88,36),(20,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,65,23),(14,29,109),(6,161,16),(12,222,169),(15,106,7),(11,137,125),(3,220,212),(4,118,109),(7,175,119),(8,167,110),(16,26,179),(17,232,111),(9,218,40),(10,37,121),(13,229,78),(18,140,178),(19,164,118),(20,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,28,32),(14,16,150),(6,140,35),(12,46,2),(15,91,253),(11,230,250),(3,23,164),(4,168,53),(7,196,162),(8,25,230),(16,85,246),(17,13,179),(9,220,87),(10,197,65),(13,124,237),(18,97,161),(19,206,155),(20,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,4),(2,0,1),(5,12,71),(14,113,86),(6,187,86),(12,100,77),(15,26,178),(11,134,156),(3,12,182),(4,186,92),(7,125,86),(8,112,79),(16,213,106),(17,49,223),(9,135,27),(10,161,48),(13,121,234),(18,174,253),(19,200,146),(20,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,4),(2,10,17),(5,74,32),(14,122,98),(6,17,141),(12,76,41),(15,132,33),(11,117,144),(3,210,134),(4,90,13),(7,163,133),(8,102,68),(16,244,143),(17,174,74),(9,211,97),(10,21,162),(13,248,96),(18,241,55),(19,220,172),(20,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,41,23),(14,146,135),(6,151,68),(12,219,195),(15,49,207),(11,228,9),(3,180,146),(4,79,47),(7,49,22),(8,118,89),(16,177,79),(17,200,100),(9,180,79),(10,126,35),(13,81,183),(18,113,199),(19,96,45),(20,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,4),(2,20,11),(5,36,77),(14,149,141),(6,196,117),(12,209,184),(15,14,168),(11,109,145),(3,13,245),(4,14,250),(7,102,67),(8,147,121),(16,41,202),(17,238,126),(9,18,178),(10,16,181),(13,176,38),(18,133,218),(19,170,124),(20,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,4),(2,14,19),(5,10,23),(14,151,88),(6,171,46),(12,38,138),(15,199,156),(11,238,16),(3,68,133),(4,87,152),(7,165,37),(8,11,123),(16,31,242),(17,79,30),(9,233,78),(10,29,131),(13,105,39),(18,144,200),(19,224,205),(20,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,4),(2,12,7),(5,3,27),(14,157,93),(6,127,6),(12,15,120),(15,139,87),(11,202,226),(3,84,153),(4,117,189),(7,115,226),(8,180,47),(16,81,38),(17,129,88),(9,108,227),(10,116,229),(13,17,195),(18,166,227),(19,93,71),(20,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,4),(2,2,13),(5,73,63),(14,159,100),(6,1,96),(12,231,103),(15,50,11),(11,221,3),(3,7,87),(4,243,69),(7,204,84),(8,241,113),(16,66,24),(17,208,148),(9,43,149),(10,137,258),(13,227,157),(18,206,5),(19,242,225),(20,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22Def : List ℕ := [1000445, 1005065, 1005695, 1007165, 1010315, 1013255, 1019345, 1026065, 1027640, 1032995, 1034045, 1037090, 1041605, 1042865, 1047695, 1052315, 1054415, 1057145, 1059770, 1066595, 1067015, 1070795, 1071845, 1072685, 1074890, 1078670, 1080665, 1084340, 1089695, 1090745, 1192070, 1192805, 1193645, 1194275, 1194695, 1195535, 1207190, 1211705, 1217795, 1226090, 1229870, 1235540, 1236695, 1240055, 1250765, 1250975, 1252865, 1255595, 1260215, 1265045, 1270295, 1273340, 1279115, 1284365, 1288145, 1289195, 1391255, 1392095, 1392515, 1392725, 1393145, 1401965, 1402595, 1404065, 1407215, 1410155, 1412045, 1422335, 1422965, 1425695, 1428320, 1433990, 1444595, 1449215, 1449425, 1451315, 1454045, 1454465, 1463495, 1466855, 1471790, 1475570, 1476305, 1482815, 1486595, 1487645, 1588970, 1589705, 1590545, 1590965, 1592435, 1602515, 1605665, 1608605, 1610495, 1614695, 1621415, 1622990, 1628345, 1629395, 1632440, 1633595, 1636955, 1652915, 1657115, 1659215, 1661945, 1665305, 1668035, 1676015, 1677485, 1679690, 1681265, 1685045, 1686095, 1787420, 1790045, 1794245, 1798445, 1799495, 1802540, 1803695, 1804115, 1819235, 1819865, 1821440, 1825220, 1826795, 1836665, 1846115, 1851365, 1853570, 1855565, 1860815, 1863755, 1865645, 1868690, 1872470, 1873205, 1878140, 1879715, 1882655, 1884545, 1986605, 1987445, 1987865, 1988495, 1992695, 1997315, 1999415, 2002145, 2002565, 2007395, 2011595, 2017685, 2018315, 2019890, 2021045, 2030495, 2049395, 2052020, 2054015, 2062205, 2064095, 2064935, 2070920, 2076590, 2081105, 2082995]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [3995, 8195, 21005, 27095, 36545, 39170, 41795, 64895, 65315, 67520, 69515, 77705, 80435, 92090, 93245, 93665, 96605, 98495, 199820, 201395, 201815, 202025, 203285, 210845, 211265, 216095, 225545, 244445, 249065, 258515, 265970, 272795, 278045, 284870, 285605, 295895, 399005, 413390, 414545, 419795, 430085, 430715, 447515, 452345, 459065, 471245, 471665, 476495, 477335, 479540, 490565, 597455, 598925, 599345, 600185, 612995, 613415, 637145, 655625, 673055, 687440, 692795, 795905, 797165, 797375, 797795, 808715, 826985, 854075, 863315, 865415, 872345, 873395, 885890, 995195, 1025435, 1028795, 1031420, 1038245, 1079405, 1203095, 1204145, 1208345, 1213595, 1232495, 1241315, 1246145, 1256015, 1268405, 1277120, 1280585, 1390520, 1401545, 1406795, 1424540, 1458665, 1460765, 1479035, 1485755, 1595795, 1599995, 1600415, 1604090, 1605245, 1626770, 1638215, 1649765, 1655120, 1662365, 1667195, 1670240, 1674020, 1674755, 1680845, 1788155, 1789625, 1822595, 1827845, 1830890, 1835405, 1841495, 1850945, 1857665, 1860395, 1874465, 1883495, 1985870, 1989335, 1997945, 2000990, 2039945, 2044775, 2046665, 2049815, 2056115, 2058845, 2067140, 2071655, 2072915, 2074385, 2077745]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [1370, 3575, 12815, 17645, 22895, 33815, 40745, 44840, 45995, 74345, 78545, 79595, 82640, 89885, 202445, 216515, 221345, 232265, 233840, 239195, 253895, 258725, 263765, 267965, 278885, 288335, 290540, 400265, 400475, 401735, 414965, 417905, 423995, 433445, 436070, 442895, 466415, 474605, 475445, 486785, 490145, 493505, 596720, 603545, 608165, 618245, 636095, 641345, 644705, 645965, 669695, 670115, 673895, 674945, 682505, 685235, 691955, 795170, 796745, 798635, 806615, 810290, 832970, 838640, 839795, 855965, 859115, 871505, 874235, 876440, 880955, 890405, 891245, 892295, 993620, 994355, 995825, 1004645, 1008740, 1009895, 1015145, 1052525, 1057565, 1061765, 1063865, 1069955, 1082135, 1085495, 1085915, 1088855, 1194065, 1198895, 1203515, 1205615, 1208765, 1223885, 1224515, 1227245, 1231445, 1258220, 1262315, 1265465, 1269245, 1271135, 1277855, 1282790, 1283945, 1287305, 1393985, 1397345, 1405640, 1416245, 1429895, 1430945, 1435145, 1438505, 1439765, 1456670, 1463915, 1467695, 1468745, 1469585, 1477565, 1481240, 1482395, 1591175, 1591595, 1601045, 1620785, 1624145, 1643045, 1647665, 1647875, 1652495, 1666145, 1684205, 1788995, 1789415, 1790885, 1798865, 1800965, 1807055, 1808945, 1813145, 1832045, 1846325, 1848215, 1864595, 1866485, 1875935, 1879295, 1988075, 1996895, 2005505, 2023670, 2025245, 2026295, 2029340, 2033855, 2035115, 2044565, 2059265, 2063045, 2078165, 2081945]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([1370, 2105, 2945, 3365, 3575, 3995, 4835, 8195, 12395, 12815, 13445, 14915, 16490, 17645, 18065, 21005, 22895, 27095, 33185, 33815, 35390, 36545, 39170, 40745, 41795, 44840, 45995, 49355, 50615, 55445, 60065, 60275, 62165, 64895, 65315, 67520, 69515, 71615, 74345, 74765, 77705, 78545, 79595, 80435, 82640, 86420, 87155, 88415, 89885, 92090, 93245, 93665, 96605, 97445, 98495] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22Def ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([1370, 2105, 2945, 3365, 3575, 3995, 4835, 8195, 12395, 12815, 13445, 14915, 16490, 17645, 18065, 21005, 22895, 27095, 33185, 33815, 35390, 36545, 39170, 40745, 41795, 44840, 45995, 49355, 50615, 55445, 60065, 60275, 62165, 64895, 65315, 67520, 69515, 71615, 74345, 74765, 77705, 78545, 79595, 80435, 82640, 86420, 87155, 88415, 89885, 92090, 93245, 93665, 96605, 97445, 98495] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22Def ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([1000445, 1005065, 1005695, 1007165, 1010315, 1013255, 1019345, 1026065, 1027640, 1032995, 1034045, 1037090, 1041605, 1042865, 1047695, 1052315, 1054415, 1057145, 1059770, 1066595, 1067015, 1070795, 1071845, 1072685, 1074890, 1078670, 1080665, 1084340, 1089695, 1090745, 1192070, 1192805, 1193645, 1194275, 1194695, 1195535, 1207190, 1211705, 1217795, 1226090, 1229870, 1235540, 1236695, 1240055, 1250765, 1250975, 1252865, 1255595, 1260215, 1265045, 1270295, 1273340, 1279115, 1284365, 1288145, 1289195, 1391255, 1392095, 1392515, 1392725, 1393145, 1401965, 1402595, 1404065, 1407215, 1410155, 1412045, 1422335, 1422965, 1425695, 1428320, 1433990, 1444595, 1449215, 1449425, 1451315, 1454045, 1454465, 1463495, 1466855, 1471790, 1475570, 1476305, 1482815, 1486595, 1487645, 1588970, 1589705, 1590545, 1590965, 1592435, 1602515, 1605665, 1608605, 1610495, 1614695, 1621415, 1622990, 1628345, 1629395, 1632440, 1633595, 1636955, 1652915, 1657115, 1659215, 1661945, 1665305, 1668035, 1676015, 1677485, 1679690, 1681265, 1685045, 1686095, 1787420, 1790045, 1794245, 1798445, 1799495, 1802540, 1803695, 1804115, 1819235, 1819865, 1821440, 1825220, 1826795, 1836665, 1846115, 1851365, 1853570, 1855565, 1860815, 1863755, 1865645, 1868690, 1872470, 1873205, 1878140, 1879715, 1882655, 1884545, 1986605, 1987445, 1987865, 1988495, 1992695, 1997315, 1999415, 2002145, 2002565, 2007395, 2011595, 2017685, 2018315, 2019890, 2021045, 2030495, 2049395, 2052020, 2054015, 2062205, 2064095, 2064935, 2070920, 2076590, 2081105, 2082995] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([3995, 8195, 21005, 27095, 36545, 39170, 41795, 64895, 65315, 67520, 69515, 77705, 80435, 92090, 93245, 93665, 96605, 98495, 199820, 201395, 201815, 202025, 203285, 210845, 211265, 216095, 225545, 244445, 249065, 258515, 265970, 272795, 278045, 284870, 285605, 295895, 399005, 413390, 414545, 419795, 430085, 430715, 447515, 452345, 459065, 471245, 471665, 476495, 477335, 479540, 490565, 597455, 598925, 599345, 600185, 612995, 613415, 637145, 655625, 673055, 687440, 692795, 795905, 797165, 797375, 797795, 808715, 826985, 854075, 863315, 865415, 872345, 873395, 885890, 995195, 1025435, 1028795, 1031420, 1038245, 1079405, 1203095, 1204145, 1208345, 1213595, 1232495, 1241315, 1246145, 1256015, 1268405, 1277120, 1280585, 1390520, 1401545, 1406795, 1424540, 1458665, 1460765, 1479035, 1485755, 1595795, 1599995, 1600415, 1604090, 1605245, 1626770, 1638215, 1649765, 1655120, 1662365, 1667195, 1670240, 1674020, 1674755, 1680845, 1788155, 1789625, 1822595, 1827845, 1830890, 1835405, 1841495, 1850945, 1857665, 1860395, 1874465, 1883495, 1985870, 1989335, 1997945, 2000990, 2039945, 2044775, 2046665, 2049815, 2056115, 2058845, 2067140, 2071655, 2072915, 2074385, 2077745] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([1370, 3575, 12815, 17645, 22895, 33815, 40745, 44840, 45995, 74345, 78545, 79595, 82640, 89885, 202445, 216515, 221345, 232265, 233840, 239195, 253895, 258725, 263765, 267965, 278885, 288335, 290540, 400265, 400475, 401735, 414965, 417905, 423995, 433445, 436070, 442895, 466415, 474605, 475445, 486785, 490145, 493505, 596720, 603545, 608165, 618245, 636095, 641345, 644705, 645965, 669695, 670115, 673895, 674945, 682505, 685235, 691955, 795170, 796745, 798635, 806615, 810290, 832970, 838640, 839795, 855965, 859115, 871505, 874235, 876440, 880955, 890405, 891245, 892295, 993620, 994355, 995825, 1004645, 1008740, 1009895, 1015145, 1052525, 1057565, 1061765, 1063865, 1069955, 1082135, 1085495, 1085915, 1088855, 1194065, 1198895, 1203515, 1205615, 1208765, 1223885, 1224515, 1227245, 1231445, 1258220, 1262315, 1265465, 1269245, 1271135, 1277855, 1282790, 1283945, 1287305, 1393985, 1397345, 1405640, 1416245, 1429895, 1430945, 1435145, 1438505, 1439765, 1456670, 1463915, 1467695, 1468745, 1469585, 1477565, 1481240, 1482395, 1591175, 1591595, 1601045, 1620785, 1624145, 1643045, 1647665, 1647875, 1652495, 1666145, 1684205, 1788995, 1789415, 1790885, 1798865, 1800965, 1807055, 1808945, 1813145, 1832045, 1846325, 1848215, 1864595, 1866485, 1875935, 1879295, 1988075, 1996895, 2005505, 2023670, 2025245, 2026295, 2029340, 2033855, 2035115, 2044565, 2059265, 2063045, 2078165, 2081945] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h22d h23 hrem q hq
  have hq' : q % 198450 ∈ ([1370, 2105, 2945, 3365, 3575, 3995, 4835, 8195, 12395, 12815, 13445, 14915, 16490, 17645, 18065, 21005, 22895, 27095, 33185, 33815, 35390, 36545, 39170, 40745, 41795, 44840, 45995, 49355, 50615, 55445, 60065, 60275, 62165, 64895, 65315, 67520, 69515, 71615, 74345, 74765, 77705, 78545, 79595, 80435, 82640, 86420, 87155, 88415, 89885, 92090, 93245, 93665, 96605, 97445, 98495] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22d _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
