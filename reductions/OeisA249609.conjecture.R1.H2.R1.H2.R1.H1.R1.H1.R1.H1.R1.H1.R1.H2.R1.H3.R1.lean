import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 52 classes mod 198450.
   Unconditionally proves 130/572 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (169 col-22 checks), H2 (139 col-23 checks), and H3 (134 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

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
private def orb2 : Orbit := (10082827755, 9533888246, [
  (6480,6914971946,1), (6599,5693519773,1), (7560,3117543311,1), (14040,498627011,0), (14159,7526761183,0), (15120,6784026131,1), 
  (21600,4165109831,0), (21719,9360002593,0), (22680,367681196,1), (29160,7831592651,0), (29279,1110416248,1), (30240,4034164016,0), 
  (36720,1415247716,1), (36839,2943657658,0), (37800,7700646836,1), (44280,5081730536,1), (44399,4776899068,0), (45360,1284301901,1), 
  (51840,8748213356,1), (51959,6610140478,1), (52920,4950784721,0), (59400,2331868421,0), (59519,8443381888,0), (60480,8617267541,0), 
  (66960,5998351241,0), (67079,193795543,0), (68040,2200922606,1), (74520,9664834061,0), (74639,2027036953,1), (75600,5867405426,1), 
  (82080,3248489126,1), (82199,3860278363,1), (83160,9533888246,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 172130263306, [
  (567000,327665450806,0), (925139,271748348603,1), (2324700,234966479056,0), (2835000,231233634556,1), (3476639,262416237353,1), (3760139,301300034228,0), 
  (4497239,258683392853,0), (5443200,12551160931,1), (6878639,10449233603,1), (7371000,38370002056,0), (8296139,204868217978,1), (9033239,162251576603,0), 
  (10206000,97473373306,0), (11907000,204792652681,1), (12814200,238077182806,0), (13324500,234344338306,1), (13569239,65819760353,0), (13966139,263971589228,0), 
  (14986739,260238744728,0), (15082200,141645366556,1), (16159500,293447709556,1), (18502139,167539772978,0), (21035700,337619702806,0), (22963500,4152260806,0), 
  (23038139,71107956728,0), (23303700,241187886556,1), (24058739,67375112228,1), (24455639,265526941103,0), (26649000,296558413306,1), (32092200,136979310931,1), 
  (32110139,237530607353,0), (33453000,7262964556,0), (33527639,72663308603,1), (34360200,40547494681,0), (38063639,335517775478,0), (38800739,292901134103,1), 
  (38896200,206970145306,1), (40218239,128033835353,0), (42241500,262340672056,0), (42599639,239085959228,1), (43432200,14106512806,0), (44754239,31602019103,1), 
  (44849700,43658198431,1), (46171739,226021003478,0), (46777500,69477039556,1), (49687139,133322031728,0), (49952700,6329753431,0), (50707739,129589187228,1), 
  (51104639,327741016103,1), (52408739,3605685353,0), (52805639,201757514228,0), (54999000,169019559556,1), (57267000,72587743306,0), (57834000,228122930806,1), 
  (58362239,101592853478,1), (59496239,257128040978,1), (60102000,131691114556,0), (60176639,134877383603,0), (62710200,272294924056,1), (64315739,199580021603,0), 
  (64978200,175863107806,0), (65488500,172130263306,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 92584671643, [
  (283500,128357764768,0), (1417500,271450137268,0), (1775639,168392014484,0), (2059139,6635419484,1), (2682839,153771706859,0), (2778300,227589214393,0), 
  (3685500,198348599143,1), (5103000,17927781643,1), (5329800,190260769393,1), (5953500,125247061018,0), (8012639,202609755734,0), (8579639,238382848859,0), 
  (8636339,349746043109,0), (8919839,187989448109,1), (13324500,336774916018,0), (13739339,312417598109,1), (14816639,272600590109,1), (15819300,76720082518,0), 
  (16726500,47479467268,1), (19504800,182484010018,0), (19976339,346635339359,1), (20259839,184878744359,1), (20638800,325576382518,0), (20770139,109288643234,1), 
  (21053639,306818331359,0), (26496839,219096485609,1), (27499500,328998156643,0), (28633500,112804246018,1), (28917000,148577339143,0), (29143800,320910326893,1), 
  (30051000,291669711643,1), (30277800,104716416268,1), (31599839,181768040609,1), (32110139,106177939484,1), (32393639,303707627609,1), (32545800,31614878143,1), 
  (34813800,317799623143,1), (39406500,35036652268,1), (40824000,213902117893,1), (43450139,103067235734,0), (44226000,283892952268,0), (44357339,88446928109,0), 
  (44452800,96939656893,0), (45586800,240032029393,1), (47004300,59611211893,0), (49687139,137284976984,1), (50310839,284421264359,1), (50594339,122664669359,1), 
  (50877839,320194357484,0), (51104639,47074568234,0), (53865000,63032986018,1), (55924139,171502718234,1), (56133000,349217731018,1), (56359800,162264435643,1), 
  (56547839,318639005609,1), (57493800,305356808143,1), (61310639,331703961359,1), (61367339,83780872484,1), (62444639,43963864484,0), (62728139,241493552609,0), 
  (63011639,79736957609,1), (65488500,92584671643,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 34167424831, [
  (170219,127397540078,1), (280980,192681975256,0), (609959,297891756278,0), (847980,348217162756,1), (1079219,337616924453,0), (1188180,225966505381,0), 
  (1871219,1414038203,0), (2764559,90407816153,1), (2853000,132426162331,1), (3456180,129534689131,1), (3668519,261612062828,1), (3966480,125801844631,1), 
  (4951800,170934699706,0), (5103000,356125262956,1), (5121000,35994346081,0), (5575619,293923880828,0), (5615219,241185108203,0), (5669100,258202283956,0), 
  (5724180,33102872881,1), (6234480,29370028381,0), (6503519,291163748453,1), (7389000,298848812956,1), (7697459,192127828778,0), (7824719,99401206328,1), 
  (7937100,161770467706,1), (9069480,88473399631,1), (9409680,325509025381,0), (9622019,312947828,0), (9657000,202416996706,1), (10205100,65338651456,1), 
  (10206000,318796817956,1), (10224000,357952184206,1), (10338300,211373848456,1), (10376219,90069095078,1), (10905300,7622752831,0), (11039519,194731932203,1), 
  (11529119,32624765828,1), (12473100,328193118331,1), (13173300,270477219706,1), (13605480,254896050256,1), (14671559,286382152403,1), (14687219,48321475703,1), 
  (14741100,231761302081,1), (14912219,352923561953,1), (15308100,28010206456,0), (15575519,98300115953,1), (16065119,295479232703,1), (16159500,155484871081,0), 
  (16769459,358550479403,0), (17290980,188015919631,1), (17709300,77613587206,1), (17790059,354817634903,0), (17805719,116756958203,0), (17860500,262804150456,0), 
  (18426600,164881171456,0), (18445500,98208421081,0), (19207559,189950336153,0), (19223219,311175942578,1), (19558980,91584103381,1), (19604459,28815881903,0), 
  (20601119,199047416453,0), (20640719,146308643828,0), (20694600,68449355206,1), (20695500,321907521706,1), (20713500,1776604831,0), (21245519,157403487203,1), 
  (21261600,223984542706,1), (21394800,10733456581,1), (22341719,20325141953,1), (22663019,351822471578,0), (23662800,273587923456,0), (23743559,93518519903,1), 
  (23759219,214744126328,1), (24094980,258006754006,1), (24140459,291670348778,1), (24661980,54255658381,1), (25137119,102615600203,0), (25401719,354478913828,0), 
  (25816500,323734442956,0), (25841459,165686846903,1), (25930800,177156107206,1), (26929980,317110125256,0), (27199019,255390655328,0), (28065600,293975377081,1), 
  (28198800,80724290956,1), (28520219,63628113203,0), (28917000,62163758581,1), (29673119,6183783953,1), (29937719,258047097578,0), (30048480,94694807131,0), 
  (30377459,69255030653,1), (30846719,108980198828,0), (31185000,325018225456,1), (31751100,227095246456,1), (31770000,160422496081,0), (31794959,263674015028,0), 
  (33212459,98806716278,1), (33453000,228586409206,0), (33471000,267741775456,1), (33949559,56190074903,0), (34020000,24835313581,1), (34038000,63990679831,1), 
  (34152300,276698627206,1), (34209119,269038250828,0), (34853519,227394321578,1), (34913459,332109497528,1), (35382719,12548382578,1), (35491680,294401987881,1), 
  (36271019,62527022828,0), (36306000,326845146706,1), (36800219,206967366953,1), (36987300,335801998456,1), (37464959,322777386278,1), (37592219,230050763828,0), 
  (37759680,197970171631,0), (38326680,353505359131,0), (39122100,93334985206,1), (39255300,239370182206,1), (39389519,130962505328,0), (39879119,328141622078,1), 
  (39903059,154177243028,0), (40254480,20037917131,0), (41390100,356189452081,0), (41955480,127357196506,0), (43021559,222612725528,1), (43418459,61478271278,0), 
  (43545719,328037931953,1), (43791300,46506549706,0), (44415119,231709805828,1), (44454719,178971033203,0), (44508600,133774133956,1), (45075600,289309321456,0), 
  (45343019,228949673453,0), (45640980,60477065881,1), (45832619,66842507078,1), (45872219,14103734453,1), (46097219,318705820703,0), (46477019,25198577828,1), 
  (47250119,261261491453,0), (47476800,338912702206,1), (47954459,324332738153,0), (48816180,356616062881,0), (48951119,135277989578,1), (48990719,82539216953,0), 
  (49045500,194368667956,0), (49063500,233524034206,1), (49215719,27855020078,1), (49371959,159465439403,0), (49630500,29772938581,0), (49744800,242480885956,0), 
  (50743980,23148620881,0), (51013019,288053044703,0), (51331500,137092217956,1), (51898500,292627405456,1), (52050719,57406705703,0), (52579800,301584257206,0), 
  (52731000,127488537331,1), (53526719,345393683828,1), (53907959,63033623153,1), (54147600,262868339581,0), (54904619,233265157703,0), (54944219,180526385078,1), 
  (54999000,31056721081,1), (55169219,125842188203,0), (55549019,191621228453,1), (55620180,67320614131,1), (56322119,68397858953,1), (57115800,108720624706,1), 
  (57285000,333066554206,0), (57834000,90160092331,0), (57852000,129315458581,1), (58023119,301700640203,0), (58062719,248961867578,0), (58287719,194277670703,0), 
  (58384019,221172914078,0), (58443959,325888090028,1), (59440619,136833341453,1), (59480219,84094568828,0), (59535000,197479371706,0), (59705219,29410371953,1), 
  (60101100,99556392706,0), (60120000,32883642331,0), (60614219,239629756328,0), (60858119,331252325828,0), (61502519,289608396578,1), (61562459,35037289403,1), 
  (62370000,256582742956,0), (62388000,295738109206,0), (62583059,31304444903,1), (62920019,124741097828,0), (62936100,158659763956,1), (63069300,304694960956,1), 
  (63501480,289113791506,1), (63976619,40401525203,1), (64016219,346949035703,0), (64621019,358043879078,0), (65204100,62227947706,0), (65488500,34167424831,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 275102663068, [
  (21420,319323045043,1), (66899,37328025659,0), (690599,184464313034,0), (1001700,18262223443,1), (1200899,108874211909,0), (1353719,289262441084,0), 
  (1637219,127505846084,0), (1728900,200129765068,1), (2551500,237774218068,1), (2721719,181671592334,1), (2862900,343222137568,1), (3054719,37295437334,0), 
  (3146400,19708947568,0), (3413819,143785195709,1), (3697319,341314883834,0), (4422719,288990871709,1), (4831319,53574786959,1), (5103000,200445773068,1), 
  (6303899,71545766909,0), (6548400,89699781943,1), (6644099,21152366159,1), (7012019,224806684334,1), (7295519,63050089334,0), (7874219,161723587334,0), 
  (9887220,270796066543,1), (10498500,276756767443,0), (10640700,156688540318,0), (10782000,312529860568,1), (10794420,241555451293,1), (11021220,54602155918,0), 
  (11304720,90375249043,1), (11632500,60562856818,0), (11774700,299780912818,1), (11916000,96335949943,0), (11928420,25361540668,1), (12211920,61134633793,1), 
  (13164599,252899795534,0), (13192200,119360095318,0), (13249019,259024425584,1), (14458500,303098996818,1), (14769900,49260633193,1), (15053400,85033726318,1), 
  (15460200,46258557193,0), (15479219,88350479834,1), (15592500,86905086193,1), (15887819,212220678209,1), (16171319,50464083209,1), (16454819,247993771334,0), 
  (16726500,229997458693,0), (17010000,265770551818,0), (19214219,158612883584,0), (19344899,175754342534,0), (19486019,293242166834,1), (19589400,298116933193,0), 
  (19769519,131485571834,0), (20137500,55896801193,1), (20433420,20695485043,1), (20582219,51022034834,0), (20631719,68402474834,1), (20915219,265932162959,1), 
  (21271500,198989173693,1), (21274319,13135638209,0), (21567420,163787857543,1), (22405500,342081546193,1), (22408319,84681824459,0), (23539500,125887635568,1), 
  (23823000,161660728693,1), (23835420,90686319418,1), (24118920,126459412543,1), (24164399,300182492534,1), (24221099,52259403659,0), (24589019,255913721834,0), 
  (24788099,88032496784,0), (24815700,148911780943,1), (25099200,184684874068,1), (25252920,269551785043,0), (25298399,12442395659,0), (25451219,192830624834,0), 
  (25479720,82598489668,0), (26006519,165703313084,0), (26233200,327777246568,1), (26365500,9137492443,1), (26613720,225690862168,0), (26868719,102620216084,1), 
  (27102719,282769464209,0), (27227819,209109974459,0), (27499500,152229864943,0), (27511319,47353379459,1), (27747720,9496951543,0), (28094400,293450877568,0), 
  (28501200,254675708443,1), (28645319,118899565709,0), (28917000,331095330568,1), (29228400,77256966943,1), (29767500,79128326818,0), (30362400,220349339443,1), 
  (30826019,290131463084,0), (31025099,122250238034,1), (31185000,257993792443,0), (31496400,4155428818,0), (31688219,227048366084,1), (31971719,65291771084,1), 
  (32630400,147247801318,1), (32913900,183020894443,1), (33464819,243327715709,1), (34031819,279100808834,0), (34596000,83893134943,1), (34608420,12918725668,1), 
  (35446500,191212414318,1), (35561099,49148699909,1), (35730000,226985507443,0), (36354899,171088286909,0), (36722700,214236559693,1), (36864000,10791596818,0), 
  (37063019,324349204334,1), (37159920,334876563793,1), (37630019,836014334,0), (37925219,261266107334,1), (38140200,33815742193,0), (39274200,176908114693,0), 
  (39293219,153675258584,1), (39576719,351204946709,1), (40268819,313318550084,1), (40824000,37133826193,1), (41135400,142581745693,1), (41542200,103806576568,1), 
  (41674500,144453105568,0), (41741399,331289530034,1), (42081599,280896129284,0), (42449519,125264164334,1), (42875399,43549433159,1), (43092000,323318571193,0), 
  (43158899,241079121284,1), (43311719,62181067334,0), (43583519,196810350584,0), (43867019,35053755584,1), (44396219,116346813584,0), (44729219,331256941709,1), 
  (44820900,248345673193,1), (45088319,78460416959,0), (45954900,32151762568,1), (46097219,223666092959,0), (46222319,150006603209,1), (46515420,78243504418,0), 
  (47353500,256537193068,0), (47637000,292310286193,0), (47649420,221335876918,0), (47978399,6220988159,0), (48403019,321238500584,1), (48771000,76116375568,0), 
  (49066920,40915059418,0), (49112399,77767174409,1), (49265219,258155403584,0), (49293720,213248047168,1), (49548719,96398808584,1), (49820519,231028091834,1), 
  (49905000,219208748068,1), (50916719,348094242959,0), (51041819,274434753209,0), (51181200,242232893443,0), (51334920,327099804418,0), (52050719,60354146084,1), 
  (52695720,283238881543,0), (54498899,237968417534,1), (54555599,349331611784,0), (54866700,347996820943,0), (54923519,193699646834,0), (55207019,31943051834,1), 
  (55310400,134804986318,1), (55785719,130616549834,0), (56727900,313670451943,0), (57153719,23025701084,0), (57267000,315541811818,1), (57437219,220555389209,1), 
  (57562319,146895899459,1), (57861900,97476541318,0), (59318399,3110284409,1), (59556420,286660655668,0), (60452399,74656470659,1), (60678000,141441154318,0), 
  (60735899,272186158784,0), (60888719,93288104834,0), (61019399,110429563784,0), (61160519,227917388084,1), (61812000,284533526818,1), (62022719,164834291084,1), 
  (62256719,344983539209,0), (62306219,3077696084,0), (62334720,62378915293,0), (63088200,307557672193,0), (63390719,57243442334,1), (63674219,254773130459,1), 
  (64222200,91363761568,0), (64363500,247205081818,0), (64366319,216886733834,1), (64659420,212003765668,1), (65356200,234456134068,1), (65488500,275102663068,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 849578234849, [
  (6480,40333098149,0), (45360,478346849324,0), (68040,822079613699,0), (74520,12834476999,1), (74639,926279043862,0), (90720,107115463799,0), 
  (97200,356567241374,1), (113400,450848228174,0), (119880,700300005749,0), (142560,1044032770124,0), (142679,912529733287,1), (158760,79616842649,0), 
  (181440,423349607024,0), (204120,767082371399,0), (226800,52118221499,1), (233280,301569999074,1), (233399,541298347762,0), (249480,395850985874,1), 
  (255960,645302763449,1), (272160,739583750249,1), (278640,989035527824,0), (294840,24619600349,0), (301320,274071377924,1), (301439,527549037187,0), 
  (317520,368352364724,1), (324000,617804142299,0), (340200,712085129099,1), (369360,246572756774,0), (385560,340853743574,0), (392040,590305521149,1), 
  (392159,156317651662,1), (437400,219074135624,1), (453600,313355122424,0), (460080,562806899999,1), (460199,142568341087,1), (476280,657087886799,0), 
  (482760,906539664374,1), (498960,1000820651174,1), (528120,535308278849,0), (544320,629589265649,0), (550919,830033869837,0), (567000,973322030024,1), 
  (589680,258357880124,0), (596160,507809657699,1), (618840,851542422074,1), (618959,816284559262,0), (657720,230859258974,0), (664200,480311036549,0), 
  (703080,918324787724,0), (709679,445053173737,0), (732240,452812415399,1), (748440,547093402199,0), (754920,796545179774,0), (771120,890826166574,1), 
  (777719,431303863162,0), (793800,175862016674,0), (822960,769046558624,1), (868320,397815173099,1), (868439,60072477637,0), (884520,492096159899,0), 
  (891000,741547937474,0), (907200,835828924274,0), (913680,26583787574,0), (936360,370316551949,1), (936479,46323167062,0), (952560,464597538749,1), 
  (959040,714049316324,0), (981720,1057782080699,1), (1027080,686550695174,1), (1027199,733788695812,1), (1043280,780831681974,1), (1065960,65867532074,1), 
  (1095120,659052074024,0), (1095239,720039385237,0), (1111320,753333060824,1), (1134000,38368910924,0), (1156680,382101675299,0), (1179360,725834439674,1), 
  (1185840,975286217249,1), (1185959,348807999712,1), (1208520,260322067349,0), (1247400,698335818524,1), (1253880,947787596099,1), (1253999,335058689137,1), 
  (1270080,1042068582899,1), (1276560,232823446199,1), (1292760,327104432999,0), (1299240,576556210574,0), (1315440,670837197374,0), (1321920,920288974949,1), 
  (1338120,1014569961749,1), (1344600,205324825049,0), (1344719,1022524217887,0), (1360800,299605811849,0), (1367280,549057589424,0), (1389960,892790353799,0), 
  (1406160,987071340599,0), (1412759,1008774907312,0), (1451520,615839955074,1), (1458000,865291732649,1), (1474200,959572719449,1), (1496880,244608569549,1), 
  (1503479,637543521787,1), (1526040,837793111499,1), (1548720,122828961599,1), (1564920,217109948399,1), (1571400,466561725974,1), (1571519,623794211212,1), 
  (1587600,560842712774,0), (1610280,904575477149,0), (1616760,95330340449,1), (1632960,189611327249,0), (1655640,533344091624,0), (1662239,252562825687,1), 
  (1684800,67831719299,0), (1701000,162112706099,1), (1707480,411564483674,1), (1730279,238813515112,0), (1746360,849578234849,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 887455117774, [
  (1231319,56614155287,1), (1605539,711541722812,0), (2551500,999440452774,0), (3515400,682459740649,1), (5103000,33566938399,1), (5678219,770120718287,1), 
  (5848200,476886661399,1), (6188400,491818039399,1), (6334319,168599490287,1), (6708539,823527057812,0), (8399700,588871996399,0), (8618400,906430410649,1), 
  (10206000,257537608399,1), (10951200,700857331399,0), (11437319,280584825287,1), (11947619,291783358787,1), (12312119,915701653787,0), (12757500,369522943399,1), 
  (13502700,812842666399,0), (13721400,52542231274,0), (13842900,827774044399,1), (15884219,994091388287,1), (16054200,924828001399,0), (16272900,164527566274,1), 
  (17050619,403768693787,0), (17415119,1027686988787,0), (17860500,593493613399,1), (18945900,1051744714399,1), (19091819,448562827787,0), (19466039,25631545937,0), 
  (20412000,705478948399,1), (20486639,48028612937,0), (21497400,85871200024,1), (21599579,903943193612,0), (23927400,500483571274,1), (24048900,197856535024,1), 
  (24705119,571746696287,0), (26260200,294910492024,0), (26702579,1015928528612,0), (28066500,1041434953399,1), (29030400,724454241274,0), (29672039,249602215937,1), 
  (29808119,683732031287,1), (30618000,75561439024,0), (30692639,271999282937,0), (31363200,518881162024,0), (31581900,836439576274,0), (31703400,533812540024,1), 
  (32826179,72452081237,1), (33744719,308181211412,0), (34911119,795717366287,1), (35275619,341776811912,0), (35721000,299532109024,0), (36806400,757783210024,0), 
  (37929179,184437416237,0), (38347139,439977285437,1), (39017700,854837167024,0), (39357900,869768545024,0), (39503819,896504167787,0), (41787900,206522066899,0), 
  (42429539,529565553437,1), (43450139,551962620437,1), (44339400,318507401899,1), (45117119,1019688036287,1), (46672200,112934322649,0), (46890900,430492736899,1), 
  (47532539,641550888437,1), (47668619,1075680703787,0), (48033119,621740149412,1), (49223700,224919657649,0), (50686679,464400753737,0), (51104639,719940622937,0), 
  (51605219,700129883912,0), (52261319,98608655912,1), (52771619,109807189412,1), (53136119,733725484412,0), (54326700,448890327649,0), (54545400,766448741899,1), 
  (54769079,553989021737,0), (55187039,809528890937,1), (55789679,576386088737,0), (56708219,812115218912,1), (57096900,878434076899,0), (57364319,210593990912,1), 
  (58684500,229541274649,0), (58759139,887918625437,1), (59648400,990419411899,1), (59915819,266586658412,1), (61236000,341526609649,0), (61310639,943911292937,1), 
  (61811219,924100553912,1), (62321400,799777710649,0), (62423579,721967024237,0), (62977619,333777859412,0), (63444179,744364091237,1), (63787500,453511944649,1), 
  (64532700,896831667649,1), (65018819,378571993412,0), (65393039,1033499560937,0), (65529119,389770526912,0), (65893619,1013688821912,0), (66413639,1055896627937,0), 
  (67084200,1008817002649,0), (68547179,856349426237,0), (68890500,677482614649,0), (69635700,42943488274,0), (69854400,360501902524,1), (70121819,490557328412,0), 
  (71442000,789467949649,0), (72017219,70212374537,0), (72405900,472487237524,0), (73650179,968334761237,0), (74957400,584472572524,1), (75224819,602542663412,1), 
  (75735119,613741196912,0), (76545000,1013438619649,1), (77630400,393830871274,0), (77776319,658535330912,0), (79671719,238190377037,1), (80060400,808443242524,1), 
  (80838119,725726531912,0), (82393200,602870163274,0), (82611900,920428577524,0), (83253539,347589384062,1), (83856179,114446581862,0), (84274139,369986451062,0), 
  (84774719,350175712037,0), (85163400,1032413912524,0), (85284900,729786876274,1), (89302500,495506445274,0), (89377139,481971786062,1), (91044119,949697201912,1), 
  (92429219,518153714537,0), (93085319,994491335912,1), (93459539,571560054062,1), (93595619,1005689869412,1), (93960119,551749315037,0), (94480139,593957121062,0), 
  (95369400,402496403149,1), (95490900,99869366899,0), (95593079,372012852362,0), (98188319,28617821537,1), (98698619,39816355037,1), (100253700,308908658899,0), 
  (100472400,626467073149,1), (100593900,323840036899,0), (101114039,739538056562,1), (101716679,506395254362,0), (102805200,420893993899,0), (104166119,775719985037,1), 
  (104268179,562387921862,0), (105575400,850437743149,1), (105842819,196595824037,1), (107738219,854109719537,1), (108248400,659796041899,0), (108904619,263787025037,0), 
  (110289719,910102387037,0), (110459700,756849998899,1), (110799900,771781376899,0), (110945819,308581159037,1), (111820619,943697987537,0), (112340639,985905793562,1), 
  (113011200,868835333899,0), (114474179,786358591862,1), (116423039,1075494061562,0), (117369000,649486280899,0), (117443639,20032279187,1), (118454400,29878532524,0), 
  (118556579,875946859862,0), (119920500,761471615899,0), (120495719,56214207662,1), (120884400,444490903774,1), (122026619,89809808162,1), (122128679,954336594362,1), 
  (123217200,238917824524,1), (123435900,556476238774,1), (123703319,588544496537,0), (125098139,188010281687,0), (125598719,168199542662,0), (125768700,350903159524,1), 
  (125987400,668461573774,0), (126211079,1043924862362,1), (127575000,19568771524,1), (128538900,780446908774,1), (129681119,257787810662,1), (129783179,44455747487,0), 
  (130701719,280184877662,0), (131211900,589805207524,1), (133641900,1004417578774,0), (133763400,701790542524,1), (133909319,812515166537,0), (134784119,369773145662,0), 
  (135304139,411980951687,0), (136193400,38544064399,0), (136314900,813775877524,1), (138356219,448162880162,1), (138744900,150529399399,1), (138866400,925761212524,0), 
  (141296400,262514734399,0), (142540679,324419084987,1), (142884000,691480781524,1), (142958639,579958954187,0), (144625619,1047684370037,1), (145435500,803466116524,0), 
  (146520900,183858368149,1), (150195179,492397087487,0), (151502400,710456074399,0), (152644619,761721818162,1), (153090000,61563272149,0), (154175400,519814373149,0), 
  (155641500,173548607149,1), (156605400,934426744399,1), (156726900,631799708149,1), (157383119,249788858162,1), (158193000,285533942149,1), (158267639,915914959187,1), 
  (160744500,397519277149,1), (161829900,855770378149,1), (165847500,621489947149,1), (166811400,304509235024,0), (167453039,39629712812,0), (167589119,473759528162,1), 
  (168055679,884345759987,0), (169362900,416494570024,1), (169484400,113867533774,1), (172035900,225852868774,0), (172138079,973934027987,1), (174247200,322906825774,1), 
  (175107539,207607715312,0), (176628719,210194043287,0), (179350200,546877495774,1), (179690400,561808873774,1), (180711119,299782311287,0), (181901700,658862830774,0), 
  (182120400,976421245024,1), (182241900,673794208774,0), (182344079,120045848612,1), (184283219,378172045787,1), (184793400,785779543774,1), (185449619,865708200662,1), 
  (186259500,439513777774,0), (187344900,897764878774,1), (188365619,467760313787,0), (189896400,1009750213774,1), (190042319,966495002162,1), (192107700,28945321399,1), 
  (192326400,346503735649,0), (193914000,775469782774,1), (194877900,458489070649,0), (196020119,635738316287,1), (196122179,422406253112,1), (196465500,887455117774,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 1881431587351, [
  (3783780,413946724276,0), (4561499,3176202340238,0), (7287840,1535853138751,0), (7922880,1425236513401,0), (9494399,1187529432863,0), (9664499,1230457144613,0), 
  (10304280,2627212442401,0), (10859940,105240484126,0), (11324999,1649513378363,1), (16427999,2937344730863,1), (16881480,557661237526,0), (21644280,2961613095526,0), 
  (25273199,1936009193738,0), (25783380,739326336526,0), (26633999,2279430887738,1), (30376199,3223840546238,1), (34741980,3105327608776,1), (35721000,509611233601,0), 
  (38347139,1786298428688,1), (40582199,2565926703113,1), (40899719,1999343122088,1), (43960439,3202912916438,1), (45492419,3158391339338,0), (46025280,1255392088651,0), 
  (46580940,1966996678501,0), (53581500,3057277604851,0), (53656139,2416215938063,1), (57365280,1589792741776,0), (58142999,530548800863,1), (63245999,1818380153363,0), 
  (63885780,569481911776,1), (73281899,1117538598488,0), (75225780,903882564901,0), (80215499,2867353896488,0), (83957699,578187006863,0), (89060699,1866018359363,1), 
  (89302500,1685457251101,0), (96590340,1339878802501,1), (97031639,428476241813,0), (99073919,512737799963,0), (99266699,1208104516238,1), (99584219,641520935213,0), 
  (102644939,1845090729563,1), (103590900,2430159728851,0), (104687219,1929352287713,0), (106183980,361686901276,1), (107237639,3004138946813,0), (109279919,3088400504963,1), 
  (110946780,2765638759276,0), (115085880,543352000276,0), (117467280,1745327929276,0), (124044480,2909353272526,0), (125023500,313636897351,0), (126863399,1705461607238,1), 
  (127033499,1748389318988,0), (131966399,2993292959738,1), (132136499,3036220671488,1), (135327780,1059417752401,0), (142642199,2453941368113,1), (142884000,2861303268601,1), 
  (150613139,1016399250563,0), (153743940,1085112165376,1), (155716139,2304230603063,1), (164528280,707908228651,1), (165922139,1646316759938,1), (168032340,1829814643126,1), 
  (168667380,1719198017776,0), (170408999,2994226170863,0), (171048780,2921173946776,1), (171604440,399201988501,1), (173067419,3018409670588,0), (175511999,1048480975238,0), 
  (176128139,988402916813,1), (178605000,1489482914851,1), (180614999,2336312327738,0), (182388780,21998051776,0), (185547899,347639420363,1), (185717999,390567132113,0), 
  (185892840,1143904466251,0), (186527880,1033287840901,0), (187378499,809623365863,1), (192893400,2234185392601,1), (195486480,165712565026,1), (196223699,3041864376863,0), 
  (200249280,2569664423026,1), (201326699,1096119181238,1), (204388380,347377664026,1), (206429699,2383950533738,0), (207325440,2260958182876,1), (209297639,2892153611813,1), 
  (210341999,137711355863,1), (210753900,1548275215726,0), (211532699,438205338113,0), (213346980,2713378936276,0), (214326000,117662561101,1), (218109780,1883754246151,1), 
  (221545919,2318501326838,1), (222248880,2895044035276,1), (224606639,288494573063,1), (226648919,372756131213,1), (231207480,2027468759401,0), (232186500,2665328932351,1), 
  (239299499,978490140863,1), (242490780,177533239276,1), (242977439,1691110893938,0), (254908199,1684042189988,1), (260011199,2971873542488,1), (260906940,203227652251,1), 
  (263923499,725634364613,0), (264335400,2724121233226,1), (264921419,330761630588,1), (267195899,1551481771613,0), (270024419,1618592983088,1), (271691280,3059600263651,0), 
  (273085139,2822162777438,0), (278188139,876417581813,1), (278211780,2039289433651,1), (280230419,960679139963,0), (282195900,2038211056351,0), (284788980,3203314776901,1), 
  (285768000,607598401726,1), (292880999,1566413149613,0), (293690880,151403327776,0), (296627940,2064983846626,0), (302649480,2517404600026,1), (303628500,3155264772976,0), 
  (307412280,1687779909901,0), (310916340,2809686324376,0), (311551380,2699069699026,1), (313932780,667469079901,1), (314488440,1379073669751,0), (317504999,1313557373363,0), 
  (318695699,1614051355613,0), (320777399,2139404780363,0), (325880399,193659584738,0), (326666639,176509238063,0), (327710999,655643530238,0), (328708919,260770796213,1), 
  (331793280,3215135451151,1), (335777400,3214057073851,1), (338370480,1145584246276,0), (346637340,1437865970626,0), (350140439,2866956911438,1), (364497840,751955793751,0), 
  (369425999,1482424148363,1), (371086499,1901480382113,0), (371498400,1842236720101,1), (372277199,2201974364363,1), (374091480,3007340440651,0), (374358899,2727327789113,0), 
  (378854280,2177715750526,1), (379461899,781582593488,0), (381292499,1243566538988,0), (382290419,848693804963,1), (382358340,66045616876,0), (382993380,3189005539651,0), 
  (385930440,1869009510376,1), (387393419,2136525157463,0), (396714780,1491805573651,0), (400661219,2251310125838,1), (403790940,1183099333501,0), (407219400,470416366351,0), 
  (410791500,2273380259851,1), (413927939,2796966077063,0), (414575280,805895396776,1), (418714380,1817185185901,1), (419030939,851220881438,0), (423007499,2070347157113,0), 
  (425079900,3018082737601,0), (427940399,81674249738,1), (428110499,124601961488,0), (428652000,1587470082976,0), (432435780,119985219901,1), (438956280,2333250938026,0), 
  (440974919,2724448166213,1), (443249399,711591759113,1), (444035639,694441412438,1), (445079999,1173575704613,1), (445533480,263699733151,0), (453925199,172240167488,1), 
  (457303439,809226380813,0), (460800900,1646262383851,1), (462406439,2097057733313,0), (463393980,2811366104401,1), (463938419,2052536156213,1), (464448719,2181319291463,0), 
  (466999139,22529402438,0), (469551719,235574095838,0), (472295880,2993031203401,0), (472612439,1439143890188,1), (474654719,1523405448338,0), (475232940,1673035174126,1), 
  (478661400,960352206976,0), (481254480,2125455927526,0), (481521899,669597258488,1), (481691999,712524970238,0), (482233500,2763316100476,0), (482818439,781230047063,1), 
  (486017280,1295831237401,1), (490156380,2307121026526,0), (493093440,987124997251,1), (493558499,473667360863,1), (499114980,1439545750651,1), (501933899,2587346120363,0), 
  (503877780,609921060526,1), (508016880,1621210849651,1), (510398280,2823186778651,0), (516975480,753635573776,1), (521738280,3157587431776,0), (522622919,694713969338,1), 
  (525877380,935300672776,0), (526193939,2027066898938,1), (528258780,2137276601776,0), (530170499,12616626488,1), (531296939,81321703313,0), (534835980,67725396901,0), 
  (535273499,1300447978988,1), (535815000,705585569851,0), (540206399,2545351619738,0), (540376499,2588279331488,0), (543102840,360007121251,1), (545309399,599606424113,1), 
  (546119280,1451366424901,1), (547139999,1061590369613,0), (550412399,1887437776613,1), (552242999,2349421722113,1), (555515399,3175269129113,0), (557345999,403676526488,1), 
  (560618399,1229523933488,0), (561088199,1348086184988,1), (561598380,2797056867151,0), (564535440,1477060837876,0), (567963900,764377870726,1), (571294199,690172341863,0), 
  (571611719,123588760838,1), (574162139,1198375419938,1), (576204419,1282636978088,1), (579265139,2486206772438,1), (579775439,2614989907688,0), (581307419,2570468330588,0), 
  (582395940,791150661001,1), (584878439,669244712063,1), (585824400,78467693851,1), (586920719,753506270213,0), (588854999,1888370987738,0), (589396500,1881431587351,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 920594769649, [
  (4082400,2023650319399,0), (4807080,2597563310974,1), (8239439,345640127687,0), (9185400,1785681482524,1), (13028699,2989696839137,0), (13141980,1885523222599,1), 
  (14288400,1547712645649,0), (15013080,2121625637224,1), (18544680,817485309349,0), (21363599,1016888520887,0), (23166540,1073131831249,0), (25515000,2964327133399,1), 
  (26099939,737588800187,0), (28269540,835162994374,1), (29471699,3145232026637,0), (30889199,148068963512,0), (35345819,1046564634662,0), (38956680,3099186509974,1), 
  (42490019,1203344103662,0), (42557940,1462280870374,1), (43759980,457710201349,0), (45420480,2151044006974,1), (48681540,3116864194999,1), (63787500,2796349130899,1), 
  (66610199,931966308512,0), (68965139,1678265614187,0), (70935480,961199822599,0), (78211019,1987241448662,1), (78290399,3138699548762,1), (79681439,1913434817687,1), 
  (83178900,3185498170024,0), (86825639,2070214286687,1), (91036440,818365194124,1), (92805599,2584683210887,1), (96071519,2379190121162,1), (97160040,2472948518749,1), 
  (97541939,2305383490187,0), (100913699,1479450168512,0), (102331199,1715863653512,0), (110666099,2976631883387,0), (115402439,2697332162687,1), (119413980,317284146349,1), 
  (120191699,2107812326012,0), (121451400,3017520167524,1), (124648319,3006307997162,0), (125407980,3117361907599,1), (125707680,2287292831224,1), (127279080,119887774099,1), 
  (128526599,135004007762,0), (130510980,2879393070724,0), (131871899,1080969018137,0), (136634699,2263347513512,1), (137781000,962589270274,1), (140407139,12483756062,0), 
  (145638540,1829032842499,0), (149732399,1472917690637,1), (150922980,1927517723224,0), (151123439,247652959562,1), (159926940,2456150718499,0), (167592899,1864866363137,1), 
  (167892480,2906945018224,1), (169929900,2373604491274,0), (170654580,2947517482849,0), (172355699,3047244858512,0), (173773199,50081795387,1), (174186180,1643377154974,0), 
  (175032900,2135635654399,1), (176053500,794611267774,1), (185374019,1105356935537,0), (185453399,2256815035637,0), (186259500,318673594024,0), (186844439,1031550304562,1), 
  (189014040,1423086003124,1), (190216199,205616982887,1), (193988639,1188329773562,0), (194298480,1521570883849,1), (194598180,691501807474,0), (198199440,2288172715999,1), 
  (199701180,453532970599,1), (199968599,1702798697762,1), (206164980,2738967015724,1), (209426040,471210655624,1), (209494199,833979140387,1), (214030080,2541570643474,1), 
  (217829099,2094747370262,1), (222565439,1815447649562,0), (231679980,1549122831349,1), (235689599,2486696042762,0), (236782980,1311153994474,1), (237673980,1115624044474,1), 
  (237973680,285554968099,1), (239545080,1351726459099,1), (241574940,1882225876624,1), (242776980,877655207599,1), (248179680,3043193842474,1), (249671819,2516372156537,0), 
  (253550099,2878644715262,1), (256816019,2673151625537,1), (256895399,591033177512,0), (274676519,3065100298037,0), (274755899,982981850012,0), (275055480,1143175991974,1), 
  (276146939,2991293667062,0), (277817580,1183748456599,1), (280158480,905207155099,1), (280936199,2401773830387,1), (281349180,3113184676849,0), (282195900,371866628149,1), 
  (282920580,945779619724,0), (283291139,3148073136062,0), (285392819,66692953412,1), (291074040,3130862361874,0), (293422500,1788481115899,1), (296177040,2892893524999,0), 
  (297379199,2557309017887,1), (298525500,1550512279024,0), (298796699,2793722502887,0), (301280040,2654924688124,0), (303253319,458641625912,1), (311667480,2515440731974,0), 
  (316657199,3185671175387,1), (318430980,737229152599,1), (321113819,850590298412,1), (321692040,1703049340624,1), (323533980,499260315724,0), (326296080,539832780349,1), 
  (331399080,301863943474,0), (334517699,344043299762,0), (334630980,3061369240099,0), (334930680,2231300163724,1), (336798000,1382534276524,1), (336872639,1090342605437,0), 
  (338974319,1242538970912,0), (341901000,1144565439649,1), (342852599,1604811529637,0), (343945980,2780961516349,1), (344655540,2248977848749,0), (346118519,1399318439912,0), 
  (346197899,2550776540012,0), (351086400,2009652152524,1), (353840940,3114064561624,0), (354733139,1482291277937,1), (355042980,2109493892599,0), (355342680,1279424816224,1), 
  (360445680,1041455979349,1), (363979019,1791267112412,1), (364046940,2638126887874,1), (364058399,2942725212512,0), (365067540,1297102501249,1), (366909480,93313476349,0), 
  (368821199,891527159762,0), (370238699,1127940644762,1), (372593639,1874239950437,0), (374774580,3129493652224,1), (375070500,1214556274024,1), (378573599,2388708874637,0), 
  (380173500,976587437149,0), (381839519,2183215784912,0), (381918899,101097336887,0), (383309939,2109409153937,1), (385276500,738618600274,1), (386681699,1283475832262,1), 
  (388099199,1519889317262,0), (390454139,2266188622937,1), (392424480,2137045840099,1), (396434099,2780657547137,0), (400289580,1939649467849,1), (401170439,2501357826437,0), 
  (403521480,1465578216349,1), (403821180,635509139974,1), (404542199,1675424504762,0), (404667900,1127767639399,0), (405688500,3020319800899,1), (405959699,1911837989762,1), 
  (407422440,2232180048499,0), (408443040,891155661874,1), (414294599,3172606219637,0), (417560519,2967113129912,1), (426175139,3050085967937,0), (432155099,330978344012,0), 
  (435500399,1276943354387,0), (435799980,1731099000724,1), (436891439,51678623312,1), (441793980,1297600213849,0), (442940400,959789636899,0), (443665080,1533702628474,0), 
  (444035639,208458092312,0), (447196680,229562300599,1), (450015599,722927016512,1), (451818540,485208822499,0), (453360899,1668892026887,0), (458123699,2851270522262,0), 
  (461896139,600406764812,1), (467608680,2511263501224,1), (471221399,2060840699387,1), (472411980,3103363740724,1), (474072480,1563120998224,1), (477401699,246056131637,0), 
  (479175480,1325152161349,1), (479756639,992355437312,1), (481858319,1144551802787,1), (481937580,1365724625974,0), (487040580,1127755789099,0), (489081899,2452789371887,0), 
  (490472939,1227524640812,1), (491418900,315873960649,0), (493844699,401591319137,1), (495262199,638004804137,0), (497617139,1384304109812,0), (499718819,1536500475287,0), 
  (502645500,1732488448399,1), (504690480,135307976974,0), (505400040,2836900857499,0), (507452580,175880441599,0), (511705199,793539991637,1), (513122699,1029953476637,1), 
  (521190180,1629378988099,1), (521457599,2290721706512,0), (524723519,2085228616787,0), (524802899,3110168762,0), (525812040,1885025509999,0), (533338139,2168201454812,0), 
  (539318099,2682670379012,1), (540918000,1564510445899,0), (542584019,2477177289287,0), (546021000,1326541609024,0), (548065980,2962937685724,0), (548843699,1813850821637,0), 
  (550828080,3003510150349,0), (553168980,2724968848849,1), (554359680,1699369822474,0), (555206400,2191628321899,0), (555931080,2765541313474,1), (557178599,3074619051512,0), 
  (559162980,2291470061974,1), (559462680,1461400985599,1), (560309400,1953659485024,1), (560444519,2869125961787,0), (563063940,3058071894124,0), (564265980,2053501225099,1), 
  (564565680,1223432148724,1), (565286699,1969386009137,0), (578305019,27498086162,0), (578384399,1178956186262,1), (583147199,2361334681637,0), (589396500,920594769649,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 7022430467449, [
  (373320,8829662443999,1), (5155139,5339919598712,1), (6005639,11769744249962,0), (7063920,13775370336124,1), (7455420,1901665993624,0), (7654500,10661953854949,0), 
  (7944660,11647731923224,1), (9218639,4922048394962,1), (9407639,9464712771212,0), (9430139,14008981875587,1), (10069139,11351873046212,0), (10258139,1882372380587,1), 
  (10280639,6426641484962,1), (10376100,6973903488949,0), (10636139,10967701133087,0), (11131139,12856466136212,0), (13047660,4732637486974,1), (13052639,2991560460587,1), 
  (15479100,58809052699,0), (15887639,1070700894962,1), (16810920,3236157902374,0), (18233820,12651162000874,1), (20140139,5195494067462,0), (20990639,11625318718712,1), 
  (21913920,10333228507999,0), (22486320,6888583303999,0), (24692220,6568343759374,0), (24716639,13104236158712,1), (25515000,471288369949,0), (27589320,13985653909624,0), 
  (27929639,6256540303712,1), (28118639,10799204679962,0), (28141139,1331308742462,1), (28944720,805765062499,0), (30197639,4719852651212,1), (33339600,3880308609574,1), 
  (33464639,3173536629962,0), (34047720,7902835668124,1), (34279920,4919196759874,1), (34598639,2405192803712,1), (38851139,6529985976212,1), (38923920,1295078762374,1), 
  (39413160,11041144691974,1), (39973500,8902850884324,0), (40025639,2731594504337,0), (42599639,12553172520587,1), (43403220,9237327576874,1), (43635420,6253688668624,1), 
  (44226000,3140272187449,1), (44278139,6856387676837,1), (44516160,4126050255724,0), (44599320,4947504163999,0), (46640639,7591032212462,1), (46805220,4627264619374,0), 
  (46852139,2665800651212,1), (47072639,7965575756837,1), (47491139,8691821837,1), (47923139,383235366212,1), (51104639,6790593823712,1), (51325139,12090368929337,1), 
  (52990920,7588180577374,1), (53309639,3739684712462,1), (54160139,10169509363712,1), (54892260,4077523277224,0), (56784420,5116578319249,0), (57886139,11648426803712,0), 
  (58736639,4066086413087,1), (59057820,13379066678374,1), (59705100,10188815814574,0), (60555600,9036300075199,0), (60645420,11227703964874,0), (61036920,13366164664249,0), 
  (61949639,11230555599962,0), (62086500,6961771744324,0), (62138639,1761054934337,0), (62376660,7947549812599,0), (62459820,8769003720874,0), (62989139,8190879585587,0), 
  (63011639,12735148689962,1), (63839639,608539194962,0), (64808100,3273721378324,1), (65516220,7296248436874,0), (65563139,4000292559962,0), (65748420,4312609528624,1), 
  (66139920,6451070227999,0), (66202139,1343183730587,1), (66629160,2184971115724,0), (66769139,959011817462,0), (67619639,7388836468712,1), (70851420,11409680134249,1), 
  (71242920,13548140833624,0), (71815320,10103495629624,0), (72020639,5074176621212,0), (76918320,3188401193374,0), (77447639,5400578321837,1), (78505920,1037038479874,1), 
  (78897420,3175499179249,1), (79096500,11935787040574,1), (79386660,12921565108849,1), (80660639,12565047508712,1), (80849639,3095546843087,0), (80872139,7639815947462,0), 
  (81722639,57475556837,1), (82078139,4598535204962,1), (82108260,9233514742849,0), (83376720,11117747993749,1), (84199500,5020692604324,1), (84494639,10634559574337,1), 
  (85124639,11764609119962,0), (85345139,3052219183712,1), (85975139,4182268729337,1), (86195639,9482043834962,1), (86825639,10612093380587,0), (86921100,1332642238324,0), 
  (87181139,1140987986837,0), (87211260,2318420306599,1), (88180139,1131359618087,0), (88252920,4509991087999,0), (88452000,13270278949324,1), (88742160,243891975724,1), 
  (91463760,10568006651599,0), (92432639,5256152790587,1), (92964420,9468600994249,1), (93355920,11607061693624,1), (93928320,8162416489624,1), (96158639,6735070230587,0), 
  (96181139,11279339334962,1), (99371639,13899539417462,1), (99583139,8974307856212,0), (99678600,12069236231449,0), (100386720,2079598248124,0), (100433639,1391967465587,0), 
  (100654139,6691742571212,0), (101072639,12747023678087,0), (101499660,10980485968849,1), (101639639,12362851764962,1), (103283820,9496908398374,1), (104056139,4386711092462,1), 
  (105041639,10057820286212,0), (106040639,10048191917462,1), (106602660,4065391532599,1), (106891139,2465851526837,0), (109742220,3414090156874,0), (110365920,2568911947999,1), 
  (110565000,11329199809324,0), (110617139,3944768966837,0), (112318139,2792253227462,1), (113576760,8626927511599,0), (114845220,10511160762499,1), (114892139,12613831243712,1), 
  (115531139,9956722414337,1), (115668000,4414105373074,0), (115742639,5031490853087,1), (116041320,6221337349624,1), (118294139,10308799764962,0), (118389600,726055007074,1), 
  (118514639,1596409828712,1), (118933139,7651690935587,0), (119329920,1764943157374,0), (119365139,8026234479962,0), (119721420,3903403856749,0), (119783639,69350544962,0), 
  (119995139,9156284025587,0), (120350639,13697343673712,1), (121201139,6115003283087,1), (122767139,5721203001212,0), (124824420,11000474462374,1), (125396820,7555829258374,0), 
  (125602139,3800343435587,0), (128425500,1138534324324,0), (130499820,640734822124,1), (131029139,4126745136212,1), (131437260,12448427068474,0), (131855220,1473011016874,0), 
  (132087420,12501537150499,0), (132705720,320495277499,1), (133391639,4861389671837,1), (133818660,9221382998224,1), (134453639,6365982761837,0), (135281639,8251538308712,0), 
  (135659639,3324702019337,1), (135689760,6685848371599,1), (136250100,4547554563949,1), (136958220,8570081622499,0), (137225639,2930901737462,0), (137581920,7724903413624,0), 
  (137644139,8986182844337,0), (138706139,10490775934337,0), (138926639,1778385998087,0), (139061639,1019670540587,0), (139912139,7449495191837,1), (140502600,12797140908949,0), 
  (140792760,13782918977224,0), (140911139,7439866823087,0), (142684920,809808977374,0), (144313139,5134835344337,1), (144637139,8918784263087,0), (145163639,11564659995587,1), 
  (149715720,5294510573749,0), (149740139,5461237044962,1), (149762639,10005506149337,0), (150828660,183233252599,1), (152612820,12711820723999,1), (152953139,12625706231837,1), 
  (153142139,3156205566212,1), (153260100,9521569860199,0), (153520139,12241534318712,1), (153803639,5043365841212,0), (153968220,13544096918749,0), (154818720,12391581179374,1), 
  (155641500,6294525789949,0), (156566639,5395443191837,1), (157417139,11825267843087,0), (157637639,3112877906837,1), (158363100,2606475423949,1), (158623139,8783987100587,1), 
  (158771639,2344534080587,1), (159303420,3645363574249,1), (159622139,8774358731837,0), (159694920,5783824273624,0), (159894000,531947093074,1), (160744500,13391596395574,1), 
  (163874639,12899151904337,1), (164198639,2670935781212,1), (164997000,7629017698699,1), (168658920,4979855482999,1), (169050420,7118316182374,1), (169539660,2852217070099,0), 
  (170473320,2521155238999,0), (171664139,13960198140587,0), (171828720,3353431433749,0), (172096139,322576643087,0), (172941660,12254319154474,1), (174725820,10770741583999,1), 
  (175498139,12029710206212,0), (176931720,10450502039374,0), (178333139,10108850640587,0), (180476100,665396283949,0), (180766260,1651174352224,0), (181184220,4687923342499,0), 
  (181807920,3842745133624,0), (182007000,12603032994949,0), (186311639,1700396211212,1), (186519420,8801355039874,0), (187400160,6673716626974,0), (188035139,5092149576212,1), 
  (189956639,9239408942462,0), (190586639,10369458488087,1), (190771920,3038776342999,0), (191437139,2787118097462,1), (191652660,911137930099,1), (191792639,7328177745587,1), 
  (192586320,580076098999,1), (195054660,10313240014474,1), (195874920,10135846948624,1), (196266420,12274307647999,1), (196465500,7022430467449,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 10935004748153, [
  (209700,1025230874153,0), (850500,8629973269403,1), (1400519,7603173774439,1), (2542079,5122097201464,1), (3039419,10053015919189,0), (5858039,10592833622614,0), 
  (7474979,12449670954964,0), (8782200,5816307164153,1), (10280639,4599751777864,0), (10302419,9552340744189,0), (10483200,1206244206653,1), (10750619,13615704924064,0), 
  (11056500,8993925608153,1), (11285100,13045093854278,1), (11897579,6456589110214,1), (11907000,6688894129403,0), (12577979,5534576518714,0), (14533139,12849338122864,1), 
  (15383639,11696822383489,1), (15796919,6777444870439,1), (15853619,6700610487814,0), (15859019,2022571246939,1), (16830479,13784162863714,1), (17000579,13553659715839,1), 
  (17287200,10790322460403,0), (18137700,8485290981653,0), (18988200,6180259502903,0), (19261019,11424673331314,1), (19636139,5934243686614,0), (20106119,938031790939,0), 
  (20412000,11662909425653,1), (20899919,13874515476064,1), (21262500,9357877946903,1), (22113000,7052846468153,0), (27216000,7234822637528,1), (28066500,4929791158778,1), 
  (28343700,8849243320403,0), (28616519,12759165240064,1), (29767500,319728201278,0), (32223539,2889175785739,1), (33074039,1736660046364,1), (33719519,5844070803814,1), 
  (36571500,9903806455028,0), (36646139,10908258982864,1), (36848700,13823258616653,0), (37326539,9986246391364,0), (37518419,696167167939,0), (37909919,4836365730439,1), 
  (37982700,10749883311653,1), (38272500,5293743497528,1), (38943479,11843083723714,0), (42451200,12651486139778,1), (43366079,5850001878964,0), (44503200,7090140349778,1), 
  (45076500,865656709403,1), (45637200,4016765044778,0), (45927000,12572790272528,0), (46487700,1711733566028,0), (46873919,2030659076689,1), (47265419,6170857639189,1), 
  (47628000,7962727315028,0), (48469079,12947072484589,1), (50105700,5918367872903,0), (50729519,10818086100064,0), (51104639,5327656455364,1), (53858700,9759124167278,1), 
  (54992700,6685748862278,1), (56803979,1652418238714,0), (58759139,8967179842864,0), (59439539,8045167251364,1), (60022919,2895286590439,1), (60079619,2818452207814,0), 
  (60085019,12152578008814,1), (60311700,6282320211653,0), (61056479,9902004583714,1), (62363700,720974421653,0), (64332119,11068038552814,0), (64348200,9354732679778,0), 
  (64734419,5852158633564,1), (66159479,2986910147464,1), (66329579,2756406999589,1), (67966200,13561366986653,1), (68986919,89579936689,0), (69435119,4152944116564,0), 
  (70582079,11005993344589,1), (70868700,5694989717903,0), (72002700,2621614412903,1), (72197039,4769596202614,1), (72842519,8877006960064,0), (72853200,316582934153,1), 
  (73703700,12023716497278,0), (74089919,7186650542314,0), (74481419,11326849104814,1), (75620700,6828248719778,0), (76471200,4523217241028,1), (76619639,12788679399739,0), 
  (78172200,13925319325403,0), (78790619,5487436025314,1), (81358200,5290598230403,1), (81744419,10826173929814,0), (82135919,954207450439,1), (82192619,877373067814,0), 
  (82198019,10211498868814,0), (82208700,2985566751653,0), (82498500,11541591979403,0), (83339579,7730422295839,1), (85826700,7192201058528,0), (86129100,6372634310528,1), 
  (86979600,4067602831778,1), (87301019,3296404432564,1), (89012700,12569645005403,1), (89302500,7113505191278,0), (90713700,7959582047903,1), (90908039,7438580020114,1), 
  (91078139,7208076872239,1), (91491419,2288699359189,1), (91564200,5654550569153,0), (92695079,9064914204589,0), (92933100,1944547522403,0), (94331700,12166216354778,1), 
  (94634100,11346649606778,0), (95182200,9861184876028,1), (95330639,1445498175364,1), (96032700,7556153397278,1), (96594419,9385769964814,1), (98368200,1226463781028,1), 
  (99218700,12933597344153,0), (100069200,10628565865403,0), (100903619,3546356885314,1), (103139100,2308499861153,0), (105452579,5789343155839,0), (106132979,4867330564339,0), 
  (106873200,6200479077278,1), (108223200,2541698952278,1), (108768539,11260079576989,1), (108960419,1970000353564,1), (109073700,236667473528,1), (109414019,1355325292564,1), 
  (109943100,11892578114903,1), (110555579,12886413761464,0), (111341700,8102081905403,1), (113021039,5497500880114,0), (113042700,3492018947903,1), (113191139,5266997732239,0), 
  (113604419,347620219189,0), (116228700,8869462894778,1), (116728200,7515714248528,1), (117578700,5210682769778,1), (118315919,3304492262314,1), (118448100,2854428369278,0), 
  (118764119,7367856442189,0), (119298600,549396890528,0), (120149100,12256530453653,1), (120697200,10771065722903,1), (121850100,7646467496153,1), (124733700,13843478191028,0), 
  (125778539,2221929831364,1), (126083700,10184698066028,0), (126934200,7879666587278,1), (127274519,5176824849439,1), (127671419,4638984171064,0), (127803600,5523412186778,0), 
  (129202200,1732915977278,1), (129504600,913349229278,0), (130052700,13440049540403,1), (130201139,10241013028489,0), (130881539,9319000436989,0), (131464919,4169119776064,1), 
  (131527019,13426411194439,0), (133738200,3451579799153,1), (134588700,1146548320403,1), (135304139,3325918592239,0), (135325919,8278507558564,0), (135439200,12853681883528,0), 
  (135717419,12418706121064,0), (135774119,12341871738439,0), (136308600,10497427483028,0), (137771579,4030240185214,0), (138009600,5887364525528,1), (138860100,3582333046778,0), 
  (139556639,11575504937239,1), (140428919,1363413122314,1), (140820419,5503611684814,1), (142594200,7474312262903,0), (143093700,6120563616653,0), (143944200,3815532137903,0), 
  (145129619,13676363647189,0), (145531919,8460483727939,0), (145923419,12600682290439,0), (147136500,4505180096903,0), (147365100,8556348343028,0), (148215600,6251316864278,0), 
  (149387519,3235745709439,0), (150232619,6761269210939,0), (151598700,11094578912903,0), (152994539,7377921296989,0), (153186419,12100007115439,0), (153367200,6301576949153,0), 
  (153577919,2228040636064,0), (153640019,11485332054439,0), (153940500,77093308778,1), (154781579,9004255481464,0), (155870100,13530363639278,1), (160954200,13763562730403,0), 
  (161669639,9634425797239,0), (161872200,11275592245403,1), (162445500,5051108605028,1), (162655200,9153499772903,1), (162933419,3562532544814,1), (163296000,2746077126278,1), 
  (163524600,6797245372403,1), (165225600,2187182414903,1), (166772639,2719331360989,1), (167242619,11735284507189,1), (167644919,6519404587939,0), (168036419,10659603150439,1), 
  (168093119,10582768767814,0), (170377200,2237442499778,1), (171227700,13944576062903,1), (171500519,1294666569439,0), (171801000,7720092422528,0), (172029600,11771260668653,1), 
  (172345619,4820190070939,0), (172651500,5415060943778,1), (172880100,9466229189903,0), (173492579,11673239298964,1), (173502000,3110029465028,0), (174581100,4856166232403,1), 
  (175753019,9544252914439,0), (176724479,7293679489339,0), (176894579,7063176341464,1), (179360039,13686428501989,1), (179455500,986974155653,0), (179530139,13455925354114,0), 
  (179665200,5089365323528,1), (180306000,12694107718778,0), (180856019,2629158478189,0), (181156500,10389076240028,1), (182857500,5779013282528,0), (184463039,6771334065739,1), 
  (185046419,1621453404814,1), (185103119,1544619022189,1), (187319700,12368412098528,0), (187387200,12185473092278,1), (188170200,10063380619778,1), (188237700,9880441613528,1), 
  (189088200,7575410134778,1), (189355619,9794205367189,0), (189890100,5402094740528,0), (190206119,8641689627814,0), (190512000,13058060057528,0), (191353079,1482573813964,0), 
  (194010419,12827911792939,0), (194401919,2955945313564,1), (195605579,9732160158964,0), (195892200,3147323346653,1), (196465500,10935004748153,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 2342124985432, [
  (7729139,1827521070491,1), (10410120,24987239502457,0), (21201059,16480242228566,1), (42559020,6644041629457,1), (52125239,5976577732241,1), (55112400,21340437068182,0), 
  (59705100,18719980229182,1), (62535359,4688186453066,1), (74707920,13522740831832,0), (75088739,24647332710116,1), (76238820,4241956193707,0), (79300620,10902283992832,0), 
  (82362420,17562611791957,0), (88792200,18938351632432,1), (90323100,9657566994307,0), (90397739,3465306594866,0), (93384900,16317894793432,0), (96446700,22978222592557,1), 
  (111449520,17780983195207,1), (112980420,8500198557082,0), (116423039,12855276934616,0), (119484839,3574492296491,1), (125533800,23196593995807,0), (126833159,11566885655441,1), 
  (127064700,13915809357682,0), (129894959,2286101017316,1), (142448339,22245247274366,0), (145129320,15378897759457,0), (158982059,2395286718941,0), (181945559,21066041696816,1), 
  (183708000,23633336802307,1), (200622539,22463618677616,0), (212869739,10562377200491,1), (215856900,5290138929307,0), (215931539,1281592562366,0), (217387800,21231251366557,1), 
  (218993339,17222704999616,1), (223279859,9273985921316,1), (226341659,25215098358566,0), (229403459,15934313720441,0), (238514220,4132770492082,0), (238895039,19952347540241,0), 
  (240045120,20073882929332,1), (241956839,10671562902116,0), (249305159,18663956261066,0), (249536700,2888053493557,1), (252366959,9383171622941,1), (252598500,9548381292682,0), 
  (264920339,4120420804616,0), (267982139,20061533241866,1), (272194020,1730685056332,1), (273724920,17671797493582,1), (283216500,485968057807,0), (287809200,23087408294182,0), 
  (290639459,6871900485566,0), (304342920,8609384258707,1), (318427200,14024995059307,0), (319726559,6981086187191,1), (332279939,1718335368866,1), (338403539,8378663167991,1), 
  (342690059,429944089691,1), (353637900,2342124985432,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 12141639915637, [
  (2347499,15019557067631,0), (3941460,18113231241337,1), (8189219,18771039126956,1), (8675219,17698246280831,0), (14555700,7573171511137,0), (16086600,23514283948387,0), 
  (16125480,13590170223862,0), (17656380,4309385585737,1), (18497279,6862518603056,0), (20718180,10969713384862,1), (21559079,22803631040306,1), (22963500,24261252796012,1), 
  (23498219,22810910087081,1), (24620879,13522846402181,0), (27046019,12457332602831,0), (28372799,24409527407381,0), (37621260,15711145805587,0), (43681799,3227501292131,0), 
  (44522579,16252488942806,0), (46704600,14451870713512,0), (48235500,5171086075387,0), (49766400,21112198512637,1), (49805280,11188084788112,0), (50009519,5906190505331,0), 
  (51336180,1907300149987,0), (52867080,17848412587237,1), (54397980,8567627949112,0), (55112400,5918054923012,1), (58174200,12578382722137,1), (62115660,18549974047837,1), 
  (69707099,12617471631881,1), (72487019,427841253956,0), (72768899,3336686993756,0), (75548819,16368953691206,1), (76671479,7080890006306,1), (79096619,6015376206956,0), 
  (81915300,2769000639637,1), (83446200,18710113076887,1), (86546880,15446327151487,1), (88918679,20401545604556,0), (91343819,19336031805206,0), (91854000,10176297286387,0), 
  (94264560,206776174837,1), (95795460,16147888612087,0), (98794199,12726657333506,1), (101574119,537026955581,0), (101855999,3445872695381,0), (105121919,15405346546706,1), 
  (114943979,4569618868931,0), (115595100,366915203887,1), (116883119,4576897915706,1), (117126000,16308027641137,0), (118656900,7027243003012,0), (119944919,20518010352956,1), 
  (120187800,22968355440262,1), (124002900,17054996488762,0), (124819499,22116627673256,1), (125533800,7774211850637,0), (126413460,7085475377212,0), (128595600,14434539649762,1), 
  (132537060,20406130975462,0), (140128499,934601558006,1), (140969279,13959589208681,0), (142908419,13966868255456,1), (144031079,4678804570556,0), (146456219,3613290771206,1), 
  (149518019,19554403208456,0), (152336700,4625157567262,0), (156278279,17999460168806,1), (161624160,20624502378712,0), (166153799,10324571897756,0), (168933719,23356838595206,0), 
  (175300200,16744770447637,0), (175339080,6820656723112,0), (175543319,3722476472831,1), (176869980,22761769160362,0), (179931780,4200199884112,0), (183708000,8210954657137,1), 
  (184242719,2174812479956,1), (188427179,8827861232306,1), (192179099,19714542237506,0), (196834860,8941632304837,1), (198020819,23466024296831,1), (198365760,24882744742087,0), 
  (201568619,13112446812581,1), (208328879,11557503772931,0), (208980000,14342685011887,0), (210268019,11564782819706,1), (210549780,20359683724612,0), (213329819,2283998181581,1), 
  (213815819,1211205335456,0), (214452479,18217831572056,1), (215856900,15089653859512,1), (216877619,17152317772706,1), (218918700,21749981658637,1), (236293319,20954753159456,0), 
  (237415979,11666689474556,0), (239355119,11673968521331,1), (240477779,2385904836431,0), (241128900,21221384214262,1), (242659800,11940599576137,0), (244190700,2659814938012,1), 
  (244229580,17957598288862,0), (245760480,8676813650737,0), (252724979,15706560434681,1), (254129400,10067111584762,1), (255009060,9378375111337,0), (256539960,97590473212,0), 
  (259538699,17312456801756,1), (262318619,5122826423831,1), (265380419,21063938861081,0), (265662299,23972784600881,1), (265866419,19991146014956,1), (279401400,16198841939512,1), 
  (279440280,6274728214987,0), (280689419,25103809821206,1), (280932300,6918057301387,1), (281812079,15815746136306,1), (284237219,14750232336956,0), (284747400,1004698349887,0), 
  (286278300,16945810787137,0), (287157960,16257074313712,1), (287809200,7665026149012,0), (288625799,17421642503381,0), (291687599,8140857865256,0), (291750660,13636617474712,1), 
  (303652919,18552667723706,0), (303934680,9113556457237,1), (307200719,8199090239456,0), (310262519,24140202676706,0), (313081200,13796756503762,1), (317712899,17530828205006,1), 
  (320837760,13854988877962,0), (321489000,5262940713262,1), (322368660,4574204239837,0), (323899560,20515316677087,1), (325430460,11234532038962,1), (326961360,1953747400837,1), 
  (329960099,5629586727881,1), (332740019,18661853425331,1), (333021899,21570699165131,0), (333862679,9373789740431,1), (336083580,15992255659612,1), (339145380,22652583458737,0), 
  (346109879,22694445338681,1), (353637900,12141639915637,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 3072432903772, [
  (14730779,8540234898311,1), (24494400,5911261146022,0), (26977979,21860890496561,0), (30039779,12580105858436,1), (40449899,11291714579261,0), (58174200,3509175710272,1), 
  (66475199,20681684919011,1), (77769720,20913376549297,0), (79300620,11632591911172,0), (80831520,2351807273047,0), (82090379,6138149462561,1), (89438699,14130542821511,1), 
  (94337579,19458805060811,0), (96446700,23708530510897,0), (109918620,2570178676297,1), (114511320,25171618912672,0), (124002900,7985789476897,0), (125533800,23926901914147,1), 
  (126486479,10287206124311,0), (128595600,5365332637897,0), (130772999,2338487046011,1), (145129320,16109205677797,1), (146660220,6828421039672,1), (152511779,19677176464061,1), 
  (159213600,21524816478397,1), (159860099,2447672747636,1), (160744500,12244031840272,1), (178537079,3845249728436,0), (183708000,24363644720647,0), (190784279,17165905326686,0), 
  (201194399,15877514047511,1), (204562379,13235220068186,0), (216809579,1333978591061,1), (217387800,21961559284897,0), (218918700,12680774646772,1), (219871379,17275091028311,1), 
  (222933179,7994306390186,0), (235452420,23424647686672,0), (251067600,19559473849147,1), (254129400,997904572897,1), (271921979,10833134632436,0), (284169179,24153790230686,1), 
  (287809200,23817716212522,0), (289340100,14536931574397,0), (294579299,22865398951511,1), (304342920,9339692177047,1), (310194479,8321863495061,0), (319958100,5474518339522,1), 
  (320604599,7033472215886,1), (326728199,13693800015011,0), (339281579,8431049196686,0), (353637900,3072432903772,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 12172731400208, [
  (74639,10923800277079,0), (2237339,24500955618829,0), (2456039,14065922134954,0), (4740120,37492491215558,0), (7729139,24026084472079,1), (10110539,27168206329954,0), 
  (12000960,8782890871133,1), (15383639,37128368667079,0), (17765039,40270490524954,0), (20049120,5828637744308,0), (21432600,26694429716333,0), (23669820,5946488977808,0), 
  (29087100,10862502980708,0), (33074039,24438563789329,0), (36741600,37067071370708,0), (50667120,26573921053058,1), (53656139,18566799390829,1), (54287820,26691772286558,1), 
  (55818839,32143954732579,1), (58321620,10741994317433,1), (61310639,31669083585829,0), (65582460,24068889098633,0), (65976120,36946562707433,1), (68965139,2734872655204,1), 
  (71346539,5876994513079,1), (75014100,41980427943833,0), (77251320,21232487205308,0), (78272039,25738393570579,1), (78782339,29414312191954,1), (81285120,5282709236183,1), 
  (82422360,14460547355633,1), (84905820,5400560469683,0), (86436839,480101261329,1), (86655539,32081562903079,1), (90323100,10316574472583,1), (97731360,24833189010008,1), 
  (101964539,16249636167454,1), (104248620,41859919280558,0), (104297220,32551404940433,0), (111903120,26027992544933,1), (113040360,35205830664383,1), (114892139,39312082699579,1), 
  (117273539,417709431829,1), (122546639,10377871768954,0), (123178320,10313917042808,1), (124199039,20279108489329,0), (127212120,36400634199308,1), (131853539,33381392684329,0), 
  (132582539,26622277821829,1), (134915220,11260193123558,1), (137781000,21453516038333,1), (138487320,20686558697183,0), (140018339,8123100375079,0), (142521120,4736780728058,1), 
  (143658360,13914618847508,0), (147891539,10790351086204,1), (150224220,21632834777933,0), (155327339,34327668765079,1), (155546039,23892635281204,1), (157878720,5800908042308,1), 
  (160744500,15994230957083,1), (162471539,1717539213079,1), (164974320,33962153529683,0), (165533220,32005476432308,1), (166621860,8455333766258,1), (168399000,162304221458,0), 
  (168473639,4918586687704,1), (169105320,41431842005933,1), (170126039,14819823408079,1), (173139120,25482064036808,0), (173187720,16173549696683,0), (174276360,34659902156258,0), 
  (176053500,26366872611458,0), (176759820,25599915270308,1), (177780539,27922107603079,0), (178509539,21162992740579,0), (180283320,2298300058433,0), (183708000,10534945875833,0), 
  (185945339,2663815293829,0), (188448120,35854705691183,1), (188496720,26546191351058,1), (191362500,36739514265833,0), (193818539,5331066004954,1), (195592320,12670941712808,1), 
  (199017000,20907587530208,1), (200744039,25192465062454,0), (201473039,18433350199954,0), (206671500,5075660794583,1), (206746139,28393512537079,0), (209127539,31535634394954,0), 
  (210901320,23043583367183,0), (216053039,9360538326829,1), (218555820,7211656631558,1), (219114720,5254979534183,0), (222686820,14681345107808,1), (223707539,22462822521829,1), 
  (224436539,15703707659329,1), (233864820,17584298285933,0), (235512360,34113973648133,1), (237289500,25820944103333,0), (237364139,38766154191454,1), (239016539,6630895786204,1), 
  (239745539,41908276049329,1), (241519320,1752371550308,0), (242078220,41832189578558,1), (245018639,9831943260829,0), (246671039,19733179981204,0), (247181339,23409098602579,0), 
  (249173820,27956939940308,0), (252673139,22934227455829,0), (254835839,36511382797579,1), (255054539,26076349313704,0), (256828320,12125013204683,0), (257387220,10168336107308,0), 
  (260327639,36036511650829,0), (264599460,32803745228633,0), (266130360,12822761831258,1), (266376600,24510715683833,1), (267982139,7102300720204,1), (269634539,17003537440579,1), 
  (274031100,8678788948208,0), (275636639,20204584915204,0), (277289039,30105821635579,0), (277799339,33781740256954,0), (278018039,23346706773079,1), (279791820,6665728123433,1), 
  (281439360,23195403485633,1), (283291139,33306869110204,1), (284943539,1171610704954,1), (285453839,4847529326329,1), (285672539,36448990968079,1), (287562960,27344460147383,1), 
  (288005220,30913619416058,0), (289340100,19051430602583,0), (292598039,14273894899954,1), (293327039,7514780037454,0), (300252539,27376179094954,1), (300762839,31052097716329,0), 
  (300981539,20617064232454,1), (304649100,29424072256958,1), (306254639,30577226569579,0), (307907039,40478463289954,0), (308417339,2117886785704,0), (310409820,27411011432183,1), 
  (312303600,13592145521333,0), (316071839,15220170980704,1), (316290539,4785137496829,0), (323216039,24646536554329,1), (323726339,28322455175704,0), (323945039,17887421691829,1), 
  (326229120,3098995203683,1), (336872639,40949868223954,0), (339035339,12490528440079,0), (339254039,2055494956204,1), (341144460,593963249258,1), (341538120,13471636858058,0), 
  (342921600,34337428830083,1), (345158820,13589488091558,0), (353834039,35019178208704,0), (354563039,28260063346204,1), (356453460,10966604903633,0), (367490639,9286014752704,0), 
  (369653339,22863170094454,1), (369872039,12428136610579,1), (371762460,21339246558008,1), (375145139,22388298947704,0), (375776820,34334771400308,0), (379810620,18384993431183,1), 
  (387465120,2553066695558,1), (390379500,3437875270208,0), (390454139,6556372212079,0), (392616839,20133527553829,1), (392835539,9698494069954,0), (398740320,28875486319058,0), 
  (405763139,32760940602079,1), (408144539,35903062459954,1), (410428620,39130276739933,1), (413417639,3826729671454,1), (419220360,32476188123758,0), (421703820,23416201237808,0), 
  (430379039,39932534781829,0), (432881820,26319154415933,0), (434529360,812334652508,0), (436306500,34555800233333,1), (437012820,33788842892183,0), (438762539,4239208988704,1), 
  (441046620,17839064923058,0), (442183860,27016903042508,0), (443961000,18723873497708,0), (444035639,14199371325829,0), (444667320,17956916156558,1), (445688039,24100608046204,1), 
  (448190820,36691796070308,0), (453342539,37202892241204,0), (456355620,28211706577433,1), (459976320,28329557810933,0), (461507339,11944599931954,1), (461726039,1509566448079,1), 
  (468651539,21370965505579,0), (469380539,14611850643079,0), (474653639,24572012980204,0), (476816339,38149168321954,0), (479367720,13443907156058,0), (480456360,31930259615633,0), 
  (491615039,18641322964954,0), (492125339,22317241586329,1), (494676720,23816548810433,1), (495765360,266406144383,0), (501772320,9941299172183,1), (502331220,7984622074808,0), 
  (505271639,34944654634579,1), (506924039,2809396229329,0), (507653039,38086776492454,1), (509985720,34189190464808,0), (511320600,22327001651333,1), (512851500,2346018253958,1), 
  (512926139,6010443703954,1), (514578539,15911680424329,1), (515088839,19587599045704,0), (517081320,20313940826558,1), (518728860,36843616188758,0), (520506000,28550586643958,0), 
  (520580639,19112727898954,0), (522233039,29013964619329,0), (522962039,22254849756829,1), (524735820,4482014090933,1), (525294720,2525336993558,0), (528160500,12718659908333,0), 
  (530397839,3755672310079,1), (532390320,30686582480933,1), (534037860,5179762717508,0), (537542039,13182037883704,1), (538271039,6422923021204,0), (540603720,12897978647933,1), 
  (545196539,26284322078704,0), (545925539,19525207216204,0), (549346860,15552404371883,1), (552851039,39386606273704,1), (555912720,23270620302308,1), (557247600,11408431488833,0), 
  (558778500,33463943217083,1), (561234539,3693280480579,1), (563008320,9395370664058,0), (564902100,37612999878833,0), (568160039,23554679538079,0), (568670339,27230598159454,1), 
  (570779460,30074102688008,0), (576324839,40332882354454,0), (578317320,19768012318433,1), (578433960,14242175952383,0), (585971820,3936085582808,1), (589396500,12172731400208,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 48132895154941, [
  (2418239,17265011352233,1), (4818960,15746419277416,1), (7521239,54626118741608,1), (13142520,31594086174016,0), (14325239,31146526836608,1), (15024960,278444880541,0), 
  (15309000,52416334218691,0), (24142439,36533688029483,1), (25114320,9174399913891,0), (28856520,38317650136516,0), (65938320,2273303644516,1), (66339000,30047263552441,1), 
  (68757239,8222195550983,1), (69275520,28976428968391,0), (71157960,52631588993041,1), (74783520,51167967327766,1), (75172439,25349152696358,1), (76144320,41776130565766,1), 
  (80664239,22103711035358,1), (84989520,35699992930891,0), (95973239,24245430567233,1), (111981960,45730492723666,1), (112821239,5370346791608,0), (116223239,48601352157233,1), 
  (121326239,30991658228483,0), (122472000,27429606346816,1), (125408520,26358771762766,0), (127649639,6552888228608,1), (132277320,39158473360141,1), (132752639,43913995617983,0), 
  (135096239,54150181067858,1), (135614520,10890797365891,0), (136635239,33133377760358,1), (141122520,33082335725266,1), (148061639,46055715149858,1), (151603920,10478318048641,0), 
  (154110600,28952606902816,0), (155508239,38682206670983,1), (156820439,18448056426983,1), (168399000,40279923538066,1), (177232439,2980082030108,1), (181946520,26181239455891,0), 
  (193988639,52480873745483,1), (199572239,35830357911608,1), (202974239,24090561959108,0), (207736920,7860660843016,0), (209297639,54622593277358,0), (214326000,53130240729316,1), 
  (214400639,37012899348608,1), (221847239,29639390869733,1), (223159439,9405240625733,1), (228651239,6159798964733,0), (232571520,1372043890891,1), (238079520,23563582250266,1), 
  (245499239,42255516507233,1), (248285520,8095607853391,0), (249063239,45662625885983,1), (251067600,19433853427816,0), (260989560,6798791010916,1), (263869920,5243003637391,1), 
  (265911239,26787542110358,1), (275636639,45579777476108,1), (288704520,53725188003391,0), (294990239,52087784481608,1), (296048639,30111803079233,0), (303495239,22738294600358,0), 
  (307200600,16816196222191,1), (309796920,18093320828641,0), (309910439,39865251745733,0), (310299239,54229504013483,0), (315402239,36619810084733,1), (325219439,42006971277608,1), 
  (331695000,12675538460566,1), (335652239,6004930356608,1), (336872639,54146655603608,1), (341500320,24404405473891,0), (344837520,51107530797766,1), (347559239,19886445840983,0), 
  (349422239,29163453195983,0), (362387639,21068987277983,1), (369834239,13695478799108,0), (371146439,48432129873233,0), (377622000,25525855651816,0), (393486239,26311604436608,1), 
  (408314639,27494145873608,1), (413898239,10843630039733,0), (414363600,46800269668441,1), (416959920,48077394274891,0), (417300239,54074635405358,0), (423623639,29635865405483,0), 
  (428726639,12026171476733,1), (433470960,25741110426166,0), (436173239,4652662997858,1), (443560320,34637065459516,1), (443676960,10273136029291,1), (444035639,14167891008608,0), 
  (452794439,41531033603858,0), (453766320,19169091062641,0), (470212560,47015524442791,0), (473092920,45459737069266,1), (480237239,1800814238483,0), (483639239,45031819604108,1), 
  (489962639,20593049604233,0), (494590320,12267994793266,1), (497409239,13219541125358,1), (499809960,7655478823666,1), (503435520,6191857158391,0), (504051239,29563845207233,0), 
  (510374639,5125075207358,0), (513641520,45694684079641,1), (517821239,52722368046608,0), (519133439,32488217802608,0), (524625239,29242776141608,0), (529728239,11633082212858,1), 
  (539545439,17020243405733,0), (540633960,754382554291,0), (540918000,52892271892441,1), (541473239,10367692365983,0), (549978239,35989003802858,0), (550723320,9650337587641,0), 
  (555942960,5037821618041,0), (560929320,49153164508891,0), (561404639,48911341192358,1), (561885239,49870519287233,0), (564266520,20885488514641,1), (565287239,38130723334733,0), 
  (569774520,43077026874016,1), (582478560,41780210031541,0), (585358920,40224422658016,1), (596766960,53107526666791,0), (606856320,7032680382016,0), (622640639,2507418001733,1), 
  (625907520,40459369668391,1), (626182920,33323326388641,0), (645396239,52246430372858,0), (650499239,34636736444108,1), (651811439,14402586200108,0), (663464639,26542270526108,0), 
  (667120439,16544305731983,0), (670911239,19168762047233,0), (672223439,53905413121358,1), (677715239,50659971460358,0), (682315920,30705669183016,0), (689925600,13960570179691,0), 
  (692521920,15237694786141,0), (697965239,20045091732233,0), (714975239,16316913287858,0), (717356520,8749077834016,1), (718377239,4577117335358,0), (719122320,1797365970766,1), 
  (733070520,15472641796516,0), (735568560,29643799350916,0), (735852600,26810887370941,1), (738951239,4256048269733,1), (744054239,41617155659108,0), (754959960,5751728128666,1), 
  (760347000,22670229609316,1), (763283520,21599395025266,1), (765165960,45254555049916,1), (770152320,34399096622641,1), (778997520,28322958987766,0), (779613239,13143995462858,0), 
  (781314239,7274097486608,1), (791985600,24193230165316,1), (794581920,25470354771766,1), (801907560,11558167748416,0), (806274000,35520546800566,1), (816195960,22885484383666,0), 
  (816480000,20052572403691,1), (825313439,20351807121983,0), (825702239,34716059389733,0), (830805239,17106365460983,1), (837912600,37043547356566,0), (845611920,3101284105516,0), 
  (845952239,4101179661608,0), (847834560,24408484939666,1), (857378639,17023517051108,0), (862407000,32902889594941,1), (864825239,9650008572233,1), (870446520,51583468471516,0), 
  (872212320,44631756608266,0), (872613000,17434915198066,0), (877790639,1555542654233,0), (881446439,46528379178233,0), (882418320,29163782211391,0), (885755520,896106217141,0), 
  (886160520,3336231115891,0), (886549439,28918685249483,0), (891652439,11308991320733,1), (892041239,25673243588483,1), (901744920,483626899891,1), (918255960,33118144369291,1), 
  (918540000,30285232389316,0), (923717639,7980701249858,0), (928345320,42014099402641,1), (929301239,46300986734108,1), (932087520,16186548307141,0), (932703239,34561190781608,0), 
  (939026639,10122420781733,0), (942293520,718573910266,1), (944129639,47483528171108,0), (946473239,2748912302858,1), (947671920,13333944091141,1), (952888439,19875869448233,1), 
  (954997560,54392558385916,0), (955281600,51559646405941,0), (957877920,52836771012391,1), (958380239,16630427787233,1), (966885239,42251739224108,1), (968197439,22017588980108,0), 
  (969570000,7916161723066,0), (973300439,4407895051358,0), (974388960,30500487163666,0), (978792239,1162453390358,1), (979375320,19645028736391,0), (982712520,46348154060266,1), 
  (984953639,16547579377358,1), (988220520,13568891101516,0), (988609439,6549614583233,0), (990056639,53908686766733,0), (990537239,54867864861608,0), (992918520,30880179663391,1), 
  (995640239,37258170932858,1), (998426520,53071718022766,0), (1001208600,9439162279066,0), (1003804920,10716286885516,1), (1010468639,38440712369858,1), (1011414600,48941989200316,1), 
  (1025418960,8131416497416,1), (1040028239,9729331517858,1), (1054559520,50454060817141,0), (1054834920,43318017537391,0), (1054948439,52477600100108,0), (1056876239,45825049060358,0), 
  (1057057560,9654417053416,1), (1057341600,6821505073441,0), (1071704639,47007590497358,1), (1077288239,30357074663483,1), (1081551960,5513759291791,0), (1085793239,1007584782233,0), 
  (1094978520,41112839649016,1), (1100875439,3931957377608,0), (1108371600,39423235725316,1), (1110967920,40700360331766,1), (1113190560,7036759847791,1), (1121287439,43434784298858,0), 
  (1126779239,40189342637858,0), (1137568320,27260031516391,1), (1137969000,63190106191,1), (1143627239,21314258862233,1), (1146008520,18743768982766,0), (1147774320,11792057119516,1), 
  (1151516520,40935307342141,1), (1158455639,22496800299233,1), (1160799239,32732985749108,1), (1164504600,36805578519691,1), (1178793000,48132895154941,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 21249700025179, [
  (74639,27047911404827,0), (997920,36978911322979,1), (1775639,54890265319202,1), (2621160,27503672149579,1), (3233639,10696052756702,1), (3476639,3330350662952,0), 
  (3913920,19006598214229,0), (4422600,54866764381054,1), (4594320,73041388773979,1), (4934639,38538406671077,0), (6123600,31149203639179,1), (6295320,49323828032104,1), 
  (6635639,66380760585452,1), (6878639,59015058491702,1), (7461720,73895810216854,0), (8336639,14820845929202,1), (8505000,61466433457054,0), (8579639,7455143835452,0), 
  (9425160,12035697752704,0), (9525600,63116350726054,0), (10206000,37748872715179,0), (10717920,3538623817354,1), (11981639,63139851664202,1), (12418920,59223331646104,1), 
  (12927600,15681229242304,1), (13099320,33855853635229,1), (13439639,18945639101702,1), (14265720,58427835819979,0), (14800320,10138292893354,1), (15309000,45998459060179,1), 
  (15383639,39422290922327,0), (15820920,11788210162354,1), (16841639,74630346930452,0), (17084639,67264644836702,1), (18202320,42105439980229,1), (18542639,23070432274202,0), 
  (18711000,77965606147054,0), (21409920,69977256702979,0), (21944639,78755140102952,1), (22187639,71389438009202,0), (22770720,19242300681229,1), (23645639,27195225446702,1), 
  (24325920,52004943594229,1), (25346639,55037579361077,1), (25754760,38434374056704,1), (27047639,3477664704827,1), (27873720,27491887026229,1), (28136160,68751603874579,0), 
  (28991639,23954316525452,1), (29428920,60254529939229,0), (29837160,45034043132704,0), (30449639,59162372533577,1), (30692639,51796670439827,1), (30857760,46683960401704,1), 
  (31615920,7074160822354,1), (32150639,7602457877327,1), (32393639,236755783577,0), (33316920,62758868651104,1), (34094639,28079109697952,0), (34259760,78651107488579,0), 
  (34677720,12023912629354,0), (35017920,39041307909229,0), (36718920,15323747167354,0), (37253639,11727251049827,1), (38419920,71008454996104,0), (38954639,39569604964202,1), 
  (39197639,32203902870452,1), (40043160,61533215822704,0), (40898639,60046256784827,0), (41744160,37815655080829,0), (42599639,8486342128577,1), (43717320,3951103134604,0), 
  (44057639,43694398136702,0), (44300639,36328696042952,0), (45246600,41461186570429,0), (46847160,46065241425829,0), (46924920,31822919857354,0), (46947600,17743625828554,1), 
  (47702639,12611135301077,1), (49160639,47819191309202,0), (49403639,40453489215452,1), (50521320,67885397308354,1), (51104639,68295843129827,0), (52222320,44167836566479,1), 
  (52562639,24101630567327,0), (52731000,625734162679,0), (52805639,16735928473577,1), (53388720,68739818751229,0), (53923320,20450275824604,1), (54506639,44578282387952,1), 
  (55089720,45022258009354,1), (55352160,6879706287079,0), (55452600,57960359260429,1), (55624320,76134983653354,1), (55964639,384069825452,1), (56207639,72420636302327,1), 
  (57153600,34242798518554,1), (57665639,28226423739827,1), (57834000,8875320507679,1), (57908639,20860721646077,1), (58345920,54067340180479,1), (59026320,28699862169604,1), 
  (59366639,56068777654202,0), (60046920,30349779438604,0), (60192720,53271844354354,1), (60727320,4982301427729,1), (61236000,40842467594554,1), (61310639,76545429474827,1), 
  (61747920,6632218696729,1), (61893720,29554283612479,1), (62768639,32351216912327,1), (63594720,5836722870604,1), (63957600,18774824121679,1), (64129320,36949448514604,0), 
  (64877760,48746356987954,1), (65149920,38599365783604,0), (65295720,61521430699354,0), (66170639,8633656170452,0), (66339000,49092053939554,0), (66413639,1267954076702,0), 
  (66578760,25028796246079,0), (66996720,37803869957479,0), (68114639,29110307991077,0), (68551920,70566512870479,0), (69037920,41103704495479,0), (69815639,56952661905452,1), 
  (70398720,69771017044354,1), (70933320,21481474117729,0), (71273639,12758449342952,0), (72099720,46053456302479,0), (72974639,40600803257327,0), (73143000,33624079542679,1), 
  (73217639,33235101163577,1), (74140920,49353290840479,0), (74675639,68443157171702,0), (74918639,61077455077952,1), (75764160,39878051667079,0), (75841920,25635730098604,1), 
  (76376639,16883242515452,0), (76619639,9517540421702,0), (77056920,31380977731729,1), (79778639,72567950344202,0), (82668600,75490730243554,1), (83423639,41484687508577,1), 
  (84346920,65852463530479,1), (84881639,76692743516702,0), (86825639,17767126766702,1), (88526639,45609480681077,0), (89372160,8942102873329,0), (89984639,1415268118577,0), 
  (90227639,73451834595452,0), (91345320,54479819497729,1), (91854000,10937717093929,0), (91928639,21891919939202,0), (92774160,40909249960204,1), (92874600,12587634362929,0), 
  (93386639,57099975947327,0), (94475160,17191689218329,1), (94575600,68272342191679,1), (95087639,5540061291077,0), (95330639,77576627767952,0), (96788639,33382415205452,1), 
  (98149320,39011845100854,1), (98489639,61224769119827,0), (98658000,74872011267679,0), (98732639,53859067026077,0), (99169920,40661762369854,1), (99678600,76521928536679,1), 
  (100359000,51154450525804,0), (101016720,39866266543729,0), (101891639,37507208377952,1), (102134639,30141506284202,1), (103592639,65349562292327,0), (103761000,3719329042054,1), 
  (103835639,57983860198577,0), (105536639,6423945542327,1), (105973920,25193787972979,0), (106119720,48115852888729,1), (106654320,79228578532729,1), (106994639,41632001550452,1), 
  (107163000,35686476128929,0), (107237639,34266299456702,0), (108695639,69474355464827,0), (108864000,11968915387054,0), (108938639,62108653371077,1), (110056320,31793457048979,1), 
  (110565000,67653623215804,0), (110639639,10548738714827,1), (110804760,43590365522329,1), (111562920,3980565942979,1), (112097639,45756794722952,1), (112340639,38391092629202,0), 
  (112777920,9725813576104,0), (112923720,32647878491854,0), (113186160,73907595340204,1), (113263920,59665273771729,0), (113798639,73599148637327,0), (114041639,66233446543577,0), 
  (114964920,35947713029854,0), (115499639,22039233981077,1), (116179920,41692960662979,1), (116665920,12230152287979,1), (118026720,40897464836854,0), (119727720,17179904094979,0), 
  (119990160,58439620943329,1), (120067920,44197299374854,0), (120602639,26164027153577,0), (120845639,18798325059827,0), (121010760,60089538212329,1), (121691160,34722060201454,0), 
  (121768920,20479738632979,1), (122303639,54006381067952,0), (122546639,46640678974202,0), (122711760,36371977470454,0), (123469920,76164446461729,1), (124004639,2446466411702,1), 
  (124412760,12654416728579,0), (125093160,66689207288329,0), (125705639,30288820326077,0), (125948639,22923118232327,0), (127406639,58131174240452,1), (127649639,50765472146702,1), 
  (128595600,70334738777929,0), (129350639,78607826061077,1), (130196160,74938793633329,0), (130273920,60696472064854,0), (130977000,21249700025179,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 14043814869202, [
  (327240,80906596655002,1), (2878859,65766749815826,1), (9002459,44584723700576,0), (21541259,43248498685451,0), (28904040,51353666748502,1), (30332999,101113800955226,1), 
  (30692639,97067344190876,0), (31965959,28206868456826,1), (42865200,95823905386327,0), (48805859,33011039328326,0), (53656139,80689488947126,1), (54929459,11829013213076,0), 
  (56751959,110616076588076,1), (56936520,70405358507602,0), (67468259,10492788197951,1), (69752340,6965346272002,1), (71769359,16633184084576,0), (77892959,121560643346201,0), 
  (84526740,2838819993127,1), (90431759,120224418331076,1), (96798240,114112914800002,1), (112107240,8202784223752,1), (117696359,109986958973951,0), (122472000,49529167897327,1), 
  (122799240,116391949683127,1), (125642459,61482510856826,1), (135965099,50997563909351,0), (136358759,87468707843576,0), (159288239,30573251901251,1), (176346720,963252274102,0), 
  (179408520,105890711535727,1), (194717520,126090066336352,1), (203609700,118752902727577,0), (207533340,62650054100752,1), (257542740,10932426764377,1), (259967999,63444733894601,0), 
  (272851740,31131781565002,0), (273848040,122324372804752,1), (274139759,115311061757951,0), (282931499,47066878650851,1), (289157040,16414242228502,0), (307527959,83891576285576,1), 
  (309350459,56569154283701,0), (312120540,109768017117877,0), (320066759,82555351270451,0), (324367859,88695747157076,1), (342636599,29706352092476,0), (355462020,22909578300727,0), 
  (365600099,13328496848726,1), (365959739,9282040084376,1), (367743240,61253170362502,0), (370294859,55940036669576,1), (375145139,103618486288376,1), (378240959,7435588552451,1), 
  (382725000,14589743377327,1), (391241340,52823340954502,0), (399381959,18380155310576,0), (401204459,117167218685576,0), (405688500,107943518266702,1), (411629040,51899595256627,1), 
  (411886739,102635814973751,1), (411920759,17043930295451,1), (434592540,19143884769127,0), (444035639,54484920557126,1), (445308959,111733930199951,1), (449901540,39343239569752,0), 
  (454970520,91150641816352,1), (457847759,110397705184826,1), (463862700,83813478207577,1), (466639499,42153522077726,1), (480777239,53502249242501,1), (482233500,82830806892952,1), 
  (505197000,50075096405452,0), (517795740,102102487621252,1), (528160500,17319385917952,1), (528487740,84182167703752,0), (529022340,108508048783252,1), (554002859,51026680096451,0), 
  (559071720,1509180782227,0), (563371200,25945056346327,0), (576966359,34648824852701,1), (581816639,82327274471501,1), (586334700,119298831235702,0), (595628759,12130573722326,1), 
  (600406020,93880284356977,0), (604780139,65949419227751,0), (613221840,30440272121377,0), (618198599,85391059921226,0), (624607200,106742475548827,0), (627743639,49571563984001,1), 
  (630839459,79498151624951,0), (638678520,81323928670102,1), (640267740,11478355272502,1), (641162099,69013204677476,1), (643305240,46513100643127,1), (650707139,33193708740251,1), 
  (651494340,17883916434502,0), (655576740,31677710073127,1), (666268740,13757390155627,0), (676766459,46742441137451,0), (678540240,125031484962502,1), (699729959,30364585893701,0), 
  (708806700,28674698886952,1), (710052599,19879638946226,1), (710412239,15833182181876,0), (710446259,56350782880451,0), (719816220,24438178123477,1), (722693459,13986730649951,1), 
  (733118040,97757589939127,0), (733375739,125564812315001,1), (745656959,123718360783076,0), (751002840,86124979950127,1), (756339239,109186957071251,0), (765777240,81998453671252,1), 
  (773966340,53369269462627,1), (776459520,10899151121977,0), (788128499,65082519418976,1), (789275340,73568624263252,1), (819324720,92679241639102,0), (834055499,32326808931476,1), 
  (834415139,28280352167126,0), (835688459,85529361809951,1), (842288220,59923531151602,0), (846587700,84359406715702,0), (855590040,7133457590377,1), (860659020,58940859836977,0), 
  (869551200,51603696228202,0), (880342139,121634127056501,1), (898455359,57577822193951,0), (898931520,46384504150102,1), (902945999,109302728577101,1), (911747340,109053977291377,0), 
  (915829740,122847770930002,0), (917117759,35059571063576,0), (921418859,41199966950201,0), (926521740,104927451012502,1), (934710840,76298266803877,1), (938793240,90092060442502,1), 
  (940081259,18681715819826,1), (944382359,24822111706451,0), (949158000,5308958739202,1), (950505959,3640085591201,1), (955098540,75374521106002,0), (963044759,2303860576076,1), 
  (972196139,56122706081501,0), (986008259,112035490709201,1), (993371040,62818165419127,1), (998255459,69671438478701,1), (1007332200,107288404056952,0), (1008578099,59186491531226,0), 
  (1008937739,55140034766876,0), (1021403520,81869857178227,1), (1030295700,74532693569452,0), (1031935259,79279780221701,0), (1034219340,18429844942627,1), (1040726999,11035597114601,1), 
  (1044182459,36915727991201,1), (1048993740,14303318663752,0), (1054864739,22384324279376,0), (1061265240,125577413470627,0), (1076574240,19667282894377,1), (1079577720,57739817119102,1), 
  (1086653999,104389372003976,0), (1086939000,60993666567952,0), (1099537740,113021057783752,0), (1109617499,88011516760226,0), (1115843040,98303518447252,0), (1123755239,99360243925001,1), 
  (1157177459,108458359151201,1), (1168076700,4107916021327,0), (1171138500,109035375282952,1), (1171465740,49788671691877,1), (1172000340,74114552771377,0), (1174017359,113262530022701,0), 
  (1178507999,38877951028976,1), (1186447500,3125244706702,1), (1186774740,69988026492502,0), (1196980859,96884674778951,0), (1201831139,18453639020876,1), (1209411000,96479019596077,1), 
  (1222009740,22396925435002,1), (1224434999,6122240541476,0), (1224794639,2075783777126,1), (1238606759,57988568404826,0), (1249031459,42946938176201,1), (1250853959,15624516174326,0), 
  (1258693020,79686143145727,0), (1265871359,47751109047701,0), (1267585200,72348979536952,0), (1270721639,95429558666501,0), (1271994959,26569082932451,0), (1273817459,125356146307451,1), 
  (1276587540,121232515788502,0), (1284140099,114871199359976,1), (1290548700,39593269049452,0), (1296780959,108978291063701,0), (1307463239,94446887351876,1), (1308919500,38610597734827,0), 
  (1319929020,34374076971352,1), (1331883000,5854887247327,1), (1332210240,72717669033127,0), (1332744840,97043550112627,0), (1359790740,78081633263752,1), (1362215999,33964594455851,1), 
  (1365671459,59844725332451,0), (1376353739,45313321620626,0), (1385179499,17586739212101,1), (1399059540,30608383439752,1), (1401066720,103597811801602,1), (1404128520,82415785686352,0), 
  (1414368540,50807738240377,1), (1419437520,102615140486977,1), (1432253340,39175128251377,1), (1455702959,21655726359326,1), (1468241759,20319501344201,1), (1469991240,2292891485002,1), 
  (1477033499,78184803613976,1), (1477393139,74138346849626,0), (1478666459,5277871115576,0), (1482262740,113566986291877,0), (1500575220,45729389940352,1), (1503452459,87687079246826,1), 
  (1513775099,77202132299351,1), (1514168759,113673276233576,0), (1518469859,119813672120201,0), (1524593459,98631646004951,1), (1536840540,86293091268502,1), (1541909520,11991008138227,1), 
  (1546283639,25004781118376,0), (1560095759,80917565746076,1), (1564396859,87057961632701,0), (1570520459,65875935517451,0), (1572342959,38553513515576,1), (1577688840,41904770792002,1), 
  (1580182020,125544137828227,1), (1592136000,97024948104202,1), (1592210639,118358556007751,0), (1604734740,22942853943127,1), (1607772240,57977599313752,0), (1614814499,106027157528351,0), 
  (1615961340,29348415105127,1), (1618269959,5797803028076,1), (1620043740,43142208743752,0), (1630735740,25221888826252,0), (1636349040,28424669407252,1), (1641233459,115529433161201,1), 
  (1651915739,100998029449376,1), (1659312540,121778444296627,1), (1661319720,68658387281602,0), (1697842739,68242318961876,1), (1702177859,114900315547076,1), (1706668499,40515736553351,1), 
  (1729917000,26600170556077,1), (1738433340,64833768133252,0), (1742515740,78627561771877,0), (1748104859,82144605059576,1), (1752880500,119953945445452,0), (1753742340,85033122933877,0), 
  (1765479240,45871851284377,1), (1768189500,14043814869202,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 69571012447414, [
  (18395219,112004590941482,0), (22443480,31519968741739,1), (30692639,31459974188882,1), (32148900,3076920157789,1), (34690799,82274537563457,1), (37145099,106569222728207,0), 
  (38347139,38557044794507,0), (42345299,89371608169082,0), (44420519,10025145623732,1), (45406980,74102392375489,1), (52075019,17122216229357,0), (68370480,116684816009239,1), 
  (91854000,113791221605539,1), (111235799,27135758242832,1), (114297480,75740177899864,1), (114892139,109527750850757,1), (118890299,34232828848457,1), (121344599,58527514013207,1), 
  (124002900,47297129315914,0), (126544799,41329899454082,1), (130772880,82270522720864,0), (146966400,89879552949664,1), (153736380,124852946354614,1), (179139719,8824102905857,1), 
  (182580599,115304078858207,0), (183708000,31901945386789,1), (187780799,98106464299082,0), (190235099,122401149463832,1), (191437139,54388971530132,0), (192893400,48934914840289,1), 
  (195435299,105203534904707,1), (197889599,3388734692582,0), (199091639,61486042135757,0), (199663380,83908308245239,1), (206151480,119960387057989,1), (206671500,74484369020539,1), 
  (209626499,98343899872457,0), (229635000,117066792654289,0), (238820400,7990276730914,1), (259125599,60165299537582,0), (260327639,118262606980757,1), (261783900,50572700364664,0), 
  (266780099,67262370143207,0), (271980299,50064755584082,0), (277593599,13232778902582,0), (279634799,57161826189707,1), (282089099,81456511354457,0), (285248099,20329849508207,0), 
  (286171499,43205120551832,0), (291517380,2019032026489,1), (314437140,1282808438389,0), (314480880,44601455660239,0), (322499880,83492362715239,0), (332229719,24656029641482,0), 
  (337444380,87183879293989,1), (339884219,31753100247107,1), (343325099,12123590822582,1), (344527139,70220898265757,0), (348525299,121035461640332,1), (350979599,19220661428207,0), 
  (356179799,2023046869082,0), (361793099,91300555564457,1), (362716499,114175826608082,1), (374142240,111997109886139,1), (380309580,40561584700114,1), (383371380,46239241184614,0), 
  (408824939,3726805976132,0), (416429219,102723806303357,0), (419870099,83094296878832,1), (420069240,71052471776764,1), (426236580,125726431967614,1), (427524599,90191367484457,1), 
  (430683599,29064705638207,0), (435179099,97288438090082,1), (436306500,121980149227414,1), (436381139,29276260156382,1), (444035639,36373330762007,0), (445992599,43258846849457,1), 
  (446915999,66134117893082,0), (459270000,38453087484289,0), (460280880,86767933763989,1), (475181640,47140803120889,0), (483244380,3240872020864,0), (485319719,40487956377107,1), 
  (504069599,35052588163832,1), (511923240,115272680934889,1), (515806499,3898267966832,0), (518090580,43837155748864,1), (544072140,48778588645264,1), (544115880,92097235867114,0), 
  (561864719,111458662433357,0), (564017580,2892517639489,0), (567035640,91361012279014,1), (575098380,47461081178989,1), (581816639,38011116286382,0), (583773599,44896632373832,0), 
  (588269099,113120364825707,0), (589471139,45108186892007,0), (590042880,51152597757739,1), (591428099,51993702979457,0), (592351499,74868974023082,1), (597051000,41728658533039,1), 
  (597125639,52205257497632,1), (599082599,59090773585082,1), (609944580,88057364906989,1), (619494480,3677614827364,1), (621025380,6516443069614,0), (632908080,4530303163864,0), 
  (638409719,56319883112732,0), (646064219,63416953718357,1), (661373219,77611094929607,0), (664814099,57981585505082,1), (665421480,88842462094864,1), (666016139,116078892948257,0), 
  (672468599,65078656110707,0), (675627599,3951994264457,1), (676550999,26827265308082,0), (684205499,33924335913707,0), (691859999,41021406519332,1), (695631240,77603613874264,0), 
  (701798580,6168088688239,0), (711348480,47897823985489,0), (718594740,120186037508014,1), (722609219,8278174397732,0), (722659439,42487730053007,0), (735842880,93319075861489,1), 
  (737918219,22472315608982,0), (741359099,2842806184457,1), (742561139,60940113627632,0), (744518099,67825629715082,0), (747725580,91332935955739,1), (750215639,68037184233257,1), 
  (753095999,97797971364332,1), (757275480,6953185876114,0), (758806380,9792014118364,1), (759827099,82019770926332,0), (767481599,89116841531957,0), (768404999,111992112575582,1), 
  (770689080,7805874212614,0), (780238980,49535609509864,0), (787485240,121823823032389,0), (789944400,21092560925914,0), (793652580,50388297846364,1), (803202480,92118033143614,0), 
  (806808719,86345951059607,1), (806858939,120555506714882,1), (814463219,93443021665232,0), (822117719,100540092270857,0), (826760639,12898404912632,1), (827696880,11429799642739,0), 
  (835871400,106257408193414,0), (836372099,26880991605707,1), (849129480,51173395034239,0), (852604499,63950403860582,0), (879339240,39934546813639,0), (883403939,65416727394257,1), 
  (885506580,94608507004489,1), (898662719,45401312950232,0), (905262599,90754627056332,1), (913840499,120726968705582,1), (919550880,55650008800864,1), (921494999,1714553934332,0), 
  (925266240,125099394081139,0), (929149499,8811624539957,0), (931433580,53663868895114,1), (950688900,66950555608414,0), (952294439,3180877468007,1), (957458880,101923949013364,0), 
  (959948939,10277948073632,0), (967603439,17375018679257,0), (971193240,84154755971764,0), (973652400,109532979242164,0), (996615900,26005917499039,1), (997116599,49809988946957,1), 
  (1024196519,35683785505607,1), (1044148439,88345724735507,0), (1049312880,20034672794614,0), (1051752719,61233239685857,0), (1056321000,10610733569914,1), (1066007099,113683624397582,1), 
  (1074584999,17546480669957,1), (1082239499,24643551275582,1), (1108396019,113751562167482,1), (1118203380,21672458318989,1), (1134396900,29281488547789,0), (1141166880,64254881952739,0), 
  (1148175000,54830942728039,1), (1157360400,71863912181539,0), (1158784499,95614257331832,1), (1164086640,63518658364639,0), (1164130380,106837305586489,0), (1171138500,97413366361789,0), 
  (1187093880,23310243843364,1), (1194102000,13886304618664,0), (1204892939,111274722076757,1), (1210013640,22574020255264,0), (1217065500,56468728252414,0), (1233020880,108475091110864,0), 
  (1235329499,40475478011207,1), (1240029000,99051151886164,0), (1255940640,107738867522764,1), (1255984380,24948029367739,1), (1261486019,3474003526232,0), (1262992500,15524090143039,1), 
  (1273783439,49038872150507,0), (1285956000,58106513776789,0), (1289092439,63233013361757,1), (1295141400,75139483230289,1), (1301911380,110112876635239,0), (1328301299,20584616145332,1), 
  (1338609240,8816621850514,0), (1344776580,63490582041364,1), (1347838380,69168238525864,1), (1354846500,59744299301164,0), (1357982939,997163435507,1), (1365637439,8094234041132,1), 
  (1378820880,24532083837739,0), (1384536240,93981469118014,0), (1390703580,22545943931989,0), (1393765380,28223600416489,0), (1404846299,91555322201582,0), (1408502639,47837829432632,1), 
  (1412500799,98652392807207,1), (1416685140,27487376828389,1), (1423216980,106858102862989,0), (1424747880,109696931105239,0), (1429885019,33500071473107,0), (1430463240,53036831008639,1), 
  (1447711380,26169869362114,1), (1481391299,36416542880957,0), (1482557580,66766153090114,0), (1485575640,29125162352764,1), (1493638380,111334716629614,0), (1498775519,97373706923732,0), 
  (1499353740,54674616533014,1), (1515070980,24968826644239,1), (1545280740,13729978423639,1), (1551448080,68403938614489,0), (1560997980,110133673911739,0), (1562528880,112972502153989,1), 
  (1568045099,12669519330707,0), (1574411580,110986362248239,0), (1595272439,94896866833007,0), (1629888480,111771459436114,1), (1631419380,114610287678364,0), (1634481299,52248469616582,1), 
  (1649790299,66442610827832,1), (1660098240,100532611215514,0), (1667174519,1290289493732,0), (1683061740,17005549472389,1), (1689229080,71679509663239,0), (1721742480,29882183217364,1), 
  (1723273380,32721011459614,0), (1728789599,35598516671957,0), (1728988740,102170396739889,1), (1733989799,18400902112832,1), (1735156080,30734871553864,0), (1743719519,72260995549982,0), 
  (1767669480,115047030484864,0), (1768189500,69571012447414,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 15966362177567, [
  (9639000,336631185692,0), (10416719,82241316177421,0), (19558379,111443811974896,1), (24948000,57113196030692,0), (30618000,3410006490692,0), (30692639,76682550790246,0), 
  (32724000,87953823973817,1), (33336479,61327574929021,0), (56343719,41296678068046,0), (61236000,116963136180692,1), (63342000,75397468286942,1), (76545000,47630215648817,1), 
  (88448879,113081597499271,1), (93960000,62841112600067,0), (99208919,95561971775671,0), (102226979,62965360453396,0), (102270719,352039958671,0), (111699000,42555102480692,1), 
  (111820500,45007448001317,0), (127129500,101784012846317,1), (136485000,38395647180692,0), (142438500,32451092314442,0), (145135919,54617333666296,1), (148153979,22020722344021,1), 
  (148197719,85516887226171,1), (157747500,89227657159442,0), (173056500,19894736627567,1), (188365500,76671301472567,0), (213030000,70059500651942,1), (217452719,27778448343046,0), 
  (236989919,98837542824421,0), (243648000,57503144965067,1), (261848819,34438776142171,0), (262971479,108823355135896,0), (263379719,112943295610546,0), (267907500,680363950067,1), 
  (285934979,25296293392771,1), (286343219,29416233867421,0), (297229500,4002151168817,1), (305880419,100475328348796,1), (312538500,60778716013817,1), (313834500,44900573108192,1), 
  (328843919,16948266605671,0), (331861979,110461140660271,0), (332270219,114581081134921,1), (343156500,48222360326942,1), (352107000,60732499843817,0), (353702819,78658985300296,1), 
  (382725000,48176144156942,0), (387261000,55657386675692,1), (398034000,104952709001942,0), (399629819,37714347190921,0), (401160719,116218866659296,1), (413343000,35619788470067,0), 
  (417879000,43101030988817,0), (430636500,48378339900692,0), (443661419,103750899397546,0), (444035639,86509263936496,0), (445945500,105154904745692,0), (448497000,30544675301942,1), 
  (448618500,32997020822567,0), (463806000,87321240146942,1), (468520319,39352132715296,1), (470051219,117856652183671,0), (476184539,95680862872996,1), (476563500,92598549058817,0), 
  (479115000,17988319615067,1), (479236500,20440665135692,0), (484339500,123439177001942,1), (489588419,62806261288171,1), (491872500,23265628526942,0), (494545500,77217229980692,0), 
  (507181500,80042193371942,1), (509854500,7884309448817,1), (530266500,41549900783192,0), (535889639,4619987717746,0), (549828000,58049073473192,0), (558778500,70559212990067,0), 
  (560374319,83572341873421,0), (561905219,35967375964921,1), (568038539,13791586654246,1), (591002039,56374010287996,0), (606301319,42627703764046,1), (618718500,61324644521942,1), 
  (627743639,48840196875871,0), (629264819,85210127397796,0), (634027500,118101209366942,0), (636929039,15429372178621,1), (649336500,48768288835067,1), (650707139,91422620509621,1), 
  (652228319,1683065654671,0), (653394719,13454324153671,1), (658287000,61278428351942,0), (673670639,7895558766496,0), (675191819,44265489288421,1), (676358219,56036747787421,0), 
  (682856039,100594219446121,1), (685499879,85239243584896,0), (705819539,17067157702996,0), (708750000,112979880028817,0), (721118819,3320851179046,0), (722285219,15092109678046,0), 
  (724059000,43646959496942,1), (734832000,92942281823192,1), (745204979,120287853806521,1), (750141000,23609361291317,0), (752125500,105700833253817,0), (754677000,31090603810067,1), 
  (754798500,33542949330692,1), (767434500,36367912721942,1), (769986000,87867168655067,1), (785295000,18534248123192,1), (791131979,79343215697146,1), (796068000,67829570449442,0), 
  (798052500,23811557035067,0), (812972819,47541060337171,1), (814139219,59312318836171,1), (828670500,11255201348192,1), (836446500,42095829291317,0), (837102719,101894742469921,1), 
  (846244379,4987752890521,0), (851755500,98872394136317,1), (860066219,18367680726796,1), (880342139,12808915339621,1), (882985979,123563424855271,1), (897682500,16983117917567,1), 
  (902931419,72632974434421,1), (903305639,55391338973371,0), (905993219,103532527994296,1), (915134879,6625538414896,1), (929321219,86738727220546,1), (938098379,49207962048646,1), 
  (948858419,31688336325046,0), (979776000,118600921705067,0), (995085000,49268001173192,0), (1001443500,93534426501317,1), (1010394000,106044566018192,0), (1030239000,44192888005067,1), 
  (1032061500,80978070814442,1), (1040712419,75908545483171,0), (1041012000,93488210331317,0), (1041086639,58666910022121,1), (1045548000,100969452850067,1), (1047370500,11645150282567,1), 
  (1062679500,68421715127567,1), (1066693979,85894357794646,0), (1066737719,23281037299921,0), (1067102219,90014298269296,0), (1071630000,80931854644442,0), (1076166000,88413097163192,1), 
  (1086639419,34963907373796,1), (1089657479,2367296051521,1), (1090065719,6487236526171,1), (1091475000,19080176631317,1), (1091596500,21532522151942,0), (1102248000,68375498957567,1), 
  (1104232500,24357485543192,1), (1106784000,75856741476317,1), (1106905500,78309086996942,0), (1112664719,108445884567421,0), (1122093000,6523820944442,1), (1122214500,8976166465067,0), 
  (1127317500,111974678331317,1), (1132566419,120128754641296,1), (1150159500,68577694701317,1), (1152832500,122529296155067,1), (1155529919,36601692898171,0), (1157935500,99418322644442,0), 
  (1158547979,4005081575896,0), (1173244500,30085402112567,1), (1181919719,50707445684296,0), (1219171500,74305611270692,1), (1224420419,38239478422546,0), (1226315819,57367773483421,0), 
  (1227846719,9762807574921,1), (1233980039,113696503641121,0), (1250401979,48225290734021,1), (1261696500,49860145851317,0), (1270347419,123404325690046,1), (1272242819,16423135374046,0), 
  (1277005500,106636710696317,1), (1279907039,72751865531746,0), (1293310919,39877263946921,1), (1296328979,7280652624646,0), (1316274419,82459687580671,0), (1318169819,101587982641546,1), 
  (1322932500,24747434477567,0), (1331883000,37257573994442,1), (1338241500,81523999322567,1), (1342255979,92445499892146,0), (1342664219,96565440366796,1), (1351728000,101515381358192,0), 
  (1364096819,60643344532171,0), (1365627719,13038378623671,1), (1377810000,81477783152567,1), (1387060319,103225768165921,0), (1393119000,12144862620692,0), (1394724539,33445012946746,1), 
  (1408128419,570411361921,1), (1410023819,19698706422796,1), (1410412500,24903414051317,1), (1414786500,113187852793817,0), (1417688039,76027436580496,1), (1428273000,7069749452567,1), 
  (1434518219,14676164148046,0), (1439046000,56365071778817,0), (1440651539,118609860214246,1), (1443582000,63846314297567,0), (1448806500,43187686307567,1), (1454055419,85735258629421,0), 
  (1455950819,104863553690296,0), (1456339500,69123623209442,0), (1464115500,99964251152567,1), (1471648500,125900188054442,0), (1480080719,33107750446171,1), (1500356639,27548985058996,1), 
  (1510042500,18074974933817,0), (1526372219,58896373306171,1), (1535149379,21365608134271,0), (1540660500,5518619246942,1), (1558521000,113794440025067,1), (1571934719,77327959604296,0), 
  (1578432539,121885431262996,0), (1581076379,106530455401771,1), (1583185500,107182639204442,0), (1589139000,101238084338192,1), (1592210639,71769194217121,1), (1601396039,38358369519871,1), 
  (1604448000,31905163806317,1), (1607445000,50359858189442,1), (1613803500,94626283517567,1), (1615174139,114351617850871,1), (1627003379,65585817292396,1), (1638137639,30824556107746,0), 
  (1640825219,78965745128671,0), (1644421500,82069927830692,0), (1659730500,12737007298817,0), (1661101139,73406979741496,0), (1663788719,121548168762421,0), (1675039500,69513572143817,0), 
  (1684064639,115989403375246,0), (1686752219,38021107019296,0), (1699299000,12690791128817,0), (1705657500,56957216456942,0), (1707028139,32462341632121,0), (1709671979,17107365770896,0), 
  (1709715719,80603530653046,1), (1714608000,69467355973817,0), (1716592500,25449342559442,0), (1729917000,134435441942,0), (1729991639,75044765265871,1), (1731901500,82225907404442,1), 
  (1739177039,41633940568621,0), (1747210500,12892986872567,0), (1755598979,102272213038396,1), (1755642719,39658892543671,1), (1768189500,15966362177567,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 176957865860483, [
  (4688759,50082899592079,1), (6846599,138453647032054,0), (8673840,175405721466683,1), (8997959,87068545038829,0), (9915959,35246738752579,0), (10206000,201706624895483,0), 
  (12629999,50183073140554,0), (13608000,209956211240483,1), (14330999,52245469726804,1), (14565359,25003502374204,0), (14703239,7878626931529,0), (16266359,27065898960454,0), 
  (17178840,196029687329183,1), (25683840,216653653191683,0), (26007959,107692510901329,1), (27708959,109754907487579,0), (29307240,8407249951808,1), (31068720,1033036380083,0), 
  (31904759,83081244972079,1), (32936040,33087262433933,1), (33276359,47689864822954,0), (33605759,85143641558329,1), (34410240,20781629469308,1), (35436240,208541559952433,0), 
  (39513240,33156008986808,1), (39573720,21657002242583,1), (41441040,53711228296433,0), (41546999,85243815106804,0), (43935959,76494670477579,1), (43941240,229165525814933,0), 
  (44718959,130378873350079,1), (48018240,53779974849308,1), (48350999,93493401451804,0), (49946040,74335194158933,1), (50051999,95555798038054,1), (50615759,105767607420829,1), 
  (51104639,194937997304404,0), (52446240,11582685965558,1), (56523240,74403940711808,1), (57549240,23957065483058,1), (60630239,63563334760279,1), (60951240,32206651828058,1), 
  (61728959,151002839212579,1), (62646959,99181032926329,1), (66054240,44581031345558,0), (66413639,213499566580654,1), (66679200,5160230225858,0), (67625759,126391573283329,0), 
  (68114639,215561963166904,1), (68997359,91000193134204,1), (69326759,128453969869579,0), (71552520,194485836170333,0), (71782200,17534609743358,0), (72059040,127957505401433,1), 
  (74559240,65204997208058,1), (75294720,108277658865083,0), (76655520,206860215687833,1), (77267999,128554143418054,1), (79656959,119804998788829,1), (80439959,173689201661329,0), 
  (81357959,121867395375079,0), (81648000,136741132428608,1), (86007359,111624158996704,0), (86145239,94499283554029,0), (88792200,58782541468358,1), (90153000,157365098291108,1), 
  (93665520,9901341700958,0), (93723840,143438574379808,1), (96351239,106873663071529,0), (96666959,140428964651329,0), (97125840,151688160724808,1), (98367959,142491361237579,1), 
  (98658000,177989064153608,0), (102400200,91780886848358,0), (102782999,159490092211804,0), (103761000,190363443671108,0), (103835639,20665485766279,0), (104718359,134310521445454,0), 
  (110733840,184686506104808,0), (110955240,206397322231808,0), (112266000,210987409533608,1), (112988999,171864471729304,0), (114924359,146684900962954,1), (120771000,231611375396108,1), 
  (120845639,41289451628779,1), (121728359,154934487307954,1), (126366959,229373909490079,0), (127965240,9438448244933,1), (129726720,2064234673208,0), (129998999,192488437591804,1), 
  (131019599,50801792116429,0), (131934359,167308866825454,1), (132072239,150183991382779,0), (132387959,183739292962579,1), (133170959,237623495835079,0), (134996040,42368047072058,1), 
  (137496240,217822344590558,0), (137855639,61913417491279,0), (140099040,54742426589558,0), (142884000,47026880926733,0), (143501040,62992012934558,0), (148604040,75366392452058,0), 
  (149273759,225386609423329,1), (149730599,73488154565179,0), (150078240,63060759487433,0), (151104240,12613884258683,1), (156566639,84599779940029,0), (157109040,95990358314558,1), 
  (160344720,76310511778208,0), (162087959,34477432089454,0), (164712240,45612229638683,1), (165107520,183142654945958,0), (165165840,78473081912933,1), (165337200,6191428518983,0), 
  (166772639,96974159457529,1), (167793239,193494319694029,0), (168108959,227049621273829,1), (168114240,53861815983683,0), (168849720,96934477640708,0), (170717040,128988703694558,1), 
  (173576639,105223745802529,1), (173670840,99097047775433,1), (173842200,26815394381483,1), (174788759,18115752505204,1), (175203000,125397951204233,0), (175313520,207891413980958,0), 
  (179097959,55101397951954,1), (182175840,119721013637933,1), (182729999,18215926053679,0), (183782639,117598125320029,0), (183818520,228515379843458,1), (184430999,20278322639929,1), 
  (184994759,30490132022704,0), (186366359,233305557585454,1), (187450200,59813739761483,1), (188811000,158396296584233,1), (192323520,10932539994083,0), (195783840,152719359017933,0), 
  (195955200,80437705623983,0), (196107959,75725363814454,1), (197025959,23903557528204,0), (200828520,31556505856583,0), (200886840,165093738535433,0), (202461599,137422448738929,0), 
  (202493639,140284487768779,0), (203514239,236804648005279,1), (203829959,32153143873204,1), (212667599,149796828256429,0), (213015240,215678106869933,0), (214818959,98411726263204,0), 
  (217896840,206341670260433,1), (218068200,134060016866483,0), (218118240,228052486387433,1), (218450999,61526254364929,1), (219429000,232642573689233,1), (219471599,158046414601429,0), 
  (219503639,160908453631279,1), (220151999,63588650951179,0), (220524239,19221808155904,1), (222087359,38409080184829,1), (231786720,11345019311333,1), (231828959,119035692125704,0), 
  (233654040,43399245365183,0), (235128240,31093612400558,1), (235460999,82150220227429,1), (236154240,218853542883683,1), (237161999,84212616813679,1), (239097359,59033046047329,0), 
  (242159040,64023211227683,0), (243633240,51717578263058,1), (245394720,44343364691333,1), (249762240,13645082551808,1), (250387200,212431087143983,0), (250664040,84647177090183,1), 
  (254171999,104836582676179,1), (254735759,115048392058954,1), (256107359,79657011909829,0), (256436759,117110788645204,1), (258267240,34269048414308,1), (260745959,154096434091954,1), 
  (263765520,184173853239083,1), (265398599,213731122430179,1), (265430639,216593161460029,1), (266451239,74906515984654,0), (267397200,15472213157108,0), (267549959,162346020436954,0), 
  (268868520,196548232756583,1), (272234639,224842747805029,1), (272270520,204797819101583,1), (272328840,100128246068558,1), (274818359,102343374358579,0), (275277240,75516980139308,1), 
  (280833840,120752211931058,1), (281005200,48470558537108,1), (282366000,147053115359858,0), (284109599,236417484878929,1), (285477959,131148180013204,1), (285878520,237796164481583,1), 
  (286108200,60844938054608,1), (286260959,185032382885704,1), (289338840,141376177793558,0), (290456759,158358720370204,1), (291828359,122967340221079,1), (292157759,160421116956454,0), 
  (294441840,153750557311058,0), (296466959,197406762403204,1), (302034359,135341719738579,1), (302172239,118216844295904,0), (303270959,205656348748204,1), (307991520,53211670012208,0), 
  (309167759,181045082818954,0), (312984000,221299392464858,1), (319182239,138840810158404,1), (319373759,193419462336454,0), (320178240,237333271025558,1), (321198959,174458508324454,0), 
  (325281240,11500844831183,1), (326177759,201669048681454,0), (327209040,32056064140808,0), (332187959,2510285002579,1), (333786240,32124810693683,1), (335819999,203831618816179,1), 
  (336192239,159464776020904,0), (340817040,65054409520808,1), (343317240,2301901327433,0), (343676639,73256598715654,1), (344888759,224355411130204,0), (347454720,53624149329458,0), 
  (348815520,152206706152208,1), (350796240,73372742418683,1), (351822240,22925867189933,0), (354425040,98052754900808,0), (354765359,199276013912329,0), (356919959,217768836635704,1), 
  (356925240,35300246707433,0), (357320520,172830672014708,0), (360327240,43549833052433,0), (361898759,6772571280829,1), (362423520,185205051532208,1), (362930040,118676720763308,1), 
  (365109239,194525517987154,0), (365883840,88785064844183,0), (367125959,230143216153204,0), (367908959,45820613313829,0), (371435040,139300686625808,0), (372104759,19146950798329,1), 
  (372561599,105455301652054,1), (373476359,221962376361079,0), (373614239,204837500918404,0), (375921000,135709934135483,0), (376031520,218203396912208,1), (379397639,116566927026904,1), 
  (379491840,121783410224183,0), (382440240,97172144294933,1), (382893840,130032996569183,0), (384135959,12560376303829,1), (384426000,156333899997983,1), (388168200,70125722692733,0), 
  (389603639,128941306544404,0), (392931000,176957865860483,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 1315949106055931, [
  (48988800,738684301564556,0), (50955480,377908284638231,1), (57069479,2117658258095053,0), (61236000,1130333413293431,0), (82526159,296609212929703,0), (93820680,676749549985856,0), 
  (118791360,1153699384522031,1), (122472000,944717720530931,1), (124438680,583941703604606,0), (125391359,1517960471306953,1), (153090000,851909874149681,1), (155056680,491133857223356,0), 
  (180027360,968083691759531,1), (201936359,330020037626953,0), (210645360,875275845378281,1), (220307159,1159722184275328,0), (243061560,763405561978406,0), (273679560,670597715597156,0), 
  (281543159,1066914337894078,1), (301478879,117221957857678,1), (334915560,484982022834656,0), (365533560,392174176453406,1), (382640879,1695691916548303,1), (392069160,168816626162531,0), 
  (396151560,299366330072156,1), (444035639,241688573931478,1), (453305160,2127062184806906,0), (465251159,788490798750328,1), (485186879,1982659670120803,1), (486900839,1463039832308728,1), 
  (514541160,1941446492044406,0), (520421879,414943636487053,1), (526487159,695682952369078,1), (545159160,1848638645663156,1), (560711160,814641385742531,0), (566507639,56072881168978,0), 
  (569494800,1304812164490181,0), (575777160,1755830799281906,1), (581657879,322135790105803,0), (590308679,179712574421053,1), (591329160,721833539361281,0), (600112800,1212004318108931,0), 
  (609372839,1277424139546228,0), (622967879,701911390059553,0), (630730800,1119196471727681,0), (663315480,665612608420106,0), (683183160,443410000217531,1), (684203879,609103543678303,1), 
  (688979639,2014318439813353,0), (704129879,136520097343303,1), (704214000,1325229890694056,1), (712780679,2137958133065428,1), (715356479,48043283793178,1), (750215639,1921510593432103,0), 
  (761769360,1348595861922656,1), (765365879,43712250962053,1), (765450000,1139614197931556,1), (774016679,2045150286684178,1), (776592479,2099096688818803,1), (792387360,1255788015541406,1), 
  (796068000,1046806351550306,1), (808389839,2047729264510603,0), (823005360,1162980169160156,0), (826601879,2094765655987678,1), (826686000,953998505169056,0), (826760639,733570159752103,1), 
  (853623360,1070172322778906,0), (859270680,500414641861481,1), (867911879,330680004534553,1), (884241360,977364476397656,0), (886039560,958302039379031,0), (887837879,2001957809606428,0), 
  (887996639,640762313370853,0), (899064479,1913480996056303,0), (911797679,764402006622928,0), (914859360,884556630016406,0), (916657560,865494192997781,0), (949232639,547954466989603,1), 
  (960300479,1820673149675053,0), (977893560,679878500235281,1), (990383879,145064311772053,1), (992097839,1769305725366853,0), (1021536479,1727865303293803,0), (1035047160,363713103563156,1), 
  (1039129560,494262807472781,0), (1065665160,270905257181906,0), (1071704639,362338774227103,1), (1098081479,539924869613803,0), (1126901160,85289564419406,1), (1142453160,1195153555905656,1), 
  (1157519160,2136342969445031,1), (1184774159,769929229474078,1), (1188137160,2043535123063781,0), (1203689160,1009537863143156,0), (1234307160,916730016761906,1), (1243090800,1406900795509556,0), 
  (1246010159,677121383092828,0), (1281789479,261501330470053,0), (1288875359,1898472641470078,1), (1307246159,584313536711578,1), (1316574000,1612934214475931,0), (1326161160,638306477618156,1), 
  (1334944800,1128477256365806,0), (1343025479,168693484088803,1), (1379776680,1066542504787106,1), (1410394680,973734658405856,0), (1435365360,1450684492942031,0), (1469664000,1148894982569681,0), 
  (1484888879,25150681685803,1), (1496601360,1265068800179531,1), (1502248680,695311119262106,1), (1506263159,1354618661675953,1), (1527219360,1172260953798281,0), (1532866680,602503272880856,1), 
  (1557837360,1079453107417031,0), (1590253560,967582824017156,0), (1607360879,1983396240330178,1), (1627782480,2029887950224481,1), (1628735159,1169002968913453,1), (1658400480,1937080103843231,0), 
  (1678025160,558609580963781,0), (1682107560,689159284873406,1), (1689018480,1844272257461981,1), (1708643160,465801734582531,1), (1709906879,126502742495803,0), (1711620839,1750744156090603,0), 
  (1729832879,1797780547567678,1), (1751207159,983387276150953,0), (1769879160,280186041820031,0), (1771142879,33694896114553,0), (1772856839,1657936309709353,0), (1785431160,1390050033306281,0), 
  (1791068879,1704972701186428,1), (1800497160,187378195438781,0), (1806377879,609840113887678,0), (1812443159,890579429769703,1), (1816049160,1297242186925031,0), (1824832800,1787412965672681,0), 
  (1831115160,94570349057531,0), (1852304879,1612164854805178,1), (1852463639,250969358569603,0), (1861733160,1762502676281,1), (1873679159,797771583388453,1), (1876264679,374609051821678,0), 
  (1907903160,1018818647781281,1), (1937500679,281801205440428,1), (1954850879,1899132608377678,1), (1956564839,1379512770565603,1), (1959552000,1807830691876556,0), (1969139160,833202955018781,0), 
  (1971873839,284380183266853,0), (1974935639,65353665807103,0), (1990170000,1715022845495306,1), (1998736679,188993359059178,1), (2001312479,242939761193803,0), (2020788000,1622214999114056,0), 
  (2022754680,1261438982187731,0), (2031395879,711192174697678,0), (2036171639,2116407070832728,1), (2047725360,1738388816723906,1), (2059972679,96185512677928,0), (2062548479,150131914812553,0), 
  (2082024000,1436599306351556,0), (2083990680,1075823289425231,1), (2097407639,2023599224451478,0), (2112557879,145800881981428,1), (2121208679,3377666296678,1), (2130870359,1694295379431328,1), 
  (2145226680,890207596662731,1), (2153867879,525576481935178,1), (2173793879,52993035600178,1), (2175844680,797399750281481,0), (2176939800,720122732288306,0), (2182444679,2054431071322303,0), 
  (2185020479,2108377473456928,1), (2192106359,1601487533050078,1), (2202613560,1255287147799031,1), (2206462680,704591903900231,1), (2207557800,627314885907056,1), (2235188639,742850944390228,1), 
  (2240142480,173731022599481,1), (2253342359,1508679686668828,0), (2258989679,866490637642303,0), (2276339879,339960789172678,0), (2294467560,976863608655281,0), (2299411800,348891346763306,1), 
  (2307492479,1922761780694428,0), (2320225679,773682791261053,1), (2321003160,753506058364406,1), (2322801479,827629193395678,1), (2325085560,884055762274031,0), (2381461679,680874944879803,0), 
  (2384037479,734821347014428,1), (2391123359,227931406607578,1), (2393232480,1853553042100106,1), (2418896639,464427405246478,1), (2445273479,642013500633178,0), (2474093160,289466826458156,1), 
  (2489645160,1399330817944406,1), (2503933679,495259252117303,1), (2504711160,196658980076906,0), (2513595359,42315713845078,1), (2550881160,1213715125181906,0), (2567745479,456397807870678,0), 
  (2612117160,1028099432419406,0), (2628981479,363589961489428,0), (2663766000,1817111476514681,1), (2665732680,1456335459588356,0), (2676087839,1360951201289353,0), (2715674159,593594321349703,0), 
  (2721321360,1840477447743281,1), (2737323839,1268143354908103,0), (2751939360,1747669601362031,1), (2755620000,1538687937370931,1), (2770844879,220047159086428,1), (2782557360,1654861754980781,1), 
  (2792219159,1549515139076578,1), (2814973560,1542991471580906,0), (2832080879,127239312705178,0), (2843793360,1469246062218281,0), (2845591560,1450183625199656,1), (2850535800,822211363307681,0), 
  (2873390879,507014912658928,1), (2876209560,1357375778818406,0), (2911771800,636595670545181,0), (2921031839,989719815764353,0), (2937445560,1171760086055906,1), (2954552879,2085484871349553,1), 
  (2968063560,1078952239674656,1), (2974974480,90203960856356,1), (2987221680,481853072585231,0), (2995862879,321399219896428,0), (2997576839,1945640633491228,1), (3015788879,1992677024968303,0), 
  (3017839680,389045226203981,1), (3057098879,228591373515178,0), (3058812839,1852832787109978,1), (3077024879,1899869178587053,0), (3077183639,538673682351478,1), (3079075680,203429533441481,0), 
  (3120048839,1760024940728728,0), (3214890000,146570241652181,1), (3223456679,476697682841053,0), (3240806879,2094029085778303,0), (3337436639,1216170960934603,0), (3345928679,291081990078553,1), 
  (3355590359,1981999703213203,0), (3377324160,1839357861025031,0), (3383363639,74634450445228,1), (3392876160,805360601104406,1), (3407164679,198274143697303,0), (3409740479,252220545831928,1), 
  (3435197159,575032752073453,1), (3462895800,1109915687089556,0), (3468400679,105466297316053,0), (3484730160,526937061960656,0), (3493513800,1017107840708306,1), (3496433159,482224905692203,1), 
  (3526098480,563523977400731,0), (3536379000,1315949106055931,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (122546639,2056751303494388,0), (126486479,1328827446283838,0), (147041039,267416025263888,0), (444035639,1082268916491263,0), (444981719,2049923788700288,0), (447975479,354345059280713,0), 
  (471517319,1540718071555163,0), (472294919,2130475106797538,1), (478593479,261537212899463,0), (499148039,1343987043286388,0), (502912919,2037667260416288,0), (503087879,616063186075838,1), 
  (505271639,896653223728763,0), (529766039,1251179196905138,0), (532753319,1355102378792663,0), (533705879,523255339694588,1), (536835719,1771500249556538,0), (539829479,75921520136963,1), 
  (541695719,633793904155913,0), (563371319,1262294532411413,0), (564148919,1852051567653788,0), (564323879,430447493313338,0), (566507639,711037530966263,1), (594766919,1759243721272538,0), 
  (597125639,618229684585013,1), (621620039,972755657761388,0), (625384919,1666435874891288,1), (1090953479,549241536681338,1), (1092819719,1107113920700288,0), (1114495319,1735614548955788,1), 
  (1115272919,181510332791288,0), (1115447879,903767509857713,1), (1121571479,456433690300088,1), (1145113319,1642806702574538,1), (1145890919,88702486410038,0), (1148249639,1091549701129388,0), 
  (1149195719,2059204573338413,1), (1152189479,363625843918838,0), (1154055719,921498227937788,1), (1172744039,1446075674305763,1), (1175731319,1549998856193288,1), (1179813719,1966396726957163,0), 
  (1206349319,1457191009812038,1), (1207126919,2046948045054413,1), (1209485639,905934008366888,0), (1215291719,735882535175288,0), (1233980039,1260459981543263,0), (1236967319,1364383163430788,0), 
  (1240103639,813126161985638,0), (1245909719,643074688794038,1), (1267585319,1271575317049538,1), (1268362919,1861332352291913,0), (1268537879,439728277951463,1), (1270721639,720318315604388,0), 
  (1271667719,1687973187813413,1), (1276527719,550266842412788,1), (1730937719,295855492094663,1), (1735797719,1302010398100913,0), (1760609639,1379254024911263,1), (1766415719,1209202551719663,0), 
  (1785104039,1733779998087638,0), (1788091319,1837703179975163,1), (1792173719,110239799332163,1), (1815722039,1640972151706388,0), (1819486919,190791117429413,0), (1822791719,17431952950913,0), 
  (1827651719,1023586858957163,0), (1849327319,1652087487212663,1), (1850279879,820240448114588,1), (1856403479,372906628556963,0), (1858269719,930779012575913,1), (1879945319,1559279640831413,0), 
  (1888887719,837971166194663,0), (1907576039,1362548612562638,1), (1910563319,1466471794450163,1), (1911340919,2056228829692538,1), (1913699639,915214793005013,1), (1914645719,1882869665214038,1), 
  (2373915719,490751969495288,0), (2376909479,939034491482588,0), (2378775719,1496906875501538,1), (2400451319,2125407503757038,1), (2401403879,1293560464658963,1), (2403587639,1574150502311888,1), 
  (2404533719,397944123114038,1), (2407527479,846226645101338,1), (2409393719,1404099029120288,0), (2428082039,1928676475488263,0), (2431846919,478495441211288,1), (2434205639,1481342655930638,0), 
  (2458700039,1835868629107013,1), (2462639879,1107944771896463,1), (2464823639,1388534809549388,0), (2470629719,1218483336357788,1), (2489318039,1743060782725763,0), (2496387719,119520583970288,1), 
  (2499381479,567803105957588,1), (2501247719,1125675489976538,1), (2523700919,200071902067538,1), (2526059639,1202919116786888,1), (2529999479,474995259576338,0), (2531865719,1032867643595288,0), 
  (2554318919,107264055686288,0), (2557623719,2077766142614663,1), (2562483719,940059797214038,1), (3019887479,1133930968883213,1), (3021753719,1691803352902163,0), (3044206919,766199764993163,0), 
  (3074047319,83634883369538,0), (3074824919,673391918611913,0), (3074999879,1395649095678338,0), (3078129719,500032754133413,1), (3081123479,948315276120713,0), (3101678039,2030765106507638,0), 
  (3104665319,2134688288395163,0), (3105442919,580584072230663,1), (3107801639,1583431286950013,0), (3135283319,2041880442013913,1), (3139365719,314417061370913,0), (3142359479,762699583358213,0), 
  (3166678919,394968379468163,0), (3172977479,669891736976963,0), (3174843719,1227764120995913,0), (3193532039,1752341567363888,0), (3196519319,1856264749251413,0), (3197296919,302160533086913,0), 
  (3199655639,1305007747806263,0), (3200601719,128801368608413,1), (3203595479,577083890595713,0), (3205461719,1134956274614663,1), (3536379000,1,1)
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

private def list22_0 : List ℕ := [137048, 137340, 138264, 145530, 145770, 147714, 154058, 155220, 155274, 155948, 163508, 164430, 164724, 165690, 166614, 167190, 173880, 174120, 174174, 174848, 183570, 184298, 191858, 193020, 336714, 337290, 343980, 344220, 344274, 346164, 353430, 353670, 354398, 354690, 355614, 356190, 361958, 362880, 364140, 372330]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,0,35),(18,0,83),(8,0,72),(16,0,190),(19,0,64),(13,0,16),(3,0,49),(4,0,50),(9,0,177),(10,0,187),(20,0,77),(21,0,58),(11,0,59),(12,0,65),(17,0,96),(22,0,37),(23,0,26),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,95,70),(18,7,95),(8,195,243),(16,95,28),(19,1,65),(14,0,41),(5,0,155),(6,0,162),(9,139,81),(10,129,74),(20,53,137),(21,69,131),(11,61,139),(12,94,161),(17,180,33),(22,17,61),(23,250,20),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,9,70),(18,195,64),(8,103,174),(16,127,53),(19,116,182),(15,0,13),(5,90,60),(6,178,152),(9,241,175),(10,213,146),(20,64,148),(21,39,105),(11,228,32),(12,150,226),(17,116,219),(22,112,158),(23,231,253),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,92,93),(18,72,212),(8,48,157),(16,133,69),(19,211,23),(14,115,18),(5,103,139),(6,113,156),(9,200,148),(10,154,99),(20,225,20),(21,221,33),(11,68,187),(12,170,22),(17,232,78),(22,101,160),(23,7,40),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,56,108),(18,15,147),(8,249,118),(16,80,25),(19,258,68),(14,17,69),(5,131,175),(6,41,92),(9,125,77),(10,130,85),(20,65,154),(21,56,127),(11,47,166),(12,256,98),(17,104,209),(22,255,51),(23,17,53),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,107,114),(18,48,197),(8,122,223),(16,117,58),(19,199,6),(15,25,42),(5,12,75),(6,144,5),(9,201,154),(10,73,28),(20,70,158),(21,41,113),(11,251,101),(12,139,255),(17,229,72),(22,236,35),(23,235,258),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,106,84),(18,143,100),(8,204,80),(16,35,1),(19,89,168),(13,28,55),(3,8,44),(4,18,55),(9,82,43),(10,206,168),(20,142,207),(21,104,176),(11,156,33),(12,238,114),(17,243,91),(22,185,249),(23,173,209),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,38,35),(18,88,57),(8,20,177),(16,70,34),(19,77,154),(14,82,145),(5,55,190),(6,8,143),(9,94,54),(10,9,218),(20,71,164),(21,59,133),(11,82,235),(12,244,129),(17,215,66),(22,128,204),(23,18,59),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,115,5),(18,115,73),(8,23,182),(16,165,130),(19,209,27),(15,22,45),(5,108,41),(6,25,165),(9,79,42),(10,175,123),(20,190,249),(21,139,219),(11,121,2),(12,130,23),(17,99,212),(22,26,104),(23,118,168),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,77,118),(18,153,133),(8,44,202),(16,241,201),(19,164,237),(13,57,21),(3,16,58),(4,38,24),(9,163,136),(10,226,193),(20,13,103),(21,5,76),(11,49,212),(12,233,123),(17,211,65),(22,257,77),(23,4,36),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,85,11),(18,223,6),(8,217,147),(16,26,8),(19,170,250),(13,56,24),(3,43,48),(4,6,13),(9,44,22),(10,67,41),(20,151,216),(21,106,182),(11,192,102),(12,224,142),(17,87,201),(22,47,146),(23,179,212),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,53,59),(18,9,27),(8,92,6),(16,114,86),(19,109,188),(14,103,31),(5,140,167),(6,27,53),(9,129,106),(10,127,101),(20,236,46),(21,226,48),(11,137,53),(12,147,73),(17,174,44),(22,96,191),(23,13,52),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,96,50),(18,189,207),(8,46,227),(16,161,138),(19,30,104),(15,46,21),(5,27,57),(6,189,21),(9,38,21),(10,33,17),(20,196,258),(21,144,224),(11,148,66),(12,121,51),(17,205,69),(22,161,247),(23,120,176),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,37,80),(18,22,42),(8,236,185),(16,74,46),(19,244,57),(14,56,129),(5,157,1),(6,82,121),(9,31,9),(10,240,215),(20,81,174),(21,75,148),(11,159,88),(12,63,253),(17,251,108),(22,149,234),(23,256,29),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,68,80),(18,205,10),(8,163,95),(16,99,79),(19,92,175),(15,17,47),(5,50,97),(6,57,112),(9,131,111),(10,55,35),(20,86,178),(21,46,125),(11,43,243),(12,119,53),(17,168,41),(22,229,75),(23,240,5),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,97,118),(18,190,224),(8,111,37),(16,251,233),(19,165,246),(14,50,127),(5,9,62),(6,56,118),(9,96,68),(10,61,43),(20,21,115),(21,18,92),(11,161,93),(12,56,254),(17,187,57),(22,97,200),(23,248,23),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,34,103),(18,82,150),(8,117,73),(16,105,92),(19,193,17),(14,23,109),(5,68,184),(6,190,115),(9,98,84),(10,8,244),(20,239,61),(21,229,52),(11,168,128),(12,134,103),(17,36,147),(22,219,78),(23,15,58),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,113,118),(18,28,90),(8,63,29),(16,54,43),(19,241,62),(14,70,9),(5,94,21),(6,125,46),(9,17,5),(10,241,223),(20,88,182),(21,66,140),(11,143,108),(12,218,187),(17,160,38),(22,122,227),(23,21,74),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,73,93),(18,45,118),(8,65,34),(16,155,146),(19,107,194),(15,15,49),(5,142,72),(6,154,71),(9,3,235),(10,147,133),(20,201,11),(21,145,233),(11,182,146),(12,108,75),(17,59,170),(22,18,144),(23,123,182),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,42,84),(18,86,161),(8,89,56),(16,228,211),(19,59,145),(13,53,27),(3,29,6),(4,15,52),(9,102,90),(10,211,200),(20,26,132),(21,10,85),(11,119,83),(12,207,181),(17,157,35),(22,250,107),(23,8,49),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,94,46),(18,105,1),(8,87,98),(16,47,49),(19,56,146),(14,133,86),(5,18,36),(6,90,105),(9,216,219),(10,95,97),(20,92,189),(21,71,151),(11,174,185),(12,206,214),(17,18,140),(22,242,124),(23,22,79),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,20,11),(18,165,69),(8,116,126),(16,216,223),(19,141,229),(13,14,59),(3,1,11),(4,1,11),(9,60,61),(10,71,75),(20,38,149),(21,12,94),(11,145,155),(12,201,205),(17,12,138),(22,125,252),(23,11,54),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,29,24),(18,8,172),(8,13,61),(16,13,21),(19,153,247),(13,9,61),(3,30,60),(4,30,58),(9,169,181),(10,172,183),(20,172,243),(21,114,203),(11,14,46),(12,190,232),(17,144,30),(22,173,64),(23,186,226),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,72,84),(18,178,140),(8,113,160),(16,40,56),(19,137,230),(14,59,19),(5,132,46),(6,42,159),(9,179,195),(10,217,234),(20,105,199),(21,73,164),(11,209,247),(12,198,248),(17,122,3),(22,113,1),(23,25,83),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,28,20),(7,63,31),(18,51,131),(8,246,151),(16,237,197),(19,235,131),(15,27,30),(5,20,148),(6,147,77),(9,192,158),(10,137,98),(20,211,111),(21,84,246),(11,51,205),(12,177,62),(17,22,8),(22,189,132),(23,6,92),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,91,65),(18,38,120),(8,207,100),(16,144,97),(19,37,205),(14,68,79),(5,169,111),(6,145,84),(9,151,122),(10,150,106),(20,168,47),(21,50,215),(11,167,41),(12,111,5),(17,42,21),(22,42,244),(23,24,109),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,30,50),(18,152,46),(8,213,133),(16,239,205),(19,66,231),(14,39,62),(5,33,37),(6,74,80),(9,156,133),(10,84,56),(20,106,256),(21,19,174),(11,171,86),(12,195,110),(17,134,124),(22,174,134),(23,55,144),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,109,65),(18,91,213),(8,176,88),(16,195,173),(19,118,28),(14,84,105),(5,63,70),(6,11,17),(9,83,56),(10,66,40),(20,212,119),(21,107,15),(11,149,60),(12,25,194),(17,11,1),(22,71,22),(23,71,155),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,69,41),(18,121,5),(8,180,93),(16,22,2),(19,249,150),(15,23,31),(5,115,121),(6,30,37),(9,66,45),(10,239,210),(20,51,227),(21,189,98),(11,193,95),(12,164,80),(17,152,141),(22,228,196),(23,181,247),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,45,70),(18,137,36),(8,14,206),(16,231,202),(19,48,217),(15,48,3),(5,134,159),(6,108,131),(9,157,138),(10,14,238),(20,218,127),(21,87,255),(11,87,9),(12,162,85),(17,130,115),(22,52,9),(23,9,97),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,7,93),(18,12,173),(8,226,196),(16,234,212),(19,147,52),(14,104,139),(5,150,47),(6,33,135),(9,123,107),(10,203,191),(20,113,8),(21,20,180),(11,203,158),(12,185,138),(17,244,238),(22,34,12),(23,60,146),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,87,108),(18,170,123),(8,197,153),(16,187,176),(19,202,106),(14,2,40),(5,181,83),(6,169,65),(9,46,32),(10,188,177),(20,219,138),(21,110,23),(11,184,138),(12,8,223),(17,120,111),(22,201,178),(23,77,162),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,14,74),(18,17,185),(8,211,178),(16,100,89),(19,24,190),(13,23,33),(3,52,28),(4,27,59),(9,126,115),(10,161,142),(20,179,76),(21,47,216),(11,152,109),(12,2,213),(17,117,109),(22,73,49),(23,51,141),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,107,114),(18,24,197),(8,140,101),(16,196,181),(19,25,191),(14,58,91),(5,163,78),(6,87,191),(9,24,10),(10,50,38),(20,217,136),(21,119,30),(11,226,190),(12,95,59),(17,53,45),(22,88,72),(23,35,125),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,26,114),(18,210,160),(8,38,251),(16,221,206),(19,130,40),(15,18,33),(5,59,176),(6,63,179),(9,124,113),(10,118,100),(20,228,147),(21,89,8),(11,120,75),(12,152,118),(17,239,233),(22,181,167),(23,12,100),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,52,35),(18,196,148),(8,235,214),(16,126,112),(19,203,111),(14,52,88),(5,15,136),(6,61,186),(9,85,72),(10,125,117),(20,177,74),(21,55,222),(11,227,196),(12,87,60),(17,253,247),(22,38,16),(23,27,117),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,25,84),(18,75,67),(8,130,124),(16,157,152),(19,33,206),(13,19,38),(3,23,19),(4,54,47),(9,243,239),(10,7,3),(20,4,195),(21,149,65),(11,19,10),(12,251,240),(17,256,254),(22,123,116),(23,222,30),(24,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,105,17),(18,84,80),(8,242,238),(16,227,224),(19,227,140),(14,25,71),(5,71,61),(6,193,184),(9,87,86),(10,63,60),(20,122,17),(21,22,186),(11,234,230),(12,171,169),(17,88,86),(22,169,168),(23,63,154),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,86,41),(18,101,103),(8,159,161),(16,191,192),(19,99,18),(14,120,24),(5,87,89),(6,40,44),(9,223,224),(10,169,171),(20,226,152),(21,122,35),(11,249,252),(12,82,83),(17,148,149),(22,215,216),(23,41,130),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,83,59),(18,163,219),(8,8,50),(16,214,232),(19,44,225),(14,89,1),(5,192,77),(6,160,39),(9,50,59),(10,186,195),(20,134,31),(21,26,193),(11,1,31),(12,158,200),(17,191,196),(22,27,50),(23,67,161),(24,0,43),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [372570, 373298, 375090, 380858, 381780, 382748, 384540, 391230, 391470, 391524, 392198, 392490, 393990, 534240, 535740, 543398, 545190, 550958, 551880, 553140, 560408, 561570, 562590, 564090, 570780, 571074, 572964, 573540, 580230, 582990, 588758, 589680, 589920, 590648, 590940, 732690, 733614, 734190, 740880, 741174]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,49,74),(18,110,151),(8,224,1),(16,177,186),(19,97,20),(14,135,49),(5,25,109),(6,94,175),(9,208,222),(10,170,180),(20,231,162),(21,115,31),(11,240,18),(12,246,30),(17,76,81),(22,193,211),(23,80,175),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,94,46),(18,169,1),(8,241,32),(16,88,101),(19,180,96),(13,15,42),(3,4,33),(4,2,34),(9,53,63),(10,134,153),(20,187,98),(21,49,227),(11,221,248),(12,236,18),(17,73,80),(22,66,85),(23,57,152),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,12,118),(18,134,188),(8,24,75),(16,109,131),(19,101,26),(14,37,96),(5,56,162),(6,180,101),(9,12,29),(10,105,121),(20,186,97),(21,60,239),(11,21,62),(12,67,116),(17,200,214),(22,30,60),(23,31,127),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,101,55),(18,11,108),(8,170,229),(16,145,162),(19,195,113),(13,11,45),(3,34,27),(4,32,21),(9,162,183),(10,237,13),(20,19,215),(21,156,81),(11,69,150),(12,227,40),(17,206,227),(22,114,159),(23,225,43),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,67,103),(18,26,129),(8,33,119),(16,207,238),(19,125,46),(14,7,81),(5,112,88),(6,119,97),(9,14,35),(10,48,70),(20,144,44),(21,27,200),(11,26,100),(12,148,229),(17,46,61),(22,163,203),(23,70,167),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,72,84),(18,30,140),(8,5,102),(16,82,110),(19,257,183),(13,46,10),(3,39,35),(4,51,46),(9,18,39),(10,12,32),(20,194,114),(21,51,234),(11,242,55),(12,221,44),(17,169,183),(22,195,226),(23,61,159),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,110,46),(18,206,96),(8,47,143),(16,98,139),(19,181,102),(14,100,32),(5,171,178),(6,146,153),(9,209,245),(10,230,16),(20,193,112),(21,62,247),(11,42,140),(12,58,145),(17,56,71),(22,166,209),(23,34,133),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,28,20),(7,48,31),(18,102,33),(8,54,179),(16,203,245),(19,208,129),(14,74,16),(5,35,104),(6,75,149),(9,211,13),(10,167,204),(20,153,59),(21,28,211),(11,52,177),(12,137,3),(17,145,163),(22,20,86),(23,76,174),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,8,46),(18,41,192),(8,4,134),(16,168,200),(19,254,184),(14,122,63),(5,67,133),(6,13,86),(9,141,170),(10,145,189),(20,242,181),(21,118,43),(11,34,157),(12,219,77),(17,29,50),(22,190,238),(23,85,187),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,88,17),(18,60,216),(8,7,141),(16,250,29),(19,123,47),(15,38,12),(5,116,189),(6,31,110),(9,128,160),(10,59,96),(20,89,9),(21,202,130),(11,64,197),(12,109,230),(17,166,189),(22,89,156),(23,195,10),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,3),(2,6,20),(7,54,11),(18,107,40),(8,31,162),(16,73,119),(19,75,7),(13,6,49),(3,21,40),(4,39,3),(9,218,19),(10,116,164),(20,200,129),(21,54,241),(11,6,129),(12,210,69),(17,26,49),(22,62,121),(23,65,165),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,30,50),(18,116,46),(8,213,76),(16,174,205),(19,76,8),(14,28,113),(5,48,127),(6,124,10),(9,117,146),(10,21,52),(20,240,180),(21,126,53),(11,71,207),(12,52,173),(17,222,240),(22,80,147),(23,47,147),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,89,84),(18,62,3),(8,66,203),(16,93,147),(19,259,192),(14,20,110),(5,95,195),(6,107,6),(9,173,214),(10,89,128),(20,198,128),(21,67,256),(11,72,217),(12,49,175),(17,151,172),(22,24,95),(23,38,140),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,81,103),(18,167,221),(8,244,208),(16,68,48),(19,239,232),(14,134,119),(5,54,137),(6,127,16),(9,51,34),(10,6,242),(20,83,78),(21,163,153),(11,255,216),(12,141,92),(17,4,126),(22,170,5),(23,90,223),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,29,24),(18,125,172),(8,120,68),(16,249,236),(19,161,157),(14,131,116),(5,99,5),(6,109,12),(9,114,103),(10,81,65),(20,23,18),(21,100,96),(11,256,223),(12,133,93),(17,197,70),(22,118,220),(23,84,215),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,87,108),(18,21,123),(8,105,90),(16,222,217),(19,55,53),(13,25,22),(3,53,46),(4,28,25),(9,121,116),(10,224,222),(20,36,33),(21,93,90),(11,225,213),(12,35,29),(17,167,47),(22,8,145),(23,101,239),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,6,65),(18,199,79),(8,139,136),(16,243,242),(19,243,242),(14,53,51),(5,22,17),(6,64,59),(9,76,75),(10,199,198),(20,34,32),(21,103,102),(11,25,23),(12,126,125),(17,54,171),(22,237,110),(23,86,219),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,97,118),(18,78,224),(8,3,30),(16,15,17),(19,69,71),(13,20,26),(3,26,38),(4,56,14),(9,233,242),(10,62,72),(20,166,170),(21,195,198),(11,81,103),(12,31,46),(17,58,177),(22,65,208),(23,254,126),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,61,50),(18,89,16),(8,146,171),(16,94,102),(19,5,10),(14,26,33),(5,81,135),(6,197,55),(9,80,88),(10,126,139),(20,244,247),(21,61,63),(11,30,57),(12,204,237),(17,143,23),(22,108,248),(23,107,243),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,45,70),(18,104,36),(8,36,69),(16,52,62),(19,136,142),(14,121,130),(5,93,164),(6,45,122),(9,213,226),(10,235,245),(20,94,104),(21,168,171),(11,48,89),(12,120,149),(17,216,89),(22,164,44),(23,94,232),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,75,46),(18,156,136),(8,27,99),(16,11,24),(19,149,159),(13,51,58),(3,59,42),(4,43,26),(9,193,212),(10,185,205),(20,173,176),(21,197,207),(11,114,179),(12,16,70),(17,153,43),(22,194,93),(23,257,131),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,2,108),(18,112,81),(8,123,191),(16,38,59),(19,132,144),(14,136,11),(5,30,185),(6,96,47),(9,203,225),(10,236,10),(20,108,118),(21,157,167),(11,38,110),(12,26,84),(17,131,13),(22,138,36),(23,116,252),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,26,114),(18,177,160),(8,58,137),(16,45,75),(19,216,226),(14,42,66),(5,14,180),(6,9,172),(9,174,202),(10,94,115),(20,107,116),(21,170,175),(11,84,164),(12,107,182),(17,63,198),(22,23,197),(23,95,236),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,82,35),(18,138,126),(8,181,240),(16,230,3),(19,138,148),(14,38,64),(5,65,42),(6,185,170),(9,1,30),(10,182,208),(20,50,60),(21,108,117),(11,85,169),(12,99,183),(17,10,142),(22,231,150),(23,89,228),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,23,17),(18,29,52),(8,188,22),(16,81,120),(19,167,178),(14,8,45),(5,118,161),(6,120,167),(9,4,36),(10,109,148),(20,252,5),(21,68,79),(11,92,204),(12,186,38),(17,100,250),(22,102,21),(23,110,246),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,64,5),(18,209,13),(8,144,237),(16,132,163),(19,79,94),(15,8,26),(5,6,52),(6,79,129),(9,155,186),(10,20,45),(20,224,234),(21,244,3),(11,105,224),(12,155,7),(17,128,17),(22,171,91),(23,230,99),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,39,41),(18,225,39),(8,234,112),(16,65,111),(19,152,166),(15,39,51),(5,26,96),(6,151,19),(9,8,40),(10,36,69),(20,123,145),(21,136,152),(11,7,126),(12,153,15),(17,95,246),(22,239,175),(23,68,210),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,66,74),(18,211,31),(8,199,51),(16,220,9),(19,220,233),(14,101,140),(5,182,58),(6,150,24),(9,205,2),(10,42,83),(20,55,72),(21,111,123),(11,118,237),(12,90,209),(17,110,5),(22,106,31),(23,91,234),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,1,59),(18,106,180),(8,205,91),(16,71,129),(19,248,2),(14,76,124),(5,39,177),(6,81,22),(9,206,16),(10,233,29),(20,259,14),(21,72,83),(11,125,8),(12,174,64),(17,207,101),(22,224,177),(23,113,251),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,47,118),(18,63,154),(8,212,121),(16,209,14),(19,35,54),(14,21,72),(5,102,73),(6,111,78),(9,165,217),(10,165,216),(20,66,85),(21,112,129),(11,144,40),(12,78,241),(17,224,114),(22,225,186),(23,93,238),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,15,55),(18,168,71),(8,96,10),(16,244,42),(19,127,151),(13,4,30),(3,47,55),(4,9,16),(9,92,143),(10,31,86),(20,185,205),(21,206,223),(11,206,127),(12,239,157),(17,228,123),(22,53,11),(23,1,148),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,100,103),(18,179,85),(8,218,154),(16,60,137),(19,63,81),(14,143,57),(5,156,194),(6,38,72),(9,166,230),(10,92,159),(20,10,27),(21,74,91),(11,154,73),(12,159,89),(17,60,223),(22,99,63),(23,115,255),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,62,118),(18,127,34),(8,184,114),(16,20,87),(19,115,134),(14,43,97),(5,191,28),(6,171,14),(9,101,150),(10,79,135),(20,139,160),(21,165,183),(11,131,56),(12,247,176),(17,185,93),(22,253,218),(23,122,3),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,106,84),(18,184,100),(8,204,138),(16,189,1),(19,200,218),(13,34,1),(3,54,9),(4,29,40),(9,172,236),(10,53,110),(20,75,95),(21,104,124),(11,98,33),(12,238,166),(17,182,91),(22,136,98),(23,108,249),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,79,5),(18,193,111),(8,129,52),(16,27,96),(19,201,219),(14,93,4),(5,170,24),(6,93,137),(9,69,132),(10,196,15),(20,135,159),(21,172,194),(11,175,104),(12,74,10),(17,125,25),(22,153,117),(23,102,244),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,19,59),(18,32,56),(8,168,192),(16,185,194),(19,95,185),(14,60,15),(5,179,34),(6,95,142),(9,7,15),(10,184,192),(20,229,48),(21,209,38),(11,90,115),(12,163,188),(17,158,162),(22,230,243),(23,132,44),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,19,32),(7,53,59),(18,218,27),(8,70,104),(16,208,219),(19,212,36),(15,20,4),(5,74,126),(6,68,133),(9,108,118),(10,11,19),(20,235,56),(21,178,16),(11,245,12),(12,222,252),(17,92,97),(22,67,82),(23,105,16),(24,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,78,98),(18,202,14),(8,12,43),(16,113,125),(19,22,108),(14,55,13),(5,29,92),(6,66,138),(9,64,78),(10,22,25),(20,184,254),(21,138,235),(11,91,122),(12,156,189),(17,107,113),(22,192,206),(23,121,32),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,16,80),(18,94,164),(8,21,82),(16,210,235),(19,41,135),(14,27,141),(5,85,16),(6,4,136),(9,67,93),(10,202,220),(20,140,223),(21,109,196),(11,94,162),(12,243,42),(17,203,221),(22,54,83),(23,160,75),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,58,70),(18,54,135),(8,231,39),(16,7,19),(19,221,49),(15,16,5),(5,166,100),(6,163,98),(9,221,244),(10,93,111),(20,82,183),(21,29,121),(11,116,172),(12,212,17),(17,235,242),(22,119,148),(23,259,194),(24,0,83),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [741848, 742140, 743064, 743640, 749408, 750570, 751298, 758858, 760074, 760748, 762540, 768308, 770490, 771414, 771990, 778920, 779648, 780864, 781440, 788370, 789390, 790890, 932064, 932640, 939570, 948780, 949020, 949074, 950040, 950964, 957308, 958230, 958470, 959198, 967680, 968940, 969864, 977370, 979314, 979890]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,27,65),(18,99,175),(8,248,62),(16,85,106),(19,176,11),(13,54,35),(3,32,18),(4,19,60),(9,74,99),(10,157,179),(20,192,7),(21,134,232),(11,44,111),(12,55,115),(17,83,90),(22,84,115),(23,149,66),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,117,103),(18,109,183),(8,190,233),(16,180,199),(19,177,12),(14,123,94),(5,98,44),(6,49,192),(9,207,228),(10,46,64),(20,233,62),(21,213,45),(11,123,191),(12,154,215),(17,14,24),(22,105,141),(23,137,48),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,34,103),(18,68,150),(8,97,164),(16,204,229),(19,32,120),(15,43,36),(5,193,141),(6,29,181),(9,70,97),(10,114,138),(20,237,68),(21,181,24),(11,17,78),(12,211,24),(17,192,210),(22,198,222),(23,106,19),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,60,24),(18,55,144),(8,35,115),(16,104,136),(19,98,196),(14,114,90),(5,146,107),(6,26,188),(9,33,55),(10,122,152),(20,191,6),(21,143,242),(11,124,198),(12,146,216),(17,218,230),(22,55,87),(23,124,39),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,33,74),(18,159,59),(8,183,2),(16,140,166),(19,189,29),(13,52,39),(3,61,7),(4,44,48),(9,182,215),(10,4,30),(20,22,146),(21,243,82),(11,183,13),(12,50,135),(17,225,237),(22,139,184),(23,37,233),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,76,24),(18,117,18),(8,247,108),(16,169,198),(19,173,15),(14,137,118),(5,38,66),(6,100,123),(9,194,227),(10,47,80),(20,238,79),(21,201,40),(11,106,214),(12,54,151),(17,181,202),(22,79,133),(23,177,88),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,2,108),(18,174,81),(8,18,131),(16,78,115),(19,253,90),(13,17,5),(3,10,22),(4,7,17),(9,37,65),(10,24,54),(20,197,16),(21,135,238),(11,74,188),(12,43,144),(17,178,199),(22,212,259),(23,153,73),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,12,118),(18,20,188),(8,201,67),(16,134,171),(19,9,110),(13,12,8),(3,37,12),(4,36,5),(9,147,190),(10,108,160),(20,30,156),(21,248,88),(11,215,79),(12,39,167),(17,67,85),(22,258,69),(23,42,237),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,21,41),(18,214,162),(8,19,169),(16,247,33),(19,119,223),(15,9,7),(5,10,125),(6,83,3),(9,144,188),(10,78,119),(20,93,203),(21,32,132),(11,173,45),(12,192,68),(17,176,204),(22,109,182),(23,2,202),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,102,35),(18,37,220),(8,40,193),(16,66,122),(19,73,179),(13,48,44),(3,45,25),(4,53,35),(9,0,47),(10,131,187),(20,204,29),(21,137,245),(11,107,250),(12,36,172),(17,40,62),(22,81,157),(23,156,78),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,22,108),(18,215,176),(8,78,222),(16,91,150),(19,255,100),(14,102,98),(5,188,130),(6,157,102),(9,199,6),(10,102,163),(20,202,28),(21,150,2),(11,186,63),(12,127,20),(17,161,190),(22,45,127),(23,129,50),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,3),(2,30,32),(7,110,46),(18,93,96),(8,215,135),(16,121,175),(19,83,197),(13,41,47),(3,15,17),(4,20,22),(9,119,164),(10,232,37),(20,39,169),(21,250,97),(11,238,153),(12,33,196),(17,164,194),(22,135,213),(23,45,241),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,57,114),(18,124,139),(8,232,173),(16,167,218),(19,158,3),(14,29,36),(5,64,86),(6,132,158),(9,104,153),(10,143,207),(20,245,100),(21,217,64),(11,218,136),(12,122,47),(17,77,102),(22,221,59),(23,145,69),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,90,114),(18,76,98),(8,158,81),(16,183,248),(19,14,117),(15,6,11),(5,151,186),(6,116,148),(9,201,23),(10,221,28),(20,250,110),(21,187,37),(11,99,28),(12,179,106),(17,6,39),(22,57,154),(23,111,28),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,0,35),(18,65,83),(8,107,25),(16,84,154),(19,74,186),(14,22,34),(5,110,144),(6,114,155),(9,159,220),(10,227,39),(20,209,43),(21,154,9),(11,220,142),(12,113,48),(17,20,52),(22,179,4),(23,134,56),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,18,35),(18,130,182),(8,60,15),(16,156,213),(19,155,4),(14,44,65),(5,197,105),(6,176,88),(9,94,152),(10,144,218),(20,251,117),(21,212,57),(11,199,160),(12,27,242),(17,252,31),(22,205,48),(23,185,98),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,62,118),(18,187,34),(8,85,45),(16,51,141),(19,236,82),(13,36,50),(3,57,31),(4,31,4),(9,163,238),(10,113,193),(20,214,58),(21,141,6),(11,170,132),(12,13,234),(17,249,28),(22,76,188),(23,163,87),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,69,41),(18,155,5),(8,180,148),(16,179,2),(19,85,204),(15,34,41),(5,76,3),(6,69,2),(9,161,237),(10,82,158),(20,255,124),(21,189,44),(11,135,95),(12,164,131),(17,106,141),(22,187,33),(23,114,33),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,99,74),(18,145,222),(8,128,94),(16,77,160),(19,160,13),(14,87,111),(5,32,158),(6,67,7),(9,127,196),(10,87,174),(20,213,57),(21,158,17),(11,241,219),(12,104,71),(17,127,155),(22,40,162),(23,139,64),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,116,74),(18,203,87),(8,83,84),(16,151,225),(19,234,84),(14,107,142),(5,117,119),(6,139,140),(9,52,134),(10,18,88),(20,257,133),(21,214,70),(11,231,232),(12,11,12),(17,98,136),(22,68,202),(23,191,104),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,16,80),(18,50,164),(8,21,26),(16,158,235),(19,51,169),(14,12,48),(5,101,114),(6,50,58),(9,31,109),(10,120,215),(20,253,130),(21,220,80),(11,4,15),(12,97,100),(17,32,74),(22,217,94),(23,150,81),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,77,118),(18,226,133),(8,145,156),(16,63,164),(19,238,91),(14,5,46),(5,149,173),(6,28,51),(9,96,168),(10,212,43),(20,220,69),(21,161,25),(11,5,20),(12,91,101),(17,231,19),(22,172,43),(23,142,72),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,105,17),(18,70,80),(8,228,71),(16,72,108),(19,67,252),(15,44,19),(5,2,23),(6,35,52),(9,62,100),(10,190,219),(20,120,24),(21,225,146),(11,76,180),(12,249,81),(17,2,139),(22,142,58),(23,157,112),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,15,55),(18,58,71),(8,189,16),(16,226,6),(19,133,58),(14,117,54),(5,153,183),(6,32,60),(9,28,57),(10,197,228),(20,52,241),(21,192,120),(11,195,24),(12,184,32),(17,16,154),(22,254,180),(23,189,135),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,36,55),(18,122,166),(8,152,9),(16,30,76),(19,213,139),(14,138,80),(5,43,138),(6,103,195),(9,184,229),(10,107,156),(20,121,37),(21,249,173),(11,176,37),(12,86,217),(17,248,135),(22,14,214),(23,218,190),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,13,29),(7,51,80),(18,35,142),(8,210,127),(16,64,135),(19,245,174),(14,10,112),(5,128,120),(6,126,117),(9,231,41),(10,2,51),(20,2,210),(21,155,86),(11,229,134),(12,1,160),(17,226,118),(22,245,207),(23,211,183),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,15,8),(7,13,98),(18,194,74),(8,172,74),(16,23,83),(19,34,224),(14,61,14),(5,160,152),(6,54,48),(9,149,204),(10,231,34),(20,131,49),(21,252,179),(11,210,112),(12,76,250),(17,94,255),(22,151,103),(23,221,193),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,95,70),(18,217,95),(8,175,79),(16,116,172),(19,162,88),(15,10,50),(5,19,8),(6,89,73),(9,142,191),(10,141,201),(20,232,175),(21,77,13),(11,239,147),(12,228,132),(17,245,137),(22,56,2),(23,46,14),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,34,103),(18,43,150),(8,117,17),(16,32,92),(19,114,42),(14,106,67),(5,145,147),(6,173,174),(9,130,178),(10,90,151),(20,126,45),(21,7,191),(11,244,165),(12,165,79),(17,27,175),(22,39,256),(23,199,158),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,3),(2,7,26),(7,67,103),(18,4,129),(8,11,200),(16,55,124),(19,228,163),(15,40,24),(5,40,49),(6,161,164),(9,232,48),(10,176,225),(20,141,54),(21,231,169),(11,141,50),(12,225,140),(17,213,112),(22,137,90),(23,164,119),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,66,74),(18,97,31),(8,109,42),(16,240,44),(19,124,61),(13,43,29),(3,20,36),(4,23,42),(9,110,167),(10,44,103),(20,188,125),(21,36,228),(11,36,246),(12,61,6),(17,236,132),(22,74,41),(23,96,62),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,1,23),(7,32,5),(18,114,44),(8,225,187),(16,57,142),(19,60,256),(14,77,47),(5,51,129),(6,91,168),(9,189,20),(10,104,181),(20,12,221),(21,159,95),(11,253,208),(12,245,193),(17,68,234),(22,120,92),(23,213,188),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,3,2),(7,112,24),(18,47,208),(8,194,142),(16,16,90),(19,112,45),(14,126,92),(5,84,165),(6,20,106),(9,120,176),(10,91,166),(20,143,63),(21,254,185),(11,236,189),(12,66,21),(17,195,105),(22,13,246),(23,224,197),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,40,108),(18,119,53),(8,209,167),(16,184,5),(19,198,128),(13,7,60),(3,24,51),(4,41,12),(9,197,27),(10,68,132),(20,80,3),(21,188,128),(11,211,163),(12,57,9),(17,193,103),(22,155,130),(23,207,180),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,22,17),(7,10,50),(18,186,171),(8,239,230),(16,50,148),(19,143,78),(14,144,125),(5,168,143),(6,43,23),(9,156,234),(10,229,56),(20,15,230),(21,162,101),(11,22,11),(12,235,220),(17,165,84),(22,240,233),(23,216,192),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,111,70),(18,201,191),(8,155,150),(16,18,107),(19,19,214),(14,95,75),(5,187,174),(6,99,85),(9,58,137),(10,76,162),(20,150,73),(21,11,205),(11,39,35),(12,143,136),(17,241,146),(22,32,29),(23,203,170),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,16,14),(7,28,70),(18,158,157),(8,57,55),(16,41,143),(19,126,70),(15,35,28),(5,82,80),(6,76,70),(9,157,240),(10,149,238),(20,155,84),(21,236,177),(11,202,200),(12,203,202),(17,159,82),(22,131,129),(23,169,128),(24,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,3),(2,12,23),(7,71,108),(18,204,23),(8,220,245),(16,10,103),(19,16,215),(14,108,99),(5,123,196),(6,141,15),(9,46,135),(10,77,177),(20,157,87),(21,1,199),(11,27,58),(12,45,72),(17,150,79),(22,3,19),(23,227,204),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,3),(2,4,8),(7,4,114),(18,19,66),(8,77,125),(16,36,149),(19,210,156),(15,2,1),(5,4,91),(6,36,128),(9,124,210),(10,23,100),(20,163,91),(21,237,184),(11,233,3),(12,191,231),(17,15,188),(22,251,7),(23,172,136),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,38,35),(18,2,57),(8,20,64),(16,193,34),(19,21,222),(14,6,3),(5,154,53),(6,34,134),(9,85,171),(10,27,117),(20,90,25),(21,204,147),(11,65,117),(12,128,168),(17,34,208),(22,111,140),(23,198,166),(24,0,123),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [985658, 986580, 986820, 987548, 987840, 988764, 989340, 1129298, 1130514, 1136858]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,9,3),(2,18,26),(7,3,84),(18,113,198),(8,166,221),(16,215,67),(19,103,50),(13,2,3),(3,3,50),(4,45,33),(9,243,105),(10,140,3),(20,208,167),(21,42,253),(11,130,201),(12,34,88),(17,37,220),(22,199,223),(23,103,82),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,31,5),(7,88,17),(18,128,216),(8,28,110),(16,39,159),(19,38,251),(14,128,132),(5,13,172),(6,166,130),(9,87,180),(10,214,60),(20,35,246),(21,166,116),(11,77,151),(12,208,28),(17,129,55),(22,232,10),(23,220,200),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,3),(2,0,17),(7,52,35),(18,61,148),(8,235,59),(16,4,112),(19,87,39),(14,30,35),(5,45,11),(6,104,62),(9,11,112),(10,194,49),(20,165,101),(21,4,210),(11,54,133),(12,37,102),(17,9,179),(22,143,176),(23,229,206),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,3),(2,9,5),(7,97,118),(18,132,224),(8,3,86),(16,170,17),(19,171,121),(13,31,32),(3,13,2),(4,8,57),(9,95,187),(10,173,26),(20,102,41),(21,195,142),(11,29,103),(12,31,96),(17,7,177),(22,6,46),(23,214,196),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,69,41),(18,141,5),(8,198,250),(16,12,123),(19,172,122),(14,78,85),(5,31,7),(6,18,187),(9,223,91),(10,57,171),(20,161,96),(21,14,218),(11,96,181),(12,124,197),(17,186,119),(22,25,70),(23,205,184),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,3),(2,25,2),(7,104,41),(18,92,200),(8,106,186),(16,31,153),(19,31,240),(15,29,32),(5,122,106),(6,196,177),(9,89,185),(10,124,243),(20,171,109),(21,240,190),(11,254,67),(12,180,4),(17,121,51),(22,126,165),(23,178,143),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,21,11),(7,14,74),(18,77,185),(8,41,132),(16,182,37),(19,93,43),(14,73,83),(5,79,69),(6,194,182),(9,49,145),(10,136,5),(20,99,40),(21,208,160),(11,97,194),(12,117,199),(17,133,64),(22,235,15),(23,201,171),(24,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,3),(2,27,14),(7,36,55),(18,181,166),(8,53,216),(16,61,128),(19,72,86),(13,18,37),(3,14,5),(4,10,61),(9,26,73),(10,155,209),(20,206,222),(21,230,251),(11,222,113),(12,112,19),(17,48,75),(22,100,183),(23,242,245),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,3),(2,10,11),(7,44,93),(18,149,146),(8,149,49),(16,188,246),(19,187,207),(15,14,37),(5,124,113),(6,1,183),(9,25,71),(10,112,178),(20,248,1),(21,21,34),(11,178,80),(12,14,178),(17,156,184),(22,210,28),(23,208,217),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,3),(2,24,29),(7,43,65),(18,25,49),(8,219,165),(16,118,178),(19,80,105),(13,13,40),(3,41,56),(4,37,49),(9,140,198),(10,1,58),(20,42,67),(21,78,99),(11,70,16),(12,105,41),(17,173,217),(22,152,241),(23,138,151),(24,0,3),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22Def : List ℕ := [1147230, 1147524, 1148198, 1148490, 1149414, 1149990, 1155758, 1157648, 1157940, 1158864, 1159440, 1165208, 1166130, 1166370, 1166424, 1167098, 1168890, 1174658, 1175580, 1175820, 1175874, 1177764, 1178340, 1185324, 1186290, 1187790, 1327748, 1328040, 1328964, 1329540, 1336230, 1336470, 1336524, 1338990, 1344758, 1346648, 1348440, 1355130, 1355424, 1356390, 1357314, 1357890, 1363658, 1364580, 1365548, 1365840, 1367340, 1373108, 1374270, 1376214, 1376790, 1383480, 1383720, 1384448, 1384740, 1526198, 1534974, 1535940, 1536864, 1537440, 1544130, 1544370, 1545098, 1546314, 1546890, 1553820, 1554840, 1556340, 1563270, 1563324, 1564290, 1565214, 1571558, 1572720, 1572774, 1573448, 1573740, 1574664, 1581930, 1582170, 1582224, 1582898, 1584114, 1724940, 1726440, 1732208, 1733130, 1733370, 1733424, 1734098, 1734390, 1735890, 1741658, 1742820, 1743548, 1743840, 1744764, 1745340, 1752030, 1752270, 1752324, 1754214, 1760558, 1761720, 1762448, 1764240, 1770930, 1771170, 1771224, 1771898, 1773114, 1779458, 1780620, 1780674, 1782564, 1783140, 1923098, 1930658, 1932548, 1932840, 1933764, 1934340, 1940108, 1941270, 1943790, 1949558, 1950774, 1951740, 1952664, 1959930, 1960224, 1962114, 1962690, 1968458, 1969674, 1970348, 1971564, 1972140, 1979070, 1979798, 1981014, 1981590, 2122764, 2123340, 2130030, 2130270, 2139480, 2139774, 2140448, 2140740, 2141664, 2148930, 2149170, 2151114, 2151690, 2157458, 2158620, 2158674, 2159640, 2161140, 2166908, 2167830, 2168070, 2168124, 2170014, 2170590, 2178248, 2179464, 2180040]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [138840, 144608, 145824, 157740, 164670, 165398, 175140, 176064, 176640, 182408, 183330, 183624, 185514, 186090, 192780, 193074, 194964, 195540, 335790, 344948, 353724, 363120, 363174, 363848, 365640, 371408, 382074, 390308, 561330, 561624, 563514, 569858, 571020, 571748, 572040, 579308, 580470, 580524, 582414, 592440, 732398, 739958, 750330, 750624, 752514, 760020, 761040, 761964, 769230, 769470, 769524, 770198, 777758, 778974, 779940, 788130, 789098, 790314, 938408, 940298, 940590, 941514, 942090, 947858, 949748, 958524, 959490, 967974, 968648, 970440, 976208, 977130, 978098, 978390, 1137780, 1138020, 1138074, 1139964, 1140540, 1146308, 1156680, 1168314, 1184108, 1185270, 1187214, 1335308, 1337198, 1345680, 1347864, 1354208, 1364820, 1374030, 1374324, 1374998, 1382558, 1385664, 1527414, 1527990, 1534680, 1534920, 1545390, 1553874, 1563030, 1565790, 1572480, 1581008, 1584690, 1724648, 1725864, 1742580, 1742874, 1752998, 1770008, 1773690, 1781640, 1924890, 1931580, 1931820, 1950720, 1953240, 1961190, 1970640, 1977908, 1979124, 1980090, 2121548, 2130998, 2132214, 2132790, 2139720, 2142240, 2149224, 2149898, 2150190, 2160564, 2176358, 2177280, 2177520, 2178540]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [146498, 146790, 148290, 154980, 156240, 157164, 172958, 184590, 193748, 194040, 335498, 343058, 345240, 346740, 352508, 365064, 372624, 373590, 374514, 382020, 383040, 383964, 393414, 533948, 535164, 541508, 542430, 542670, 542724, 543690, 544614, 552120, 552174, 552848, 554064, 554640, 562298, 581198, 581490, 589974, 591864, 741120, 751590, 753090, 759780, 778680, 787208, 788424, 930848, 931140, 939330, 939624, 951540, 960414, 960990, 966758, 967920, 977424, 986874, 1129590, 1131090, 1138748, 1139040, 1147470, 1156920, 1156974, 1167390, 1176548, 1176840, 1185030, 1185998, 1337490, 1338414, 1345920, 1345974, 1346940, 1355370, 1356098, 1364874, 1366764, 1375290, 1383774, 1386240, 1526490, 1533758, 1535648, 1543208, 1544424, 1552658, 1553580, 1554548, 1555764, 1562108, 1563998, 1575240, 1583190, 1735314, 1751108, 1753290, 1754790, 1761480, 1761774, 1762740, 1763664, 1772190, 1780380, 1781348, 1923390, 1924314, 1931874, 1941030, 1941324, 1941998, 1942290, 1943214, 1950480, 1951448, 1959008, 1960170, 1960898, 1969380, 1969620, 1978830, 2121840, 2129108, 2130324, 2131290, 2138558, 2148008, 2158380, 2159348, 2168798, 2169090, 2177574]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([137048, 137340, 138264, 138840, 144608, 145530, 145770, 145824, 146498, 146790, 147714, 148290, 154058, 154980, 155220, 155274, 155948, 156240, 157164, 157740, 163508, 164430, 164670, 164724, 165398, 165690, 166614, 167190, 172958, 173880, 174120, 174174, 174848, 175140, 176064, 176640, 182408, 183330, 183570, 183624, 184298, 184590, 185514, 186090, 191858, 192780, 193020, 193074, 193748, 194040, 194964, 195540] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22Def ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([137048, 137340, 138264, 138840, 144608, 145530, 145770, 145824, 146498, 146790, 147714, 148290, 154058, 154980, 155220, 155274, 155948, 156240, 157164, 157740, 163508, 164430, 164670, 164724, 165398, 165690, 166614, 167190, 172958, 173880, 174120, 174174, 174848, 175140, 176064, 176640, 182408, 183330, 183570, 183624, 184298, 184590, 185514, 186090, 191858, 192780, 193020, 193074, 193748, 194040, 194964, 195540] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22Def ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([1147230, 1147524, 1148198, 1148490, 1149414, 1149990, 1155758, 1157648, 1157940, 1158864, 1159440, 1165208, 1166130, 1166370, 1166424, 1167098, 1168890, 1174658, 1175580, 1175820, 1175874, 1177764, 1178340, 1185324, 1186290, 1187790, 1327748, 1328040, 1328964, 1329540, 1336230, 1336470, 1336524, 1338990, 1344758, 1346648, 1348440, 1355130, 1355424, 1356390, 1357314, 1357890, 1363658, 1364580, 1365548, 1365840, 1367340, 1373108, 1374270, 1376214, 1376790, 1383480, 1383720, 1384448, 1384740, 1526198, 1534974, 1535940, 1536864, 1537440, 1544130, 1544370, 1545098, 1546314, 1546890, 1553820, 1554840, 1556340, 1563270, 1563324, 1564290, 1565214, 1571558, 1572720, 1572774, 1573448, 1573740, 1574664, 1581930, 1582170, 1582224, 1582898, 1584114, 1724940, 1726440, 1732208, 1733130, 1733370, 1733424, 1734098, 1734390, 1735890, 1741658, 1742820, 1743548, 1743840, 1744764, 1745340, 1752030, 1752270, 1752324, 1754214, 1760558, 1761720, 1762448, 1764240, 1770930, 1771170, 1771224, 1771898, 1773114, 1779458, 1780620, 1780674, 1782564, 1783140, 1923098, 1930658, 1932548, 1932840, 1933764, 1934340, 1940108, 1941270, 1943790, 1949558, 1950774, 1951740, 1952664, 1959930, 1960224, 1962114, 1962690, 1968458, 1969674, 1970348, 1971564, 1972140, 1979070, 1979798, 1981014, 1981590, 2122764, 2123340, 2130030, 2130270, 2139480, 2139774, 2140448, 2140740, 2141664, 2148930, 2149170, 2151114, 2151690, 2157458, 2158620, 2158674, 2159640, 2161140, 2166908, 2167830, 2168070, 2168124, 2170014, 2170590, 2178248, 2179464, 2180040] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([138840, 144608, 145824, 157740, 164670, 165398, 175140, 176064, 176640, 182408, 183330, 183624, 185514, 186090, 192780, 193074, 194964, 195540, 335790, 344948, 353724, 363120, 363174, 363848, 365640, 371408, 382074, 390308, 561330, 561624, 563514, 569858, 571020, 571748, 572040, 579308, 580470, 580524, 582414, 592440, 732398, 739958, 750330, 750624, 752514, 760020, 761040, 761964, 769230, 769470, 769524, 770198, 777758, 778974, 779940, 788130, 789098, 790314, 938408, 940298, 940590, 941514, 942090, 947858, 949748, 958524, 959490, 967974, 968648, 970440, 976208, 977130, 978098, 978390, 1137780, 1138020, 1138074, 1139964, 1140540, 1146308, 1156680, 1168314, 1184108, 1185270, 1187214, 1335308, 1337198, 1345680, 1347864, 1354208, 1364820, 1374030, 1374324, 1374998, 1382558, 1385664, 1527414, 1527990, 1534680, 1534920, 1545390, 1553874, 1563030, 1565790, 1572480, 1581008, 1584690, 1724648, 1725864, 1742580, 1742874, 1752998, 1770008, 1773690, 1781640, 1924890, 1931580, 1931820, 1950720, 1953240, 1961190, 1970640, 1977908, 1979124, 1980090, 2121548, 2130998, 2132214, 2132790, 2139720, 2142240, 2149224, 2149898, 2150190, 2160564, 2176358, 2177280, 2177520, 2178540] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([146498, 146790, 148290, 154980, 156240, 157164, 172958, 184590, 193748, 194040, 335498, 343058, 345240, 346740, 352508, 365064, 372624, 373590, 374514, 382020, 383040, 383964, 393414, 533948, 535164, 541508, 542430, 542670, 542724, 543690, 544614, 552120, 552174, 552848, 554064, 554640, 562298, 581198, 581490, 589974, 591864, 741120, 751590, 753090, 759780, 778680, 787208, 788424, 930848, 931140, 939330, 939624, 951540, 960414, 960990, 966758, 967920, 977424, 986874, 1129590, 1131090, 1138748, 1139040, 1147470, 1156920, 1156974, 1167390, 1176548, 1176840, 1185030, 1185998, 1337490, 1338414, 1345920, 1345974, 1346940, 1355370, 1356098, 1364874, 1366764, 1375290, 1383774, 1386240, 1526490, 1533758, 1535648, 1543208, 1544424, 1552658, 1553580, 1554548, 1555764, 1562108, 1563998, 1575240, 1583190, 1735314, 1751108, 1753290, 1754790, 1761480, 1761774, 1762740, 1763664, 1772190, 1780380, 1781348, 1923390, 1924314, 1931874, 1941030, 1941324, 1941998, 1942290, 1943214, 1950480, 1951448, 1959008, 1960170, 1960898, 1969380, 1969620, 1978830, 2121840, 2129108, 2130324, 2131290, 2138558, 2148008, 2158380, 2159348, 2168798, 2169090, 2177574] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h22d h23 hrem q hq
  have hq' : q % 198450 ∈ ([137048, 137340, 138264, 138840, 144608, 145530, 145770, 145824, 146498, 146790, 147714, 148290, 154058, 154980, 155220, 155274, 155948, 156240, 157164, 157740, 163508, 164430, 164670, 164724, 165398, 165690, 166614, 167190, 172958, 173880, 174120, 174174, 174848, 175140, 176064, 176640, 182408, 183330, 183570, 183624, 184298, 184590, 185514, 186090, 191858, 192780, 193020, 193074, 193748, 194040, 194964, 195540] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22d _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
