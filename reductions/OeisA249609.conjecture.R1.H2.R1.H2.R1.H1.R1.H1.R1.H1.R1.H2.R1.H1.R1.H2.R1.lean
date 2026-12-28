import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- Column-22 shared-orbit binary long-division proof and reduction
   for OeisA249609 progression 3240*q + 209 on 58 classes mod 198450.
   Unconditionally proves 130/638 mod-2182950 lifts via column 22 inline, and reduces the rest to
   H1 (150 col-22 checks), H2 (186 col-23 checks), and H3 (172 remaining classes mod 2182950). -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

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
private def orb1 : Orbit := (3556553, 513782, [
  (360,3423689,1), (479,2945577,1), (720,2777043,1), (1080,2130397,1), (1440,1483751,1), (1800,837105,0), 
  (2160,190459,1), (2520,3100366,1), (2880,2453720,0), (3240,1807074,1), (3600,1160428,0), (3960,513782,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 5081730536, [
  (119,4776899068,1), (1080,1284301901,0), (7560,8748213356,0), (7679,6610140478,0), (8640,4950784721,1), (15120,2331868421,1), 
  (15239,8443381888,1), (16200,8617267541,1), (22680,5998351241,1), (22799,193795543,1), (23760,2200922606,0), (30240,9664834061,1), 
  (30359,2027036953,0), (31320,5867405426,0), (37800,3248489126,0), (37919,3860278363,0), (38880,9533888246,0), (45360,6914971946,1), 
  (45479,5693519773,1), (46440,3117543311,1), (52920,498627011,0), (53039,7526761183,0), (54000,6784026131,1), (60480,4165109831,0), 
  (60599,9360002593,0), (61560,367681196,1), (68040,7831592651,0), (68159,1110416248,1), (69120,4034164016,0), (75600,1415247716,1), 
  (75719,2943657658,0), (76680,7700646836,1), (83160,5081730536,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (359286283125, 335663744956, [
  (119,99124699328,0), (1278000,241404483706,0), (1977300,289516701706,0), (2188019,149419347578,0), (4245300,193084885456,0), (4421700,289378448206,1), 
  (5358780,186460567756,0), (5571119,110431860578,1), (5953619,197111867453,1), (6513300,96653069206,0), (6724019,52987531328,0), (7672259,207681347528,1), 
  (8107200,222498317581,1), (8505119,187779756203,0), (8544719,135040983578,1), (9499500,340947003706,1), (9842519,121423013828,1), (10206000,261006854956,1), 
  (10375200,126066501331,0), (10461780,149132122756,1), (11524619,208419028703,1), (11616300,59324624206,1), (11663219,203476466078,1), (11767500,244515187456,1), 
  (11907119,295099035578,0), (12942119,43551729953,1), (13324500,38591536831,1), (14378519,24991197578,1), (14602500,303618558706,1), (15478200,88738056331,1), 
  (15796019,219410181953,1), (16060619,111987212453,1), (16159500,97694908081,1), (16177259,296336404403,1), (16870500,207186742456,0), (17213519,54542883203,1), 
  (17569800,255298960456,0), (17616719,301463634203,0), (18683280,248674642756,0), (19179119,180422694953,1), (19989000,344057707456,0), (20556000,140306611831,1), 
  (20695500,264117558706,1), (21518280,307778014006,1), (21749519,317397350078,0), (22014119,209974380578,0), (22113119,257770590578,1), (22152719,205031817953,0), 
  (22824000,43874795581,0), (22963500,167685742456,0), (23219280,55811010256,0), (23530619,92903291828,0), (23699700,188280576331,1), (23715119,83990878703,1), 
  (23786280,211346197756,0), (25249259,103472771903,1), (25967700,91848760081,0), (26649119,161338774328,0), (27360000,210297446206,1), (28106219,303018986078,0), 
  (29172780,251785346506,1), (29628000,113865629956,0), (31224719,12168185453,0), (31486259,240343736903,0), (31955519,280068905078,0), (32007780,310888717756,0), 
  (32595300,65546031706,1), (32642219,206587169828,1), (32903759,75476438153,0), (33313500,46985499331,1), (34037759,231011625653,1), (34321259,269895422528,1), 
  (35581500,309839966206,0), (35622119,279965214953,0), (37138619,162894126203,0), (37439759,338330905028,0), (38725200,357813930706,0), (39292200,154062835081,0), 
  (39378780,177128456506,1), (39973500,163019686831,1), (39991259,328998793778,1), (41079780,284447735881,1), (41292119,339068586203,0), (41383800,320623739206,1), 
  (41560200,57631018831,0), (41674619,66462309953,0), (42241500,66587870581,1), (42445019,281624256953,0), (42497280,313999421506,0), (45332280,13816509631,1), 
  (45828119,242636769953,0), (45919800,127760106706,1), (45944759,67699678778,0), (46777500,233010521206,0), (47245619,77769471203,0), (47513700,253605355081,0), 
  (47600280,276670976506,1), (48187800,31328290456,1), (49868280,180239160256,0), (50179619,155117366828,1), (50364119,146204953703,0), (51022800,90431661706,1), 
  (51174000,275622224956,1), (51517019,88760624453,0), (51781619,340623938078,1), (51880619,29133864953,1), (52049700,60741722581,1), (52731000,69698574331,0), 
  (53337719,170814076703,1), (53442000,179190408706,0), (53599259,39703345028,1), (54999000,332553041206,0), (55016759,234122329403,1), (55821780,16927213381,0), 
  (56277000,238293779956,0), (56416619,291988331828,0), (56456219,239249559203,0), (57834000,32370129331,1), (58089780,279781680256,0), (58135259,302557811903,1), 
  (59244300,189974181706,1), (59251619,321540017453,0), (59436119,312627604328,1), (59535000,139689408706,0), (59552759,137690513153,1), (60853619,147760305578,1), 
  (60992219,142817742953,0), (62230500,74981833081,0), (62370000,198792779956,1), (62409719,337236727328,1), (62671259,206125995653,0), (63140519,245851163828,0), 
  (63787619,225108201203,0), (64088759,41258696903,1), (65389619,51328489328,0), (65488500,335663744956,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (359286283125, 227958219568, [
  (281099,234857713784,0), (850619,195738885959,1), (1275300,167605629193,0), (1369620,138902227543,0), (1996319,330185477084,0), (2491200,352969009318,1), 
  (2623500,34329255193,0), (2664119,244571997209,1), (2947619,82815402209,1), (3757500,177421627693,0), (3921120,101573782543,1), (5100599,359285863784,1), 
  (5103000,153301329568,1), (6670919,90177401084,1), (7654619,265729720334,0), (7949819,166873530209,0), (8233319,5116935209,1), (8516819,202646623334,0), 
  (9184619,117033143459,1), (9468119,314562831584,1), (10487099,160200823784,0), (10914300,306031946068,0), (11621099,231747010034,1), (12048300,89838035443,0), 
  (12188099,267520103159,0), (13191419,321924830459,1), (13276620,204227006293,0), (13474919,160168235459,0), (14287619,79704698459,0), (14398200,59007504943,1), 
  (14470319,39334676459,1), (14694120,23806188793,1), (15421619,151250884709,1), (16440599,356175160034,0), (16724099,194418565034,1), (17082000,62325588943,1), 
  (18379620,129570116293,1), (19230120,236889395668,0), (19350000,348510333943,1), (19573319,2006231459,0), (19711919,194385976709,1), (19845119,136635514709,1), 
  (20241119,275679034709,1), (20990819,271082105834,1), (21658619,185468625959,1), (22821300,12070441693,0), (24531419,318814126709,0), (24664619,261063664709,0), 
  (25089300,298255186693,1), (25231619,296836757834,0), (26305200,124332283693,1), (26365500,321279332068,0), (26601120,89130967543,1), (27499500,105085421443,1), 
  (27735120,232223340043,1), (28573200,51230745568,1), (28705500,91877274568,1), (28917000,283950887068,0), (28989000,127650367693,0), (29198099,262854047534,0), 
  (29707200,194323118068,0), (29767500,31983883318,1), (30123000,270742740193,1), (31124700,13902300568,1), (31185000,210849348943,1), (31468619,331054499084,1), 
  (32391000,197641202068,0), (32998619,182357922209,1), (33282119,20601327209,1), (33525000,340733574568,1), (35435099,297071788784,1), (35862300,220487592943,1), 
  (36996300,4293682318,0), (37288919,225493014209,0), (37422119,167742552209,1), (38101619,145029477209,0), (39346200,332749434943,1), (39406500,170410200193,1), 
  (39547800,326251520443,0), (40480200,116555524318,0), (40538099,259743343784,0), (40776120,81354208168,0), (40824000,349275665818,0), (41614200,259647896818,1), 
  (41955599,169532935034,1), (42193620,260219673793,1), (42391919,188164569209,0), (42525119,130414107209,0), (43044120,8252670043,0), (43092000,276174127693,0), 
  (43327620,44025763168,1), (43387319,67331010209,1), (44055119,341003813459,1), (44165700,222319451818,1), (44226000,59980217068,0), (44226119,237733386584,1), 
  (44298000,262965980818,0), (45432000,46772070193,1), (46775099,293961085034,0), (46849500,225637535818,0), (47058599,132204490034,0), (48345419,24852622334,1), 
  (48762119,164631848459,1), (49045619,2875253459,1), (49624319,101548751459,0), (50179619,74421439709,0), (50859119,51708364709,0), (51171300,355803206068,1), 
  (51454800,32290016068,0), (52588800,175382388568,1), (52683120,146678986918,0), (52731000,55314161443,0), (53865000,198406533943,0), (54100620,325544452543,0), 
  (54582419,59070363584,0), (54655200,108778764943,1), (54865919,256600051709,1), (55234620,109350541918,0), (55861319,135766492709,1), (56133000,125304995818,0), 
  (56144819,333296180834,0), (56205000,328290759568,0), (56368620,252442914418,0), (56812619,247682700959,1), (57096119,85926105959,1), (57339000,112096848943,1), 
  (58115099,290850381284,1), (58756500,290962314568,0), (59816099,38883377534,1), (59890500,74768403943,1), (59968919,219271606709,1), (60385619,359050832834,1), 
  (61519619,71310735959,0), (62199119,48597660959,0), (64635599,163311527534,1), (65488500,227958219568,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (359286283125, 47321916181, [
  (276239,36510018353,1), (698339,190213346978,0), (830639,136501862228,1), (2115839,25346048228,1), (2627100,121252975306,0), (2753100,155816350306,0), 
  (3791639,303097329728,0), (3949139,204937344728,0), (4510800,63117378556,0), (5103000,9993471181,0), (5366639,40070045978,1), (5588100,214919721556,1), 
  (5946239,95613389603,1), (7371000,272847938056,1), (7730100,83924530306,0), (8196300,355523531056,1), (9639000,176416121806,0), (9745139,41798214728,0), 
  (9998100,346778997181,0), (10124100,22056089056,0), (10464300,259091714806,0), (11899739,193600557728,0), (12266100,250347180931,0), (12392100,284910555931,0), 
  (13299300,318195086056,1), (15000300,66228082306,0), (15415139,100901585978,0), (15592500,13104174931,1), (15723839,95336882603,0), (16077600,218030425306,0), 
  (16435739,97168741478,1), (16832639,295320570353,1), (16990139,197160585353,1), (18219600,87035234056,0), (19554239,165604223978,0), (19951139,4469769728,0), 
  (20695500,335062013056,0), (21393839,154440253853,1), (21526139,100728769103,1), (22389239,195155909603,1), (22786139,34021455353,1), (22811339,348859238228,1), 
  (22881600,288021259681,0), (23448600,84270164056,0), (23788800,321305789806,0), (24487139,267324236603,1), (25507739,263591392103,1), (25590600,312561255931,0), 
  (25904639,102456937853,0), (26056800,224873973556,0), (26062139,4296952853,1), (27322139,296875922228,1), (27479639,198715937228,1), (28835100,124709312806,1), 
  (29402100,280244500306,1), (30043739,167159575853,0), (30440639,6025121603,0), (30465839,320862904478,1), (31544100,149249309056,1), (31858139,200444105978,0), 
  (32015639,102284120978,0), (32595239,157827464603,1), (33559139,74460604103,0), (33812100,52817492806,1), (33938100,87380867806,0), (34020000,37989804931,0), 
  (35001839,224431088228,0), (35721000,145309084306,1), (35997239,265146743978,0), (36080100,315671959681,0), (36288000,300844271806,1), (36394139,104012289728,1), 
  (36546300,227984677306,0), (36551639,5852304728,1), (37113300,24233581681,1), (38348100,219240143431,0), (38474100,253803518431,1), (38915100,15489047806,1), 
  (39381300,287088048556,0), (39537839,127999271978,1), (39670139,74287787228,0), (39973500,233964141181,1), (40955339,322418256353,0), (42033600,152360012806,1), 
  (42089339,118667160728,0), (42159600,186923387806,1), (42241500,137532324931,0), (43084739,159382816478,0), (44509500,41100508681,0), (45466139,270434940353,1), 
  (46600139,66683844728,1), (46625339,22235344478,0), (46695600,353346038431,0), (46757639,327810142853,0), (47136600,115031567806,0), (47620739,62951000228,1), 
  (49045500,207523159306,0), (51161339,285089811353,0), (51293639,231378326603,0), (51798600,316017593431,0), (52138800,193766936056,0), (52731000,140643028681,0), 
  (53996339,314641496978,0), (56674800,903303556,0), (56692739,229373650853,1), (57241800,156438491056,1), (57626100,118142271556,0), (58664639,164498195978,0), 
  (60020100,56273830306,0), (60102000,6882767431,0), (60208139,136674679103,0), (60233339,92226178853,1), (60365639,38514694103,1), (60927300,89558360431,0), 
  (61650839,286645163228,1), (61783139,232933678478,1), (62162100,284564922181,1), (62362739,288477022103,1), (62370000,269737234306,0), (62729100,80813826556,0), 
  (63200639,68066379728,1), (64769339,355080645728,1), (65123100,18945385306,0), (65488500,47321916181,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (359286283125, 292464669268, [
  (1688400,178163588143,1), (1915200,350496575893,0), (2551500,255136224268,1), (3049200,134302665268,0), (3350639,108217178609,1), (3514439,30726091859,0), 
  (3634139,305746866734,0), (3685500,38942313643,0), (3956400,105062050018,0), (4466700,313168130893,1), (4819500,182034686143,1), (4950839,97398842234,1), 
  (5317200,61201127143,1), (7862400,39046003768,0), (9530939,31071725609,0), (9751439,64943833109,1), (9871139,339964607984,1), (10034939,262473521234,1), 
  (10413900,1717558768,1), (10664939,102617911859,0), (10948439,300147599984,1), (11187839,131616583484,1), (11547900,144809931268,1), (12681900,287902303768,1), 
  (14729400,27294456268,0), (14854439,27615388109,0), (15484439,227046061859,0), (15988439,99161574359,0), (16051439,262819154984,1), (16090200,342719816518,0), 
  (16108139,14896066109,0), (16373700,19206626518,0), (16391639,212425754234,0), (17010000,283132558018,0), (17280900,349252294393,0), (17507700,162298999018,0), 
  (17708339,4077729734,0), (17860500,31165554268,0), (18144000,66938647393,0), (21091439,61833129359,1), (21211139,336853904234,0), (21374939,259362817484,0), 
  (21494639,175097309234,1), (22320900,67042337518,0), (22527839,128505879734,1), (22628639,246643495484,0), (22912139,84886900484,1), (23454900,210134710018,1), 
  (24228839,235825159109,1), (24588900,353227082518,1), (25502400,308813145643,1), (25722900,137033171893,1), (26006400,172806265018,0), (26365500,26499498643,0), 
  (27328439,96050870609,1), (27611939,293580558734,1), (28241939,133724949359,1), (28280700,84531405268,0), (28481339,324480215984,1), (28904400,19517696893,1), 
  (29048339,967025984,0), (29187900,55290790018,1), (30051000,132263426143,1), (31185000,275355798643,0), (32816700,297614612143,1), (33968639,243532791734,1), 
  (34132439,166041704984,1), (34252139,81776196734,0), (35361900,275459488768,0), (37629900,202357950643,0), (37913400,238131043768,0), (38543400,157944013768,0), 
  (39865439,328143933734,1), (40205639,277750532984,1), (40540500,18722739268,0), (40811400,84842475643,0), (41238839,231159103484,0), (41805839,266932196609,1), 
  (42455700,76754645893,0), (43092000,340680577393,1), (43362900,47514030643,1), (43589700,219847018393,0), (45025139,42892399859,1), (45818939,164831986859,1), 
  (46102439,3075391859,1), (46385939,200605079984,0), (46625339,32074063484,1), (47759339,103620249734,0), (48402900,124590356893,0), (51205439,325033229984,0), 
  (51425939,358905337484,1), (51584400,7074881893,1), (51709439,197148742484,1), (52088400,230354284393,0), (52578839,228048399734,0), (52622939,234822821234,0), 
  (52731000,119820611143,0), (52862339,66291804734,0), (53001900,185940347518,1), (53865000,262912983643,0), (53996339,137837990984,0), (54999000,46719073018,1), 
  (55269900,112838809393,0), (56403900,255931181893,0), (56528939,321576892484,0), (56630700,68977886518,1), (57158939,161721283109,1), (57267000,332903818018,0), 
  (57662939,33836795609,1), (57946439,231366483734,1), (58576439,71510874359,1), (58898700,355162631518,1), (59099339,100509545984,1), (59182200,31649441518,0), 
  (59382839,298039234109,1), (60309900,189915135643,1), (62861400,152586690643,0), (63679439,34182429359,1), (63899939,68054536859,1), (63962939,231712117484,0), 
  (64586639,19562121734,0), (64625400,215492033143,0), (64908900,251265126268,0), (65488500,292464669268,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1058696914275, 851542422074, [
  (119,816284559262,1), (16200,945823408874,0), (38880,230859258974,1), (61560,574592023349,0), (84240,918324787724,1), (90839,445053173737,1), 
  (106920,203360637824,0), (129600,547093402199,1), (158760,81581029874,0), (158879,431303863162,1), (204120,769046558624,0), (220320,863327545424,0), 
  (243000,148363395524,1), (249480,397815173099,0), (249599,60072477637,1), (265680,492096159899,1), (294840,26583787574,1), (311040,120864774374,1), 
  (317639,46323167062,1), (333720,464597538749,0), (362880,1057782080699,0), (401760,437098917599,0), (408359,733788695812,0), (424440,780831681974,0), 
  (447120,65867532074,0), (453600,315319309649,1), (469800,409600296449,1), (476399,720039385237,1), (492480,753333060824,0), (515160,38368910924,1), 
  (537840,382101675299,1), (544320,631553452874,1), (560520,725834439674,0), (567119,348807999712,0), (583200,10870289774,1), (605880,354603054149,1), 
  (628560,698335818524,0), (635040,947787596099,0), (635159,335058689137,0), (651240,1042068582899,0), (657720,232823446199,0), (673920,327104432999,1), 
  (696600,670837197374,1), (725879,1022524217887,1), (741960,299605811849,1), (748440,549057589424,1), (764640,643338576224,1), (771120,892790353799,1), 
  (793919,1008774907312,1), (810000,272107190699,1), (832680,615839955074,0), (855360,959572719449,0), (861840,150327582749,0), (878040,244608569549,0), 
  (884639,637543521787,0), (900720,588341333924,0), (923400,932074098299,0), (946080,217109948399,0), (952679,623794211212,0), (968760,560842712774,1), 
  (1020600,439063104824,1), (1036800,533344091624,1), (1043399,252562825687,0), (1059480,877076855999,0), (1065960,67831719299,1), (1104840,505845470474,1), 
  (1111320,755297248049,0), (1111439,238813515112,1), (1127520,849578234849,0), (1150200,134614084949,0), (1156680,384065862524,0), (1172880,478346849324,0), 
  (1179360,727798626899,0), (1195560,822079613699,0), (1202040,12834476999,1), (1202159,926279043862,0), (1218240,107115463799,0), (1263600,794580992549,0), 
  (1270199,912529733287,1), (1286280,79616842649,0), (1308960,423349607024,0), (1315440,672801384599,0), (1338120,1016534148974,0), (1354320,52118221499,1), 
  (1360919,541298347762,0), (1377000,395850985874,1), (1399680,739583750249,1), (1406160,989035527824,0), (1428959,527549037187,0), (1445040,368352364724,1), 
  (1451520,617804142299,0), (1467720,712085129099,1), (1490400,1055817893474,0), (1496880,246572756774,0), (1513080,340853743574,0), (1519679,156317651662,1), 
  (1535760,684586507949,0), (1558440,1028319272324,1), (1564920,219074135624,1), (1581120,313355122424,0), (1587719,142568341087,1), (1603800,657087886799,0), 
  (1626480,1000820651174,1), (1649160,285856501274,1), (1671840,629589265649,0), (1678439,830033869837,0), (1694520,973322030024,1), (1701000,164076893324,0), 
  (1717200,258357880124,0), (1723680,507809657699,1), (1746360,851542422074,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 557142818149, [
  (2551500,669128153149,0), (2867519,260987391662,1), (4017600,322862387149,0), (4868100,360190832149,1), (5103000,781113488149,0), (6303539,983106160187,0), 
  (6439619,339377126162,0), (6569100,434847722149,1), (7419600,472176167149,0), (7926779,772360424987,1), (9015300,952824335149,0), (10011719,417766860662,1), 
  (10522019,428965394162,1), (11566800,1064809670149,1), (12427139,39629712812,1), (12522600,696146837149,0), (14337000,416494570024,0), (15114719,529752195662,0), 
  (20081639,207607715312,1), (20177100,1032102842149,1), (20412000,375166648774,0), (21878100,28900882774,1), (21991500,752450575024,0), (22728600,66229327774,0), 
  (24300119,731325798662,1), (25184639,319593050312,0), (27831600,290199997774,1), (28066500,711122653774,1), (29427300,770848165774,0), (29532600,364856887774,0), 
  (29646000,10547730649,1), (30287639,431578385312,0), (30618000,823107988774,0), (30890279,198435583112,1), (32197500,122533065649,0), (32975219,921700868162,1), 
  (33485519,932899401662,1), (34370039,521166653312,0), (34506119,955296468662,1), (37081800,28945321399,0), (37300500,346503735649,1), (38037600,738141337774,0), 
  (38452439,610754921312,0), (38588519,1044884736662,1), (39633300,140930656399,1), (41096279,422406253112,0), (42160619,45415621787,1), (43045139,711541722812,1), 
  (43140600,962112007774,1), (43375500,305175814399,0), (43647779,478398920612,1), (44736300,364901326399,0), (45692100,1074097342774,1), (45927000,417161149399,0), 
  (47393100,70895383399,1), (47506500,794445075649,1), (48148139,823527057812,1), (48750779,590384255612,0), (48794519,190996557287,0), (50179619,837311919287,0), 
  (50795100,220209163399,0), (52390800,700857331399,1), (52496100,294866053399,1), (52609500,1018415745649,0), (53460000,1055744190649,0), (56011500,89870676274,1), 
  (56449019,358974559787,0), (57333539,1025100660812,1), (57834119,1005289921787,0), (58956779,814354925612,1), (60264000,276512901274,0), (61001100,668150503399,1), 
  (61415939,36830079437,0), (61508279,870347593112,0), (62572619,493356961787,0), (63552600,780135838399,1), (63666000,425826681274,1), (64988039,115219813937,0), 
  (65253600,854792728399,1), (65488619,95409074912,1), (66008639,137616880937,0), (66655019,582945229787,1), (67699800,294910492024,1), (67805100,966778063399,1), 
  (68769000,649797351274,0), (69162779,1038325595612,0), (70251300,406895827024,0), (70356600,904549024,1), (71111639,249602215937,0), (71320500,761782686274,0), 
  (71621939,260800749437,0), (73758600,150218329024,0), (75459600,224875219024,1), (75573000,948424911274,1), (76310100,262203664024,0), (78124500,1060410246274,0), 
  (78861600,374188999024,1), (78902219,851710033787,0), (80297039,451175818937,1), (80562600,448845889024,0), (81317639,473572885937,1), (83114100,560831224024,1), 
  (83227500,206522066899,1), (84379439,540764086937,0), (85779000,318507401899,0), (86420639,585558220937,1), (88330500,430492736899,0), (88972139,641550888437,0), 
  (89067600,822130339024,0), (89482439,652749421937,0), (89618519,9020387912,0), (90768600,896787229024,1), (91854000,277179480649,1), (93054539,731139156437,0), 
  (93320100,1008772564024,1), (93433500,654463406899,0), (93555119,711328417412,1), (94075139,753536223437,0), (94284000,691791851899,1), (95871600,42899049649,0), 
  (96762719,165799856912,1), (97136939,820727424437,0), (98157539,843124491437,1), (99178139,865521558437,1), (101088000,990419411899,0), (101825100,304198164649,0), 
  (104281139,977506893437,0), (104883779,744364091237,0), (106928100,528168834649,1), (107342939,1044698094437,0), (108499619,423366127412,1), (109593000,285845012524,1), 
  (110915039,45228979562,1), (111180600,714811059649,1), (111415619,25418240537,1), (111935639,67626046562,1), (113732100,826796394649,0), (114582600,864124839649,1), 
  (116018039,157214314562,0), (116154119,591344129912,1), (116397000,584472572524,0), (116518619,137403575537,1), (117548939,190809915062,0), (118835100,1050767064649,1), 
  (118948500,696457907524,0), (119590139,235604049062,1), (121257119,703329464912,1), (121386600,84893550274,1), (122237100,122221995274,1), (122744279,58453914362,1), 
  (123938100,196878885274,1), (124051500,920428577524,1), (124173119,305381578037,1), (124693139,347589384062,0), (125339519,792917732912,0), (126360119,815314799912,1), 
  (129041100,420849555274,1), (129276119,417366913037,1), (130306439,470773252562,1), (134038800,1050811503274,1), (134379119,529352248037,1), (135035219,1005689869412,0), 
  (135409439,582758587562,0), (135501779,338417251862,1), (136809000,402496403149,0), (138981539,661148322062,1), (139117619,17419288037,1), (139141800,196923323899,0), 
  (139247100,868790895274,1), (140002139,683545389062,0), (140211000,551810183149,1), (141798600,980776230274,0), (142033619,697330250537,0), (143200019,107007556037,1), 
  (145105139,795530724062,1), (145200600,52231160899,0), (145435500,473153816899,0), (145707779,562387921862,1), (146772119,185397290537,1), (147015000,850437743149,0), 
  (147656639,851523391562,1), (147752100,164216495899,1), (147865500,887766188149,1), (149453100,238873385899,1), (152118000,1074408413149,1), (153090000,809109821899,0), 
  (153362279,730365924362,1), (154450800,868835333899,1), (154669500,108534898774,0), (155641500,921095156899,0), (155821439,1030699927562,0), (156978119,409367960537,1), 
  (157221000,220520233774,1), (157862639,1075494061562,1), (160509600,724143170899,1), (160550219,487757695037,0), (161945039,87223480187,1), (162081119,521353295537,1), 
  (162210600,798800060899,1), (162324000,444490903774,0), (162445619,67412741162,0), (163061100,836128505899,1), (164656800,238917824524,0), (164762100,910785395899,1), 
  (164875500,556476238774,0), (165517139,165613214687,1), (165726000,593804683774,1), (167313600,1022770730899,0), (168399000,403162982524,0), (168671279,1066321929362,1), 
  (169865100,56897216524,0), (170620139,277598549687,1), (170715600,94225661524,0), (170756219,711728365037,1), (171130439,288797083187,0), (171266519,722926898537,1), 
  (172530000,892432243774,1), (174702539,367186817687,0), (174838619,801316633037,0), (175723139,389583884687,1), (175818600,318196331524,1), (176233439,400782418187,1), 
  (178370100,430181666524,1), (178605000,851104322524,0), (179805539,479172152687,1), (179941619,913301968037,0), (179965800,910829834524,0), (180306119,459361413662,0), 
  (180826139,501569219687,0), (180962219,935699035037,1), (181336439,512767753187,0), (181428779,268426417487,1), (183513719,991691702537,0), (183887939,568760420687,1), 
  (185044619,1025287303037,1), (185929139,613554554687,0), (186024600,766137671524,1), (187620300,168926990149,0), (187725600,840794561524,1), (187960619,627339416162,0), 
  (188616719,25818188162,1), (191032139,725539889687,0), (191634779,492397087487,1), (193063619,739324751162,0), (193583639,781532557187,1), (193679100,24234827149,1), 
  (194093939,792731090687,1), (195114539,815128157687,1), (195274800,504882995149,1), (196344000,859769854399,1), (196465500,557142818149,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 508512118276, [
  (13509720,2081760908851,0), (13721400,2044888700401,1), (22656359,3140076700688,1), (23972760,1183099333501,0), (29573759,1652227097063,1), (30538739,1464613147463,1), 
  (31581900,1358978523526,0), (34757100,805895396776,1), (35187059,3068841584813,1), (35721000,2370268312651,1), (36094259,64212832688,0), (41292720,2092648371976,0), 
  (45393059,2410927741688,0), (49230720,709940555101,0), (52204619,1111939331738,1), (53581500,1684358135776,0), (54982919,1813091956988,1), (59153220,1406738195101,1), 
  (62410619,454025488613,0), (63519120,1454643032851,1), (70591619,2518644006113,1), (75694619,572898810488,1), (75823020,119840053726,1), (83665559,2368933241063,1), 
  (85900619,3148561515488,0), (88338600,1981741414276,1), (88768559,423188045438,0), (93361259,1582236262688,0), (93683520,2667506424976,1), (94326239,1394622313088,0), 
  (98974559,2998850750438,1), (99201359,3056087699438,0), (99881759,3227798546438,0), (103023900,1848914364151,0), (104304359,1110342503813,0), (105786119,1699862340488,0), 
  (106199100,1295831237401,1), (110889119,2987693692988,1), (113275260,987124997251,1), (117100620,2630489050351,1), (120672720,1199876395726,0), (121095119,2329779849863,1), 
  (124059600,609921060526,1), (126198119,384034654238,1), (129276119,1160821819238,1), (130595220,1896674035726,0), (131135760,301214820376,1), (134961120,1944578873476,0), 
  (135043319,2616275665238,1), (136736759,2828073114563,1), (138533220,513966218851,0), (138744900,477094010401,0), (144301500,1125986812651,0), (146942759,2170159271438,1), 
  (147453059,2298942406688,1), (147907739,1982545321838,1), (148360259,2527890202688,1), (148455720,1210763858851,1), (152045759,224414075813,0), (157885859,1698265512563,0), 
  (162988859,2986096865063,1), (165125520,3157442265601,0), (166856760,2162971014751,0), (170682120,572758519726,0), (170871239,1310633311838,1), (174676619,2917702858613,0), 
  (177641100,1785767078026,0), (179779619,971957662988,0), (180022500,2987743007026,0), (182986020,2471532088726,0), (190318259,182419575188,0), (193727819,1258453478363,1), 
  (195501600,1099856901151,1), (200524259,2758082280188,1), (202577760,791150661001,1), (206403120,2434514714101,1), (207044759,1170068015813,1), (209975220,1003902059476,0), 
  (210186900,967029851026,1), (210730259,2100168437063,0), (212147759,2457899368313,0), (214326000,1978319640151,1), (215743500,1615922653276,1), (216570359,340443325688,0), 
  (217250759,512154172688,1), (227835720,317991882601,1), (228047400,281119674151,1), (228258119,272049319238,0), (233361119,1559880671738,0), (233604000,930012476401,1), 
  (237758220,1014789522601,0), (246645119,1678753993613,0), (255618720,328879345726,0), (259208759,1400260093313,1), (259945859,1586280177563,0), (260626259,1757991024563,0), 
  (263556720,2179748076976,0), (265048859,2874111530063,1), (265729259,3045822377063,1), (267907500,3154165657651,1), (269325000,2791768670776,0), (269608619,1006841983613,0), 
  (270151859,928366334438,1), (270832259,1100077181438,0), (272288520,2275557752476,1), (275935259,2387908533938,1), (277845120,2924450554726,1), (278034239,2486479329338,1), 
  (280357859,270452491313,1), (281628900,1456965691651,0), (281839619,859972327988,0), (283137239,540734133713,0), (286942619,2147803680488,1), (287185500,2105858493901,1), 
  (297375419,1547126786363,0), (299277720,807927723226,1), (300890819,2434299495863,1), (303628500,1782345303901,1), (307687259,700351749563,0), (309200220,1504725363226,0), 
  (309740760,3142842696001,0), (313566120,1552630200976,0), (317349900,85145337901,1), (319310759,400168837688,1), (321489000,1096435127026,1), (322906500,734038140151,1), 
  (322996259,1330269258938,0), (327060720,818815186351,0), (327601260,2456932519126,0), (328836359,2804120695688,1), (329516759,2975831542688,0), (331426620,866720024101,1), 
  (331615739,3074402338088,1), (333939359,858375500063,1), (334998720,2669683917601,0), (336718739,1128657142463,0), (339042359,2146206852563,1), (340767000,48127963276,1), 
  (341367059,2732885579813,0), (341821739,2416488494963,1), (343730520,2765493593101,0), (344921220,132905009476,1), (350956919,2135049795113,0), (354472319,3022222504613,0), 
  (356059919,189304599488,1), (361591020,2079583416226,1), (366371759,2576106110813,0), (370719720,1297863563851,1), (376577759,1918192267688,0), (376771619,2182688001113,0), 
  (377995259,2275923198938,0), (379451520,1393673239351,1), (381182760,399201988501,1), (386977619,1524774157988,0), (389845559,2032977236063,0), (392931000,1586370967651,1), 
  (397312020,707763062476,1), (397726859,788384665688,0), (398502720,1308751026976,0), (399043260,2946868359751,0), (399208619,1377904502363,0), (400506239,1058666308088,0), 
  (402868620,1356655864726,0), (406652400,3122747549776,0), (408053819,376568965238,0), (409827600,2569664423026,1), (410791500,900460790776,0), (415172520,21852885601,1), 
  (416363220,622840850101,0), (416903760,2260958182876,1), (418259819,2952231670238,0), (419847419,119313765113,0), (423362819,1006486474613,0), (424301220,2473709581351,1), 
  (424512900,2436837372901,0), (425056259,1218283923938,1), (428652000,214550613901,0), (430069500,3085730175151,1), (430353119,2770611009863,0), (431576759,2863846207688,0), 
  (433033020,2569519256851,1), (434223720,3170507221351,1), (434764260,1575048006001,0), (435999359,746390165063,0), (438589620,3218412059101,0), (440559119,2112697166738,0), 
  (443427059,2620900244813,0), (445662119,166951971113,1), (447930000,2399819998276,1), (448530059,675155049188,0), (448984739,358757964338,1), (450893520,1883609079976,0), 
  (452084220,2484597044476,0), (463222919,1365150616988,0), (466738319,2252323326488,0), (468325919,2652981969488,1), (468754020,1197698903101,0), (469396739,2276506826213,0), 
  (471841319,306578130863,1), (476944319,1594409483363,0), (478094400,379106842276,0), (480856619,2581746853613,1), (482233500,1390396631401,1), (483740759,3094038285188,1), 
  (483934619,124957470488,1), (488345760,2750894023501,1), (489037619,1412788822988,1), (490261259,1506024020813,1), (495743220,2963645421976,0), (497008559,3208823253563,1), 
  (499243619,754874979863,0), (499786859,676399330688,0), (500094000,704486454526,1), (502566239,946680973088,0), (505665720,426866513851,1), (507669239,2234512325588,0), 
  (516804419,1953073625738,0), (516990600,1687779909901,0), (517420559,1892995567313,0), (522335520,2373544920601,1), (527010419,1295159782613,1), (527892120,3022437722851,0), 
  (531464220,1591825068226,0), (534438119,3169669862363,1), (535628819,236587296488,0), (535815000,2566242648901,0), (537232500,2203845662026,1), (539541119,1223924666738,1), 
  (541386720,2288622708226,1), (541927260,693163492876,1), (545752620,2336527545976,0), (549324720,905914891351,0), (555093000,1517935485151,0), (560796059,3138832419188,1), 
  (565388759,1064304088313,1), (565899059,1193087223563,0), (566353739,876690138713,1), (570572100,2863625927401,1), (571909259,2709866372063,0), (575488919,595251438863,1), 
  (576559739,218776295588,0), (580591919,1883082791363,1), (581473620,964707192226,0), (588432600,2177715750526,1), (589396500,508512118276,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (3233576548125, 1764516846724, [
  (2355059,1085987620187,0), (2778419,1837803240512,0), (5398920,2845187179774,0), (10501920,2607218342899,1), (12277559,2740882015187,0), (14776139,2183215784912,0), 
  (20215559,1477936292687,1), (20412000,812641499224,1), (20638919,2229751913012,0), (21035819,1519889317262,0), (25515000,574672662349,1), (30913920,1655342995399,1), 
  (32636639,2575164457412,1), (36016920,1417374158524,0), (38896319,1911837989762,1), (40670100,1423139329474,1), (43659119,3094216485137,0), (43902000,949068077974,0), 
  (49005000,711099241099,1), (53480520,1465278996274,0), (53555159,53856115937,0), (58714859,526372015562,1), (60001020,622278280024,0), (61025400,366122195224,1), 
  (66128400,128153358349,1), (71415659,445804788437,1), (76575359,918320688062,0), (83719559,1075100157062,1), (84045600,1017192490099,0), (85516020,2666010643774,0), 
  (85900619,2378754622637,1), (86218139,517433926787,1), (89148600,779223653224,0), (89276159,837753460937,1), (91412820,666450273274,1), (92380500,305152401724,0), 
  (92477819,3087684007262,0), (94435859,1310269360562,1), (97240619,1036485954512,0), (101580059,1467048829562,1), (101618820,190512599524,0), (104078639,909382599287,1), 
  (104400900,3193751903974,1), (107163000,747820474,1), (109518059,204103107062,0), (109941419,955918727387,0), (117268020,107456809399,0), (117895500,2348884765474,1), 
  (119440559,1858997502062,1), (121939139,1301331271787,0), (122371020,3103064520649,1), (122767920,605480479774,0), (124997159,1621650805937,0), (127378559,596051779562,0), 
  (127421100,611245650724,1), (127801919,1347867399887,1), (127870920,367511642899,0), (128891520,2260063804399,1), (129915900,2003907719599,0), (130682160,1577065838749,0), 
  (134788320,260503433899,0), (135785160,1339097001874,1), (137781000,1806511347349,0), (139097520,1784126130649,0), (139482119,321024092012,1), (139799639,1693279944287,1), 
  (139891320,22534597024,0), (146059319,1029953476637,1), (150822119,2212331972012,1), (156168000,2180906762974,1), (157342619,712972764512,0), (160643520,2935086518149,1), 
  (165746520,2697117681274,0), (172267020,1854116965024,1), (174057660,1171118999374,1), (176053500,1638533344849,0), (177370020,1616148128149,1), (178163820,3088133142649,0), 
  (178394400,1359992043349,1), (178578659,2797496823437,0), (179160660,933150162499,0), (180960059,1771897797062,0), (182473020,1378179291274,1), (186158520,1745242333774,0), 
  (193063619,1496870109512,0), (196439159,3189445495937,0), (196761420,2005297167274,0), (198820559,2163846469562,1), (199243919,2915662089887,0), (199640819,2205799494137,1), 
  (201414600,2011062338224,0), (201598859,428384847437,1), (204646500,1536991086724,1), (208743059,585164316437,0), (208781820,1660320121399,0), (211241639,27498086162,0), 
  (212330160,1003140996874,0), (214299659,347817620312,1), (216681059,2555795142062,0), (217104419,74034214262,1), (220745520,1210201288774,1), (221769900,954045203974,1), 
  (222264119,546550113887,0), (222536160,527203323124,1), (225058500,585115739224,0), (225848520,972232451899,0), (226603559,977112988937,0), (229534020,1339295494399,0), 
  (229635000,756648831724,1), (231745320,2206248629524,0), (234637020,1101326657524,0), (239687100,1843084335724,0), (240136920,1599350327899,1), (242948160,2808904523749,1), 
  (244790100,1605115498849,1), (246260520,20357104399,1), (246645119,2672716127012,1), (252157320,1254373282024,1), (255180359,1604230864937,0), (257260320,1016404445149,0), 
  (257985119,1330447458887,0), (264505619,3064664799512,0), (265911660,121256483749,0), (270685919,1249880231762,1), (272909520,933348655024,0), (273040859,1996179537437,1), 
  (275845619,1722396131387,0), (278012520,695379818149,0), (278640000,2936807774224,1), (283512420,1193403488524,0), (288123059,890013283937,0), (289636020,2847986813149,0), 
  (290660400,2591830728349,1), (291426660,2164988847499,0), (295532820,848426442649,1), (298525500,2394434356099,0), (300226619,614985596387,1), (300544139,1987241448662,0), 
  (303602159,2307560982812,1), (305983559,1281961956437,1), (306803819,1323914981012,1), (308577600,247293311974,1), (308761859,2780076882437,0), (311809500,3006798608599,1), 
  (315906059,2936856351437,0), (316912500,2768829771724,0), (323844059,1673910628937,0), (326491020,51464141899,0), (326622359,3172025554937,1), (328932900,2423852725849,0), 
  (329427119,2898242148887,0), (334035900,2185883888974,1), (336798000,2226456353599,1), (339138900,1947915052099,1), (339905160,1521073171249,0), (344011320,204510766399,1), 
  (344482859,330397679312,0), (346903020,2333165342524,1), (347287619,56614273262,0), (352402920,2831189012899,0), (354125639,3163087466162,0), (357183659,249830452187,1), 
  (357505920,2593220176024,0), (362159100,2598985346974,0), (364423320,2486211967024,1), (365148119,448562945762,1), (383280660,1115126331874,0), (385276500,1582540677349,0), 
  (385803000,1173038747974,0), (387348059,1271074493312,0), (389846639,713408263037,1), (390675420,2663211010399,0), (392904659,1033727797187,0), (395709419,759944391137,0), 
  (395778420,2425242173524,1), (400431600,2431007344474,1), (405688500,630665329849,1), (412901820,1842296290774,0), (413146559,400077443312,1), (413569919,1151893063637,0), 
  (415924859,1898192369312,0), (426656160,709179492499,0), (429178500,767091908599,1), (431827319,833979140387,0), (433654020,1521271663774,1), (434050920,2257264171024,1), 
  (434281500,529123071724,1), (436590119,2016357635762,1), (438757020,1283302826899,0), (440929559,2446920510812,0), (443110619,516998428262,0), (445277520,440302110649,0), 
  (446301900,184146025849,1), (447068160,2990880693124,0), (449064000,224718490474,0), (450380520,202333273774,1), (451174320,1674318288274,0), (459270000,2982357364849,1), 
  (460971119,908947100762,1), (461380320,1198380614524,0), (466728059,1575923460812,0), (467151419,2327739081137,0), (469506359,3074038386812,1), (472554000,361145069224,1), 
  (476650559,3230817855812,0), (477657000,123176232349,0), (478831619,1300895773262,0), (482207159,2993471159687,0), (485011919,2719687753637,1), (485408819,2009825157887,1), 
  (495546660,2346965016874,1), (498859020,2791994145649,1), (500067659,151843284062,0), (502449059,2359820805812,1), (503269319,2401773830387,0), (512371559,781138652687,0), 
  (514552619,2084793118262,1), (514870139,223472422412,1), (520309559,2751769478312,0), (521129819,2793722502887,1), (525167820,3074134975774,1), (530232059,1173087325187,1), 
  (533819160,2178987014374,1), (535788659,935740629062,0), (540948359,1408256528687,1), (541444500,1998930593599,0), (542234520,2386047306274,1), (543753119,1134473122637,0), 
  (546021000,2170463686099,0), (548092559,1565035997687,0), (550273619,2868690463262,0), (551023020,2515141511899,1), (564437160,751173993124,0), (567749520,1196203121899,1), 
  (568134119,27062587637,1), (568451639,1399318439912,1), (573891059,694038947687,0), (576669359,2192153873687,0), (579474119,1918370467637,0), (581588100,2067055005724,1), 
  (583813559,2348933342687,1), (586312139,1791267112412,0), (589295520,2347163509399,1), (589370159,2111586646562,1), (589396500,1764516846724,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (14012165041875, 9575090752624, [
  (307080,6845846184574,1), (332640,12860906385724,0), (1062119,10457076643712,0), (1819080,126207633949,1), (1875780,49373251324,1), (1912619,2874736253087,0), 
  (2038619,5903179170587,1), (2889119,12333003821837,1), (4946400,10211911061749,0), (7082100,2647094302249,1), (7654500,13214614140124,0), (11231280,1383865160074,0), 
  (11907119,884873378087,0), (13090140,9585335336974,1), (13630619,4276626743087,1), (14197619,3892454829962,1), (15520619,7666775379962,0), (15898619,2739939090587,0), 
  (17032619,1971595264337,1), (17221619,6514259640587,0), (17317080,11819861480824,0), (17347619,9542702558087,0), (17860500,13396590309499,0), (18576119,11045690919962,1), 
  (19679580,3947707190824,0), (20038680,8131811114824,0), (20749619,7237671079337,0), (20992500,2479945820749,0), (22420080,4904767044574,0), (22445640,10919827245724,0), 
  (23908619,9100760432462,0), (23932080,12197293535824,0), (25245000,10729532165749,0), (25515000,3023948655124,1), (27216119,4524396765587,0), (29195100,706015162249,1), 
  (29394180,9466303023574,0), (30357119,13961802868712,0), (31311900,2508253224874,0), (31680119,3723958376837,0), (31775580,6239258953324,1), (32319119,1066849547462,0), 
  (32341619,5611118651837,0), (32530619,10153783028087,1), (33192119,12040943303087,1), (33344280,13454951061949,0), (33759119,11656771389962,0), (33790619,12413882119337,1), 
  (35208119,4447369815587,1), (36689580,8921722487074,1), (37287119,12380182828712,1), (38137619,4797842438087,0), (39460619,8572162988087,0), (42151680,6190731974824,0), 
  (42619619,10435252341212,0), (43105500,538866680749,0), (44226000,5692932472624,0), (44533080,2963687904574,0), (44558640,8978748105724,1), (45409140,7826232366349,0), 
  (45927119,5858888674337,1), (46045080,10256214395824,0), (46777619,12288713325587,1), (48217619,8866470126212,1), (49068119,1284129735587,1), (50179619,9983681846837,0), 
  (50391119,5058450285587,1), (51052619,6945610560587,0), (51903119,13375435211837,0), (52357680,6372708144199,1), (52470119,12991263298712,0), (53352119,6166033637462,1), 
  (53424900,567174084874,0), (53793119,2753418806837,1), (54202619,12595858288712,1), (56610180,610129447324,1), (57928619,62610686837,1), (60560280,4598777485699,1), 
  (62181119,4187403859337,1), (63905580,65548910824,0), (64812780,12848363830699,1), (64849619,2268149021837,0), (65218500,12609952582624,1), (66339000,3751853332624,0), 
  (67779119,2618621644337,0), (68629619,9048446295587,0), (70898580,9272195109574,1), (71464619,7127586729962,0), (72157619,9771857734337,1), (72913619,13930350197462,0), 
  (73421100,10836021924124,1), (73480619,13546178284337,1), (74331119,5963837893712,1), (74574000,13944444491374,0), (76001580,2357100673324,0), (76639619,1397102595587,0), 
  (77490119,7826927246837,1), (78723180,12681215349199,0), (79096500,476282283874,1), (80640900,5723165550499,1), (80797619,3250563579962,0), (81130140,1457066438224,0), 
  (82776600,12170513832874,0), (84199500,7573352889499,0), (84199619,945532101212,1), (85357080,3691592582074,0), (87372119,11140048933712,0), (87776280,9754768951324,1), 
  (88663619,145093712462,0), (88759080,13093694666449,0), (88784640,5096589825724,1), (88789619,3173536629962,0), (90018119,4676524991837,1), (90868619,11106349643087,1), 
  (91584000,4906294745749,1), (91719119,3524009252462,0), (92028780,3992190254449,0), (92434500,3753779006374,1), (95374080,13471126721449,0), (95733180,3643065603574,0), 
  (96583680,2490549864199,1), (96687000,12003365351374,0), (98114580,416021533324,1), (98658119,12167395879337,1), (98990640,5278565995099,0), (101799119,7592636940587,1), 
  (103217580,7513092138949,1), (104729580,793453588324,1), (104786280,716619205699,0), (104889600,10229434692874,0), (106312500,5632273749499,1), (106524119,9061926011837,0), 
  (106645140,8918089382599,0), (106650119,12090368929337,1), (107374619,1479585621212,1), (107470080,1750513442074,1), (107856900,10879157016124,0), (108131580,10195555672699,1), 
  (108225119,7909410272462,1), (109444500,8727794302624,0), (109579619,12440841551837,0), (109889280,7813689811324,0), (110659619,6371117891837,1), (115668000,6966765658249,0), 
  (115762619,2913570673712,1), (117487080,11530047581449,0), (119070119,12349372048712,1), (120510119,8927128849337,0), (122590080,4614953145199,1), (122683619,5119109008712,1), 
  (122750100,38769207874,1), (122949180,8799057069199,0), (123345119,7006269283712,1), (123534119,11548933659962,0), (124195619,13436093934962,1), (124866900,1841007270499,0), 
  (124888619,2068199897462,0), (125356140,11587073200099,1), (125644619,6226692360587,0), (126842580,12864539490199,0), (126899280,12787705107574,0), (126936119,9243902181212,0), 
  (127062119,12272345098712,0), (129141119,6192993069962,0), (129583080,13821599343949,0), (129969900,8938077876124,0), (130221119,123269409962,0), (131151780,7025126410699,0), 
  (132002280,5872610671324,1), (132105600,1373261116624,0), (132678000,11940780954499,0), (133623119,11830402973087,0), (136291619,9911148135587,1), (137142119,2328807744962,0), 
  (138113640,8311502151349,1), (138654119,10645792671212,1), (139600080,9588968441449,1), (140071619,2679280367462,0), (140544119,23776266212,1), (140913000,8121207071374,0), 
  (140953619,9866215748087,0), (142056119,8340761192462,0), (142727400,5662506827374,1), (142906619,758420801837,0), (144703080,2673874005199,0), (144796619,4148569438712,0), 
  (144863100,12109855109749,1), (144922619,7177012356212,1), (145773119,13606837007462,1), (146016000,1206112635124,1), (148081619,9040101709337,1), (149012280,10846625967574,0), 
  (149966100,5194760673499,0), (150165180,13955048534824,0), (151696080,11880520203949,1), (152082900,6996998736124,0), (152572140,2730899623849,0), (154530119,13901144145587,0), 
  (155641500,8847186075124,0), (155641619,8588531214962,1), (155853119,3663299653712,0), (158773500,11942706628249,1), (158814119,4770883005587,0), (159321600,6529252582249,0), 
  (159633119,10443596927462,1), (160105619,7788092826212,1), (160226640,6370423011349,0), (160767119,9675253101212,1), (160956119,205752435587,0), (161082119,3234195353087,1), 
  (162922680,10679477486074,0), (163026000,6180127931374,1), (164241119,5097284706212,0), (164840400,3721427687374,0), (165329640,13467493616974,0), (166816080,732794865199,1), 
  (167175180,4916898789199,1), (167643119,2792253227462,1), (168129000,13277198536999,0), (169344119,1639737488087,0), (169556580,1689854718949,0), (169582140,7704914920099,1), 
  (170100119,5798229951212,0), (171801119,4645714211837,1), (172278180,12013969394824,0), (172390619,8805811403087,1), (174091619,7653295663712,0), (174564119,4997791562462,1), 
  (175414619,11427616213712,1), (176076119,13314776488712,0), (176228280,1990452391324,1), (176331600,11503267878499,0), (177381180,5098874958574,1), (177484500,599525403874,1), 
  (177525119,6105374914337,1), (177754500,6906106935124,1), (178375619,12535199565587,1), (178942619,12151027652462,1), (179793119,4568687261837,1), (180480780,10240038736324,0), 
  (180886500,10001627488249,1), (182007000,1143528238249,1), (182101619,1951963712,0), (182952119,6431776614962,0), (187442640,11526414476974,0), (189873119,8637314949962,1), 
  (190512119,5980206120587,0), (190723619,1054974559337,1), (193684619,2162557911212,0), (194032080,5888786330824,0), (194125619,12762108122462,0), (194787119,637103355587,0), 
  (194939280,4659436208824,0), (194976119,5179767731837,1), (195637619,7066928006837,0), (195922080,7998361923949,1), (196308900,3114840456124,1), (196330619,9711199011212,1), 
  (196465500,9575090752624,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (14012165041875, 3862711144778, [
  (375239,7480367140489,0), (583139,2527919390239,1), (788519,2560989627439,1), (823500,1630855268528,0), (850500,1557679666028,1), (1433639,1375403650864,0), 
  (1674000,13337988831653,1), (3192300,4552359103778,0), (4627739,1717788443614,0), (5359500,3349519090403,0), (9328500,6604870564778,0), (9355619,293123652064,0), 
  (9996300,124272315653,1), (10179000,4299839086028,0), (10374300,13111978922528,0), (12075300,8501915965028,0), (12487619,5390382068314,1), (12925800,6196884486278,1), 
  (12941219,4775707007314,1), (13864500,8323534386653,0), (14144879,11551921852714,1), (16740119,13639968413314,0), (17833500,11578885861028,1), (18443639,6349418947114,0), 
  (19561500,6895647301028,1), (19729800,1768797698153,1), (20412000,4590615822278,0), (20580300,13475931261278,0), (21052800,12195358217528,0), (21430800,11170899782528,1), 
  (21799379,1179280198339,1), (21843119,6724873977064,1), (23220000,10992518204153,1), (24170339,12601311343864,1), (26060339,698721895114,1), (26740739,13788874345489,1), 
  (26902379,8276350803964,1), (26910839,13558371197614,1), (27006300,10072302908153,1), (27856800,7767271429403,1), (28066500,11869662597278,1), (28422839,6838732646989,1), 
  (28707300,5462239950653,0), (29935800,2132750036903,0), (31154879,2513772107089,1), (31198619,8059365885814,0), (31468619,12364209553939,0), (34600619,3449302928314,0), 
  (35511300,1034153162528,1), (35694000,5209719932903,0), (35721119,6601630857064,0), (37422000,526481372903,1), (38062800,8131223768153,1), (38913300,5826192289403,1), 
  (39291300,4801733854403,1), (40157219,9931698472939,1), (40230000,6928383754778,0), (41080500,4623352276028,0), (43750739,4750724599864,1), (43920839,4520221451989,0), 
  (44016300,6008168458778,1), (44601239,3598208860489,1), (45014519,12690996389314,0), (45659639,11505410412739,1), (45927000,5500496669153,0), (46283339,10660232203864,0), 
  (46945800,12080780629403,1), (47418300,10800207585653,1), (47796300,9775749150653,1), (49015379,6335271663964,0), (49023839,11617292057614,0), (49912139,5742831715864,1), 
  (50179619,1021028329564,0), (50535839,4897653506989,1), (52521300,10982183755028,1), (52655400,1277301568028,0), (53505900,12984435131153,1), (53581500,12779543444153,0), 
  (54370019,13323256189,1), (55072800,4067089318778,0), (57167219,893548727314,1), (57834119,4660551717064,0), (58090500,559217826653,1), (58370879,7669763572714,1), 
  (58379339,12951783966364,1), (62270219,7990619332939,1), (62727300,11346136093778,0), (63293339,1622082458239,1), (63577800,9041104615028,1), (64370639,162229188364,1), 
  (64428300,6736073136278,0), (64806300,5711614701278,0), (66595500,5533233122903,0), (66790800,333207917528,0), (67641300,12040341480653,1), (67772639,9564331272739,0), 
  (68040119,4842527886439,1), (68296500,923170165403,1), (69665400,11225332160528,0), (70515900,8920300681778,0), (70966739,9906716065489,1), (71128379,4394192523964,1), 
  (71136839,9676212917614,1), (71172119,9939786302689,1), (71232300,2307986348153,0), (71366400,6615269203028,1), (72648839,2956574366989,1), (72933300,11710088432528,0), 
  (73311300,10685629997528,1), (75027719,4715048284189,1), (75100500,10507248419153,0), (75295800,5307223213778,1), (75424619,4177207605814,0), (75694619,8482051273939,0), 
  (76146300,3002191735028,0), (76483019,12084409158064,0), (76801500,5897185461653,1), (76996800,697160256278,0), (77128139,10898823181489,1), (79020900,13894315978028,0), 
  (79871400,11589284499278,0), (80483879,5728684432714,0), (80587800,4976970165653,0), (81438300,2671938686903,1), (81816300,1647480251903,0), (83139300,12074040771278,0), 
  (84383219,6049540192939,0), (84456000,13176232236653,1), (84651300,7976207031278,0), (85501800,5671175552528,1), (86352300,3366144073778,1), (86675400,7161197711153,1), 
  (87525900,4856166232403,1), (88242300,12256016940653,0), (90509339,6778073923864,0), (91354500,8492030839778,1), (93285119,7998707162689,1), (94006800,10645190848778,1), 
  (94343519,1893743673064,1), (94405619,11151035091439,1), (97140719,2773969144189,1), (97502339,1972555080739,1), (97731900,5220118571153,1), (98182739,1050542489239,1), 
  (98448300,12619969279403,1), (99241139,8957744041489,1), (99859500,13466046136028,1), (102596879,3787605292714,0), (102605339,9069625686364,0), (103447379,2635089553339,1), 
  (103699019,3228235581814,0), (104212800,11009143187528,1), (104535900,792031783028,1), (106102800,5886851012528,0), (106236900,10194133867403,0), (106953300,3581819533778,0), 
  (107087400,7889102388653,0), (107803800,1276788055028,1), (108654300,12983921618153,1), (109215000,2122864911653,1), (110940239,11787136482364,1), (111867300,4276024920653,1), 
  (111960839,10404117595114,0), (114741900,1155984121778,0), (115192739,6024557785489,1), (115362839,5794054637614,0), (115398119,6057628022689,1), (115458300,8555834830028,1), 
  (116456519,13964829574939,0), (116518619,9209955951439,0), (118570500,4791848729153,0), (120295739,13121628391114,0), (120372300,9250040216903,1), (121222800,6945008738153,1), 
  (121559519,7049735138689,0), (121977839,6171486692614,0), (124718339,7128546546364,1), (124753619,7392119931439,0), (125398739,6206533954864,0), (125664300,8919787168778,0), 
  (126225000,12070895504153,1), (126457139,101570465239,0), (126697500,10790322460403,1), (128609219,2167381912939,0), (128877300,211890471278,1), (129276119,5934384902689,0), 
  (129821339,213452110114,0), (130709639,8351156810239,0), (130915019,8384227047439,0), (131333339,7505978601364,1), (133712219,9264452518564,1), (134073839,8463038455114,0), 
  (134379119,13031455508314,0), (134735339,2895915643864,1), (135580500,727714279778,0), (136431000,12434847842903,0), (138232800,2880874288778,0), (139168379,10278088667089,1), 
  (140256900,2065864968653,0), (141763619,12366135227689,0), (142614119,11213619488314,0), (144085500,5701729576028,0), (144090839,4230407552614,0), (144558000,4421156532278,0), 
  (144936000,3396698097278,0), (145435500,2042949451028,0), (146737800,7854889585028,0), (146822879,13917612054589,1), (146866619,5451040791439,0), (147925019,13358242343689,0), 
  (149193839,11327478158239,1), (152212500,11700203307278,1), (153063000,9395171828528,1), (153446339,5564899461364,0), (153673139,5257561930864,1), (155809800,11292217228778,0), 
  (156186839,6521959315114,1), (156492119,11090376368314,1), (157028879,87423182089,0), (157925639,13507148275864,0), (159624119,2175469742689,1), (160077719,1560794681689,0), 
  (161095500,1637595126653,1), (163296000,9685948564778,0), (164521739,9239470111114,0), (164683379,3726946569589,0), (165847619,12424868277064,0), (166203839,2289328412614,1), 
  (169222500,7636068857903,0), (170073000,5331037379153,0), (170683139,10231577227114,0), (170950500,2952830297903,1), (171306839,9386399018239,0), (171801000,647798819153,0), 
  (173877239,10573962019864,0), (175141019,4502068767439,1), (175786139,3316482790864,0), (175977900,3339698154278,0), (178299839,4580880175114,0), (178578000,10305052675403,1), 
  (179455500,7926845594153,1), (179806500,6975562761653,1), (180279000,5694989717903,1), (181156500,3316782636653,0), (181324800,12202098075653,1), (182175300,9897066596903,1), 
  (182190719,13631880583564,1), (182857619,3386718531439,0), (183394379,6395930387089,0), (186634739,7298390971114,1), (187933500,12974036492903,0), (191092619,1568882511439,1), 
  (192796139,8290498087114,1), (193419839,7445319878239,0), (196151879,3120359338339,0), (196160339,8402379731989,0), (196195619,8665953117064,1), (196438500,3935886747278,1), 
  (196465500,3862711144778,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (25221897075375, 13956548911537, [
  (3232019,23895141435281,1), (6794399,646212657206,0), (9856199,16587325094456,1), (13122119,3324901870406,1), (15479219,11993899958156,1), (17753580,19146855883387,0), 
  (19284480,9866071245262,1), (20815380,585286607137,1), (23060700,13876826018287,0), (26122500,20537153817412,0), (28431119,7364772830531,0), (35881499,755398358831,1), 
  (44566319,12103085659781,0), (54456419,16754743170281,0), (55112400,7732963918912,0), (57518219,7473958532156,0), (58174200,14393291718037,0), (59705100,5112507079912,1), 
  (59802300,18135068381662,1), (61333200,8854283743537,1), (64968599,864584060456,1), (67529819,5551943562281,0), (88753320,15254992207687,1), (91951200,25013767584037,1), 
  (93482100,15732982945912,1), (108864119,18981784862156,0), (112630619,16973114573531,0), (112669380,23841841053262,1), (114705839,22733266921481,0), (124002900,18869905484662,0), 
  (125494920,19513234571062,0), (125533800,9589120846537,0), (127161900,13330897510162,0), (128595600,16249448645662,1), (141013019,9810185925656,1), (144818280,5498643180262,1), 
  (150903119,14461843436156,0), (151656300,16169725752412,1), (153964919,5181058798031,0), (154582020,19731605974312,0), (157643820,1170036698062,0), (163976519,3259043828156,0), 
  (173662499,11892339924581,0), (176928419,23851813775906,1), (176967180,12377342382637,0), (179003639,4390069048481,1), (179990219,14571029137781,0), (180028980,19037670181762,0), 
  (181559880,9756885543637,0), (182065439,20331181485731,1), (182347319,23240027225531,1), (183708000,10025863653037,1), (185127239,11050396847606,0), (192854520,14709063699562,1), 
  (196625999,5341197827081,0), (206015519,23960999477531,0), (208090739,4499254750106,0), (215239680,7354800107887,0), (215856900,16904562855412,1), (215954100,4705227081787,1), 
  (217485000,20646339519037,0), (218918700,23564890654537,0), (220546800,2084770242787,1), (222077700,18025882680037,1), (228774899,21391495965956,0), (231336119,856958392406,0), 
  (234397919,16798070829656,0), (246645119,4896829352531,0), (247349819,12168943702031,0), (248005800,23783262057787,1), (249425039,17929096049981,1), (249536700,14502477419662,1), 
  (250411619,2888159063906,1), (252598500,21162805218787,1), (252695700,8963469445162,0), (254226600,24904581882412,1), (267047399,18880224828581,0), (270109199,9599440190456,0), 
  (270313319,5617801604531,0), (271882980,17072327552512,0), (272670419,14286799692281,1), (275450339,2097169314356,0), (281646720,6083393271187,1), (283177620,22024505708437,0), 
  (293072699,3048298092956,0), (302462219,21668099743406,0), (304537439,2206355015981,1), (314709419,9766858266281,1), (315326520,3681307835437,1), (316857420,19622420272687,1), 
  (318427200,417521910037,0), (319846439,6246225976106,1), (324721019,7844843296406,1), (330844619,14505171095531,1), (337468799,7197354754706,1), (337711680,21548941319137,0), 
  (342809939,24916980953981,0), (343796519,9876043967906,0), (344549700,6998126815912,1), (345871739,15636196315856,1), (346080600,22939239253162,0), (349006320,1279222399687,1), 
  (350537220,17220334836937,0), (353637900,13956548911537,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (25221897075375, 21852373583272, [
  (5545379,20550662077061,0), (17792579,8649420599936,1), (23916179,15309748399061,0), (43817879,18039390939686,1), (46879679,8758606301561,0), (55112400,15628788590647,1), 
  (56643300,6348003952522,1), (58174200,22289116389772,1), (69843179,2207464204061,0), (72904979,18148576641311,1), (90323100,3945918516772,1), (96446700,17266574115022,0), 
  (125533800,17484945518272,1), (128595600,24145273317397,1), (160744500,5802075444397,0), (166289879,25136461545311,0), (183708000,17921688324772,1), (184660679,19895547867311,1), 
  (207624179,13344405769811,0), (215856900,24800387527147,1), (217387800,15519602889022,0), (236711279,13453591471436,1), (248958479,1552349994311,0), (252598500,3836732815147,0), 
  (274983779,10942320334061,0), (283216500,19996216655647,0), (284747400,10715432017522,1), (301009079,20332290673811,0), (318427200,8313346581772,1), (330096179,20441476375436,1), 
  (345405179,24481347335561,0), (353637900,21852373583272,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (25221897075375, 11511297573007, [
  (3748799,25202966613941,1), (8096760,6704700352582,1), (14158919,23914575334766,1), (16336199,15072959852066,1), (17220719,14633790696641,1), (22963500,23630910453382,1), 
  (24494400,14350125815257,0), (26161380,8167788754357,0), (27692280,24108901191607,0), (28583399,3171718374941,1), (30754080,5547331915357,1), (31740660,9094654043707,0), 
  (32835899,90255240191,0), (33271560,25035766480957,1), (34802460,15754981842832,0), (35897699,16031367677441,1), (40245660,13583399554957,0), (43307460,20243727354082,0), 
  (57670499,3280904076566,1), (58174200,11948040379507,0), (60732299,19222016513816,0), (65420460,6692568607957,1), (68482260,13352896407082,0), (69271319,8191834300766,1), 
  (72333119,24132946738016,1), (74408339,4671202010591,1), (75456360,1900529481082,1), (83695799,12670874416316,1), (84580319,12231705260891,0), (86757599,3390089778191,0), 
  (87642119,2950920622766,1), (91854000,9545954943757,1), (93384900,265170305632,1), (94915800,16206282742882,1), (99100260,4290483172207,1), (99950760,4739357723332,0), 
  (112680839,2159930873216,0), (112782899,12780060117941,1), (118015380,6202446125107,0), (118804439,8820258672341,1), (124002900,16424654146132,0), (125030099,878818640816,1), 
  (128091899,16819931078066,1), (129282599,23019252581441,0), (135161460,18278384724832,0), (141767939,2269116574841,1), (150164280,13081145327482,0), (151055399,10268788980566,1), 
  (154117199,988004342441,0), (155307899,7187325845816,1), (156287880,1179903850357,1), (157274460,4727225978707,0), (164248560,18496756128082,0), (167310360,25157083927207,1), 
  (167555099,20507981444066,1), (170372160,6595514650957,1), (170616899,11227196805941,0), (170855039,2378302276466,0), (183102239,15698957874716,1), (184088819,658020888641,1), 
  (188436780,8058603052732,0), (190954260,2325140542957,0), (191498580,14718930851857,0), (192389699,23698630280441,0), (193580399,4676054708441,0), (196642199,20617167145691,1), 
  (199459260,6813886054207,1), (199703999,11336382507566,0), (204051960,4193429215207,1), (207052319,19328775866516,0), (210114119,10047991228391,1), (212189339,15808143576341,0), 
  (217387800,5178526878757,1), (218918700,21119639316007,1), (219605699,14066025048191,0), (222116580,5656517616982,0), (224538599,14527031343941,1), (224634060,25144952182582,0), 
  (225729299,20726352847316,0), (226164960,15864167544457,0), (227695860,6583382906332,0), (229226760,22524495343582,0), (230015819,12777633769016,1), (233077619,3496849130891,0), 
  (234669960,20352913055707,1), (235152839,9257001478841,1), (238214639,25198113916091,1), (247502099,7975889246441,1), (248005800,21338010719257,0), (249536700,12057226081132,0), 
  (250461839,13296872438966,1), (251067600,2776441443007,1), (251754599,4894426111691,0), (254129400,9436769242132,0), (259844760,13462082108707,0), (264239939,9366187180466,1), 
  (267063599,8934297071816,0), (274411919,16926690430766,0), (280290780,6093260423482,0), (282610739,4125273502466,0), (289340100,22975796243632,1), (292844160,20789655862207,0), 
  (293524560,11059996672957,1), (300437219,1094763695141,0), (305574239,22796028480341,1), (308636039,13515243842216,0), (310908780,22252744263982,0), (312439680,12971959625857,1), 
  (314861699,5573803810691,0), (316052399,11773125314066,0), (317923499,21514916247941,1), (318018960,13898824915207,0), (319958100,13913383008757,1), (324993060,2446457989207,1), 
  (326462519,10484734034891,1), (328054860,9106785788332,0), (328537739,16244886382841,0), (329585760,25047898225582,0), (331361399,15812996274191,0), (334661339,22905214181966,1), 
  (346119480,10569874190107,1), (347650380,1289089551982,1), (353229660,2215954841332,1), (353637900,11511297573007,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (42036495125625, 7608537991433, [
  (2600219,25299917657704,0), (5224500,36837377005808,0), (7533119,4785137496829,0), (9355619,29923845466204,0), (10254719,38402201852704,0), (10954440,28108760058758,1), 
  (12051180,24025445898833,1), (15357719,33124892940829,0), (17909219,9467990922079,1), (25563719,22570275117079,0), (27360180,34398087553208,0), (30666719,17292966205204,1), 
  (32270400,6119799615308,1), (32319119,27194202925579,0), (33218219,35672559312079,0), (38151119,15157779151204,1), (38321219,30395250400204,0), (39924900,32324368005308,0), 
  (40702619,33537372258079,1), (40872719,6738348381454,0), (41572440,6817548241883,0), (42669180,2734234081958,0), (45975719,1461039469579,0), (48357119,4603161327454,0), 
  (48527219,19840632576454,1), (48622680,18444843371333,0), (53241419,9760885899454,1), (53630219,14563323664579,0), (55282619,24464560384954,0), (56011619,17705445522454,1), 
  (56181719,32942916771454,1), (65632680,39311444126333,1), (70542900,11033156188433,1), (70591619,8632633649329,1), (71490719,17110990035829,0), (72190440,27562831550633,0), 
  (76423619,38632705000579,0), (76593719,11833681123954,1), (78246119,21734917844329,1), (78975119,14975802981829,1), (79145219,30213274230829,0), (79240680,39190126680083,1), 
  (80941680,7647590655083,0), (83859419,20133527553829,1), (84078119,9698494069954,0), (84248219,24935965318954,0), (88596180,33852159045083,1), (88936380,10729053789833,0), 
  (91732619,22800778264954,1), (91902719,38038249513954,0), (93555119,5902991108704,1), (94284119,41180371371829,0), (99168419,4301600818204,1), (102108719,27483631690204,1), 
  (102374280,22169288971208,1), (104245380,21101695444208,1), (106822919,17403885013204,1), (109858680,17898914863208,1), (111559680,28392873963833,1), (114477419,30506169208204,0), 
  (117417719,11651704954579,0), (117513180,2066988127583,0), (119214180,12560947228208,0), (124902119,9516517900579,1), (125167680,28271556517583,1), (130005119,4239208988704,1), 
  (130175219,19476680237704,0), (132556619,22618802095579,0), (132822180,12439629781958,0), (134523180,22933588882583,1), (134863380,41846978752958,0), (137659619,17341493183704,1), 
  (140646780,27082645544333,0), (145095419,40878810862579,1), (145314119,30443777378704,0), (148131180,22812271436333,1), (148301280,11250718808708,0), (149832180,33306230536958,1), 
  (150172380,10183125281708,0), (152749919,11944599931954,1), (152968619,1509566448079,1), (153090000,27261964283933,1), (155955780,37455287198708,1), (157826880,36387693671708,1), 
  (158314500,14454308172683,0), (160404419,25046884126954,0), (165141180,1642377065708,0), (165481380,20555766936083,1), (168058919,38149168321954,0), (168277619,27714134838079,0), 
  (168399000,37634605938308,1), (173135880,4723840200458,1), (173623500,24826949827058,1), (175932119,40816419033079,0), (176053500,21802679202683,0), (178919280,31996002117458,1), 
  (180790380,30928408590458,0), (183367919,22317241586329,1), (186573780,16164075381833,1), (190803600,34131997954433,1), (191241119,24984492297454,0), (191362500,32175320857058,1), 
  (194228280,332148646208,0), (198458100,18300071218808,1), (198895619,38086776492454,1), (201882780,26536717036208,0), (206720219,24390036810829,0), (209971440,36843616188758,0), 
  (214326000,26716035775808,0), (217021680,6434416192583,0), (219550500,13908379664558,1), (225280440,5179762717508,0), (226717380,20009838427958,1), (229076100,39045354527558,1), 
  (229683719,21660394270204,1), (232235219,40039987377079,1), (232330680,16807057846958,0), (232934940,31384331107508,1), (237289500,21256750694558,0), (238941900,41059224135308,1), 
  (240155280,31450073609333,0), (240589440,15552404371883,1), (244385100,7381501056308,0), (246645119,15729704254954,0), (247544219,24208060641454,0), (248243940,41756972761883,1), 
  (252477119,3693280480579,1), (252647219,18930751729579,0), (254250900,9395370664058,0), (257823000,18821736237683,1), (262853219,8376133905829,1), (265477500,2989809502058,1), 
  (267348600,1922215975058,0), (267786119,29897848870579,1), (270507719,21478418100829,0), (272644380,9091268265458,0), (273132000,29194377892058,0), (275003100,28126784365058,0), 
  (277263119,26102345909329,1), (278861940,20465760945008,1), (282657600,12294857629433,1), (283265219,29303393383954,0), (285816719,5646491365204,1), (286516440,4633834209383,0), 
  (292572119,10270419173704,0), (294170940,30838402599383,1), (298574219,13471466648329,1), (301125719,31851059755204,0), (302922180,10923161703833,1), (307832400,24681368891558,1), 
  (309479940,41211044253758,0), (311404500,34107734465183,1), (321148919,5939386342579,1), (321537719,10741824107704,1), (329192219,23844108302704,1), (331743719,187206283954,0), 
  (333540180,31668445012583,1), (338450400,3390157074683,1), (338499119,4811134092454,0), (339398219,13289490478954,0), (340097940,19919832436883,1), (342022500,12816522648308,1), 
  (344331119,34811205443704,0), (346882619,11154303424954,1), (347052719,26391774673954,0), (351766919,16312027996954,1), (353759400,13762798729058,0), (356503680,26209159931333,1), 
  (359640119,18979278708079,0), (359810219,34216749957079,1), (361413900,39967367119058,1), (369068400,24135440383433,0), (370016219,23662132133329,1), (370111680,26087842485083,1), 
  (376722900,8303513647808,1), (377500619,21526945079329,1), (379467180,20749874850083,0), (382384919,26684669651329,0), (385325219,7830205397704,0), (390258119,29351920362454,0), 
  (390379500,40910176987058,1), (392080619,12454133206204,1), (395116380,7999411249208,1), (397912619,417709431829,1), (399735119,25556417401204,0), (400634219,34034773787704,0), 
  (405567119,13519993626829,1), (410425380,18372052903583,1), (413221619,26622277821829,1), (415044119,9724490665579,0), (416038680,15169272322583,0), (420997500,19618965170183,0), 
  (421046219,12925538140204,1), (425734380,28744694557958,0), (428530619,10790351086204,1), (431082119,29169944193079,0), (431347680,25541913976958,0), (436185119,23892635281204,1), 
  (436306500,29991606824558,0), (436355219,39130106530204,1), (443961000,14159680088933,0), (445662119,20097132319954,0), (446391119,13338017457454,0), (446656680,35914555631333,1), 
  (451275419,18495742029454,1), (451664219,23298179794579,0), (454311180,20082628895708,0), (456352380,7453482741083,0), (459148619,21162992740579,0), (462135780,34725644658083,1), 
  (462569940,18827975420633,0), (464006880,33658051131083,0), (466365600,10657072105058,0), (466584419,2663815293829,0), (466803119,34265276935579,1), (466973219,7466253058954,0), 
  (469620180,30455270550083,1), (474457619,5331066004954,1), (474627719,20568537253954,1), (479803500,22097307286433,0), (481674600,21029713759433,0), (484833719,10013919430204,1), 
  (484929180,40827912204458,1), (492753780,13434432841208,1), (497542500,29445678316433,1), (497591219,17838894713329,1), (500142719,36218487820204,0), (500408280,39639001231208,0), 
  (505245719,30941178908329,1), (510421500,806095469558,1), (516151440,34113973648133,1), (520165919,10306814407579,1), (520554719,15109252172704,0), (523106219,33488845279579,0), 
  (523371780,34179716149958,1), (525242880,33112122622958,0), (525730500,11178737123933,0), (531460440,2450120176883,0), (533385000,37383305513933,1), (535256100,36315711986933,0), 
  (538680780,2515862678708,0), (541039500,21551378778308,1), (543469500,18527108153933,0), (543518219,12379609632079,1), (548694000,5719452042683,1), (558778500,28899749808308,0), 
  (558827219,38584178022079,0), (565874100,15024500170058,1), (569033219,28029560198329,0), (570829680,3280162590083,1), (574136219,22752251286454,1), (579312000,26464735351433,1), 
  (581790719,35854535481454,0), (584342219,12197633462704,0), (589396500,7608537991433,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (54970801318125, 52048829752516, [
  (162119,8248636532858,1), (465480,29640072431566,1), (5189519,27547027837358,1), (15309000,1361467498141,1), (17010119,44344354075358,1), (18549000,20882466688141,1), 
  (19618319,35343843845108,1), (25110119,32098402184108,0), (27001080,11411659526941,1), (28512119,20358606231608,0), (34538400,20469987370891,1), (47147519,47668615044233,0), 
  (48924119,4890631834733,0), (59621519,4622696551733,0), (62456519,49810334576108,1), (71528519,18504212036108,1), (72928080,24261976718191,0), (76839840,34783926227416,0), 
  (78246119,52911232202858,0), (85957319,26301028043858,1), (98658119,37443257805983,0), (99690480,22791858125941,0), (107628480,4653344559691,0), (110236680,4975924538566,1), 
  (111861119,7587611985983,0), (115263119,50818617351608,0), (120442680,44478751459816,1), (120857519,13189574679233,1), (122472000,31345540944391,0), (125712000,50866540134391,1), 
  (125960519,50550682068608,1), (132764519,27071090163608,1), (139267080,6176345115691,1), (152814600,47048462351641,0), (155823480,20174200920316,0), (168399000,44195858135641,0), 
  (171639000,8746056007516,0), (173097119,16154490113483,0), (173796840,25265172752416,0), (184002840,9797198355541,0), (190031519,49334396902358,1), (202937400,12617015754016,0), 
  (209688480,14886004545316,0), (214488119,38232709979108,1), (219515519,2560299965483,1), (224532000,41578200930016,1), (227605680,19492023587941,1), (231336119,19357626203483,0), 
  (242838119,50342679677858,1), (246645119,21499345735358,1), (253967400,45218746405891,0), (254356319,49859942894483,0), (256370519,40291581101108,0), (260718480,47487735197191,0), 
  (262986480,50158274366566,1), (268353119,17265011352233,1), (273532680,32342340779191,1), (273947519,34606769997983,0), (275562000,19209130263766,0), (285854519,48488285482358,0), 
  (292572119,27924504330983,1), (294359519,19138795601108,1), (296268840,4561883944291,0), (299894400,3098262279016,0), (302563080,33542761356316,0), (305775119,53039659829108,0), 
  (308913480,8037790239691,1), (312984119,12456529934108,0), (315592319,3456019703858,1), (316110600,19444077274141,0), (319119480,47540617160941,0), (319459680,45192657970441,1), 
  (320695319,40817127093233,0), (322709519,31248765299858,0), (327812519,13639071371108,0), (329589119,25831889479733,0), (329665680,29724683573566,1), (334935000,36112472248141,1), 
  (343121519,15780790902983,0), (347090519,2084362291733,0), (352193519,39445469681108,0), (360698519,10095979799858,0), (362037600,32294394465391,0), (362475119,22288797908483,1), 
  (362778480,2749593864691,1), (365046480,5420133034066,0), (372243600,16826420068516,0), (375252480,44922959955316,1), (385798680,27107026367941,0), (389048519,22205949498608,1), 
  (393225840,50013931787416,0), (409460519,6737975101733,0), (414563519,44099082491108,0), (416076480,38021863685941,0), (418911480,131936659066,0), (421934519,18662857927358,0), 
  (428376600,14208762862891,0), (429117480,39634763580316,1), (449358840,47396274581791,0), (469941480,32733667310941,0), (472209480,35404206480316,1), (474303600,27059080054141,0), 
  (475799519,52665960618608,1), (482679119,47249084798483,1), (488273519,9620042126108,1), (492961680,2120298496066,1), (495285840,5275790454916,0), (501580080,34256667866941,1), 
  (503334000,28259500631266,1), (528342480,32786549274691,1), (535021319,15830399221358,1), (536280480,14648035708441,0), (537035519,6262037427983,0), (538888680,14970615687316,0), 
  (540918000,1837405171891,1), (543915119,845161607858,1), (551124000,41340232093141,0), (555433319,362424824483,1), (557447519,45764864349233,1), (561624840,42160960170541,1), 
  (566519519,14458741809233,1), (575456400,25229364108391,0), (576801119,52272871354733,0), (577859519,30296889952358,0), (581466600,2072352182266,1), (582207480,27498352899691,0), 
  (593649119,33397787579108,1), (600291000,18740747156266,0), (602448840,35259863901166,0), (610254119,46773147124733,0), (610497000,3272772759391,0), (614061119,17929813182233,0), 
  (617757840,39543302964916,1), (621772319,46290410341358,1), (623786519,36722048547983,0), (627264119,43044968680358,1), (628889519,19112354619233,1), (636260519,48646931373608,1), 
  (637599600,54425496294766,0), (638340480,24880695694066,1), (643140119,43230055553483,0), (648167519,7557645539858,0), (653184000,51572892078766,0), (656424000,16123089950641,1), 
  (656672519,33178956976733,0), (659988119,24354971777858,1), (661775519,15569263047983,1), (663552119,27762081156608,1), (664876080,6652282789441,0), (668579519,47060472461108,1), 
  (680400119,8886997380983,1), (683008319,54857288468858,1), (688500119,51611846807858,1), (693732600,51807839089141,1), (703420319,39389314071983,1), (714506519,53485631056733,0), 
  (721009080,4034625583816,1), (723011519,24136141175483,0), (724788119,36328959284108,0), (724920840,14556575093041,0), (725846519,14352977881733,1), (731215080,43537452505066,1), 
  (734918519,38017656659858,0), (744244319,8453365278233,1), (745503480,54864769140316,1), (756464519,18636416945483,0), (758317680,39719374722316,1), (763587000,46107163396891,1), 
  (769759319,30346498270733,0), (770847840,27406892284291,0), (771773519,20778136477358,1), (776876519,3168442548608,0), (778653119,15361260657233,1), (784247519,32703019302983,0), 
  (784679400,10475296222141,0), (789350519,15093325374233,0), (791430480,12744285013441,0), (793698480,15414824182816,1), (800895600,26821111217266,1), (801257519,28974840858608,0), 
  (804244680,52569691913566,1), (807975119,8411059707233,0), (814450680,37101717516691,0), (816480000,23968507001266,0), (816774840,40257209475541,0), (821178119,33526215205358,1), 
  (836098319,21303682469483,0), (841590119,18058240808483,0), (843215519,49096428065483,0), (851407319,23445402001358,0), (855274680,30200621247316,0), (862493519,37541718986108,0), 
  (872613000,21350849795641,0), (884305080,31401041824441,1), (889623119,1509963437858,1), (896945400,5239981810891,1), (900861480,45398897629066,1), (902826119,26625118935983,0), 
  (903696480,7508970602191,1), (911331119,52246430372858,0), (911407680,27582964041691,0), (917746319,14402586200108,0), (918540000,34201166986891,0), (919760519,4834224406733,0), 
  (921780000,53722166176891,0), (924863519,42195331796108,1), (931986000,38254191780016,1), (934143840,54773308524916,1), (940438080,28783384618816,0), (944217119,48703338801608,0), 
  (945275519,26727357399233,0), (947975400,37841712462766,0), (949244519,13030928787983,1), (954726480,40110701254066,1), (956994480,42781240423441,1), (969570000,11832096320641,0), 
  (972810000,31353095510641,0), (981477119,14360280629108,0), (989577119,2114328737858,0), (990276840,52155651319291,1), (992979119,45345334103483,0), (993902400,50692029654016,0), 
  (996571080,26165727413191,0), (1003676519,45077398820483,1), (1004108400,35224055257141,0), (1005453119,2299415610983,1), (1006511519,35294235526733,1), (1013127480,40163583217816,0), 
  (1028943000,28735438305016,1), (1039149000,13267463908141,1), (1042498080,39016044604441,1), (1050035400,48074372448391,1), (1055916119,48042314254733,0), (1059054480,53013900409066,1), 
  (1059318119,36302518302233,1), (1065733319,53429475447608,0), (1066992480,34875386842816,1), (1071630000,22064756306266,0), (1079730119,20834543905358,1), (1079806680,19729992424816,0), 
  (1085076000,26117781099391,1), (1092204119,32759426730983,1), (1093262519,10783445328608,1), (1105736519,22708328154233,1), (1125393480,34928268806566,1), (1125657119,27259702500983,0), 
  (1130836680,52331723076691,0), (1139189519,17208603924233,0), (1141209000,23500123893766,1), (1143366840,40019240638666,0), (1146069119,11791728104108,1), (1149661080,14029316732566,1), 
  (1154498519,19350323456108,1), (1158543119,23716610929733,1), (1159601519,1740629527358,1), (1159867080,53532143653816,0), (1163570519,43015002234233,0), (1178517600,4214071714141,0), 
  (1178793000,52048829752516,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (79402268570625, 14469325724479, [
  (119,35444811791702,0), (243119,28079109697952,0), (1944119,55921463612327,0), (2187000,40691225178229,1), (3230280,28261848418429,0), (3645119,4361548956077,1), 
  (5103119,39569604964202,1), (5346119,32203902870452,1), (6292080,33211600225429,1), (6804000,78403619898229,0), (6804119,67411958878577,1), (7047119,60046256784827,0), 
  (8505000,54686059156354,1), (8505119,15852044222327,0), (8748119,8486342128577,1), (9013680,11143956752554,1), (10034280,12793874021554,1), (10206119,43694398136702,0), 
  (10449119,36328696042952,0), (10714680,66828664581304,1), (11395080,41461186570429,0), (11907000,7250937672604,0), (11907119,71536752051077,1), (12150119,64171049957327,1), 
  (13608000,62935645501354,0), (13851119,12611135301077,1), (14116680,19393543097554,1), (14797080,73428333657304,0), (15309000,39218084759479,1), (15552119,40453489215452,1), 
  (15817680,75078250926304,0), (16838280,76728168195304,1), (17253119,68295843129827,0), (18199080,25993212173554,1), (18539280,53010607453429,0), (18711000,71185231846354,1), 
  (20240280,29293046711554,0), (20655119,44578282387952,1), (21578400,72039653289229,0), (22113119,384069825452,1), (22621680,59610276529429,1), (23302080,34242798518554,1), 
  (23642280,61260193798429,1), (24057119,20860721646077,1), (24902640,38846853373954,1), (24980400,24604531805479,0), (25515119,56068777654202,0), (25758119,48703075560452,0), 
  (26681400,886971063604,0), (26704080,66209945605429,0), (27459119,76545429474827,1), (28722600,4186805601604,0), (28745280,69509780143429,1), (29160119,24985514818577,1), 
  (29425680,44142302132554,1), (30005640,47096439718954,1), (30106080,18774824121679,1), (30446280,45792219401554,0), (30861119,52827868732952,0), (31104000,34504035419479,0), 
  (31706640,23378878977079,1), (31807080,74459531950429,0), (32124600,36153952688479,1), (32805000,10786474677604,0), (33508080,50741971208554,1), (34263119,29110307991077,0), 
  (35964119,56952661905452,1), (37665119,5392747249202,1), (38510640,7910904580204,1), (38611080,58991557553554,0), (38928600,20685978291604,1), (39123119,40600803257327,0), 
  (39366119,33235101163577,1), (40211640,63595612408954,0), (40629600,76370686120354,0), (40824119,68443157171702,0), (41067119,61077455077952,1), (41912640,39878051667079,0), 
  (42525119,16883242515452,0), (42768119,9517540421702,0), (44226119,44725596429827,1), (44469119,37359894336077,1), (47871119,13642333594202,1), (49572119,41484687508577,1), 
  (50417640,692516528329,1), (51030119,76692743516702,0), (51273119,69327041422952,1), (52219080,28055608759804,0), (54675119,45609480681077,0), (56376119,73451834595452,0), 
  (57322080,36305195104804,0), (58077119,21891919939202,0), (58342680,37955112373804,1), (59535119,57099975947327,0), (60724080,68272342191679,1), (61236000,34062093293854,0), 
  (61236119,5540061291077,0), (61479119,77576627767952,0), (61744680,69922259460679,0), (62425080,44554781449804,1), (62765280,71572176729679,1), (62937119,33382415205452,1), 
  (63180119,26016713111702,1), (63445680,46204698718804,1), (64103400,34916514736729,0), (64126080,20837220707929,0), (64638000,66029240380729,0), (64881119,53859067026077,0), 
  (65146680,22487137976929,1), (65827080,76521928536679,1), (66339000,42311679638854,1), (66339119,9664854463577,0), (66582119,2299152369827,0), (66825000,12848871263854,1), 
  (67528080,52804367794804,0), (67868280,419494504054,1), (68283119,30141506284202,1), (68526000,68533579092604,0), (69128640,57408422650204,1), (69206400,43166101081729,1), 
  (69984119,57983860198577,0), (71247600,46465935619729,1), (71442119,13789647636077,1), (72631080,61053954139804,1), (73143000,26843705241979,1), (73386119,34266299456702,0), 
  (73629000,76783165437604,1), (75330000,53065604695729,0), (76350600,54715521964729,0), (76788119,10548738714827,1), (77633640,18222887511454,1), (77734080,69303540484804,0), 
  (78051600,30997961222854,0), (78732000,5630483211979,0), (80190119,66233446543577,0), (80433000,61315191040729,0), (81113400,35947713029854,0), (81891119,14673531887327,1), 
  (83349119,49881587895452,0), (83592119,42515885801702,0), (84437640,2754913114579,1), (85293119,70358239716077,1), (85536000,69564777385729,1), (86138640,58439620943329,1), 
  (86556600,71214694654729,0), (86751119,26164027153577,0), (87237000,45847216643854,0), (87839640,34722060201454,0), (88695119,46640678974202,0), (90396119,74483032888577,1), 
  (91854000,4157342793229,0), (91854119,30288820326077,0), (92097119,22923118232327,0), (93798119,50765472146702,1), (95256119,6571259584202,0), (95764680,71984656046929,0), 
  (96785280,73634573315929,0), (97200119,27047911404827,1), (98658119,62255967412952,1), (98901119,54890265319202,0), (99847080,78584325122929,1), (100602119,3330350662952,1), 
  (102060119,38538406671077,1), (102303119,31172704577327,0), (102568680,56516681650054,0), (103249080,31149203639179,0), (104004119,59015058491702,0), (104269680,32799120908179,0), 
  (105290280,34449038177179,1), (105705119,7455143835452,1), (105948000,23160854195104,0), (106628400,77195644754854,0), (106651080,63116350726054,1), (106991280,10731477435304,1), 
  (107406119,35297497749827,0), (108251640,67720405581454,1), (108329400,53478084012979,1), (108352080,39398789984179,0), (108692280,66416185264054,1), (108864000,5188541086354,0), 
  (109107119,63139851664202,0), (110030400,29760523271104,1), (110053080,15681229242304,0), (111073680,17331146511304,1), (111754080,71365937071054,0), (112266000,37155688173229,1), 
  (112509119,39422290922327,1), (113455080,47648376329179,0), (113772600,9342797067229,1), (113795280,74665771609054,0), (114453000,63377587626979,1), (115473600,65027504895979,1), 
  (115496280,50948210867179,0), (115668119,23070432274202,1), (115911119,15704730180452,0), (116154000,39660026885104,1), (116756640,28534870442704,1), (116834400,14292548874229,1), 
  (116857080,213254845429,0), (117369119,50912786188577,1), (120158640,60502017529579,1), (121014119,19829523352952,0), (121257000,47909613230104,1), (121960080,8462841190429,1), 
  (122472119,55037579361077,0), (122715119,47671877267327,1), (124416119,75514231181702,0), (124659000,474491746354,0), (126117119,23954316525452,0), (126962640,45034043132704,1), 
  (127040400,30791721564229,1), (127380600,57809116844104,1), (127818119,51796670439827,0), (129519119,236755783577,1), (130977000,14469325724479,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (126109485376875, 84376275617752, [
  (8626619,102536334667826,0), (15226499,18053291448251,1), (18383760,112262419353202,0), (19585800,46963708300627,0), (32672160,97485954399952,1), (54553619,69780624180326,1), 
  (55295460,95108132453452,0), (67894200,21026038292377,0), (71393519,74584795051826,0), (84199500,6308498955877,0), (90517500,18648216345877,0), (96629760,61369750651327,1), 
  (100480619,37024913692826,1), (122472000,119861628645877,1), (134902260,48813394964452,1), (140855760,21638287004452,1), (146407619,4269203205326,0), (154791119,80361238599701,1), 
  (159792059,109302728577101,0), (179032799,18926777061251,1), (182604899,111661832974751,0), (185700719,15478935238826,1), (190366200,56511391320502,0), (200718119,47605528112201,0), 
  (201704580,106982568551977,1), (201996299,2548921817501,0), (205568399,95283977731001,0), (205675200,76710746121127,1), (205719059,76547018089601,0), (219101760,96855103679452,1), 
  (228638700,43955035633627,1), (228682559,60169162845851,1), (234410760,117054458480077,0), (239977080,94426212865102,1), (241566300,24580639467502,1), (244861499,106493709764501,0), 
  (246645119,14849817624701,0), (278636760,77322994833202,1), (283644299,14377372826876,0), (290788499,73737999277001,1), (313751999,57360144033251,1), (316909260,64766639146327,0), 
  (324176580,16358436203227,0), (331197660,49990174193077,1), (335461500,89618922402127,1), (338511960,27412997445952,0), (352534799,91353292472501,1), (356882760,26430326131327,0), 
  (362449080,3802080516352,1), (369919019,113891647636826,0), (376042619,92709621521576,0), (385704299,123745050621251,0), (392882519,97513792393076,1), (412239899,73992765914126,1), 
  (421425299,42219726741251,0), (430706160,118231237708702,1), (435354059,38877951028976,0), (439381260,100251992174452,1), (453669660,85475527221202,0), (454594799,74611484890001,0), 
  (458166899,41237055426626,0), (460983960,62898350474077,1), (473242500,19194144854002,0), (476292960,83097705274702,1), (476633160,52719816733702,0), (484226219,54785787823826,0), 
  (484921080,39287433544477,1), (488891700,9015611113627,0), (496206000,112547919743377,0), (505197000,120407557154002,1), (511515000,6637789167127,0), (517627260,49359323472577,0), 
  (528160500,87651846666502,1), (538889760,42383570313202,1), (540091800,103194344637502,1), (540590760,16603612985077,1), (550171559,83098160187101,1), (561853260,9627859825702,0), 
  (566350499,3313221728876,0), (569412299,118831694048126,1), (575801460,25229283413452,0), (576080219,115383852225701,0), (576141660,120960880249327,0), (582714119,71418409704701,1), 
  (595714500,54679497882127,1), (598764960,118583058302827,1), (605133299,37306370168126,0), (614414160,108404524562452,1), (621728460,85827347815327,1), (628096799,20928514924376,1), 
  (633987000,42123142195252,0), (637024619,114754734611576,1), (642978000,49982779605877,0), (651060299,4550659680626,0), (678371760,72288320813827,1), (682951619,81999024124076,1), 
  (691408019,10711159601201,0), (697531619,115638618862826,1), (707193299,20564562585626,0), (713922660,50536102701202,1), (733495500,110364205710877,1), (733728899,96921763255376,0), 
  (733879559,78184803613976,0), (736886160,17780392213702,0), (745174080,4348009024477,0), (752195160,37979747014327,0), (753120299,113918337475001,1), (756843059,61806948370226,0), 
  (759509460,15402570267202,1), (759788219,110470495652576,0), (766422119,66505053131576,0), (772108200,67429961483002,1), (800344800,68254920117502,0), (802770059,29051237882726,0), 
  (818948999,75375784801376,1), (822010799,64784771743751,0), (823308300,35499209630002,0), (828678719,61336929921326,0), (836394660,86021455729327,1), (848697059,122405012772101,0), 
  (860378760,88241564995702,0), (864875999,42620074313876,0), (875116019,5797803028076,0), (887839499,26242219070126,0), (894240000,7183717675252,0), (900352260,49905251980702,0), 
  (903658799,76613222753126,0), (904203119,94347407045951,0), (910802999,9864363826376,0), (921227580,47476361166352,1), (926622299,60235367509376,1), (944578260,10173788333827,0), 
  (949585799,43857512265626,0), (950130119,61591696558451,1), (956729999,103218138715751,1), (959887260,30373143134452,1), (963363899,59252696194751,0), (972549299,27479657021876,1), 
  (973093619,45213841314701,0), (974175660,15596678181202,1), (982850760,123726918023827,1), (989933519,50018012186201,0), (995512799,11101801778126,0), (997139160,108950453070577,0), 
  (1002656999,70462428228251,1), (1004440619,104928021465326,1), (1005718799,59871415170626,1), (1009290899,26496985707251,0), (1016712000,42669070703377,0), (1019020619,12458130827201,0), 
  (1019762460,106572631124077,1), (1027404119,88550166221576,1), (1043699580,82961714194477,1), (1048666500,17772997626502,0), (1050367619,72172310977826,1), (1051645799,27115704683126,1), 
  (1055217899,119850760596626,0), (1061096760,72834249321952,1), (1073331119,55794455734076,0), (1074609299,10737849439376,0), (1081277219,7290007616951,1), (1086939000,5216641939627,1), 
  (1101144899,87095050109126,0), (1119611160,18326320721827,1), (1127204219,100643782506326,1), (1131869700,100731600478627,0), (1139184000,78154423731502,0), (1140437999,98304782142626,0), 
  (1143499799,87713769085001,0), (1150167719,84265927262576,1), (1154833200,67975889991127,1), (1170186059,19224524736476,1), (1171138500,53258350654627,1), (1183568760,108319602350077,1), 
  (1186364999,65549071655126,1), (1198877760,2409471773827,0), (1221342300,56244492938752,0), (1221841260,95763246663202,0), (1242532019,122080575258701,0), (1243103760,88787493503827,1), 
  (1244305800,23488782451252,0), (1255255499,16415505923876,0), (1257039119,50881099160951,1), (1271619119,84520693899701,0), (1280002619,34503243917201,0), (1292614200,123660597819877,0), 
  (1307967059,47066878650851,1), (1308919500,108943058483377,0), (1326916080,15266579186977,0), (1330930559,30689023407101,0), (1331883000,76187347995877,0), (1344313260,5139114314452,1), 
  (1353743399,33048127804751,0), (1359622260,25338469115077,1), (1373134799,50044702024376,1), (1376857559,124042798296476,0), (1379864160,109496381578702,0), (1394820119,78723453075326,0), 
  (1396098299,33666846780626,1), (1399670399,292417317251,0), (1403461080,116263353190102,1), (1415086200,33036465471127,0), (1425450960,74362849144702,1), (1426424580,83507642702602,1), 
  (1431819299,78251008277501,1), (1437709500,30658643524627,1), (1448693219,123572779847576,0), (1449203519,100789363441826,1), (1449388080,50751932215102,1), (1460673000,124012418414002,0), 
  (1466286300,1105713618127,1), (1477746299,45495297790001,0), (1484890499,104855924240126,1), (1492627500,99116345337127,0), (1503356760,53848068983827,0), (1504558800,114658843308127,0), 
  (1517645160,39071604030577,0), (1518094019,51655797710576,0), (1524217619,30473771595326,1), (1524959460,16494427283452,0), (1540268460,36693782084077,1), (1547181119,14095916351576,0), 
  (1560565559,119129441723351,0), (1564021019,18900087223076,1), (1564205580,13082865154477,1), (1569600299,106093362191876,1), (1575830700,55965462812377,0), (1578528119,73810096502201,1), 
  (1581602760,2955400281952,1), (1586984519,2522231979326,0), (1587169080,106436640043852,0), (1593108119,107449691240951,0), (1598454000,53587640865877,1), (1601491619,57432241258451,0), 
  (1606341899,105110690877251,0), (1615527299,73337651704376,1), (1625733299,122107265096876,1), (1625828760,89333422011952,0), (1627030800,24034710959377,0), (1629305399,88732835633501,0), 
  (1629456059,69995875992101,1), (1630408500,28691567789002,0), (1648696799,105729409853126,0), (1652268899,72354980389751,1), (1662740460,72179135112202,0), (1664101260,76777066325077,0), 
  (1685703960,39423424624702,0), (1697962500,121828704381502,1), (1698346559,20862310260851,1), (1701291719,69525857543201,0), (1709641080,15812507695102,1), (1714525499,67186857179501,0), 
  (1720926000,89072993894002,0), (1724950080,36011862495727,0), (1747218719,36770147055701,0), (1752880500,64176920817127,1), (1753308299,101180005618751,1), (1763609760,18908644463827,0), 
  (1764811800,79719418788127,0), (1768189500,84376275617752,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (126109485376875, 86695143296239, [
  (16941960,8816621850514,0), (25259159,88830994520507,0), (39905460,51399045484264,1), (47372159,39272817727382,0), (55015319,87461724943832,1), (58183920,64075332132289,1), 
  (60225120,25823941329664,0), (62868960,93981469118014,0), (62937119,44763183182957,0), (70324319,101655866155082,0), (70591619,51860253788582,1), (71356259,19473810499382,0), 
  (79010759,26570881105007,0), (86665259,33667951710632,1), (91854000,4805867077489,1), (96592500,73644852292489,0), (101804159,33692215199882,0), (106152120,110988788597164,1), 
  (108795960,53036831008639,1), (116262659,103146453178007,1), (123917159,110243523783632,1), (131560319,32322945623207,0), (137781000,89970714344989,0), (142519500,32700214183114,0), 
  (146869319,46517086834457,0), (147901259,90444516555632,0), (149590919,21016159632707,0), (150792959,79113467075882,1), (152079120,70044150487789,1), (155555759,97541587161257,0), 
  (158447459,86210537681507,1), (170694659,97565850650507,1), (170864759,111735728372507,1), (178349159,104662921256132,0), (195964920,67350903181039,0), (200462159,55104744463007,1), 
  (218928420,109933326814789,0), (223414319,117487792890707,0), (234373500,76920423341239,1), (238990619,81886321735457,0), (241891920,26406265071664,1), (243933120,114264359645914,1), 
  (246645119,88983392341082,0), (257337000,119502846974989,1), (264855420,68988688705414,0), (269352659,118978379913632,1), (275562000,93246285393739,0), (277102620,91699314643414,1), 
  (278769600,33136956989614,1), (280300500,35975785231864,1), (287818920,111571112339164,1), (288863939,74881452388982,1), (301733100,75719380623364,0), (303264000,78558208865614,0), 
  (317989919,51042227579582,1), (323029620,50754676534039,1), (324696600,118301804257114,1), (331439159,120494847991757,1), (333745920,70626474229789,0), (347660100,34774742513989,1), 
  (349191000,37613570756239,0), (361206659,78033741804257,1), (376504319,7210234249457,1), (380427959,39806614490882,1), (384158819,14307304855082,1), (384426119,90621177865457,1), 
  (392845259,65331805181882,0), (393587100,119939589781489,1), (399735119,104815319076707,1), (400499759,72428875787507,0), (425599920,114846683387914,1), (430097159,15797891878007,0), 
  (436306500,12994794699364,0), (437751659,22894962483632,1), (441045000,81833779914364,1), (445406159,29992033089257,1), (459270000,55577218333114,1), (463425419,59777083709582,0), 
  (468625619,42579469150457,0), (471079919,66874154315207,0), (471526920,73902045278539,1), (472281959,124971461758382,0), (476280119,49676539756082,0), (485441100,38050313562739,1), 
  (505197000,14632580223739,0), (514296659,93865668539882,0), (518498939,35574599803982,0), (521672400,21162925044739,0), (521951159,100962739145507,1), (522138960,62863544154889,1), 
  (528680520,11738985820039,0), (529605659,108059809751132,0), (529701120,55668033107164,1), (537248819,30139231590707,0), (539970419,4638304388957,1), (542862119,119416740286082,0), 
  (544635900,63745348678489,1), (545170619,113550175206707,0), (547624919,11735374994582,0), (548826959,69832682437757,1), (556481459,76929753043382,1), (567599400,106327772312239,1), 
  (575628120,14723394997789,1), (587389439,99448235254607,1), (595043939,106545305860232,1), (597051000,58852789381864,1), (598496159,45823959824882,1), (598591620,57305818631539,1), 
  (606150659,52921030430507,1), (610352939,120739447071482,1), (613992960,107083753313014,1), (621448319,108207008252582,0), (621555120,99888242265289,1), (630134759,33122023202507,1), 
  (631824419,89803151656457,1), (633026459,21790973722757,1), (636489900,107965557836614,1), (643498020,98541618611914,1), (644518620,16361180522164,1), (646185600,83908308245239,1), 
  (666461520,15014556868789,1), (671588939,51406526539607,0), (682416900,67020919727239,1), (689425020,57596980502539,0), (692112600,42963670135864,0), (697993319,53068228931957,1), 
  (700714919,27567301730207,0), (701916959,85664609173382,1), (703606619,16236252250457,1), (705846960,25194477094264,1), (705915119,10369687171082,0), (712388520,100179404136289,1), 
  (736372620,60581389680289,1), (763442939,10461888430232,1), (771097439,17558959035857,0), (772497119,80109887701082,0), (774270900,111241128885364,0), (778461959,30525829852757,1), 
  (780151619,87206958306707,0), (781279020,101817189660664,1), (784914419,105635078392082,1), (786116459,37622900458382,0), (797234400,27714067142239,1), (804242520,18290127917539,1), 
  (818020620,43839582097789,1), (827206020,60872551551289,1), (828226620,104801598838414,0), (832333439,74335523880857,0), (839987939,81432594486482,1), (849042119,24971108380457,1), 
  (854388000,91660493060614,1), (856696619,32068178986082,0), (864351119,39165249591707,0), (869113919,57593369677082,0), (870315959,115690677120257,0), (886911120,45477367622164,1), 
  (908878439,19196744560232,1), (912518460,30107833667389,1), (916532939,26293815165857,0), (924187439,33390885771482,0), (930796920,42784120315414,1), (939206459,53454827194007,0), 
  (940896119,110135955647957,0), (942023520,21565698966289,1), (945658919,2454590356457,0), (946242000,9771216841864,1), (955801620,47115153146539,0), (958445460,115272680934889,1), 
  (1009786619,47900105721707,1), (1025095619,62094246932957,1), (1047655620,91335362304664,0), (1056321000,27734864418739,0), (1061059500,96573849633739,0), (1069622939,42125741901482,0), 
  (1077277439,49222812507107,0), (1084023000,13046787890614,0), (1099950959,76383824535257,1), (1101640619,6955467612332,0), (1106986500,55629211524364,1), (1109295119,14052538217957,0), 
  (1114504920,5115053254789,0), (1119189960,35021190240514,0), (1125211500,29372649943114,1), (1137468420,47697476888539,0), (1150470659,123224490532382,0), (1194102000,31010435467489,1), 
  (1197309600,97010592440239,0), (1221804000,16322358939364,1), (1227015659,68085711211757,0), (1229322420,91917686046664,1), (1234670159,75182781817382,1), (1240029000,116175282734989,1), 
  (1254730619,22787394347957,0), (1262385119,29884464953582,0), (1262992500,32648220991864,0), (1275249420,50973047937289,1), (1287496620,73683673875289,0), (1289163600,15121316221489,1), 
  (1296076259,20019739007507,0), (1303560659,12946931891132,0), (1308919500,117813068259364,1), (1312127100,57703739855239,1), (1321176420,10028409827914,1), (1331275619,93758100404207,1), 
  (1333423620,32739035765914,0), (1359585000,19597929988114,0), (1372621259,90990445063757,1), (1379350620,117903883033414,1), (1395414659,98111779158632,1), (1401293520,116557259380039,1), 
  (1402314120,34376821290289,1), (1405512000,104762777255614,0), (1440212400,85036560495364,0), (1447220520,75612621270664,0), (1448241120,119541668557789,0), (1449166259,35851665743132,0), 
  (1456650659,28778858626757,0), (1460998620,101162075450914,1), (1464305159,35875929232382,0), (1486605960,85792541496139,0), (1492020119,116687097745457,1), (1494168120,78597030448414,1), 
  (1506925620,60217437341539,1), (1516111020,77250406795039,0), (1532066400,3147284276614,0), (1532601119,20196400317332,1), (1539074520,119832830428789,1), (1548504659,113943705894257,1), 
  (1552852620,19272799232164,1), (1578459960,3903265277389,1), (1598779620,104437646499664,0), (1601491619,84070035767957,0), (1602256259,51683592478757,1), (1609910759,58780663084382,1), 
  (1617395159,51707855968007,0), (1621743120,20910584756539,1), (1624386960,89068112544889,0), (1625049659,58804926573632,1), (1630928520,37943554210039,0), (1631949120,81872601497164,0), 
  (1647350460,5541050801764,1), (1654817159,16343820386132,0), (1670313960,48123474435514,0), (1678036619,28931256447332,0), (1678801259,122654298535007,0), (1688592420,60799761083539,1), 
  (1690633620,22548370280914,0), (1692810900,49005278959114,1), (1713597120,65130793914664,1), (1716903659,17860288464257,1), (1731362159,87314526442382,1), (1735564439,29023457706482,0), 
  (1738737900,8060640849739,0), (1754314319,23588089493207,1), (1759524120,24186155805289,0), (1762167960,92343683593639,1), (1762236119,106999033109207,1), (1763000759,74612589820007,1), 
  (1765892459,63281540340257,0), (1768189500,86695143296239,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (126109485376875, 122771931047567, [
  (6303539,115152312996121,1), (14094119,88683272573296,0), (16159500,70605429160067,1), (19571339,122940893045371,0), (29267039,31625251252996,1), (30618000,110215575360692,0), 
  (35482979,115374497233396,1), (42534839,39413831302246,1), (45927000,40882654828817,1), (46777500,58049073473192,0), (58490219,95343600372421,0), (62086500,114825638318192,0), 
  (75194039,116790098520496,0), (77395500,45492717786317,1), (87067019,5410977467296,0), (91854000,85102863986942,1), (106191000,122260664666942,1), (108013500,32936362099442,0), 
  (121500000,52927744135067,1), (127336979,33485221014646,0), (132994019,90575824734796,0), (134388839,83634040460371,0), (136809000,109704308980067,0), (144084539,118427884044871,1), 
  (163741500,106833129418817,1), (167427000,97147953293192,1), (172530000,74036979782567,1), (180315839,42689402350996,0), (190011539,77483245935496,0), (192563039,40178131213621,0), 
  (194359500,94276773731942,0), (203148000,61480624095692,0), (209668500,24943853200067,0), (215622000,18999298333817,1), (219234719,15092109678046,0), (226242839,1744764241621,1), 
  (230931000,75775863178817,0), (235938539,36538607826121,0), (238490039,125342978481121,0), (246645119,39497713650796,1), (249075000,105700833253817,0), (261549000,63219507491942,1), 
  (265161719,100256956945546,0), (270904500,125940627203192,1), (284417039,84398340371746,0), (292167000,50663151805067,0), (307380539,871278628621,0), (316831500,44051350984442,1), 
  (327792539,80758816984246,1), (334008479,38398577587771,0), (336676500,108309158348192,1), (338499119,83717922808921,1), (343197000,71772387452567,0), (351985500,38976237816317,1), 
  (352107000,41428583336942,1), (353307539,86036125896121,1), (379935479,123563424855271,1), (384426119,42773284699546,1), (389124000,115992596610692,1), (398034000,85648792495067,1), 
  (399234539,45091487786746,0), (413343000,16315871963192,1), (414193500,33482290607567,1), (427437119,98509985719546,0), (429502500,90258855452567,0), (435051000,34103320391942,1), 
  (442989000,110250237488192,0), (485230500,38046137395067,0), (509328000,62026552603817,0), (519291119,16620709500796,1), (522207119,46048855748296,0), (524637000,118803117448817,0), 
  (531157500,82266346553192,0), (537015539,48367058835496,1), (540679979,43311934160896,1), (555255000,106246761761942,1), (561775500,69709990866317,1), (570564000,36913841230067,1), 
  (577084500,377070334442,1), (593658839,52516115497246,1), (607702500,113930200024442,1), (612539939,53899134384496,1), (634108619,103423342292671,0), (638320500,101373844337567,1), 
  (642856500,108855086856317,0), (657072119,19896280549546,0), (659137500,59140930489442,1), (673474500,96298731169442,0), (679995000,59761960273817,0), (680035619,62478704183296,1), 
  (682951619,91906850430796,1), (684118019,103678108929796,1), (697855500,41928295675067,1), (705064500,103361139647567,0), (705915119,8379788687671,1), (707081519,20151047186671,0), 
  (713164500,98704860520067,1), (720373500,34028219115692,1), (727357439,14592281799496,1), (730045019,62733470820421,0), (731439839,55791686545996,0), (734832000,73638365316317,1), 
  (735682500,90804783960692,1), (741231000,34649248900067,1), (750320939,57174705433246,0), (751842119,93544635955171,1), (770358719,28194393873046,0), (773284439,99757129066996,0), 
  (794853119,23171851598296,1), (796247939,16230067323871,1), (798935519,64371256344796,0), (810405000,85683454622567,1), (822028500,26035710216317,1), (825714000,16350534090692,0), 
  (830817000,119349045956942,1), (837337500,82812275061317,1), (843696119,11655359736421,0), (844862519,23426618235421,1), (846126000,50016125425067,0), (852646500,13479354529442,0), 
  (862212719,72414603031171,0), (865138439,17867852848246,0), (869220839,59067257594746,0), (883264500,922998842567,1), (885176219,114997026664921,0), (888101939,60450276481996,0), 
  (892184339,101649681228496,1), (898573500,57699563687567,1), (901880039,10334039436121,1), (908095979,94083285416521,1), (911065439,103032700115746,0), (913882500,114476128532567,0), 
  (915147839,18122619485371,1), (932634119,26447422647046,0), (933727500,52624450519442,1), (936716519,67646827393546,1), (938111339,60705043119121,0), (944500500,101919772845692,1), 
  (950358539,58193771981746,0), (959680019,110229251027296,0), (959809500,32586852313817,0), (961074839,103287466752871,0), (964345500,40068094832567,1), (964467000,42520440353192,1), 
  (970770539,11971824960496,1), (978561119,111612269914546,1), (979654500,96844659677567,1), (996285539,17249133872371,0), (999949979,12194009197771,1), (1007001839,62342828643496,0), 
  (1010272500,84288303990692,0), (1010394000,86740649511317,0), (1025703000,17407728979442,1), (1025882939,63725847530746,1), (1032102000,104528097940067,1), (1034653500,29917868496317,1), 
  (1039661039,13609610484871,0), (1045876979,97358856465271,0), (1047411000,35195177408192,1), (1049962500,86694433341317,1), (1065271500,17361512809442,0), (1068840479,13831794722146,0), 
  (1072480500,78794356781942,0), (1091803979,56414218355896,1), (1098855839,106563037801621,1), (1131515039,57829819642996,0), (1144782839,65618399692246,1), (1152306000,50562053933192,1), 
  (1167615000,107338618778192,0), (1182924000,38005698246317,1), (1183657979,100634427514021,1), (1189444500,1468927350692,0), (1202957039,22162490445496,1), (1206621479,17107365770896,0), 
  (1213542000,25449342559442,0), (1229584979,59689789404646,0), (1248884039,107327337712996,1), (1252548479,102272213038396,1), (1271847539,23800275969871,1), (1277329500,51835887118817,1), 
  (1288953000,118297628089442,0), (1292638500,108612451963817,0), (1294811039,66382699603621,1), (1298475479,61327574929021,0), (1302115500,47676431818817,1), (1302966119,106646920150171,0), 
  (1304262000,48964707557567,1), (1316452500,84834232498817,1), (1317774539,108965123237371,0), (1319571000,105741272402567,0), (1331761500,15501311966942,1), (1331883000,17953657487567,0), 
  (1334880000,36408351870692,1), (1338282000,105074026448192,1), (1347192000,74730222332567,0), (1365498000,23851996183817,1), (1368900000,92517670761317,0), (1371451500,17907441317567,0), 
  (1371856619,108284705674546,0), (1377810000,62173866645692,0), (1384209000,23184750229442,0), (1386760500,74684006162567,1), (1399518000,79961315074442,1), (1402069500,5351085630692,1), 
  (1409628539,27075847018621,0), (1437831119,80494344951421,0), (1440747119,109922491198921,1), (1462860000,13282935806942,0), (1473795000,107884547286317,0), (1483758119,39549706842046,0), 
  (1485152939,32607922567621,1), (1486674119,68977853089546,1), (1493478000,726580120067,1), (1501482539,71296056176746,1), (1509637619,111560276723296,1), (1510933500,58791420703817,1), 
  (1519722000,25995271067567,1), (1524096000,114279709810067,1), (1531079939,117772769835121,1), (1535031000,82771835912567,0), (1541551500,46235065016942,0), (1544858039,67656532789246,1), 
  (1555564619,70615638613921,0), (1575612119,83769916000171,1), (1583509500,52381815626942,0), (1587478500,90455274175067,0), (1590785039,26711894679871,0), (1598575619,242854257046,0), 
  (1599970439,119410555359496,1), (1602658019,41442259003546,1), (1604052839,34500474729121,1), (1607323500,28603596161942,0), (1614127500,39825459940067,1), (1620008219,90430243799296,1), 
  (1621539119,42825277890796,0), (1622933939,35883493616371,0), (1629153000,48843390111317,1), (1636712039,111876741947371,1), (1642971719,6903182056171,1), (1644462000,105619954956317,1), 
  (1644502619,85407701524546,0), (1659771000,36287034424442,0), (1662322500,87786290357567,0), (1665935219,49485605689921,1), (1677631500,18453369825692,0), (1682639039,70932103837996,0), 
  (1686987000,81174489536942,1), (1688898719,92068029323671,0), (1690389000,23730678737567,0), (1690429619,44463063415171,1), (1692940500,75229934670692,0), (1694512019,85662468161671,0), 
  (1705602539,113514527471746,1), (1705698000,80507243582567,0), (1711818479,71154288075271,1), (1714787939,80103702774496,1), (1734825719,51123391214296,0), (1738867500,119450143828817,0), 
  (1768189500,122771931047567,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (238206805711875, 223423551827183, [
  (743760,67834170930233,1), (1630800,57986609156183,0), (2862119,61219841157829,1), (3105000,45680976191558,1), (7169760,215753837199608,0), (7603200,173045423151308,1), 
  (8208000,58055355709058,0), (10003799,153163008674029,1), (10135800,78610575018683,0), (10206000,9965505150308,0), (11907119,125121398877829,0), (18711000,30589471012808,1), 
  (19872119,81843807020329,0), (20737080,2682953649083,1), (20777760,10545376867733,1), (22113119,137495778395329,1), (23196960,26998718522483,1), (28034399,32100329061154,1), 
  (28714799,175849371122779,1), (29282760,31169342730233,0), (29716200,226667734393808,0), (31555559,38839891916179,0), (32248800,132232886261183,0), (34345080,35681299029083,1), 
  (36200160,174987131344733,0), (36882119,102467772882829,1), (38583119,104530169469079,1), (40243799,57490722589654,0), (44933519,96349329676954,1), (45309960,80621029764983,1), 
  (48565559,59463857778679,0), (51355080,76929230754083,1), (53814960,101244995627483,1), (55175760,199827552450233,0), (61715160,236859028932233,1), (63755399,75410657372404,1), 
  (65575559,80087823641179,0), (66818160,11026602737858,1), (69276719,25288309521829,1), (72603119,145778101194079,0), (75927960,154867306869983,0), (75964799,100801050900904,1), 
  (77438999,213751637274529,1), (79650000,231296668954058,0), (80426160,44024948117858,1), (81445799,1576859584654,0), (81648000,183206818395308,0), (84286559,102774186089929,0), 
  (84432960,175491272732483,1), (86286719,45912275384329,0), (88155000,13713829104683,1), (88931160,64648913980358,0), (90860519,152034037505704,0), (90971399,108409002752404,1), 
  (92653200,141078276064433,0), (92672399,110471399338654,1), (92974799,121425016763404,0), (93258000,26088208622183,0), (94298760,56490989705858,0), (95185800,46643427931808,0), 
  (97436160,85272879842858,0), (98658000,224454750120308,1), (100724760,204410655975233,0), (101158200,161702241926933,1), (101296559,123398151952429,1), (101763000,46712174484683,1), 
  (104654999,8543176942654,0), (105787080,208922612274083,1), (105827760,216785035492733,0), (106261200,174076621444433,0), (106355999,10605573528904,0), (108661799,34575204964654,1), 
  (108793800,79641773311808,0), (109682399,131095365201154,1), (110268000,67336140347183,1), (112266000,19246289788433,1), (114292080,229546578136583,0), (117298800,100265739174308,1), 
  (119395080,3714151942208,1), (122007719,89222603695579,1), (122401800,112640118691808,1), (122797080,11963738287208,0), (123365999,31229539391404,0), (124880519,193281969230704,0), 
  (125803800,120889705036808,1), (129276119,29219957617204,0), (130359960,48653882678108,0), (133003080,36712497322208,1), (136445760,52824506885858,1), (138864960,69277848540608,0), 
  (139482119,41594337134704,1), (140375999,51853505253904,1), (140718719,111908966144329,0), (143591519,215968331679454,0), (144045119,232398757816579,0), (145705799,185359310937154,0), 
  (146286119,49843923479704,0), (147223559,179082859781179,0), (147369960,89901814403108,0), (147406799,187421707523404,1), (155609399,186780073029904,1), (157235760,209108337088358,0), 
  (161392799,98509499138404,1), (162413399,195029659374904,1), (164416799,208045673385904,0), (164700000,199329521867183,1), (165476160,12057801030983,0), (165740760,229732302950858,1), 
  (167934719,144907311524329,0), (169292999,86914247220154,0), (170843760,3899876756483,0), (179312519,21071854278829,1), (179766119,37502280415954,1), (181124399,217716021823654,1), 
  (181426799,228669639248404,1), (183127799,230732035834654,0), (183708000,192487603033433,0), (186208200,129735094840058,1), (186645719,167593673973079,1), (188811000,204861982550933,1), 
  (189972119,49876659933454,0), (191330399,230090401341154,0), (192956760,57522187998983,0), (193150559,234767567609929,1), (194807999,117850196013904,1), (195318000,35368993260308,0), 
  (196322519,41695820141329,0), (197113799,141819827449654,0), (199382760,205441854268358,1), (199954559,4810348243054,0), (200137799,13149195985279,0), (200421000,47743372777808,0), 
  (204445080,209953810567208,0), (204485760,217816233785858,0), (206982119,70500625795954,1), (208321200,183357406082558,0), (208340399,12507561491779,1), (209223119,126152597170954,1), 
  (210343799,25523575502779,1), (211817999,138474161876404,0), (212950080,230577776429708,0), (214123799,162443793312154,0), (216826200,203981371945058,0), (217431000,88991304502808,1), 
  (218665559,27496710691804,1), (219429000,40901453944058,0), (221455080,12994936580333,0), (221495760,20857359798983,1), (222023999,150848541393904,1), (225693119,93186988244704,0), 
  (226558080,25369316097833,1), (229960080,33618902442833,0), (232043519,85006148452579,0), (232419960,57934667316233,1), (232834799,185130155760904,1), (235063080,45993281960333,1), 
  (235675559,48120676554304,0), (237522960,70309046833733,0), (239376719,231527968146829,0), (244404119,115873350693454,1), (244944119,169462925482204,1), (245423160,205923080138483,0), 
  (246064799,68833903814029,1), (246645119,171525322068454,0), (249844799,205754121623404,0), (251545799,207816518209654,1), (254532960,111556978558733,1), (256386719,13945128297454,1), 
  (257744999,194158869705154,1), (259031160,714619806608,1), (259635960,123931358076233,1), (261414119,136497316555954,1), (261954119,190086891344704,1), (263655119,192149287930954,0), 
  (264592559,83181418520554,0), (265681080,120239559065333,1), (267764519,128316476763829,1), (269501760,4931075049608,0), (271863000,220984686022808,1), (272639160,33712965186608,0), 
  (274754999,214782835567654,0), (275097719,36631490746204,0), (277970519,140690856281329,0), (278006760,25555040912108,0), (279782399,99128218114279,0), (282366000,193518801326558,1), 
  (287398800,36331445000558,0), (288873000,24025812035933,1), (289649160,74960896911608,0), (292937760,194098673043983,1), (297135119,179807644867204,0), (298040760,206473052561483,0), 
  (298795799,132768197987779,0), (299376119,235459616242204,1), (302481000,57024157415933,1), (304276799,33544006671529,1), (304479000,8934306857183,0), (306545760,227097018423983,0), 
  (306979200,184388604375683,0), (310475999,19886358167029,1), (311608080,231608974722833,0), (311648760,1264592229608,1), (312176999,21948754753279,0), (313691519,184001184592579,1), 
  (314145119,200431610729704,0), (314482799,45918386189029,0), (315503399,142438546425529,0), (318016800,110577722105558,0), (320153760,21888558092108,1), (321286799,54167972534029,0), 
  (321489000,50182238582183,1), (323119800,122952101623058,0), (324351119,212805990247204,1), (327828719,100565784919954,1), (328658760,42512523954608,1), (331492799,66542352051529,0), 
  (333396119,38500742255329,0), (334516799,176078526299029,0), (336034559,169802075143054,0), (340943760,178172388294608,1), (344081160,206954278431608,1), (346196999,63196686478279,0), 
  (347711519,225249116317579,0), (348087960,100213797334358,0), (349448760,198796354157108,0), (350203799,89228714500279,1), (353227799,198764888747779,1), (357007799,97478300845279,1), 
  (357689160,1745818099733,0), (357953760,219420320019608,1), (360072119,17909512846579,1), (361091160,9995404444733,1), (363206999,83820652340779,0), (363549719,143876113231204,1), 
  (366194160,22369783962233,0), (367416000,161551654239683,1), (368234399,206372840599279,1), (369117119,81811070566579,1), (370054559,211050006868054,1), (370200960,153836108576858,1), 
  (370237799,219388854610279,0), (371561760,14211859687733,1), (371755559,213112403454304,1), (373923000,230265470660933,0), (374699160,42993749824733,1), (376664760,26586239205233,1), 
  (378421200,119423111908808,1), (379323119,94185450084079,1), (380066760,34835825550233,1), (382428000,12682630811558,1), (384426000,202799585964683,0), (385169760,47210205067733,0), 
  (385244399,226996806461779,1), (387064559,231673972730554,0), (387247799,1806014760904,1), (388765559,233736369316804,1), (391595760,195129871337108,0), (392029200,152421457288808,1), 
  (392123999,118881394307029,1), (392931000,223423551827183,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (2143861251406875, 263156538579281, [
  (3680640,54174874588181,1), (46024200,586451934878156,1), (61236000,77540845816781,0), (91854000,2128594250842406,0), (95534640,1919612586851306,0), (100213319,1760451169356553,0), 
  (107260200,400836242115656,1), (161449319,1667643322975303,0), (178277879,1019624566264978,0), (183708000,1850170711698656,0), (239513879,926816719883728,1), (246645119,337279673610553,1), 
  (300749879,834008873502478,1), (345316079,28024287595978,1), (365131800,1143711492482906,1), (369117119,151663980848053,1), (398652840,1429587157958306,1), (426367800,958095799720406,0), 
  (426708000,433009628861156,1), (429270840,1336779311577056,1), (430353119,58856134466803,1), (438530879,1697121844848103,1), (457326000,340201782479906,0), (459888840,1243971465195806,0), 
  (462610440,1331004601135556,1), (482607720,1010857796958356,0), (482938319,108471503770303,1), (483097079,891137258941603,0), (499766879,1604313998466853,1), (507516840,623190092734556,0), 
  (513225720,918049950577106,1), (521124840,1058355772433306,1), (529024079,1893461999859103,1), (538134840,530382246353306,1), (544174319,15663657389053,0), (554464440,1052581061991806,0), 
  (568134119,921969105812428,0), (568752840,437574399972056,1), (578476199,1373180230952203,1), (585422640,434687044751306,1), (614061119,1924293846729928,1), (616040640,341879198370056,1), 
  (622238879,1418698305704353,1), (623939879,1535223712827478,1), (627766200,966964105041281,1), (646318440,774157522848056,1), (658384200,874156258660031,1), (660606840,159150860828306,0), 
  (677276640,156263505607556,0), (689002200,781348412278781,0), (700948199,1187564538189703,1), (704214000,272437323217406,0), (712233119,380295373838053,0), (713072279,2067115792421353,1), 
  (738512640,2114509064251931,0), (744710879,1233082612941853,1), (746411879,1349608020064978,1), (750238200,595732719516281,1), (751842119,643545566668678,1), (762184199,1094756691808453,0), 
  (773469119,287487527456803,0), (796068000,2137875035480531,1), (807647879,1256800173683728,1), (813078119,550737720287428,0), (823420199,1001948845427203,0), (826686000,2045067189099281,1), 
  (895941119,101871834694303,1), (896780279,1788692253277603,0), (945892199,816333152664703,0), (946873800,1524223662646031,1), (957177119,9063988313053,0), (972495720,1669793506265231,0), 
  (1001062919,442785990401428,1), (1008109800,1338607969883531,1), (1033722119,964984806039928,0), (1038727800,1245800123502281,0), (1064349720,1391369967121481,1), (1069686000,627906106261781,0), 
  (1080488279,1510268714133853,1), (1094967720,1298562120740231,0), (1099963800,1060184430739781,0), (1100304000,535098259880531,1), (1123534919,257170297638928,0), (1125585720,1205754274358981,1), 
  (1130922000,442290413499281,1), (1136206440,1433093232154931,1), (1150494840,818086570135181,1), (1157033279,322328280453853,0), (1181112840,725278723753931,0), (1192158000,256674720736781,1), 
  (1217430119,686561266896178,0), (1242348840,539663030991431,1), (1258678440,1061861846629931,0), (1259018640,536775675770681,1), (1267381199,1401022584866578,1), (1278666119,593753420514928,1), 
  (1279505279,136712587691353,0), (1289636640,443967829389431,1), (1301362200,1069052736060656,0), (1303584840,354047338228931,0), (1324933319,2048155493138428,1), (1332501840,742809094737056,0), 
  (1340741279,43904741310103,1), (1350872640,258352136626931,1), (1363119840,650001248355806,1), (1381490640,165544290245681,0), (1393737840,557193401974556,0), (1401977279,2094958146335728,0), 
  (1424355840,464385555593306,0), (1445023919,841859729840803,0), (1447405319,1862539800375928,1), (1469664000,96102415093031,0), (1485591840,278769862830806,1), (1506259919,749051883459553,0), 
  (1508800079,408536457759103,0), (1525469879,1121713197284353,0), (1570036079,315728611377853,0), (1586705879,1028905350903103,1), (1588406879,1145430758026228,1), (1646422319,488983673933428,0), 
  (1647941879,936097504521853,1), (1649642879,1052622911644978,1), (1655073119,346560458248678,0), (1692508079,130112918615353,1), (1710878879,959815065263728,1), (1712323800,1347888754521656,1), 
  (1712664000,822802583662406,0), (1742941800,1255080908140406,0), (1769053079,1086033736342228,0), (1772114879,867007218882478,1), (1799181720,1307842905378356,1), (1804518000,544379044518656,1), 
  (1814980079,2088358477259728,1), (1835136000,451571198137406,0), (1838781119,68136919104928,1), (1840420440,1442374016793056,0), (1840760640,917287845933806,0), (1871038440,1349566170411806,1), 
  (1891525079,900418043579728,0), (1894586879,681391526119978,1), (1900017119,2119190324130553,1), (1909895879,1730120190228103,1), (1928934000,847845970781156,1), (1998189119,575191851238678,0), 
  (2020788000,569422431637406,0), (2036194200,985525674317531,0), (2037798119,838442044069303,0), (2051406000,476614585256156,0), (2059425119,482384004857428,1), (2060264279,25343172033853,0), 
  (2066812200,892717827936281,0), (2075233079,621994504435978,1), (2093603879,1451696651084353,0), (2099034119,745634197688053,1), (2114961840,38500660532681,0), (2128569840,473666340231431,1), 
  (2145579840,2089554065558306,0), (2164546919,823298160564553,1), (2170612199,1104037476446578,1), (2185921199,8904889147828,1), (2216075879,1266080958321853,0), (2221506119,560018504925553,1), 
  (2225782919,730490314183303,0), (2231848199,1011229630065328,0), (2258451720,2059586461066481,0), (2287018919,637682467802053,0), (2294065800,1728400924684781,1), (2305208279,1797973037915728,0), 
  (2320517279,702840450616978,1), (2367464879,917535935245603,1), (2381753279,610032604235728,0), (2409490919,452066775039553,1), (2428700879,824728088864353,1), (2442989279,517224757854478,1), 
  (2452780440,1730078340574931,1), (2483738640,1112184323334431,1), (2488417319,284806411894678,0), (2514016440,1544462647812431,0), (2544634440,1451654801431181,0), (2544974640,926568630571931,1), 
  (2565461279,331609065091978,0), (2575252440,1358846955049931,0), (2579940720,1085104074063356,0), (2610889319,99190719132178,1), (2618457840,1132602049538306,0), (2626697279,238801218710728,1), 
  (2636828640,648145091428181,1), (2641176720,899488381300856,0), (2646513000,136024520441156,1), (2663766000,764318909038031,0), (2672125319,6382872750928,1), (2679693840,946986356775806,1), 
  (2688953879,1502225367447478,0), (2694384000,671511062656781,0), (2702412720,713872688538356,1), (2707749000,2094270079085531,0), (2710311840,854178510394556,1), (2750189879,1409417521066228,1), 
  (2755620000,485895369894281,0), (2788557840,140589291552056,0), (2794597319,1964628431395303,1), (2799603000,1815846539941781,1), (2811425879,1316609674684978,1), (2819175840,47781445170806,0), 
  (2828899199,1178283753551578,0), (2849793840,2098834850196431,0), (2855992079,510625088778478,1), (2901420119,278206742818678,1), (2917228079,417817242397228,0), (2951371199,992668060789078,1), 
  (2970043200,298747611096281,0), (2995133879,1038186135541228,0), (3000661200,205939764715031,0), (3023892119,92591050056178,1), (3034522440,2110590510738056,0), (3039700079,232201549634728,0), 
  (3065140440,2017782664356806,1), (3073843199,807052368026578,1), (3095758440,1924974817975556,1), (3100936079,139393703253478,0), (3150388199,1762973185753453,1), (3156994440,1739359125213056,0), 
  (3180542879,876288003520603,1), (3185973119,170225550124303,0), (3187612440,1646551278831806,0), (3207600119,1958028762319303,0), (3222918720,1280000551463981,1), (3257087879,1832208821247478,1), 
  (3261435840,1327498526938931,1), (3284145119,770088328639303,1), (3284154720,1094384858701481,0), (3289150800,856007168701031,1), (3312721919,155081666619553,0), (3314772720,1001577012320231,0), 
  (3318323879,1739400974866228,1), (3319768800,763199322319781,0), (3320109000,238113151460531,0), (3334096199,1484549646609703,1), (3345381119,677280482258053,0), (3345390720,908769165938981,0), 
  (3350727000,145305305079281,0), (3353289840,1049074987795181,1), (3373957919,62273820238303,1), (3379559879,1646593128484978,0), (3395332199,1391741800228453,1), (3406617119,584472635876803,1), 
  (3406626720,723153473176481,0), (3411963000,2103550863723656,1), (3414525840,863459295032681,1), (3442581000,2010743017342406,1), (3456568199,1298933953847203,0), (3462153840,242677922571431,0), 
  (3468692279,34623956671978,1), (3492771840,149870076190181,0), (3502031879,1460977435722478,1), (3511738919,925386791583928,0), (3523389840,57062229808931,0), (3529089119,398856943114303,0), 
  (3529928279,2085677361697603,1), (3536379000,263156538579281,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (2143861251406875, 1, [
  (246645119,221402975331038,1), (248958479,957596060758838,1), (250461839,1526096661852263,1), (252503039,662364971530763,0), (254907119,1931866315541663,0), (255905039,1366673405735138,1), 
  (283121039,569557125149513,1), (286523039,1273865559353888,0), (307881119,35787282568538,1), (310194479,771980367996338,1), (316143119,1746250622779163,1), (317141039,1181057712972638,0), 
  (338499119,2086840687594163,1), (341635439,1535583686149013,0), (342315839,1247673122708513,0), (342678719,1237044905634038,0), (347441519,1365532212957413,1), (347759039,1088249866591388,0), 
  (371430479,586364675233838,1), (373296719,1144237059252788,0), (378059519,1272724366576163,1), (407997119,1467827083635413,0), (408995039,902634173828888,1), (430353119,1808417148450413,0), 
  (433489439,1257160147005263,1), (434169839,969249583564763,1), (891936479,1152492538159463,0), (923377439,1916095856312138,1), (924057839,1628185292871638,1), (926099039,764453602550138,0), 
  (928503119,2033954946561038,0), (950859119,230683759969163,0), (953172479,966876845396963,0), (953995439,1823288009930888,0), (955038719,1524749229415913,0), (956717039,671645756168888,1), 
  (959121119,1941147100179788,1), (959801519,1653236536739288,0), (983790479,874068999015713,0), (987335039,578837909787638,1), (1014408479,781261152634463,1), (1015231439,1637672317168388,1), 
  (1016274719,1339133536653413,1), (1020357119,1755531407417288,1), (1021037519,1467620843976788,1), (1042713119,2096121472232288,1), (1046529839,1256953907346638,0), (1050975119,1662723561036038,1), 
  (1051973039,1097530651229513,0), (1073331119,2003313625851038,1), (1075644479,595645459871963,0), (1076467439,1452056624405888,1), (1536780719,1905261399579038,1), (1541543519,2033748706902413,1), 
  (1541861039,1756466360536388,1), (1567398719,1812453553197788,1), (1571481119,84990172554788,0), (1596973439,2018184487331513,1), (1598016719,1719645706816538,1), (1599695039,866542233569513,1), 
  (1602099119,2136043577580413,0), (1602779519,1848133014139913,1), (1603097039,1570850667773888,1), (1627591439,1925376640950263,0), (1628271839,1637466077509763,0), (1630313039,773734387188263,1), 
  (1633397519,1755325167758663,1), (1633715039,1478042821392638,1), (1658889839,1544658231128513,1), (1659252719,1534030014054038,0), (1660931039,680926540807013,1), (1688004479,883349783653838,0), 
  (1688827439,1739760948187763,1), (1694633519,1569709474996163,1), (1716309119,54348851844788,1), (1718622479,790541937272588,1), (1719445439,1646953101806513,1), (2175579119,806092407532913,0), 
  (2177892479,1542285492960713,1), (2178715439,254835406087763,0), (2181437039,1247054403732638,1), (2184839039,1951362837937013,1), (2210376719,2007350030598413,1), (2212055039,1154246557351388,1), 
  (2214459119,279886649955413,0), (2240631839,1925170401291638,1), (2242673039,1061438710970138,1), (2245077119,187078803574163,1), (2267433119,527668868389163,0), (2269746479,1263861953816963,0), 
  (2275695119,94270957192913,1), (2276693039,1672939298793263,0), (2298051119,434861022007913,0), (2300364479,1171054107435713,0), (2301867839,1739554708529138,0), (2306993519,1857413798778038,1), 
  (2330982479,1078246261054463,1), (2332485839,1646746862147888,0), (2334527039,783015171826388,1), (2336931119,2052516515837288,1), (2337611519,1764605952396788,0), (2337929039,1487323606030763,0), 
  (2363103839,1553939015766638,0), (2821693439,449731883488388,1), (2822373839,161821320047888,0), (2824415039,1441950881133263,1), (2852991839,69013473666638,0), (2855033039,1349143034752013,1), 
  (2857437119,474783127356038,0), (2858435039,2053451468956388,0), (2882929439,264116190725888,1), (2883609839,2120066878692263,0), (2888735519,94064717534288,1), (2889053039,1960643622575138,0), 
  (2910411119,722565345789788,1), (2916269039,1163527341989513,1), (2919671039,1867835776193888,1), (2941029119,629757499408538,1), (2944845839,1934451185929763,0), (2945208719,1923822968855288,1), 
  (2949291119,196359588212288,0), (2974783439,2129553902989013,1), (2975463839,1841643339548513,1), (2975826719,1831015122474038,1), (2977505039,977911649227013,1), (2979909119,103551741831038,1), 
  (2980907039,1682220083431388,1), (3002265119,444141806646038,0), (3004578479,1180334892073838,1), (3463848479,1932078447761963,0), (3536379000,1,1)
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

private def list22_0 : List ℕ := [76125, 76839, 77303, 77933, 78675, 78983, 87383, 88433, 95025, 95739, 97575, 97883, 104475, 105443, 105653, 105765, 107235, 107333, 114639, 115215, 116685, 125925, 126233, 132825, 133793, 134003, 275289, 284993, 285203, 285833, 286575, 293475, 294189, 294443, 294765, 295283, 296025, 296235, 303639, 304733]
private lemma col22_ok_0 : checkRows22 orbitTable list22_0 [
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(7,0,23),(18,0,194),(8,0,60),(16,0,124),(19,0,37),(13,0,68),(3,0,100),(4,0,106),(9,0,92),(10,0,117),(20,0,43),(21,0,40),(11,0,66),(12,0,73),(17,0,50),(22,0,164),(23,0,12),(24,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(7,32,96),(18,176,155),(8,11,74),(16,36,153),(19,130,172),(14,0,23),(3,61,34),(4,27,1),(9,206,56),(10,182,32),(20,90,135),(21,208,255),(11,102,172),(12,132,198),(17,129,190),(22,82,243),(23,183,205),(24,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,4,49),(18,5,206),(8,126,191),(16,136,234),(19,106,145),(15,0,91),(5,0,103),(6,0,101),(9,146,3),(10,110,208),(20,246,33),(21,53,80),(11,253,71),(12,15,90),(17,191,244),(22,35,203),(23,25,54),(24,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(7,105,59),(18,9,213),(8,76,146),(16,117,222),(19,42,80),(15,103,64),(5,5,108),(6,14,119),(9,91,208),(10,20,140),(20,48,92),(21,93,139),(11,128,208),(12,112,190),(17,94,150),(22,63,227),(23,155,170),(24,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(7,43,39),(18,171,160),(8,107,179),(16,162,3),(19,71,111),(13,33,11),(3,41,26),(4,57,45),(9,53,161),(10,36,159),(20,151,180),(21,27,64),(11,234,53),(12,229,46),(17,217,13),(22,250,160),(23,189,208),(24,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(7,90,39),(18,21,8),(8,79,154),(16,87,193),(19,194,236),(15,27,119),(5,54,41),(6,122,111),(9,86,204),(10,227,94),(20,218,250),(21,181,222),(11,106,186),(12,75,163),(17,100,161),(22,108,19),(23,102,119),(24,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(7,86,101),(18,88,126),(8,97,206),(16,110,227),(19,121,169),(15,35,10),(5,84,121),(6,116,28),(9,58,180),(10,148,7),(20,56,109),(21,97,148),(11,160,19),(12,94,214),(17,197,3),(22,190,116),(23,157,173),(24,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(7,70,79),(18,91,138),(8,100,212),(16,78,200),(19,15,55),(15,85,55),(5,6,52),(6,92,20),(9,51,176),(10,106,216),(20,223,2),(21,187,227),(11,136,3),(12,61,192),(17,214,15),(22,230,166),(23,105,122),(24,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(7,71,106),(18,151,11),(8,33,173),(16,246,139),(19,162,198),(13,91,81),(3,27,122),(4,78,42),(9,167,45),(10,229,122),(20,15,69),(21,6,52),(11,57,200),(12,241,140),(17,216,21),(22,251,194),(23,3,16),(24,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(7,108,63),(18,119,200),(8,45,187),(16,21,166),(19,34,77),(14,29,25),(3,89,56),(4,111,71),(9,121,6),(10,167,42),(20,111,160),(21,213,7),(11,158,55),(12,99,249),(17,91,155),(22,77,22),(23,188,210),(24,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(7,7,10),(18,114,202),(8,145,47),(16,152,16),(19,233,17),(13,24,14),(3,70,46),(4,7,124),(9,233,111),(10,19,166),(20,166,194),(21,32,70),(11,33,188),(12,212,113),(17,168,239),(22,244,191),(23,196,214),(24,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(7,52,10),(18,166,51),(8,120,19),(16,70,206),(19,95,143),(15,17,1),(5,86,60),(6,72,57),(9,14,147),(10,212,107),(20,229,17),(21,190,238),(11,165,74),(12,49,217),(17,54,124),(22,102,46),(23,107,125),(24,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(7,53,34),(18,10,139),(8,54,240),(16,243,145),(19,242,24),(13,30,26),(3,108,133),(4,52,75),(9,125,21),(10,109,235),(20,23,83),(21,9,58),(11,84,13),(12,232,170),(17,59,132),(22,117,86),(23,4,21),(24,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,60,19),(18,16,149),(8,30,218),(16,121,253),(19,109,163),(15,8,3),(5,16,40),(6,2,31),(9,132,24),(10,57,203),(20,91,155),(21,44,82),(11,37,228),(12,43,235),(17,194,12),(22,154,114),(23,1,14),(24,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(7,57,59),(18,17,150),(8,182,122),(16,113,249),(19,88,135),(15,41,37),(5,102,4),(6,54,77),(9,29,184),(10,200,98),(20,6,70),(21,59,101),(11,81,16),(12,245,188),(17,247,62),(22,162,125),(23,36,68),(24,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(7,5,28),(18,172,90),(8,17,196),(16,175,66),(19,181,230),(13,6,2),(3,3,36),(4,77,115),(9,43,195),(10,33,184),(20,49,112),(21,180,234),(11,39,235),(12,20,222),(17,212,25),(22,60,29),(23,211,233),(24,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(7,95,89),(18,189,117),(8,66,13),(16,141,19),(19,31,82),(13,102,97),(3,13,60),(4,72,119),(9,87,240),(10,25,180),(20,88,154),(21,51,92),(11,103,51),(12,147,79),(17,70,148),(22,118,93),(23,232,6),(24,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,33,49),(18,34,167),(8,134,81),(16,63,216),(19,178,226),(15,67,65),(5,30,72),(6,51,84),(9,232,119),(10,83,222),(20,231,34),(21,193,246),(11,195,132),(12,39,239),(17,165,243),(22,225,196),(23,109,130),(24,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(7,67,34),(18,56,14),(8,87,58),(16,6,178),(19,189,249),(14,26,28),(3,114,72),(4,53,12),(9,47,214),(10,155,50),(20,130,175),(21,218,20),(11,222,191),(12,76,45),(17,40,118),(22,68,48),(23,195,218),(24,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(7,97,68),(18,39,3),(8,31,12),(16,171,75),(19,4,53),(13,45,55),(3,84,45),(4,51,14),(9,8,165),(10,164,68),(20,57,126),(21,182,244),(11,73,48),(12,10,247),(17,51,136),(22,187,177),(23,213,243),(24,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,77,19),(18,52,26),(8,90,67),(16,133,30),(19,112,170),(13,40,46),(3,96,68),(4,46,16),(9,52,217),(10,154,56),(20,102,165),(21,54,100),(11,130,113),(12,136,116),(17,179,1),(22,247,234),(23,236,8),(24,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,60,19),(18,127,149),(8,205,226),(16,132,45),(19,210,13),(13,60,79),(3,42,74),(4,59,93),(9,114,36),(10,129,39),(20,176,221),(21,41,86),(11,115,134),(12,183,200),(17,230,56),(22,106,113),(23,202,226),(24,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,109,19),(18,183,209),(8,172,194),(16,47,226),(19,76,133),(15,53,75),(5,55,90),(6,123,27),(9,148,71),(10,64,230),(20,247,58),(21,196,1),(11,256,17),(12,13,35),(17,112,211),(22,220,228),(23,113,140),(24,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,27,28),(7,110,44),(18,25,86),(8,113,158),(16,225,159),(19,214,18),(13,70,93),(3,80,25),(4,112,48),(9,16,205),(10,198,137),(20,47,131),(21,16,71),(11,171,223),(12,206,248),(17,117,218),(22,236,11),(23,10,41),(24,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(7,5,28),(18,31,90),(8,93,139),(16,103,17),(19,89,157),(15,47,83),(5,114,69),(6,58,5),(9,20,210),(10,163,92),(20,121,177),(21,48,105),(11,120,173),(12,8,59),(17,256,93),(22,17,36),(23,5,33),(24,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(7,3,68),(18,32,92),(8,246,43),(16,97,10),(19,65,129),(15,89,117),(5,82,29),(6,97,59),(9,168,95),(10,41,224),(20,35,114),(21,66,123),(11,168,226),(12,216,2),(17,47,147),(22,25,43),(23,46,79),(24,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,24,10),(7,83,55),(18,45,1),(8,160,51),(16,161,27),(19,254,120),(14,15,31),(3,7,93),(4,4,85),(9,153,30),(10,123,236),(20,220,110),(21,3,130),(11,197,79),(12,153,21),(17,39,236),(22,152,219),(23,227,39),(24,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(7,36,10),(18,156,164),(8,151,78),(16,241,142),(19,64,200),(15,76,29),(5,73,88),(6,30,46),(9,163,55),(10,4,157),(20,210,101),(21,77,211),(11,76,251),(12,89,9),(17,149,92),(22,224,56),(23,40,115),(24,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,33,49),(18,157,167),(8,53,234),(16,236,135),(19,44,182),(15,113,59),(5,28,42),(6,75,88),(9,62,212),(10,156,34),(20,161,14),(21,89,231),(11,117,47),(12,26,220),(17,201,145),(22,232,71),(23,86,150),(24,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(7,24,59),(18,161,181),(8,9,181),(16,223,116),(19,246,116),(15,95,42),(5,34,53),(6,89,109),(9,12,151),(10,73,214),(20,197,76),(21,156,30),(11,4,182),(12,129,42),(17,101,45),(22,5,100),(23,200,9),(24,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(7,74,39),(18,118,135),(8,35,219),(16,2,163),(19,11,150),(13,25,88),(3,73,95),(4,10,33),(9,227,113),(10,93,228),(20,16,170),(21,69,206),(11,94,27),(12,240,178),(17,229,173),(22,188,27),(23,237,53),(24,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(7,11,63),(18,13,79),(8,190,153),(16,119,4),(19,14,159),(13,32,5),(3,112,52),(4,54,133),(9,118,22),(10,168,71),(20,172,40),(21,55,186),(11,144,105),(12,5,227),(17,115,68),(22,62,174),(23,52,123),(24,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(7,46,23),(18,197,40),(8,203,164),(16,151,44),(19,153,32),(14,13,2),(3,39,113),(4,82,23),(9,75,237),(10,104,242),(20,230,134),(21,10,149),(11,2,218),(12,133,84),(17,250,202),(22,147,256),(23,231,51),(24,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,18,49),(18,20,83),(8,169,133),(16,235,147),(19,151,27),(15,9,98),(5,21,96),(6,4,74),(9,122,27),(10,130,22),(20,214,116),(21,79,219),(11,98,67),(12,80,36),(17,252,206),(22,99,207),(23,42,117),(24,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(7,72,59),(18,177,30),(8,152,121),(16,33,198),(19,216,97),(13,7,77),(3,5,88),(4,80,26),(9,37,199),(10,115,10),(20,187,65),(21,225,107),(11,100,72),(12,57,19),(17,11,219),(22,9,112),(23,2,73),(24,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(7,8,101),(18,28,89),(8,24,245),(16,217,125),(19,58,199),(15,22,109),(5,107,61),(6,69,16),(9,229,124),(10,189,99),(20,205,89),(21,160,39),(11,32,252),(12,115,74),(17,215,163),(22,129,241),(23,204,11),(24,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(7,56,79),(18,191,48),(8,56,25),(16,252,169),(19,91,232),(13,75,37),(3,16,105),(4,122,68),(9,189,88),(10,206,121),(20,24,178),(21,72,210),(11,122,92),(12,230,209),(17,78,26),(22,51,172),(23,241,61),(24,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(7,52,10),(18,192,51),(8,207,174),(16,248,164),(19,68,207),(13,103,71),(3,19,109),(4,73,31),(9,79,242),(10,102,2),(20,213,115),(21,85,230),(11,170,141),(12,181,151),(17,125,84),(22,64,182),(23,15,101),(24,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(7,26,63),(18,61,159),(8,227,232),(16,146,53),(19,231,114),(14,27,19),(3,119,125),(4,55,60),(9,39,216),(10,211,138),(20,237,149),(21,12,158),(11,30,31),(12,120,122),(17,99,52),(22,14,145),(23,234,60),(24,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(7,100,28),(18,95,2),(8,42,48),(16,207,131),(19,141,26),(15,78,48),(5,59,74),(6,44,55),(9,193,96),(10,51,219),(20,208,107),(21,161,45),(11,62,68),(12,95,107),(17,55,16),(22,257,131),(23,206,13),(24,0,40),(0,0,0)]
] = true := by decide +kernel

private def list22_1 : List ℕ := [313089, 313343, 313665, 314925, 315135, 321825, 323003, 324375, 324683, 331275, 331989, 332243, 474315, 475785, 475883, 483765, 485025, 492893, 493215, 493733, 494475, 494685, 494783, 502343, 502553, 503183, 504135, 504233, 512003, 512115, 512633, 520989, 521243, 523035, 529725, 530439, 530693, 671475, 672189, 672443]
private lemma col22_ok_1 : checkRows22 orbitTable list22_1 [
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(7,9,106),(18,131,81),(8,249,34),(16,140,60),(19,49,196),(14,11,4),(3,66,134),(4,32,99),(9,4,191),(10,81,6),(20,243,159),(21,14,164),(11,59,96),(12,100,148),(17,208,169),(22,141,31),(23,240,65),(24,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,92,19),(18,165,121),(8,211,6),(16,224,155),(19,46,193),(15,121,104),(5,45,105),(6,79,17),(9,48,234),(10,113,27),(20,227,142),(21,81,236),(11,152,201),(12,53,101),(17,209,172),(22,90,237),(23,49,124),(24,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(7,35,28),(18,120,68),(8,189,241),(16,18,215),(19,117,9),(13,96,85),(3,37,104),(4,30,102),(9,218,144),(10,91,15),(20,198,94),(21,233,121),(11,156,203),(12,33,81),(17,225,188),(22,2,153),(23,7,83),(24,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,18,49),(18,128,83),(8,96,140),(16,245,180),(19,253,139),(13,61,44),(3,49,126),(4,63,8),(9,101,38),(10,187,127),(20,39,193),(21,76,224),(11,180,238),(12,213,252),(17,30,251),(22,44,205),(23,248,67),(24,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(7,16,89),(18,129,84),(8,250,44),(16,240,176),(19,227,118),(13,89,82),(3,53,130),(4,22,105),(9,7,194),(10,79,9),(20,225,141),(21,88,252),(11,232,24),(12,160,210),(17,87,44),(22,55,214),(23,18,111),(24,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(7,65,76),(18,29,18),(8,5,80),(16,102,29),(19,256,152),(13,72,66),(3,87,75),(4,113,103),(9,10,207),(10,11,207),(20,186,79),(21,60,207),(11,242,61),(12,234,51),(17,184,151),(22,186,97),(23,62,135),(24,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(7,69,101),(18,35,33),(8,129,215),(16,212,156),(19,104,2),(15,90,86),(5,87,83),(6,100,95),(9,157,98),(10,120,53),(20,181,67),(21,104,4),(11,240,64),(12,246,72),(17,106,82),(22,221,140),(23,93,168),(24,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(7,2,89),(18,203,207),(8,116,198),(16,239,187),(19,69,222),(13,9,4),(3,128,135),(4,36,43),(9,69,15),(10,48,239),(20,50,204),(21,78,235),(11,212,49),(12,204,22),(17,131,104),(22,179,95),(23,250,71),(24,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(7,47,89),(18,50,59),(8,88,170),(16,168,115),(19,192,90),(15,114,110),(5,12,18),(6,99,107),(9,97,50),(10,234,190),(20,156,32),(21,247,145),(11,87,179),(12,40,142),(17,23,255),(22,34,210),(23,156,223),(24,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(7,48,6),(18,96,146),(8,21,135),(16,95,34),(19,73,234),(13,15,22),(3,33,86),(4,83,2),(9,226,179),(10,136,85),(20,192,98),(21,62,212),(11,11,124),(12,224,82),(17,29,5),(22,47,238),(23,66,141),(24,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(7,82,76),(18,69,112),(8,29,150),(16,126,74),(19,209,108),(14,6,9),(3,90,12),(4,114,34),(9,183,133),(10,62,13),(20,256,174),(21,18,171),(11,111,243),(12,77,208),(17,160,134),(22,133,65),(23,247,69),(24,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(7,54,101),(18,104,153),(8,3,123),(16,210,170),(19,203,102),(15,107,115),(5,75,1),(6,32,83),(9,231,187),(10,87,38),(20,239,162),(21,84,256),(11,217,82),(12,29,165),(17,162,137),(22,87,18),(23,55,133),(24,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,50,49),(18,105,54),(8,23,233),(16,172,72),(19,177,142),(13,58,95),(3,67,132),(4,116,41),(9,67,225),(10,55,210),(20,53,10),(21,17,239),(11,137,90),(12,111,56),(17,222,38),(22,85,53),(23,45,158),(24,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(7,29,1),(18,122,77),(8,77,37),(16,138,24),(19,28,255),(13,54,92),(3,77,15),(4,108,44),(9,110,17),(10,43,202),(20,97,55),(21,135,96),(11,204,164),(12,223,189),(17,83,159),(22,143,119),(23,70,177),(24,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(7,80,68),(18,173,130),(8,144,108),(16,59,219),(19,176,138),(15,18,57),(5,93,32),(6,76,21),(9,1,149),(10,101,241),(20,236,209),(21,25,253),(11,41,6),(12,134,85),(17,177,253),(22,249,226),(23,185,44),(24,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(7,30,89),(18,182,170),(8,41,36),(16,167,81),(19,259,224),(13,8,43),(3,10,4),(4,84,74),(9,26,200),(10,176,90),(20,60,25),(21,19,248),(11,166,159),(12,93,86),(17,64,153),(22,208,204),(23,47,163),(24,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(7,13,1),(18,196,195),(8,193,192),(16,137,37),(19,125,98),(13,76,16),(3,24,21),(4,126,125),(9,178,89),(10,18,188),(20,173,153),(21,115,83),(11,190,189),(12,258,257),(17,128,221),(22,4,3),(23,19,144),(24,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(7,66,10),(18,93,140),(8,84,114),(16,106,12),(19,7,244),(15,61,5),(5,101,22),(6,106,33),(9,76,9),(10,52,225),(20,118,82),(21,128,99),(11,194,229),(12,108,144),(17,157,248),(22,167,185),(23,94,207),(24,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,12,19),(18,46,87),(8,64,98),(16,158,90),(19,75,50),(13,48,3),(3,92,11),(4,56,117),(9,244,171),(10,29,215),(20,68,38),(21,23,257),(11,196,237),(12,83,127),(17,175,8),(22,78,94),(23,50,166),(24,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(7,57,59),(18,100,150),(8,182,220),(16,76,249),(19,180,160),(15,80,19),(5,64,116),(6,48,91),(9,182,99),(10,128,45),(20,93,62),(21,198,173),(11,119,153),(12,138,176),(17,110,213),(22,198,218),(23,252,116),(24,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(7,107,39),(18,60,98),(8,217,7),(16,130,49),(19,206,184),(13,19,69),(3,103,32),(4,97,19),(9,138,66),(10,146,69),(20,179,163),(21,119,90),(11,219,7),(12,251,32),(17,241,76),(22,126,150),(23,23,149),(24,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(7,104,79),(18,63,103),(8,119,155),(16,123,40),(19,186,165),(13,41,100),(3,107,38),(4,49,121),(9,34,221),(10,24,209),(20,117,80),(21,143,111),(11,10,52),(12,202,236),(17,34,123),(22,136,159),(23,74,184),(24,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(7,43,39),(18,115,160),(8,184,229),(16,43,229),(19,72,47),(15,2,66),(5,109,49),(6,25,85),(9,174,94),(10,77,5),(20,249,228),(21,31,5),(11,95,135),(12,105,149),(17,126,227),(22,242,8),(23,192,57),(24,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,50,49),(18,168,54),(8,102,166),(16,99,23),(19,86,61),(15,122,70),(5,50,31),(6,82,66),(9,40,236),(10,175,119),(20,124,100),(21,132,108),(11,225,40),(12,91,172),(17,9,103),(22,33,74),(23,98,209),(24,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(7,47,89),(18,169,59),(8,4,73),(16,92,15),(19,59,41),(15,32,105),(5,10,115),(6,3,113),(9,197,130),(10,67,244),(20,37,13),(21,155,127),(11,12,85),(12,28,119),(17,57,158),(22,38,83),(23,136,253),(24,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(7,37,101),(18,178,67),(8,202,26),(16,69,254),(19,3,243),(15,12,88),(5,15,3),(6,19,6),(9,142,77),(10,232,179),(20,103,74),(21,202,177),(11,146,230),(12,130,203),(17,228,60),(22,69,105),(23,254,118),(24,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(7,84,10),(18,133,15),(8,132,216),(16,114,52),(19,8,250),(13,90,50),(3,57,48),(4,24,17),(9,2,196),(10,152,89),(20,123,99),(21,147,118),(11,36,114),(12,195,3),(17,139,242),(22,6,39),(23,76,191),(24,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(7,22,79),(18,188,82),(8,204,32),(16,32,233),(19,158,131),(15,54,13),(5,65,57),(6,1,118),(9,135,74),(10,196,145),(20,255,238),(21,33,13),(11,123,206),(12,87,177),(17,237,79),(22,111,155),(23,197,63),(24,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,27,19),(18,37,175),(8,20,130),(16,84,25),(19,144,124),(15,92,46),(5,89,2),(6,102,22),(9,152,103),(10,178,139),(20,45,30),(21,159,137),(11,46,148),(12,16,146),(17,167,14),(22,170,222),(23,138,259),(24,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(7,86,101),(18,198,126),(8,103,214),(16,150,105),(19,239,218),(13,36,12),(3,121,31),(4,6,47),(9,166,117),(10,16,220),(20,84,63),(21,26,11),(11,257,107),(12,58,184),(17,122,233),(22,73,127),(23,58,172),(24,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(7,20,28),(18,42,187),(8,223,89),(16,62,5),(19,78,60),(15,62,28),(5,95,11),(6,117,40),(9,93,57),(10,111,54),(20,113,86),(21,204,183),(11,177,43),(12,118,228),(17,71,180),(22,192,255),(23,257,121),(24,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(7,41,106),(18,74,47),(8,168,70),(16,238,205),(19,251,241),(14,7,30),(3,97,69),(4,118,81),(9,170,136),(10,134,96),(20,158,148),(21,63,50),(11,175,77),(12,121,255),(17,220,73),(22,79,157),(23,26,159),(24,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,12,19),(18,109,87),(8,137,38),(16,83,38),(19,247,235),(15,108,84),(5,79,47),(6,36,7),(9,222,190),(10,160,126),(20,140,128),(21,138,122),(11,26,174),(12,68,225),(17,223,75),(22,30,104),(23,104,216),(24,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(7,47,89),(18,71,59),(8,171,82),(16,104,64),(19,171,161),(13,83,57),(3,78,63),(4,109,92),(9,175,143),(10,133,100),(20,137,127),(21,151,136),(11,91,258),(12,171,63),(17,97,210),(22,258,80),(23,81,201),(24,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,18,7),(7,99,76),(18,180,205),(8,177,117),(16,201,182),(19,191,185),(13,59,42),(3,118,9),(4,58,88),(9,177,150),(10,63,31),(20,73,66),(21,102,91),(11,99,35),(12,244,186),(17,193,48),(22,120,217),(23,112,224),(24,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,30,13),(7,21,34),(18,144,163),(8,188,128),(16,231,214),(19,67,57),(14,20,16),(3,44,76),(4,86,127),(9,129,108),(10,233,218),(20,168,157),(21,65,57),(11,207,143),(12,106,31),(17,63,187),(22,201,37),(23,31,164),(24,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(7,105,59),(18,184,213),(8,157,99),(16,73,50),(19,62,54),(15,39,24),(5,25,56),(6,10,41),(9,185,155),(10,14,238),(20,146,138),(21,141,131),(11,54,246),(12,54,250),(17,65,189),(22,158,253),(23,106,220),(24,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,3,16),(7,38,15),(18,22,152),(8,224,244),(16,109,14),(19,93,155),(13,34,51),(3,124,14),(4,62,96),(9,100,25),(10,44,217),(20,183,226),(21,144,199),(11,23,42),(12,78,97),(17,238,195),(22,211,91),(23,143,37),(24,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,15,22),(7,73,85),(18,201,123),(8,238,10),(16,144,57),(19,225,29),(14,14,18),(3,51,81),(4,89,129),(9,63,241),(10,223,161),(20,241,52),(21,87,162),(11,125,145),(12,199,219),(17,107,69),(22,32,175),(23,72,221),(24,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(7,45,1),(18,27,158),(8,199,225),(16,228,154),(19,221,21),(15,11,31),(5,26,62),(6,13,47),(9,107,31),(10,3,181),(20,224,31),(21,172,229),(11,233,254),(12,158,179),(17,108,74),(22,240,122),(23,137,28),(24,0,80),(0,0,0)]
] = true := by decide +kernel

private def list22_2 : List ℕ := [673283, 674333, 682215, 682733, 683475, 691553, 692183, 692925, 699825, 700539, 702375, 702683, 709275, 709989, 710453, 712035, 719439, 719903, 720533, 721275, 721485, 721583, 729353, 870893, 871103, 871733, 880553, 881183, 881925, 882233, 889793, 890003, 891585, 891683, 898275, 900083, 901133, 907725, 908903, 909015]
private lemma col22_ok_2 : checkRows22 orbitTable list22_2 [
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,33,49),(18,34,167),(8,53,81),(16,204,135),(19,136,195),(15,23,43),(5,117,33),(6,70,110),(9,215,131),(10,72,237),(20,211,4),(21,243,47),(11,149,184),(12,185,211),(17,67,32),(22,20,163),(23,30,193),(24,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(7,20,28),(18,42,187),(8,55,89),(16,177,107),(19,33,94),(15,69,97),(5,43,91),(6,60,96),(9,209,127),(10,23,205),(20,145,191),(21,68,129),(11,127,162),(12,154,187),(17,85,41),(22,59,206),(23,229,142),(24,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,81,49),(18,49,19),(8,200,18),(16,13,218),(19,113,179),(13,49,78),(3,98,65),(4,61,28),(9,238,173),(10,112,37),(20,202,254),(21,67,125),(11,9,75),(12,128,191),(17,232,198),(22,23,183),(23,99,256),(24,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(7,16,89),(18,106,84),(8,72,136),(16,197,143),(19,215,20),(15,81,111),(5,70,39),(6,50,18),(9,169,104),(10,185,131),(20,215,21),(21,245,56),(11,185,255),(12,173,233),(17,178,142),(22,148,42),(23,34,198),(24,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(7,62,68),(18,64,38),(8,105,167),(16,242,184),(19,248,51),(13,20,39),(3,110,83),(4,98,69),(9,126,68),(10,204,151),(20,44,129),(21,168,228),(11,28,93),(12,23,104),(17,37,10),(22,75,231),(23,78,230),(24,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(7,7,10),(18,174,202),(8,138,247),(16,208,160),(19,100,175),(15,33,72),(5,14,38),(6,8,37),(9,192,134),(10,135,80),(20,184,234),(21,194,8),(11,78,178),(12,67,182),(17,114,96),(22,245,169),(23,175,88),(24,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,109,19),(18,183,209),(8,95,194),(16,191,148),(19,38,107),(15,14,49),(5,19,51),(6,23,56),(9,128,81),(10,47,1),(20,222,36),(21,251,61),(11,216,69),(12,162,254),(17,22,257),(22,15,193),(23,38,203),(24,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(7,45,1),(18,134,158),(8,125,235),(16,237,189),(19,63,134),(13,63,98),(3,59,91),(4,67,107),(9,90,42),(10,70,17),(20,54,139),(21,169,241),(11,56,163),(12,11,137),(17,144,116),(22,195,121),(23,82,239),(24,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(7,94,23),(18,36,94),(8,28,161),(16,91,39),(19,70,146),(13,74,13),(3,94,47),(4,120,66),(9,0,211),(10,153,117),(20,195,257),(21,152,215),(11,104,247),(12,41,193),(17,36,19),(22,76,16),(23,145,59),(24,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(7,17,96),(18,210,72),(8,40,178),(16,122,80),(19,204,19),(14,24,5),(3,20,111),(4,11,101),(9,206,162),(10,75,32),(20,1,87),(21,94,174),(11,215,97),(12,164,37),(17,170,152),(22,156,98),(23,77,238),(24,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(7,25,39),(18,208,80),(8,141,39),(16,230,195),(19,149,219),(13,10,47),(3,2,101),(4,39,9),(9,53,19),(10,183,159),(20,61,152),(21,170,250),(11,83,239),(12,4,167),(17,249,235),(22,66,13),(23,85,246),(24,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(7,74,39),(18,57,135),(8,115,15),(16,157,128),(19,12,87),(15,116,44),(5,20,111),(6,103,73),(9,86,54),(10,132,94),(20,167,219),(21,73,157),(11,221,109),(12,123,256),(17,140,119),(22,184,128),(23,242,153),(24,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(7,75,63),(18,107,7),(8,50,228),(16,82,51),(19,154,228),(13,17,67),(3,43,58),(4,90,104),(9,213,186),(10,8,231),(20,201,11),(21,153,223),(11,131,63),(12,25,218),(17,143,127),(22,197,161),(23,148,64),(24,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(7,0,23),(18,78,194),(8,62,243),(16,112,89),(19,25,103),(14,8,22),(3,99,120),(4,123,135),(9,160,140),(10,194,171),(20,8,105),(21,98,178),(11,245,167),(12,155,70),(17,18,7),(22,24,239),(23,80,245),(24,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(7,78,89),(18,116,24),(8,176,110),(16,194,173),(19,5,79),(15,20,87),(5,37,58),(6,80,98),(9,105,84),(10,118,86),(20,190,258),(21,197,22),(11,129,65),(12,44,231),(17,77,58),(22,235,200),(23,178,97),(24,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(7,7,10),(18,75,202),(8,65,2),(16,221,196),(19,202,22),(13,84,29),(3,85,117),(4,110,5),(9,164,145),(10,193,174),(20,248,78),(21,188,15),(11,151,89),(12,205,139),(17,154,141),(22,199,168),(23,126,27),(24,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(7,91,63),(18,148,97),(8,83,46),(16,108,98),(19,105,187),(14,21,10),(3,55,131),(4,91,35),(9,121,112),(10,60,42),(20,19,122),(21,103,184),(11,14,244),(12,143,102),(17,120,111),(22,151,130),(23,84,251),(24,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,60,19),(18,190,149),(8,195,163),(16,188,179),(19,83,168),(15,73,26),(5,110,67),(6,63,12),(9,70,60),(10,221,213),(20,196,12),(21,201,28),(11,161,126),(12,30,253),(17,183,176),(22,107,92),(23,179,103),(24,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(7,51,28),(18,199,154),(8,149,124),(16,174,165),(19,16,99),(15,52,4),(5,120,81),(6,71,26),(9,18,11),(10,158,147),(20,240,72),(21,258,74),(11,50,15),(12,131,88),(17,88,81),(22,134,115),(23,48,212),(24,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(7,102,10),(18,143,108),(8,180,156),(16,220,209),(19,45,128),(13,99,56),(3,29,123),(4,128,76),(9,233,224),(10,169,166),(20,75,169),(21,175,2),(11,140,112),(12,243,221),(17,207,200),(22,58,40),(23,90,258),(24,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,98,49),(18,145,113),(8,85,59),(16,213,203),(19,23,110),(13,23,87),(3,30,127),(4,79,40),(9,123,115),(10,59,46),(20,253,95),(21,191,21),(11,187,157),(12,196,169),(17,258,254),(22,70,50),(23,128,35),(24,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(7,36,10),(18,204,164),(8,151,127),(16,149,142),(19,174,257),(15,102,50),(5,44,7),(6,62,15),(9,14,5),(10,116,107),(20,171,235),(21,77,166),(11,21,251),(12,89,60),(17,98,92),(22,178,165),(23,249,161),(24,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(7,42,59),(18,53,66),(8,221,231),(16,183,186),(19,164,252),(15,6,96),(5,66,80),(6,34,45),(9,29,32),(10,95,98),(20,203,26),(21,203,36),(11,192,198),(12,18,24),(17,27,31),(22,229,233),(23,182,108),(24,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(7,97,68),(18,99,3),(8,112,197),(16,96,28),(19,81,240),(15,63,60),(5,104,118),(6,112,121),(9,64,13),(10,186,143),(20,132,259),(21,216,110),(11,70,154),(12,180,1),(17,17,113),(22,49,101),(23,176,129),(24,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(7,93,1),(18,101,6),(8,16,104),(16,88,20),(19,56,213),(15,101,100),(5,68,85),(6,38,49),(9,220,158),(10,78,21),(20,41,199),(21,237,133),(11,108,205),(12,125,215),(17,72,174),(22,61,110),(23,215,169),(24,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,11,31),(7,84,10),(18,110,15),(8,213,57),(16,65,1),(19,258,156),(15,82,77),(5,76,94),(6,52,67),(9,159,106),(10,243,201),(20,108,242),(21,34,179),(11,250,88),(12,207,34),(17,234,80),(22,89,139),(23,87,22),(24,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(7,74,39),(18,179,135),(8,27,159),(16,79,31),(19,140,40),(15,34,40),(5,17,92),(6,11,78),(9,181,137),(10,197,162),(20,51,207),(21,240,142),(11,142,18),(12,109,237),(17,181,28),(22,189,259),(23,217,171),(24,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,64,49),(18,185,142),(8,237,118),(16,58,9),(19,74,237),(15,15,21),(5,23,99),(6,24,93),(9,120,85),(10,125,82),(20,119,251),(21,37,189),(11,25,155),(12,197,66),(17,86,192),(22,215,28),(23,89,29),(24,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(7,5,28),(18,136,90),(8,17,147),(16,111,66),(19,101,6),(13,64,73),(3,62,8),(4,70,20),(9,83,44),(10,144,103),(20,188,96),(21,209,109),(11,118,8),(12,50,201),(17,205,49),(22,144,213),(23,127,75),(24,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,2),(2,5,28),(7,51,28),(18,199,154),(8,239,124),(16,22,244),(19,229,127),(15,56,68),(5,77,27),(6,9,86),(9,116,80),(10,74,28),(20,7,185),(21,113,24),(11,1,139),(12,168,38),(17,95,204),(22,1,72),(23,17,228),(24,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(7,58,39),(18,41,44),(8,148,68),(16,77,46),(19,245,148),(15,51,71),(5,9,13),(6,65,68),(9,243,219),(10,172,149),(20,144,28),(21,221,126),(11,121,44),(12,159,62),(17,231,90),(22,41,137),(23,180,139),(24,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(7,56,79),(18,43,48),(8,49,222),(16,71,35),(19,217,122),(15,94,106),(5,97,98),(6,108,115),(9,141,109),(10,61,26),(20,59,216),(21,242,150),(11,169,86),(12,92,6),(17,24,138),(22,52,149),(23,219,174),(24,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(7,93,1),(18,212,6),(8,183,111),(16,100,68),(19,166,66),(13,31,53),(3,6,23),(4,3,18),(9,201,172),(10,150,124),(20,143,27),(21,232,140),(11,193,116),(12,242,175),(17,102,226),(22,21,109),(23,167,120),(24,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,2),(2,26,22),(7,31,68),(18,62,73),(8,8,175),(16,11,247),(19,48,212),(15,118,16),(5,24,36),(6,104,120),(9,78,59),(10,192,170),(20,18,189),(21,116,29),(11,29,209),(12,156,71),(17,199,53),(22,123,216),(23,20,235),(24,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,12,4),(7,32,96),(18,111,155),(8,186,142),(16,199,185),(19,188,96),(13,18,35),(3,50,106),(4,95,15),(9,203,188),(10,76,65),(20,77,232),(21,192,95),(11,199,147),(12,65,12),(17,203,61),(22,146,248),(23,190,147),(24,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,27,19),(18,124,175),(8,20,236),(16,42,25),(19,238,147),(15,123,30),(5,48,113),(6,94,42),(9,46,33),(10,108,88),(20,133,20),(21,42,205),(11,80,45),(12,174,135),(17,35,156),(22,209,57),(23,92,43),(24,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,2),(2,14,16),(7,13,1),(18,132,195),(8,22,242),(16,7,251),(19,126,39),(15,45,79),(5,100,46),(6,81,29),(9,41,28),(10,58,40),(20,29,200),(21,120,38),(11,58,20),(12,145,103),(17,43,171),(22,252,103),(23,24,244),(24,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,2),(2,0,31),(7,14,23),(18,186,76),(8,209,201),(16,192,190),(19,10,183),(13,62,94),(3,129,116),(4,65,50),(9,156,154),(10,195,191),(20,85,244),(21,195,106),(11,236,224),(12,52,47),(17,46,182),(22,12,138),(23,194,154),(24,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,18,49),(18,193,83),(8,92,91),(16,56,54),(19,119,36),(15,74,120),(5,119,112),(6,64,61),(9,62,61),(10,35,34),(20,71,233),(21,249,165),(11,231,227),(12,69,64),(17,240,105),(22,45,181),(23,222,181),(24,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,7,2),(2,8,13),(7,77,19),(18,137,26),(8,165,162),(16,129,127),(19,211,123),(13,28,65),(3,22,17),(4,94,87),(9,73,72),(10,142,141),(20,120,5),(21,112,35),(11,183,181),(12,117,110),(17,196,66),(22,212,84),(23,146,110),(24,0,120),(0,0,0)]
] = true := by decide +kernel

private def list22_3 : List ℕ := [910275, 918143, 918353, 918465, 918983, 919725, 920033, 926625, 927339, 1069089]
private lemma col22_ok_3 : checkRows22 orbitTable list22_3 [
  [(0,0,0),(0,0,1),(1,8,2),(2,2,10),(7,58,39),(18,147,44),(8,71,75),(16,93,94),(19,85,1),(13,101,27),(3,35,40),(4,130,134),(9,227,228),(10,226,228),(20,206,136),(21,217,134),(11,202,210),(12,14,17),(17,6,130),(22,7,135),(23,132,91),(24,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,32,25),(7,4,49),(18,55,206),(8,208,248),(16,55,67),(19,220,137),(15,99,25),(5,106,35),(6,114,43),(9,122,139),(10,12,22),(20,164,64),(21,226,154),(11,211,248),(12,126,161),(17,33,166),(22,171,54),(23,187,152),(24,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,20,19),(7,2,89),(18,58,207),(8,109,143),(16,48,61),(19,197,115),(15,7,58),(5,71,122),(6,39,87),(9,23,35),(10,165,173),(20,81,245),(21,254,167),(11,5,38),(12,55,96),(17,89,224),(22,180,67),(23,225,186),(24,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,2),(2,29,7),(7,57,59),(18,211,150),(8,185,230),(16,120,134),(19,35,208),(13,80,21),(3,102,28),(4,64,131),(9,37,49),(10,240,10),(20,125,22),(21,114,43),(11,214,249),(12,98,141),(17,42,186),(22,81,223),(23,151,114),(24,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,17,1),(7,103,101),(18,65,214),(8,61,101),(16,26,41),(19,132,52),(15,112,38),(5,78,8),(6,53,105),(9,229,239),(10,84,99),(20,147,46),(21,46,214),(11,138,176),(12,152,194),(17,245,121),(22,202,96),(23,100,56),(24,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(7,40,79),(18,4,162),(8,94,131),(16,85,101),(19,167,84),(13,38,86),(3,115,54),(4,100,29),(9,189,202),(10,105,121),(20,212,150),(21,220,146),(11,241,22),(12,7,48),(17,109,246),(22,132,26),(23,134,96),(24,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,2),(2,23,4),(7,87,79),(18,70,12),(8,63,106),(16,250,8),(19,30,205),(15,36,93),(5,123,63),(6,35,90),(9,223,235),(10,30,49),(20,42,217),(21,124,49),(11,110,150),(12,124,166),(17,2,135),(22,246,142),(23,32,255),(24,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,2),(2,9,19),(7,88,106),(18,125,102),(8,1,69),(16,181,202),(19,173,92),(13,52,1),(3,18,1),(4,13,132),(9,82,102),(10,177,199),(20,106,9),(21,200,117),(11,34,101),(12,27,114),(17,4,146),(22,10,173),(23,199,162),(24,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,2),(2,21,25),(7,11,63),(18,85,79),(8,14,86),(16,211,232),(19,43,223),(14,17,1),(3,79,64),(4,37,21),(9,39,65),(10,114,138),(20,182,104),(21,163,75),(11,133,213),(12,157,226),(17,133,20),(22,88,254),(23,131,95),(24,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,2),(2,6,1),(7,61,6),(18,141,23),(8,52,210),(16,118,86),(19,201,190),(14,12,3),(3,82,71),(4,38,25),(9,230,198),(10,97,66),(20,3,252),(21,185,176),(11,60,220),(12,238,150),(17,185,164),(22,176,124),(23,165,160),(24,0,130),(0,0,0)]
] = true := by decide +kernel

private def list22 : List ℕ := list22_0 ++ (list22_1 ++ (list22_2 ++ (list22_3)))

private lemma column22 : ∀ r ∈ list22,
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 :=
  forall_append (checkRows22_sound orbitTable_ok col22_ok_0) (forall_append (checkRows22_sound orbitTable_ok col22_ok_1) (forall_append (checkRows22_sound orbitTable_ok col22_ok_2) (checkRows22_sound orbitTable_ok col22_ok_3)))

set_option maxRecDepth 4096 in
private def list22DefA : List ℕ := [1069553, 1070925, 1071233, 1078793, 1079633, 1080683, 1088453, 1089083, 1090035, 1098015, 1099583, 1106889, 1108725, 1116803, 1125075, 1125789, 1126253, 1267539, 1267793, 1268003, 1268115, 1269683, 1276989, 1277565, 1279035, 1285725, 1286439, 1287015, 1287533, 1288485, 1288583, 1295175, 1296143, 1296353, 1296983, 1297725, 1304625, 1305339, 1305593, 1307175, 1314789, 1315043, 1315253, 1315365, 1315883, 1316933, 1323525, 1324239, 1465275, 1465989, 1466243, 1466453, 1467083, 1468133, 1474725, 1475439, 1475693, 1475903, 1476533, 1477275, 1484889, 1485353, 1485983, 1496175, 1504043, 1504883, 1512525, 1513493, 1513703, 1513815, 1515075, 1515285, 1521975, 1522943, 1663725, 1664693, 1664903, 1673889, 1674983, 1683339, 1683803, 1683915, 1685175, 1685385, 1685483, 1692075, 1693043, 1693365, 1693883, 1694625, 1702703, 1702815, 1704075, 1704285, 1704383, 1712265, 1712783, 1713735, 1720425, 1721393, 1721603, 1862175, 1863143, 1863353, 1864935, 1865033, 1872803, 1874175, 1881789, 1882043, 1883835, 1883933, 1891493, 1891815, 1893383, 1899975, 1900689, 1900943, 1901783, 1902833, 1910139, 1910603, 1910715, 1911233, 1912185, 1912283, 1918875, 2060625, 2061915, 2071253, 2071883, 2072835, 2079525, 2080493, 2081333, 2089943, 2090153, 2091525, 2091735, 2098425, 2100233, 2100975, 2107875, 2108589, 2108843, 2109683, 2110425, 2110635, 2118293, 2118503]
set_option maxRecDepth 4096 in
private def list23 : List ℕ := [77415, 85575, 86865, 88125, 96203, 96833, 97785, 105189, 113925, 114893, 115103, 116475, 124553, 124665, 133539, 274575, 275753, 275865, 276383, 286785, 286883, 304103, 304215, 305475, 305783, 312375, 315233, 322539, 323633, 324585, 473739, 474833, 482475, 483443, 484283, 485235, 485333, 491925, 492639, 503925, 511539, 520275, 521453, 522083, 522825, 523133, 672653, 672765, 674025, 674235, 681893, 682103, 683685, 683783, 691089, 691343, 693135, 693233, 700793, 701633, 710243, 710565, 711083, 711825, 712133, 719693, 720015, 728175, 728889, 871215, 872685, 879375, 880089, 882135, 889539, 899453, 899565, 900825, 908439, 909533, 910583, 917175, 927803, 1069343, 1078539, 1079115, 1080375, 1080585, 1087275, 1088243, 1088565, 1096725, 1097439, 1097693, 1106175, 1107353, 1107465, 1107983, 1109033, 1115625, 1118175, 1126043, 1266825, 1268633, 1269375, 1269585, 1279133, 1286903, 1295889, 1296465, 1297935, 1306433, 1307385, 1307483, 1314075, 1316625, 1316835, 1324703, 1468035, 1477485, 1477583, 1484175, 1485465, 1486935, 1494593, 1494915, 1495433, 1496385, 1496483, 1503075, 1504365, 1513239, 1514333, 1664439, 1665015, 1666275, 1666485, 1674143, 1674353, 1674465, 1676033, 1683593, 1684433, 1693253, 1694933, 1711689, 1712153, 1713833, 1721139, 1862889, 1863983, 1872339, 1872915, 1873433, 1874385, 1874483, 1881075, 1883625, 1891239, 1891703, 1893075, 1902525, 1902735, 1909425, 1910393, 2061593, 2061803, 2063175, 2063385, 2071043, 2080239, 2080703, 2080815, 2082075, 2082285, 2089689, 2090265, 2091833, 2099139, 2099393, 2099603, 2101185, 2101283, 2109165, 2110733, 2118039]
set_option maxRecDepth 4096 in
private def listRem : List ℕ := [77093, 78885, 86289, 86543, 86753, 88335, 95993, 96315, 106283, 107025, 115733, 116783, 123375, 124089, 124343, 125183, 126135, 275543, 277125, 277335, 277433, 284025, 284739, 285315, 294653, 296333, 302925, 303893, 305685, 313553, 314183, 322793, 323115, 332453, 473025, 473993, 474203, 475575, 483189, 483653, 493103, 501375, 502089, 502665, 510825, 511793, 513375, 513585, 513683, 521565, 530903, 680925, 681639, 690375, 691665, 701003, 701115, 702585, 718725, 729143, 869925, 870639, 872475, 872783, 880343, 880665, 888825, 890115, 890633, 891375, 898989, 899243, 901035, 908693, 910485, 917889, 919935, 927593, 1068375, 1069665, 1070183, 1071135, 1077825, 1079003, 1087989, 1089825, 1090133, 1097903, 1098533, 1099275, 1099485, 1107143, 1108935, 1116339, 1116593, 1116915, 1117433, 1118385, 1118483, 1276275, 1277243, 1277453, 1278083, 1278825, 1286693, 1288275, 1298033, 1305803, 1305915, 1324493, 1466565, 1467825, 1476015, 1485143, 1486725, 1487033, 1493625, 1494339, 1494803, 1503789, 1504253, 1505625, 1505835, 1505933, 1515383, 1522689, 1523153, 1665533, 1666583, 1673175, 1675725, 1675935, 1682625, 1692789, 1694835, 1701525, 1702239, 1702493, 1703333, 1710975, 1711943, 1713525, 1863465, 1864725, 1871625, 1872593, 1882253, 1882365, 1882883, 1890525, 1892333, 1893285, 1901153, 1901265, 1911975, 1919589, 1919843, 1920053, 2061339, 2062433, 2063483, 2070075, 2070789, 2071365, 2072625, 2072933, 2082383, 2088975, 2090783, 2099715, 2109053, 2117325]

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 198450 ∈ ([76125, 76839, 77093, 77303, 77415, 77933, 78675, 78885, 78983, 85575, 86289, 86543, 86753, 86865, 87383, 88125, 88335, 88433, 95025, 95739, 95993, 96203, 96315, 96833, 97575, 97785, 97883, 104475, 105189, 105443, 105653, 105765, 106283, 107025, 107235, 107333, 113925, 114639, 114893, 115103, 115215, 115733, 116475, 116685, 116783, 123375, 124089, 124343, 124553, 124665, 125183, 125925, 126135, 126233, 132825, 133539, 133793, 134003] : List ℕ)) :
    q % 2182950 ∈ list22 ∨ q % 2182950 ∈ list22DefA ∨ q % 2182950 ∈ list23 ∨ q % 2182950 ∈ listRem := by
  have hfin : ∀ r0 ∈ ([76125, 76839, 77093, 77303, 77415, 77933, 78675, 78885, 78983, 85575, 86289, 86543, 86753, 86865, 87383, 88125, 88335, 88433, 95025, 95739, 95993, 96203, 96315, 96833, 97575, 97785, 97883, 104475, 105189, 105443, 105653, 105765, 106283, 107025, 107235, 107333, 113925, 114639, 114893, 115103, 115215, 115733, 116475, 116685, 116783, 123375, 124089, 124343, 124553, 124665, 125183, 125925, 126135, 126233, 132825, 133539, 133793, 134003] : List ℕ), ∀ j : Fin 11,
      r0 + 198450 * j.val ∈ list22 ∨ r0 + 198450 * j.val ∈ list22DefA ∨ r0 + 198450 * j.val ∈ list23 ∨ r0 + 198450 * j.val ∈ listRem := by decide +kernel
  have h := hfin (q % 198450) hq ⟨(q / 198450) % 11, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have h1 : q % 198450 + 198450 * (q / 198450 % 11) = q % 2182950 := by omega
  rwa [h1] at h

set_option maxRecDepth 4096 in
def H1 : Prop :=
  ∀ r ∈ ([1069553, 1070925, 1071233, 1078793, 1079633, 1080683, 1088453, 1089083, 1090035, 1098015, 1099583, 1106889, 1108725, 1116803, 1125075, 1125789, 1126253, 1267539, 1267793, 1268003, 1268115, 1269683, 1276989, 1277565, 1279035, 1285725, 1286439, 1287015, 1287533, 1288485, 1288583, 1295175, 1296143, 1296353, 1296983, 1297725, 1304625, 1305339, 1305593, 1307175, 1314789, 1315043, 1315253, 1315365, 1315883, 1316933, 1323525, 1324239, 1465275, 1465989, 1466243, 1466453, 1467083, 1468133, 1474725, 1475439, 1475693, 1475903, 1476533, 1477275, 1484889, 1485353, 1485983, 1496175, 1504043, 1504883, 1512525, 1513493, 1513703, 1513815, 1515075, 1515285, 1521975, 1522943, 1663725, 1664693, 1664903, 1673889, 1674983, 1683339, 1683803, 1683915, 1685175, 1685385, 1685483, 1692075, 1693043, 1693365, 1693883, 1694625, 1702703, 1702815, 1704075, 1704285, 1704383, 1712265, 1712783, 1713735, 1720425, 1721393, 1721603, 1862175, 1863143, 1863353, 1864935, 1865033, 1872803, 1874175, 1881789, 1882043, 1883835, 1883933, 1891493, 1891815, 1893383, 1899975, 1900689, 1900943, 1901783, 1902833, 1910139, 1910603, 1910715, 1911233, 1912185, 1912283, 1918875, 2060625, 2061915, 2071253, 2071883, 2072835, 2079525, 2080493, 2081333, 2089943, 2090153, 2091525, 2091735, 2098425, 2100233, 2100975, 2107875, 2108589, 2108843, 2109683, 2110425, 2110635, 2118293, 2118503] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H2 : Prop :=
  ∀ r ∈ ([77415, 85575, 86865, 88125, 96203, 96833, 97785, 105189, 113925, 114893, 115103, 116475, 124553, 124665, 133539, 274575, 275753, 275865, 276383, 286785, 286883, 304103, 304215, 305475, 305783, 312375, 315233, 322539, 323633, 324585, 473739, 474833, 482475, 483443, 484283, 485235, 485333, 491925, 492639, 503925, 511539, 520275, 521453, 522083, 522825, 523133, 672653, 672765, 674025, 674235, 681893, 682103, 683685, 683783, 691089, 691343, 693135, 693233, 700793, 701633, 710243, 710565, 711083, 711825, 712133, 719693, 720015, 728175, 728889, 871215, 872685, 879375, 880089, 882135, 889539, 899453, 899565, 900825, 908439, 909533, 910583, 917175, 927803, 1069343, 1078539, 1079115, 1080375, 1080585, 1087275, 1088243, 1088565, 1096725, 1097439, 1097693, 1106175, 1107353, 1107465, 1107983, 1109033, 1115625, 1118175, 1126043, 1266825, 1268633, 1269375, 1269585, 1279133, 1286903, 1295889, 1296465, 1297935, 1306433, 1307385, 1307483, 1314075, 1316625, 1316835, 1324703, 1468035, 1477485, 1477583, 1484175, 1485465, 1486935, 1494593, 1494915, 1495433, 1496385, 1496483, 1503075, 1504365, 1513239, 1514333, 1664439, 1665015, 1666275, 1666485, 1674143, 1674353, 1674465, 1676033, 1683593, 1684433, 1693253, 1694933, 1711689, 1712153, 1713833, 1721139, 1862889, 1863983, 1872339, 1872915, 1873433, 1874385, 1874483, 1881075, 1883625, 1891239, 1891703, 1893075, 1902525, 1902735, 1909425, 1910393, 2061593, 2061803, 2063175, 2063385, 2071043, 2080239, 2080703, 2080815, 2082075, 2082285, 2089689, 2090265, 2091833, 2099139, 2099393, 2099603, 2101185, 2101283, 2109165, 2110733, 2118039] : List ℕ),
    (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0

set_option maxRecDepth 4096 in
def H3 : Prop :=
  ∀ q : ℕ, q % 2182950 ∈ ([77093, 78885, 86289, 86543, 86753, 88335, 95993, 96315, 106283, 107025, 115733, 116783, 123375, 124089, 124343, 125183, 126135, 275543, 277125, 277335, 277433, 284025, 284739, 285315, 294653, 296333, 302925, 303893, 305685, 313553, 314183, 322793, 323115, 332453, 473025, 473993, 474203, 475575, 483189, 483653, 493103, 501375, 502089, 502665, 510825, 511793, 513375, 513585, 513683, 521565, 530903, 680925, 681639, 690375, 691665, 701003, 701115, 702585, 718725, 729143, 869925, 870639, 872475, 872783, 880343, 880665, 888825, 890115, 890633, 891375, 898989, 899243, 901035, 908693, 910485, 917889, 919935, 927593, 1068375, 1069665, 1070183, 1071135, 1077825, 1079003, 1087989, 1089825, 1090133, 1097903, 1098533, 1099275, 1099485, 1107143, 1108935, 1116339, 1116593, 1116915, 1117433, 1118385, 1118483, 1276275, 1277243, 1277453, 1278083, 1278825, 1286693, 1288275, 1298033, 1305803, 1305915, 1324493, 1466565, 1467825, 1476015, 1485143, 1486725, 1487033, 1493625, 1494339, 1494803, 1503789, 1504253, 1505625, 1505835, 1505933, 1515383, 1522689, 1523153, 1665533, 1666583, 1673175, 1675725, 1675935, 1682625, 1692789, 1694835, 1701525, 1702239, 1702493, 1703333, 1710975, 1711943, 1713525, 1863465, 1864725, 1871625, 1872593, 1882253, 1882365, 1882883, 1890525, 1892333, 1893285, 1901153, 1901265, 1911975, 1919589, 1919843, 1920053, 2061339, 2062433, 2063483, 2070075, 2070789, 2071365, 2072625, 2072933, 2082383, 2088975, 2090783, 2099715, 2109053, 2117325] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 209)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 209)).choose k) = true

theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h22d h23 hrem q hq
  have hq' : q % 198450 ∈ ([76125, 76839, 77093, 77303, 77415, 77933, 78675, 78885, 78983, 85575, 86289, 86543, 86753, 86865, 87383, 88125, 88335, 88433, 95025, 95739, 95993, 96203, 96315, 96833, 97575, 97785, 97883, 104475, 105189, 105443, 105653, 105765, 106283, 107025, 107235, 107333, 113925, 114639, 114893, 115103, 115215, 115733, 116475, 116685, 116783, 123375, 124089, 124343, 124553, 124665, 125183, 125925, 126135, 126233, 132825, 133539, 133793, 134003] : List ℕ) := hq
  have bound : 23 ≤ 2 ^ (3240 * q + 209) :=
    le_trans (by decide : 23 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases route q hq' with h | h | h | h
  · exact witness _ 22 (by decide) (by omega) (lift22 q (column22 _ h))
  · exact witness _ 22 (by decide) (by omega) (lift22 q (h22d _ h))
  · exact witness _ 23 (by decide) (by omega) (lift23 q (h23 _ h))
  · exact hrem q h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
