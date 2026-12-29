import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
# Shared-orbit binary long-division parity certificate for `OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3`

Verifies all 166 column-23 residue rows in `H3` via folded `2^22`-bit
block binary long division along shared `<2>`-orbits modulo divisors of `49308808782358125`.
-/

namespace A249609CertH3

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

private def checkOrbitBase (base : ℕ) (o : Orbit) : Bool :=
  decide (0 < o.1) && decide (o.2.1 < o.1) &&
    ((pick o.2.1 o.2.2 o.2.2.length).2.1 == o.2.1) &&
    checkPathQM o.1 (base / o.1) (base % o.1) (0, o.2.1, 0) o.2.2

private theorem checkOrbitBase_sound {o : Orbit} (h : checkOrbitBase (twoPow exp22) o = true) : OrbitValid o := by
  unfold checkOrbitBase at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, checkPathQM_sound h4, h3⟩

private def checkOrbitsBase (base : ℕ) : List Orbit → Bool
  | [] => true
  | o :: os => checkOrbitBase base o && checkOrbitsBase base os

private theorem checkOrbitsBase_sound : ∀ {os : List Orbit}, checkOrbitsBase (twoPow exp22) os = true → ∀ o ∈ os, OrbitValid o
  | [], _, _, h => by cases h
  | o :: os, h, x, hx => by
    simp only [checkOrbitsBase, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact checkOrbitBase_sound h.1
    · exact checkOrbitsBase_sound h.2 x hx'

private def checkOrbitsW (w : ℕ) (os : List Orbit) : Bool :=
  checkOrbitsBase (twoPow w) os

private theorem checkOrbitsW_sound {os : List Orbit} (h : checkOrbitsW exp22 os = true) : ∀ o ∈ os, OrbitValid o :=
  checkOrbitsBase_sound h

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

private def spec23 : List (Bool × ℕ) :=
  [(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma fallingCol (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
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
        rw [f23]
        simp only [Nat.succ_sub_one]
        ring

private theorem expandCol (w : ℕ) : word w spec23 = (2 ^ (w + 90)).descFactorial 23 := by
  rw [pow_add]
  exact fallingCol (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 49308808782358125 w spec23 ws with
  | some (_, 0) => true
  | _ => false

private theorem checkRow_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  unfold checkRow at h
  cases hcs : checkSteps orbs 49308808782358125 w spec23 ws with
  | none => rw [hcs] at h; cases h
  | some sp =>
    rcases sp with ⟨s, p⟩
    rw [hcs] at h
    cases p with
    | zero =>
      have hst := checkSteps_sound horbs (by decide : 0 < 49308808782358125) hcs
      have hpar : wt (word w spec23 / 49308808782358125) % 2 = 0 := congrArg Prod.snd hst
      rw [expandCol] at hpar
      exact hpar
    | succ _ => cases h

private def checkRows (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 209 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 3240 * r + 209 - 90 + 90 = 3240 * r + 209 by omega] at h1
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
set_option maxRecDepth 4096 in
private def orb0 : Orbit := (23, 5, [
  (1,10,0), (2,20,0), (3,17,1), (4,11,0), (5,22,0), (6,21,1),
  (7,19,0), (8,15,1), (9,7,0), (10,14,0), (11,5,1)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (7436429, 2603423, [
  (241,765409,1), (360,4220038,0), (601,5291931,1), (720,1633454,1), (961,3998639,0), (1080,1310131,1),
  (1321,118763,0), (1440,340162,0), (1681,3351993,1), (1800,4866684,1), (2041,5615254,0), (2160,3573392,0),
  (2401,4968608,0), (2520,7129945,0), (2761,3028670,0), (2880,2926746,0), (3121,4645285,0), (3240,5190007,1),
  (3481,2058701,1), (3600,4543361,1), (3841,1735378,1), (3960,2603423,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (231905038365, 181274830183, [
  (59400,148145538988,0), (67079,4087208849,1), (83160,181274830183,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (231905038365, 201309539878, [
  (23760,2533792708,0), (37919,185578108439,1), (83160,201309539878,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (231905038365, 171977677318, [
  (23760,205106968513,1), (75719,225909419459,1), (83160,171977677318,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (231905038365, 51900364963, [
  (23760,85029656158,0), (30359,84749830889,1), (83160,51900364963,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (231905038365, 104147745148, [
  (22799,125081141909,1), (23760,137277036343,1), (83160,104147745148,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (231905038365, 6069329713, [
  (23760,39198620908,1), (53039,215826591704,0), (83160,6069329713,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (231905038365, 229724781733, [
  (23760,30949034563,1), (45479,165412452929,1), (83160,229724781733,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (231905038365, 2402846893, [
  (23760,35532138088,1), (68159,114998314154,1), (83160,2402846893,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (231905038365, 165561332383, [
  (23760,198690623578,1), (60599,205743763949,0), (83160,165561332383,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (231905038365, 82279794043, [
  (59400,49150502848,1), (59519,64584175379,0), (83160,82279794043,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (231905038365, 8033516938, [
  (59400,206809264108,1), (74639,155329625174,0), (83160,8033516938,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (550905634125, 375959397344, [
  (1455300,192324185969,1), (2210339,462273152722,0), (2626139,357338746222,0), (4365900,375959397344,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (550905634125, 130370488394, [
  (528239,492525322747,0), (4365900,130370488394,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (550905634125, 175951592039, [
  (1455300,543222014789,0), (1571519,83028287107,1), (1779419,30561083857,0), (4365900,175951592039,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (550905634125, 232478016382, [
  (1036681,28672442714,0), (2491981,395942865464,1), (3326400,494814032632,1), (4365900,232478016382,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (550905634125, 237947687354, [
  (1633079,547313297527,0), (2256779,389911687777,0), (4365900,237947687354,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (550905634125, 266480850247, [
  (19861,263923369394,0), (623700,109079240497,1), (2930461,447558580769,1), (3950100,371415256747,1), (4365900,266480850247,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (550905634125, 20924255729, [
  (158879,8435717902,0), (366779,506874148777,0), (1455300,388194678479,0), (4365900,20924255729,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (550905634125, 154699724864, [
  (247079,120929825782,0), (510419,238106579707,1), (718319,185639376457,1), (1164240,117972682589,0), (1342019,28237766707,0), (1455300,521970147614,0),
  (2090459,390261469132,0), (2231460,313850241389,1), (2619540,485243105339,1), (2922059,180392656132,0), (3129959,127925452882,1), (3337859,75458249632,0),
  (4074840,301607893964,1), (4365900,154699724864,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (550905634125, 325877066969, [
  (1038539,385646150347,1), (4365900,325877066969,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (550905634125, 376280913539, [
  (1455300,192645702164,1), (3140219,290304846982,1), (3556019,185370440482,1), (4365900,376280913539,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (550905634125, 279084094589, [
  (1911719,80675673382,1), (2535419,474179697757,1), (4365900,279084094589,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (550905634125, 381201717277, [
  (207900,328734514027,1), (389221,154477136729,1), (3299821,338112348104,1), (3742200,538603327027,0), (4365900,381201717277,1)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (550905634125, 115067877382, [
  (235501,146909140139,0), (415800,10133470882,0), (623581,318302004089,1), (1690801,514179562889,0), (1690920,55605047032,0), (1898820,3137843782,0),
  (1954260,172781800957,1), (2369941,538664257739,1), (2370060,67847394457,0), (2522520,396641868157,0), (2730420,344174664907,0), (3146101,330544351514,0),
  (3534181,501937215464,0), (3825241,355029046364,0), (4365900,115067877382,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (550905634125, 362523252472, [
  (719161,158935965719,0), (4365900,362523252472,1)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (550905634125, 248706113879, [
  (1455300,65070902504,1), (2910600,432341325254,0), (3050579,454446117352,0), (3466379,349511710852,0), (3882179,244577304352,1), (4365900,248706113879,1)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (550905634125, 389672245882, [
  (129481,345860535089,1), (4365900,389672245882,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (550905634125, 511851274777, [
  (415800,406916868277,0), (623700,354449665027,1), (1447621,121088916479,0), (2902921,488359339229,0), (4365900,511851274777,0)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (550905634125, 547723241519, [
  (36839,142571150872,0), (868439,483607971997,0), (2910600,180452818769,1), (4365900,547723241519,1)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (550905634125, 176932171027, [
  (143521,37618365854,1), (1039500,465501788902,1), (1598821,404888788604,0), (4365900,176932171027,0)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (550905634125, 451854885089, [
  (291060,304946715989,1), (1558739,237892286782,0), (1746360,121311504614,1), (1822079,355069040707,1), (2029979,302601837457,0), (2237879,250134634207,0),
  (2522520,464097232514,0), (3201660,488581927364,0), (3402119,507223930132,0), (4365900,451854885089,0)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (550905634125, 292488846719, [
  (188039,320113991347,0), (4365900,292488846719,0)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (550905634125, 147064598519, [
  (1265339,374733340747,1), (4365900,147064598519,1)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (550905634125, 58349839852, [
  (2449321,81765012629,1), (4365900,58349839852,0)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (550905634125, 63594047894, [
  (1945739,269073103372,1), (4365900,63594047894,0)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (550905634125, 507846070882, [
  (26341,87923284364,1), (207900,455378867632,0), (415800,402911664382,0), (1190581,51196242089,0), (1481641,455193707114,1), (2645881,418466664839,0),
  (3201660,250756774957,1), (3409560,198289571707,0), (4101181,234831453464,0), (4365900,507846070882,1)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (550905634125, 75465415094, [
  (1000739,353813281972,0), (1208639,301346078722,1), (1455300,442735837844,1), (1832339,143944468972,1), (2040239,91477265722,0), (2910600,259100626469,0),
  (4365900,75465415094,0)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (550905634125, 438199224382, [
  (356281,496107526214,0), (831600,228330411382,1), (1811581,312472314839,1), (4365900,438199224382,1)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (550905634125, 407266649632, [
  (415800,302332243132,0), (623700,249865039882,0), (907081,184749123089,0), (1198141,37840953989,0), (3146220,531439030657,0), (3409560,97710150457,1),
  (3429601,196991470514,1), (3817681,368384334464,0), (4365900,407266649632,1)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (550905634125, 353605901722, [
  (378961,25383084719,1), (415800,248671495222,1), (831600,143737088722,1), (1834261,392653507469,0), (3289561,209018296094,0), (4365900,353605901722,0)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (550905634125, 509833794539, [
  (3215819,146382953482,0), (3839519,539886977857,0), (4365900,509833794539,1)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (550905634125, 180454870207, [
  (11221,518631325589,0), (540540,44040141757,0), (748440,542478572632,0), (1372140,385076962882,1), (1757581,188087945114,1), (1787940,280142556382,1),
  (2921821,151360902839,0), (4365900,180454870207,1)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (550905634125, 175630075844, [
  (17939,244731270472,1), (4365900,175630075844,1)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (550905634125, 255464767477, [
  (86821,398953105004,0), (1542121,215317893629,1), (3534300,465333580477,0), (4365900,255464767477,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (550905634125, 226982439757, [
  (1943881,446025195839,0), (4365900,226982439757,1)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (550905634125, 235922174407, [
  (55440,405566131582,0), (207900,183454971157,1), (623700,78520564657,1), (633661,251525563589,1), (1700881,447403122389,1), (2051280,452786614507,1),
  (2380021,471887817239,1), (2467080,347852208007,0), (3156181,263767911014,1), (3544261,435160774964,1), (3742200,393323784157,0), (4365900,235922174407,0)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (550905634125, 92159525219, [
  (1945739,375173447722,1), (4365900,92159525219,0)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (550905634125, 9200918107, [
  (3531481,159257481914,1), (4365900,9200918107,1)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (550905634125, 412636975589, [
  (1455300,229001764214,0), (1571519,17735767507,1), (2403119,358772588632,0), (4365900,412636975589,1)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (550905634125, 197146928894, [
  (1455300,13511717519,1), (1813439,273428088622,0), (2437139,116026478872,0), (2852939,11092072372,0), (4365900,197146928894,1)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (550905634125, 22090752757, [
  (16081,362554645214,0), (207900,520529183632,0), (831600,363127573882,1), (1471381,178919433839,0), (4365900,22090752757,0)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (550905634125, 371500568354, [
  (1455300,187865356979,0), (2540279,504904036402,1), (2748179,452436833152,1), (4365900,371500568354,1)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (550905634125, 181929673379, [
  (725879,432878571352,1), (1141679,327944164852,0), (1455300,549200096129,1), (1557479,223009758352,0), (2910600,365564884754,1), (4365900,181929673379,1)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (550905634125, 42398711039, [
  (1288019,303369802732,1), (4365900,42398711039,0)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (550905634125, 445872293632, [
  (242881,329166424964,0), (4365900,445872293632,1)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (550905634125, 30205827644, [
  (1095239,227493363247,1), (4365900,30205827644,0)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (550905634125, 113927944357, [
  (3871681,292810362914,0), (4365900,113927944357,1)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (550905634125, 245695874339, [
  (437519,172545124132,0), (1061219,15143514382,1), (1269119,513581945257,0), (1455300,62060662964,0), (4365900,245695874339,1)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (550905634125, 284394312352, [
  (3356521,315482554379,0), (4365900,284394312352,1)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (550905634125, 377054112277, [
  (3243121,71006586104,0), (4365900,377054112277,0)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (550905634125, 39533077657, [
  (263340,156709831582,1), (471240,104242628332,0), (641221,238170275489,1), (1417381,30050369264,1), (1635480,361331924257,0), (1805461,201443233214,1),
  (2096521,54535064114,1), (2872681,397320792014,0), (3326400,301869093907,0), (3551821,421805486864,1), (3797640,366578644582,1), (4005540,314111441332,1),
  (4365900,39533077657,1)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (550905634125, 536930042722, [
  (207900,484462839472,1), (265561,42077194844,1), (1720861,409347617594,1), (4365900,536930042722,1)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (550905634125, 505053449354, [
  (1455300,321418237979,1), (1784279,19945321777,0), (2200079,465916549402,1), (4365900,505053449354,1)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (550905634125, 280617479519, [
  (925139,215983759372,1), (4365900,280617479519,1)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (550905634125, 516349319482, [
  (677581,242728032539,0), (3588181,426363243914,0), (3950100,70378091857,0), (4365900,516349319482,1)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (550905634125, 34502131964, [
  (1067220,230379690764,1), (1273979,176929405957,1), (1634339,453256676407,1), (1897679,19527796207,1), (2854019,329084295382,1), (2910600,218137343339,1),
  (3201660,71229174239,0), (3477719,171682685632,1), (3685619,119215482382,1), (4365900,34502131964,1)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (550905634125, 58771304969, [
  (471539,490995317347,1), (4365900,58771304969,0)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (550905634125, 48376792379, [
  (1066079,328151545102,0), (4365900,48376792379,0)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (550905634125, 443057354039, [
  (1099019,503491743982,1), (1455300,259422142664,0), (1514819,398557337482,0), (4365900,443057354039,0)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (550905634125, 148624766902, [
  (11221,454971118979,0), (207900,96157563652,0), (831600,489661588027,1), (1466521,271335907604,0), (4365900,148624766902,1)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (550905634125, 115153232879, [
  (3390779,517386023227,1), (4365900,115153232879,0)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (550905634125, 25704600914, [
  (1174619,239807756107,1), (4365900,25704600914,1)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (550905634125, 379248755339, [
  (1344719,369660051757,1), (4365900,379248755339,1)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (550905634125, 288030017729, [
  (1455300,104394806354,1), (3220679,39957515902,0), (3428579,538395946777,0), (3844379,433461540277,0), (4365900,288030017729,0)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (550905634125, 101278572464, [
  (1644419,308449960507,1), (1746360,321640826114,1), (2522520,113520919889,0), (2919539,353921536657,0), (4014479,261229477582,1), (4365900,101278572464,0)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (550905634125, 85981689097, [
  (322261,309182956844,0), (623700,479485713472,0), (831600,427018510222,0), (1777561,125547745469,1), (4365900,85981689097,0)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (550905634125, 297311589644, [
  (1038539,279545805997,1), (1662239,122144196247,1), (4365900,297311589644,1)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (550905634125, 164479678282, [
  (396781,363932571764,1), (679140,176722025707,1), (831600,505516499407,1), (1039500,453049296157,0), (1075921,388417266614,0), (1843380,433811321632,1),
  (1852081,180297360389,0), (2240161,351690224339,0), (3307381,547567783139,0), (4365900,164479678282,0)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (8263584511875, 4251938998072, [
  (78059,2008843975136,1), (81900,2674362872947,0), (981540,3309610054747,1), (1832040,220681230997,0), (2002259,3459819395261,1), (2228940,2994806835247,0),
  (2229059,7383350035136,0), (2268000,5116714640572,1), (2349900,6772715063572,0), (2380140,800931170497,1), (2569259,154696660886,1), (2588940,6428381883997,1),
  (2653679,5030337679211,0), (2673659,7789188246761,0), (2913059,4525403308886,0), (3196559,1615339950761,0), (3415979,4934147806586,0), (3540240,6427828869997,1),
  (3570959,1824729814136,0), (3646440,7667083867747,1), (3685500,7273987691197,1), (3767400,4259266433572,1), (3982979,1629025072211,1), (4780559,234952817636,0),
  (5063940,6590780370247,0), (5120759,3066315370886,1), (5215140,5834049837997,0), (5508659,3479308201136,0), (5687759,8024777148386,0), (6035400,4405469509822,0),
  (6250979,2779985459711,0), (7256459,3156111019136,1), (7332059,990853828886,1), (7955759,912153024011,1), (8040179,5428507759211,0), (8182559,7709973928886,1),
  (8522759,8026332500261,1), (8866559,1977736937636,1), (8900640,6700380832372,1), (9085979,4577972227211,1), (9109440,471384202747,1), (9493740,5284645241872,1),
  (9524459,5744216539136,0), (9639000,741509816197,1), (9652979,4147139757836,1), (10053540,5331567492247,0), (10734059,2358008127011,0), (11442179,4280658075461,0),
  (11761740,7945852299997,0), (12019140,5913372783622,0), (12434940,5808438377122,0), (12552059,434827877636,0), (12555900,7789915189822,0), (12586140,5410994127997,1),
  (12642959,5350712514761,0), (13285559,2395336572011,1), (13569059,203845780136,0), (14277179,4641499710461,0), (14476259,1885803297761,1), (14580659,3771714353636,0),
  (14820059,3382219680761,1), (14854140,5916483487372,1), (15062940,3280349688997,1), (15156540,1888018440997,1), (15606479,1599473386586,0), (17027759,1923131742761,0),
  (17594759,1492299273386,0), (17715240,7161954954997,1), (17821440,7323351103372,0), (18275040,1101010392247,1), (18539640,2112092801122,1), (18724979,1205969362211,1),
  (19132740,2492788626247,0), (19598940,1057751859622,1), (20089440,7469554179622,1), (20514179,3854491661711,1), (20656440,2655740126497,1), (20773559,3349557291386,1),
  (20777400,4996503222322,0), (20992979,1279070900336,1), (21016440,3215024910247,0), (21400740,3357564268747,1), (21546000,7437299638072,0), (21714959,253824420386,1),
  (21998459,4170200441636,1), (22924559,7286918218886,0), (23045400,5501992581697,1), (23369159,6974183864261,0), (23652659,5860551921761,0), (23774940,1868732077747,0),
  (24111479,885566875961,0), (24175559,2201707607636,1), (24493140,2765340588622,1), (24549959,1333238621636,0), (24678479,2610452105336,0), (25116959,3776696417261,1),
  (25192440,433142297122,1), (25313400,3133191676072,0), (25816259,7281318952136,1), (25936740,4727829270622,1), (26042940,7044943117747,1), (26043059,6893414194511,0),
  (26099759,1496965329011,0), (26649000,1838032888072,1), (26727059,83318353886,0), (26730900,1697601895447,1), (27384959,4209084238511,1), (27611640,1978332539872,0),
  (28311059,6966515732636,0), (28877940,6688767538372,0), (29039159,1228714038011,1), (29218259,1103461304636,1), (29322659,6582235191761,0), (29331540,8011438772872,0),
  (29606159,6187175815511,1), (29767500,1051024839322,0), (30295440,4175318908372,0), (30348479,98558827211,0), (30503459,3815580214136,1), (31146059,3015921970136,1),
  (31185000,4645443022447,1), (31429559,6573011708261,1), (31713059,788658085136,0), (31890240,6458935907497,1), (31996440,5901759489622,1), (32714640,7876226849872,1),
  (32899979,495173555336,0), (32923440,4521520485247,1), (33247559,1775541193886,1), (33867540,5429554660372,0), (34831440,8060587892122,1), (34831559,395154060761,1),
  (35191440,5386296127747,0), (35559659,5795227143011,1), (35575740,858113805622,1), (35799059,3609301054511,1), (36018479,101669530961,1), (36041940,3734512436497,1),
  (36082559,7166390792636,0), (36135540,8090761718497,1), (36369900,1061462978572,0), (36702540,7588383062872,1), (37099440,302492739622,1), (37220400,4798973534197,1),
  (37250640,5653629020497,0), (37383059,2228913921386,0), (37553040,3062309106622,0), (37666559,5786003659511,0), (37723259,6497421607136,0), (37950059,1650036386,1),
  (38309940,4599288078997,1), (38394659,48201964886,0), (38970540,8093872422247,0), (39201059,6772886768261,1), (39261240,7473025329997,0), (39291959,4143759459761,1),
  (39420479,3624541527836,0), (39727440,6756561129622,0), (40824000,1135013840572,0), (40841759,6103917582761,1), (40905900,7461735944197,0), (40926179,4153119221711,1),
  (41125259,1756709092136,0), (41144940,6039543915247,1), (41635440,3109902873997,1), (41786640,7023894022372,0), (42089040,7306864373497,1), (42202440,6918959615872,0),
  (42323400,6026146163572,1), (42946740,75771812497,1), (42977459,2241564116636,1), (43052940,4548603358372,0), (43506540,2637698044747,1), (43797240,4891141217497,1),
  (43942500,348005791822,1), (43960259,5710413558386,0), (44024400,6674727895447,0), (44263440,5252535866497,0), (44328179,490265556086,1), (44470440,2753727294622,0),
  (44587559,8248915697636,0), (44591400,5813062956697,1), (44621640,1278424196122,1), (44830440,4750157210872,1), (44924040,4076398529122,0), (45090479,394075683461,0),
  (45528959,3356751411011,0), (45774540,3502473687247,0), (46171559,6868528564511,1), (46455059,5395610338886,0), (46738440,5414934352747,0), (46795259,6789827759636,0),
  (47163179,3366111172961,0), (47362259,969701043386,1), (47628000,3010768201822,0), (47740140,491416147372,1), (47948940,3963149162122,1), (48208979,571659086,1),
  (48273059,2035284957011,1), (48363959,5873310744761,0), (48647459,2963247386636,1), (48930959,2568188010386,0), (49127400,3231178844197,0), (49290059,6475024540136,0),
  (50018159,7922948508011,0), (50423940,4125547648372,1), (50544900,717730214197,1), (51395400,5892385902322,0), (52843140,1718588776747,0), (53116679,3692735066711,1),
  (53136659,7529444483636,1), (53400179,2579103124211,1), (53420159,6775098824261,1), (53663400,8194306677322,1), (54162479,2482913251586,1), (54226559,5595485398886,0),
  (54563040,4158832178497,0), (54960059,1807413563261,0), (55080900,4602999197947,0), (55668179,6604353776711,0), (55704240,2964060244372,0), (55931400,76925241697,0),
  (55961640,931580727997,1), (56150759,5609315686511,0), (56170440,451164628372,1), (56377440,826646321497,0), (56713979,3598100545961,1), (56778059,1680664729511,0),
  (56831040,1790031272872,0), (57227940,7438447142122,0), (57348900,5108488557322,1), (57564479,7083644097836,1), (57681540,3371824129747,1), (58002959,1782735313511,0),
  (58078559,1413909538886,0), (58645559,5294512467011,1), (58702259,1335208734011,1), (58985759,221576791511,0), (59099040,6966242312872,1), (59647140,7187205969247,0),
  (59832479,3204596521586,1), (60062940,7082271562747,1), (60115979,2809537145336,1), (60180059,6281395575761,1), (60183900,1878022712947,1), (60214140,5606968464247,0),
  (60399479,1695905202836,1), (60516540,141358285372,0), (61197059,1020405514511,0), (61273440,4552627522747,0), (61925159,312611783636,0), (62370000,5038947046822,1),
  (62690940,1320606326497,1), (62784540,1724706494122,1), (63517979,1302401178461,0), (63541440,28108918372,1), (63956459,3905790622886,0), (64032059,1021960866386,0),
  (64492740,3620418735622,1), (64598940,3781814883997,0), (65307179,2513778345461,1), (65488500,4251938998072,1)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (8263584511875, 6514661284897, [
  (194339,8233670945036,0), (584939,5070569118536,1), (868439,3597650892911,0), (1151939,7514026914161,0), (1435439,2807532140411,0), (1701000,6803956733647,1),
  (2387700,4834224555772,0), (3118500,5727653236147,0), (3703439,4677065094161,0), (4655700,4621141348897,1), (5580839,5757550760036,0), (6147839,4967432007536,0),
  (6538439,7552910711036,1), (8341200,5487472343272,1), (10223939,2417138819786,0), (11340000,1497096136147,0), (11907000,8180443143022,0), (12757500,7247232018022,0),
  (12775439,6765902662286,1), (13058939,3496553021036,0), (14369339,1055722041911,1), (15025500,7393435094272,1), (16177439,3103048996661,0), (17293500,2868916489897,0),
  (17413200,3916566949522,1), (18445439,7487585932286,1), (19012439,5978894613536,1), (21098700,112176263272,0), (22396500,143940004897,1), (23441339,988841911286,0),
  (26276339,990397263161,1), (26843339,7745290456286,0), (28084439,5912014482911,0), (30737700,7739621858272,0), (33470939,6669470846036,1), (35154000,7702950117397,1),
  (35631839,8073469701911,1), (35721000,4685567479897,1), (36571500,3033783788647,0), (37541700,2788936840147,0), (37989000,4472484273022,0), (38108700,6597993582022,1),
  (39424439,8073953589161,1), (39707939,5882462797286,1), (39991439,7643121119786,0), (40376700,2432761260772,1), (41107500,3685476224272,1), (41868839,7286461653161,1),
  (43942500,7640736042397,1), (44062200,65515707022,1), (44136839,1970268944411,0), (44703839,1539436475036,0), (44793000,4551807218647,1), (46210500,7786939118647,1),
  (47180700,7542092170147,0), (49448700,3017573565772,0), (49896000,2186117016772,1), (51614939,7254283151036,0), (53014500,1399108968022,0), (53492339,789756871286,1),
  (55402200,7982256750772,0), (55849500,2120792238022,1), (56043839,6934952129411,1), (56819700,1875945289522,1), (61922700,8133125882647,1), (61997339,2590854342536,1),
  (62280839,6147944080661,0), (63238439,3991154917286,1), (63805439,3201036164786,1), (65488500,6514661284897,1)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (14874452121375, 10740427569194, [
  (6547921,8369172962488,1), (17774521,9785787450238,1), (34614421,11910709181863,0), (43470961,11706087089188,1), (71600760,6002639115719,1), (110893860,1044488408594,1),
  (117879300,10740427569194,1)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (14874452121375, 9838945622444, [
  (3157261,9049235016313,1), (19997161,11174156747938,1), (25610461,11882463991813,0), (39293100,4880794915319,0), (78586200,14797096329569,1), (115423261,8340927772438,0),
  (117879300,9838945622444,1)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (14874452121375, 12763753716344, [
  (6985440,7585240755569,0), (24431101,112805283313,0), (38027761,3150656351488,1), (88359409,1627411546378,0), (117879300,12763753716344,1)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (14874452121375, 9833895520633, [
  (2263140,2658630710458,0), (7876440,3366937954333,1), (9230760,10668124052308,0), (10121760,9600041700433,0), (14170259,2638919017904,1), (15735060,10308348944308,1),
  (21348360,11016656188183,0), (22028879,13546850573579,0), (30885419,10965464173679,1), (31683960,13501353027808,1), (53463359,12555220432154,0), (61321979,8588699866454,0),
  (70178519,6007313466554,0), (71924879,8431298256704,0), (100615079,3630549159329,0), (111217979,3473147549579,1), (112266000,9125588276758,0), (117879300,9833895520633,1)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (14874452121375, 4257579935624, [
  (3492720,9105549515924,1), (35879641,568499089573,0), (41492941,1276806333448,1), (42785820,4147398808799,1), (67937821,5274807221098,0), (117879300,4257579935624,0)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (14874452121375, 9039440839829, [
  (934621,953458455133,1), (2823541,7613795141983,1), (3197761,8652645766333,0), (10165381,1787686986808,1), (27005281,3912608718433,1), (32618581,4620915962308,0),
  (33509581,3552833610433,1), (36673560,445312947479,1), (39293100,4081290132704,0), (44736181,4969448098183,0), (48149640,1499903732804,1), (49896000,3923888522954,1),
  (75966660,10361614361729,0), (87023041,3363951678733,1), (87442740,11416205147054,0), (89189100,13840189937204,1), (103862941,5488873410358,1), (107587321,14411296088758,1),
  (109476241,6197180654233,0), (110020680,13005961405529,1), (117879300,9039440839829,1)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (14874452121375, 14514441196424, [
  (21670621,6624106079698,0), (27283921,7332413323573,0), (39293100,9556290489299,0), (89624748,8589038562644,1), (117879300,14514441196424,0)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (14874452121375, 14808925299029, [
  (5239080,7206427548104,0), (7858620,10842404733329,0), (18336661,10186658213608,0), (18461520,10685003123579,0), (23949961,10894965457483,0), (38900941,6359550502258,0),
  (39293100,9850774591904,1), (40789861,13019887189108,1), (41164081,14058737813458,1), (44532180,2248276840979,1), (46403161,13728194432983,1), (47151720,5884254026204,1),
  (50127541,7776164990008,0), (52390681,600900179833,0), (53745001,7902086277808,1), (56008260,3302867626304,0), (57754620,5726852416454,0), (76198201,10735315253308,1),
  (82702501,10375540145308,1), (83825280,12164578255229,1), (93929101,11792154633058,0), (95301360,13219169040554,0), (117879300,14808925299029,0)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (14874452121375, 14220157859938, [
  (13596660,2383556806738,1), (16839900,1470627470188,1), (22453200,2178934714063,0), (27619499,1495229381969,1), (34604939,11191168542569,0), (73898039,6233017835444,1),
  (117879300,14220157859938,0)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (14874452121375, 8021048476933, [
  (4722300,9797438072683,0), (5069099,1737437071154,0), (44362199,11653738485404,1), (49601279,4051240734479,0), (53513460,7832166545233,1), (61077359,5105831519804,1),
  (62823719,7529816309954,0), (79691040,4713366077758,0), (81579960,11373702764608,1), (81954180,12412553388958,1), (83655299,6695587778279,0), (87567480,13120860632833,1),
  (88894379,13967542148729,0), (91513919,2729067212579,0), (96530940,6838287809383,0), (104407380,371330243083,1), (110020680,1079637486958,0), (117879300,8021048476933,1)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (14874452121375, 6401103675674, [
  (50331648,4081628828894,1), (74231521,2791407989323,1), (78586200,11359254382799,1), (79844821,3499715233198,1), (96684721,5624636964823,0), (117879300,6401103675674,0)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (14874452121375, 12077791894198, [
  (10047359,3356097988874,0), (13540079,8204067569174,0), (16839900,14202713625823,1), (22453200,36568748323,1), (52833179,3245916862049,1), (65737980,6159491367598,1),
  (116069628,3185663189788,0), (117879300,12077791894198,1)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (14874452121375, 1945970355344, [
  (6985440,11641909515944,0), (42620461,14136417714988,1), (59460361,1386887325238,1), (62703601,473957988688,0), (113035249,4046045926078,0), (117879300,1945970355344,0)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (14874452121375, 6177593389829, [
  (20831580,5343364858154,0), (28690200,1376844292454,1), (67983300,11293145706704,1), (70364581,6484049754058,1), (75977881,7192356997933,1), (79345861,1667560495708,1),
  (91926781,10385361081433,0), (92817781,9317278729558,0), (104044381,10733893217308,1), (117879300,6177593389829,0)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (14874452121375, 8107909494854, [
  (30958081,11303711930233,0), (34054020,10752256538654,0), (39293100,3149758787729,1), (41912640,6785735972954,0), (45909061,6768296975008,0), (52515540,6628334363204,1),
  (53411281,14136940905733,1), (59024581,14845248149608,0), (65012101,1717953896458,1), (72870721,8659364886433,1), (78586200,13066060201979,0), (83206321,11144061726058,1),
  (90062280,14120650987304,0), (117879300,8107909494854,1)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (14874452121375, 6962025775874, [
  (3640021,12506260228723,1), (14866621,13922874716473,0), (26093221,465037082848,0), (39293100,2003875068749,1), (42785820,6851844649049,0), (61394641,4258415877823,1),
  (67007941,4966723121698,1), (78234541,6383337609448,0), (78586200,11920176482999,0), (82078920,1893693941924,0), (117879300,6962025775874,0)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (14874452121375, 13444873409444, [
  (32307660,13665235663094,0), (39293100,8486722702319,0), (65742721,1434481092613,0), (71600760,8707084955969,0), (74599261,1229858999938,1), (78586200,3528571995194,0),
  (85825861,2646473487688,0), (88195921,4267710068113,0), (97052461,4063087975438,1), (117879300,13444873409444,0)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (14874452121375, 2738214955198, [
  (11226600,4154829442948,0), (16839900,4863136686823,0), (53853779,2344434915299,0), (93146879,12260736329549,0), (117879300,2738214955198,0)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (14874452121375, 1666850662738, [
  (20083140,2878843057813,1), (70414788,6980061703078,0), (93629639,10510048849469,0), (100615079,5331535888694,1), (117879300,1666850662738,0)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (14874452121375, 2837620604233, [
  (10240139,4441882911404,0), (14950980,13176657770383,0), (15479219,11713837281854,1), (18098759,475362345704,0), (22827420,6709700204083,0), (26177580,14593272258133,0),
  (26955299,12768428067179,0), (28440720,7418007447958,0), (41912640,193273560433,0), (45280620,9542929179583,1), (49533239,14358184325654,0), (57391859,10391663759954,0),
  (64365840,3026502535933,1), (69979140,3734809779808,0), (75592440,4443117023683,0), (96684959,5433513052829,0), (105541499,2852126652929,1), (117879300,2837620604233,0)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (14874452121375, 4557976648948, [
  (27318179,992211995174,1), (77649827,2729405908769,0), (117879300,4557976648948,0)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (14874452121375, 12252787644358, [
  (9337680,7009065445258,1), (11260739,3540400964654,1), (18568440,7843293976933,0), (22827420,1250415122833,1), (28440720,1958722366708,0), (34054020,2667029610583,0),
  (41912640,9608440600558,1), (50553839,13456702378904,1), (58412459,9490181813204,1), (67268999,6908795413304,0), (69015359,9332780203454,0), (89846939,8498551671779,0),
  (95086019,896053920854,1), (117879300,12252787644358,1)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (14874452121375, 9157825929344, [
  (6985440,3979312968569,1), (46278540,13895614382819,0), (56398561,11955503315863,0), (59641801,11042573979313,1), (65255101,11750881223188,1), (73238461,14080425047488,1),
  (78586200,14115976636469,1), (84465061,622587413863,0), (117879300,9157825929344,0)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (14874452121375, 10953944400583, [
  (2245320,2312596025308,1), (8425739,7980557283329,1), (18194220,5505600108808,1), (19085220,4437517756933,1), (24698520,5145825000808,1), (37115939,3179808185954,0),
  (68550419,2188178044529,0), (73789499,9460132414979,1), (76409039,13096109600204,1), (85265579,10514723200304,1), (87011939,12938707990454,1), (93162960,421528113883,0),
  (95051880,7081864800733,0), (101039400,8829022668958,0), (108007020,1964063889433,0), (117879300,10953944400583,0)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (14874452121375, 11042051973598, [
  (20854379,5159061882374,0), (24347099,10007031462674,0), (52141320,2085900378823,1), (80207820,5627436598198,0), (102933299,90730048424,0), (117879300,11042051973598,0)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (14874452121375, 9608566902719, [
  (6985440,4430053941944,0), (12002461,13545695072863,0), (15245701,12632765736313,0), (65577349,12559731019453,0), (115908997,5039715382543,0), (117879300,9608566902719,1)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (14874452121375, 7847471207683, [
  (5613300,8555778451558,1), (7201019,7079075336579,0), (35891219,2278326239204,1), (46494119,2120924629454,0), (67325699,1286696097779,1), (72564779,8558650468229,1),
  (81579960,11200125495358,1), (94535100,6082324584058,0), (100148400,6790631827933,0), (104407380,197752973833,1), (106652700,6430856719933,1), (114477419,7236476946329,0),
  (116988300,8915553559558,1), (117879300,7847471207683,1)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (14874452121375, 13723140376499, [
  (39293100,8764989669374,0), (78586200,3806838962249,0), (84267421,14155244286598,1), (95494021,697406652973,1), (106720621,2114021140723,0), (117879300,13723140376499,0)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (14874452121375, 8422889187358, [
  (4762919,6304945601354,1), (14950980,3887474232133,1), (16238999,7359536386679,0), (38816939,8949292645154,1), (45280620,253745641333,0), (46634940,7554931739308,0),
  (57278459,4825370469704,1), (63474840,9679853470933,1), (75592440,10028385606808,1), (85968659,24621372329,0), (117879300,8422889187358,0)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (14874452121375, 2911792224448, [
  (11226600,4328406712198,0), (27397559,7863507722624,1), (30890279,12711477302924,1), (54511380,10451329331473,1), (70183379,7753326595799,0), (76964580,13284558306973,1),
  (105983759,12821658429749,0), (117879300,2911792224448,0)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (14874452121375, 12994132436069, [
  (12342661,14637303232813,0), (23569261,1179465599188,0), (39293100,8035981728944,1), (89624748,6047050262639,0), (117879300,12994132436069,1)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (14874452121375, 5499621728924, [
  (4229701,5456783390473,1), (35800380,10567953562874,1), (50757721,10666776673198,0), (67597621,12791698404823,1), (117879300,5499621728924,0)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (14874452121375, 6929912551438, [
  (13596660,9967763619613,0), (49052099,12313012742969,1), (56037539,7134499782194,1), (106369187,13258905836639,0), (117879300,6929912551438,0)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (24350029028325, 252426118976, [
  (45241,7579605748777,1), (249480,21123879571826,0), (294721,622454597827,1), (401641,21990847418602,0), (651121,15033696267652,1), (793681,11058181324252,0),
  (1150081,1119393965752,0), (1292641,21493908050677,0), (1399561,18512271843127,1), (1542121,14536756899727,1), (1746360,252426118976,0)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (24350029028325, 19969698764077, [
  (142560,15994183820677,1), (392040,9037032669727,1), (709679,12186827698076,1), (748440,23448274339552,1), (959159,8708252122601,0), (997920,16491123188602,0),
  (1140480,12515608245202,1), (1247400,9533972037652,0), (1389960,5558457094252,0), (1496880,2576820886702,1), (1639440,22951334971627,1), (1746360,19969698764077,1)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (24350029028325, 3674801545477, [
  (22799,13039284953726,1), (498960,14110528271902,0), (748440,7153377120952,1), (997920,196225970002,0), (1104840,21564618790777,1), (1247400,17589103847377,1),
  (1354320,14607467639827,0), (1519679,16517860529201,1), (1603800,7650316488877,0), (1746360,3674801545477,1)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (24350029028325, 14041781719027, [
  (249480,7084630568077,1), (476399,19790196446051,0), (498960,127479417127,1), (605880,21495872237902,1), (725879,16311620870576,0), (748440,17520357294502,1),
  (855360,14538721086952,0), (997920,10563206143552,1), (1247400,3606054992602,1), (1354320,624418785052,0), (1496880,20998932869977,0), (1603800,18017296662427,0),
  (1746360,14041781719027,0)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (24350029028325, 23735045674402, [
  (385679,18923989879826,0), (498960,9820743372502,0), (605880,6839107164952,1), (635159,15445414304351,1), (748440,2863592221552,1), (997920,20256470098927,0),
  (1104840,17274833891377,0), (1354320,10317682740427,0), (1496880,6342167797027,0), (1603800,3360531589477,1), (1746360,23735045674402,1)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (24350029028325, 10975685460802, [
  (106920,7994049253252,1), (356400,1036898102302,1), (498960,21411412187227,1), (605880,18429775979677,0), (748440,14454261036277,0), (997920,7497109885327,1),
  (998039,12860543916251,0), (1104840,4515473677777,0), (1247400,539958734377,0), (1247519,9381968340776,1), (1354320,21908351555152,1), (1746360,10975685460802,0)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (24350029028325, 18551555587627, [
  (106920,15569919380077,1), (356400,8612768229127,0), (498960,4637253285727,1), (605880,1655617078177,1), (855360,19048494955552,1), (907319,19405215749951,0),
  (997920,15072980012152,0), (1104840,12091343804602,1), (1156799,15926640174476,0), (1247400,8115828861202,0), (1746360,18551555587627,0)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (24350029028325, 22291368064027, [
  (106920,19309731856477,0), (748440,1419914611177,0), (855360,22788307431952,1), (997920,18812792488552,0), (1104840,15831156281002,0), (1179479,10358169391601,0),
  (1247400,11855641337602,1), (1354320,8874005130052,1), (1428959,6879593816126,1), (1746360,22291368064027,1)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (24350029028325, 17962299420127, [
  (142560,13986784476727,0), (249480,11005148269177,0), (641520,72482174827,1), (748440,21440874995602,1), (891000,17465360052202,0), (997920,14483723844652,1),
  (1140480,10508208901252,1), (1231319,24313719625226,0), (1247400,7526572693702,0), (1389960,3551057750302,0), (1480799,20835144049751,1), (1496880,569421542752,1),
  (1639440,20943935627677,0), (1746360,17962299420127,0)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (24350029028325, 6880355096677, [
  (6599,2259825462926,1), (142560,2904840153277,0), (392040,20297718030652,0), (641520,13340566879702,0), (748440,10358930672152,0), (891000,6383415728752,0),
  (1140480,23776293606127,0), (1496880,13837506247627,0), (1503479,5738401038401,1), (1746360,6880355096677,1)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (24350029028325, 8019583687177, [
  (106920,5037947479627,1), (249480,1062432536227,0), (294959,15940389485051,0), (356400,22430825357002,1), (498960,18455310413602,1), (544439,12461813909576,1),
  (605880,15473674206052,0), (748440,11498159262652,1), (855360,8516523055102,0), (997920,4541008111702,0), (1104840,1559371904152,0), (1247400,21933885989077,0),
  (1354320,18952249781527,1), (1496880,14976734838127,0), (1603800,11995098630577,0), (1746360,8019583687177,1)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (193367877577875, 54868346602757, [
  (2415539,140427576411466,1), (5783519,157001965918141,1), (16839900,27244364091632,0), (19085220,178255468485782,0), (19255439,29931646366966,0), (22987800,100031365628882,1),
  (26793299,76234702766566,0), (29038619,151740254963641,1), (45878519,41244324919141,0), (46937880,99417499350857,0), (52765020,123007503463532,0), (52935239,2307663855841,1),
  (56667600,44783400606632,1), (63777780,71793516839732,0), (69775139,85179611389216,0), (86444820,67759538441282,1), (89983019,184625948429266,0), (90347400,182903313162257,0),
  (96398219,96492289941391,0), (96718979,24406849864741,1), (103284720,40135555930157,1), (107775360,148789887140582,1), (110992799,103858685277691,0), (117879300,54868346602757,0)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (193367877577875, 152825803472686, [
  (24698520,16547489751136,0), (61841761,168098864318072,0), (107122381,55147469161472,1), (117879300,152825803472686,1)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (193367877577875, 15610991535827, [
  (12009179,60499275393901,1), (28849079,143371222927276,1), (50519700,126106921580327,1), (100851348,329998004387,1), (117879300,15610991535827,1)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (193367877577875, 183272118198857, [
  (792299,156193991726116,0), (7528259,189342770739466,0), (10896239,12549282668266,1), (15066119,42277949561191,1), (17311439,117783501758266,1), (27157680,94524593432957,0),
  (33679800,128024153176607,1), (34472099,128570009214991,1), (37261620,603052895132,1), (41208059,161718788228341,0), (51311999,18074079170491,0), (60837480,39276628410707,1),
  (73186740,96366192267032,0), (77089320,18142089410132,0), (77677380,11652645899582,1), (82425719,180397862116816,0), (90026640,68742209755907,1), (101831699,73322044192741,0),
  (111357180,149772558455207,0), (117879300,183272118198857,0)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (193367877577875, 18788630520347, [
  (50331648,261182127257,0), (55153019,76068255230311,0), (72598680,131740025676947,1), (79851539,133157819086636,1), (117879300,18788630520347,0)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (193367877577875, 96106500462316, [
  (9302040,132675391596091,1), (12193621,14149358943407,1), (19085220,61116122614891,0), (29033521,179893254010157,0), (29509920,38753851058266,0), (49776001,74045168642132,0),
  (53085780,154774577604991,1), (60468001,167002062171632,1), (62713321,124645288987907,0), (73726081,73431302364107,1), (76661640,77427426573841,1), (84043861,12307760109332,0),
  (110341440,49803444062716,0), (117879300,96106500462316,1)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (193367877577875, 160956987135632, [
  (247979,101382769510366,1), (6983939,134531548523716,1), (7110180,187967103368732,1), (17087879,184254717043741,0), (17427960,126843561113957,0), (29777220,183933124970282,1),
  (50446919,35348297031391,1), (61211700,171041933131757,1), (65041499,42714692367691,1), (67947660,43971613580582,0), (77711519,95857973008141,1), (84787560,16347631069457,1),
  (101287379,18510821976991,1), (117879300,160956987135632,1)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (193367877577875, 125516440684322, [
  (925139,103364680636561,1), (17765039,186236628169936,1), (33679800,70268475662072,0), (67359600,15020510639822,0), (68284739,48116715614311,0), (78960420,150684958083347,0),
  (92983259,105206279470636,1), (117879300,125516440684322,1)
])

set_option maxRecDepth 4096 in
private def orb134 : Orbit := (193367877577875, 12894309485401, [
  (12485221,133203992185952,1), (16839900,95766257018776,0), (46165021,77956027163702,0), (67359600,151014222041026,0), (79844821,22708062141452,1), (117879300,12894309485401,0)
])

set_option maxRecDepth 4096 in
private def orb135 : Orbit := (193367877577875, 119022811464901, [
  (12349260,50883654604126,0), (20139721,106671866691077,0), (50519700,174270776487151,1), (67359600,63774846442651,0), (68039881,105444134135027,1), (70659421,23799919157702,0),
  (104339221,161919831713327,0), (117879300,119022811464901,0)
])

set_option maxRecDepth 4096 in
private def orb136 : Orbit := (193367877577875, 147584889794686, [
  (7858620,121802506117636,0), (32108281,91287936399347,1), (37347361,121367384022572,0), (87679009,92904036781607,0), (117879300,147584889794686,1)
])

set_option maxRecDepth 4096 in
private def orb137 : Orbit := (193367877577875, 28668723342947, [
  (22561859,53015514093886,1), (45280620,109085205764222,1), (48383039,51173915259811,0), (56241659,25391531582761,1), (62120520,81461223253097,1), (65222939,134045862793186,1),
  (67359600,111540670876322,1), (78960420,53837240741972,0), (89921459,191135426649511,1), (117879300,28668723342947,1)
])

set_option maxRecDepth 4096 in
private def orb138 : Orbit := (193367877577875, 83383697239186, [
  (50331648,151601878668766,1), (84199500,111007679750311,0), (90928861,187861476312197,1), (107768761,160237493801072,0), (117879300,83383697239186,0)
])

set_option maxRecDepth 4096 in
private def orb139 : Orbit := (193367877577875, 169139048510776, [
  (1768921,11571120575702,1), (12349260,100999891650001,1), (16839900,58643118466276,0), (35448721,149691033131327,0), (46029060,73375909138876,1), (49669081,10343388019652,0),
  (66508981,176087283086402,1), (83348881,148463300575277,0), (84199500,3395153444026,0), (96548760,128623874161126,0), (102808321,39195103086827,1), (117879300,169139048510776,1)
])

set_option maxRecDepth 4096 in
private def orb140 : Orbit := (193367877577875, 89759336576597, [
  (16839900,62135354065472,0), (20146439,83478324847261,0), (45967619,81636726013186,0), (70666139,138726289869511,1), (89438580,175086749222072,0), (101039400,117383319087722,0),
  (104345939,111102307358386,1), (117879300,89759336576597,0)
])

set_option maxRecDepth 4096 in
private def orb141 : Orbit := (193367877577875, 146428422572776, [
  (24732421,56883186750077,1), (33679800,118804440061651,1), (58412221,1635221727827,0), (75252121,167379116794577,0), (101039400,63556475039401,1), (117879300,146428422572776,0)
])

set_option maxRecDepth 4096 in
private def orb142 : Orbit := (193367877577875, 193055084594716, [
  (2177161,13486965686882,1), (3367980,16261596523516,0), (10103940,49410375536866,1), (21262381,136874087569907,1), (25164961,58649984713007,1), (42004861,31026002201882,1),
  (52696861,123982895731382,0), (53887680,71509561545766,1), (59432821,190280453758082,1), (60302880,176743780635766,0), (60623640,104658340559116,1), (70727580,154381509079141,1),
  (86376661,68734930709132,0), (91737360,73614245927566,1), (93112621,135032488735832,0), (93982680,149119798124641,0), (99634741,168532048479482,1), (117879300,193055084594716,1)
])

set_option maxRecDepth 4096 in
private def orb143 : Orbit := (193367877577875, 49458559039577, [
  (27318179,116074797521026,1), (77649827,90633484096681,1), (117879300,49458559039577,0)
])

set_option maxRecDepth 4096 in
private def orb144 : Orbit := (193367877577875, 24320541167266, [
  (320760,145602978668491,0), (14594580,31686936503566,1), (31434480,114558884036941,0), (32197381,84020928936632,0), (50519700,79568506189516,1), (55185181,129183947962757,1),
  (55773241,122694504452207,0), (60944400,57206234632891,1), (62295361,156194064195857,1), (77784300,140078182166266,0), (82717081,1148981403257,1), (88864981,73935982940507,0),
  (94624200,29582252121766,1), (99556981,166892876470007,1), (101360160,62731031135116,1), (106292941,39822556918832,0), (112815061,73322116662482,0), (117879300,24320541167266,1)
])

set_option maxRecDepth 4096 in
private def orb145 : Orbit := (193367877577875, 190608981402527, [
  (8505119,153088750371901,1), (19459440,81340783914077,1), (20854379,84949593511126,1), (36299340,53716801402952,1), (42184919,125464767860776,0), (92516567,168046146548806,1),
  (117879300,190608981402527,0)
])

set_option maxRecDepth 4096 in
private def orb146 : Orbit := (193367877577875, 120730132362527, [
  (5545379,36580327691251,1), (16839900,93106149851402,1), (33679800,65482167340277,0), (39225179,8956345180126,0), (72904979,174700240246876,0), (117879300,120730132362527,0)
])

set_option maxRecDepth 4096 in
private def orb147 : Orbit := (193367877577875, 120053596957982, [
  (12004319,119799797714941,0), (16839900,92429614446857,0), (20421720,158376391743257,0), (27157680,31306072192082,1), (31410299,12723979790866,1), (37261620,130752409232132,0),
  (41514239,62447148310891,0), (58354139,145319095844266,0), (60837480,169425984747707,0), (73186740,33147671026157,0), (75194039,34823165799766,0), (81929999,67971944813116,1),
  (87781320,47880461698757,1), (88665959,101120723826466,0), (92033939,117695113333141,0), (96203819,147423780226066,0), (98769899,150843892346491,0), (104621220,20256479187632,1),
  (111357180,86554037214332,0), (117879300,120053596957982,0)
])

set_option maxRecDepth 4096 in
private def orb148 : Orbit := (193367877577875, 158175902852311, [
  (8260261,93197473003322,1), (58591909,54033927003107,1), (75218220,77145554153011,0), (87220681,118365990402347,0), (117879300,158175902852311,0)
])

set_option maxRecDepth 4096 in
private def orb149 : Orbit := (193367877577875, 64936238832152, [
  (5443319,115310497609651,1), (33679800,9688273809902,0), (51472379,19547358237751,1), (53139240,93787953899327,1), (69979140,66163971388202,1), (89642819,142934480120776,1),
  (101992079,74795323260001,0), (117879300,64936238832152,1)
])

set_option maxRecDepth 4096 in
private def orb150 : Orbit := (193367877577875, 57619826283707, [
  (13117259,148901426721391,0), (16251840,36485287283132,0), (23541959,126539155164766,0), (26943840,129442180812632,1), (40381859,16043225120266,0), (43783740,101818198301507,1),
  (49931640,174605199838757,1), (63636959,10781514165766,0), (70693679,165212730680341,1), (74061659,181787120187016,1), (79708860,4213460095532,0), (80797619,21568021622491,1),
  (100451340,91733252305382,1), (111143340,184690145834882,1), (114156659,66029479188016,1), (117879300,57619826283707,0)
])

set_option maxRecDepth 4096 in
private def orb151 : Orbit := (193367877577875, 124693188902626, [
  (4490640,82336415718901,0), (21568561,58193415169577,1), (55248361,2945450147327,0), (71850240,27088450696651,0), (86308621,29341700102402,1), (117879300,124693188902626,0)
])

set_option maxRecDepth 4096 in
private def orb152 : Orbit := (193367877577875, 78457403283947, [
  (2456039,161888216707561,1), (19295939,51392286663061,0), (33679800,23209438261697,1), (67359600,161329350817322,0), (69815639,106640251685311,0), (84199500,133705368306197,0),
  (86655539,189512199218686,1), (117879300,78457403283947,1)
])

set_option maxRecDepth 4096 in
private def orb153 : Orbit := (193367877577875, 134908744940657, [
  (11012760,83694758316857,0), (12723599,151433495135266,1), (16839900,107284762429532,0), (19459559,184582274148616,1), (26195519,24363175584091,0), (27852660,56070775805732,0),
  (33733379,70666231983691,1), (35978699,146171784180766,1), (43035419,107235123117466,1), (46403399,123809512624141,1), (50519700,52036797407282,1), (53139359,156958291637491,1),
  (55010340,160691128617707,1), (67413179,43042249472566,0), (71262180,139556589617132,1), (71850240,133067146106582,1), (76715219,79611140606341,0), (81954180,39145605568757,0),
  (84199500,190156709962907,0), (86498399,8051871625141,1), (93555119,162483088139716,1), (98794080,11521623057632,0), (104941980,84308624594882,1), (117879300,134908744940657,0)
])

set_option maxRecDepth 4096 in
private def orb154 : Orbit := (193367877577875, 67643073692882, [
  (6147900,140430075230132,1), (8845319,20629024588516,0), (32100419,15367313634016,0), (33679800,12395108670632,0), (49261079,26153821090741,0), (50519700,178139003737382,1),
  (59365019,75876989610766,0), (67359600,150515021226257,0), (76204919,158748937144141,1), (93044819,48253007099641,0), (107775360,161564614230707,1), (117879300,67643073692882,1)
])

set_option maxRecDepth 4096 in
private def orb155 : Orbit := (193367877577875, 50670855394847, [
  (5239080,80750303018072,1), (24739139,87299824404136,0), (67400219,168330173103436,1), (75258839,142547789426386,1), (84199500,105918820417097,1), (117879300,50670855394847,1)
])

set_option maxRecDepth 4096 in
private def orb156 : Orbit := (193367877577875, 103350122543011, [
  (4994341,149100552235322,0), (16595161,91397122100972,1), (25821180,101508523708936,0), (59500980,73884541197811,1), (67359600,48102157520761,1), (89193841,10980639679697,0),
  (93180780,46260558686686,0), (100794661,146645087123222,1), (106033741,176724534746447,1), (117879300,103350122543011,0)
])

set_option maxRecDepth 4096 in
private def orb157 : Orbit := (193367877577875, 1047074748407, [
  (4762919,61377128434966,0), (31385999,72689806987141,0), (37582380,60942884447132,0), (44692560,87953000680232,1), (45980579,80056202323441,0), (65386559,166348261977241,0),
  (71262180,5694919424882,0), (71850240,192573353492207,1), (81905699,127937772009391,0), (81954180,98651812954382,0), (92330399,105575500452766,0), (117879300,1047074748407,1)
])

set_option maxRecDepth 4096 in
private def orb158 : Orbit := (193367877577875, 36329585006402, [
  (36299340,92805282584702,1), (37592219,121643268303901,1), (49941479,53504111443126,1), (54432119,11147338259401,0), (86819040,9933335051327,1), (117879300,36329585006402,0)
])

set_option maxRecDepth 4096 in
private def orb159 : Orbit := (223116781820625, 209460744087157, [
  (48381300,179543195262532,1), (98712948,166983364041742,1), (149044596,18619902172252,1), (199376244,115792644317437,0), (216610081,105438184731389,0), (262809360,155177426073232,0),
  (295196281,140145239681264,1), (308293981,34371357929264,0), (358625629,23166566448059,0), (408957277,46756950250079,1), (413075581,80647431195764,0), (420997500,103214657505907,1),
  (471329148,207525521524492,0), (504759481,9580604393639,0), (508939200,56230276995532,1), (559270848,86168880407242,1), (609541081,55856677660139,1), (654617700,26548830585532,1),
  (704949348,13988999364742,1), (733203900,155460748970782,1), (783535548,142900917749992,0), (833867196,217654237701127,1), (884157120,4508108031682,0), (934488768,74111917100392,0),
  (984820416,7912095520402,0), (1013120460,15404796615232,1), (1052556120,185126455219807,0), (1075615200,143419525824907,0), (1081058281,40982225538764,1), (1131389929,104149694664434,1),
  (1154201400,49214662389532,0), (1182535200,109353320286157,0), (1232866848,139291923697867,0), (1283198496,33426896460877,0), (1305154620,121378803271057,1), (1355486268,190982612339767,0),
  (1357402860,102054382782607,0), (1404322920,220305714998932,0), (1406799900,208583792261407,1), (1435133700,45605668337407,0), (1485465348,75544271749117,1), (1535796996,192796026332752,0),
  (1586128644,109350421289812,0), (1591868581,155019691802639,0), (1642200229,218187160928309,1), (1659398400,144836140312657,0), (1709730048,132276309091867,1), (1760061696,207029629043002,0),
  (1768189500,209460744087157,0)
])

set_option maxRecDepth 4096 in
private def orb160 : Orbit := (223116781820625, 105660728292682, [
  (29795040,17630505148357,0), (80126688,182564630269192,1), (130458336,34436337603202,1), (180789984,94805099400637,1), (205678440,146778525948232,1), (256010088,162968129855317,0),
  (306341736,89212097796202,1), (319713361,51564839696264,0), (363866580,94815757380907,0), (414198228,183252700163242,0), (423474480,210809500794532,0), (450792540,134501200387732,0),
  (458276940,83030873999482,0), (508608588,99220477906567,1), (558940236,25464445847452,0), (574427700,59856859855432,0), (624759348,113586747687892,1), (675090996,77370999554152,0),
  (725422644,26535524063212,1), (775754292,87438790892197,0), (826085940,182775988218232,0), (830523661,165602305960139,1), (880855309,123825518023934,0), (926194500,95036119634557,0),
  (976526148,74393746860142,0), (1026857796,186922519940152,0), (1077189444,61714783842337,1), (1127521092,48245790064447,1), (1177852740,69210726783607,1), (1223454661,116020798888889,1),
  (1271082780,71272973751157,1), (1302040861,150727853838764,0), (1315138561,44953972086764,1), (1347192000,211906814873932,1), (1349668980,200184892136407,0), (1376987040,123876591729607,1),
  (1416422700,70481468513557,1), (1419920161,91230045353264,1), (1470251809,49453257417059,1), (1506841380,11775165265657,0), (1511604061,20163218551139,0), (1518067980,157686457503907,1),
  (1546401780,217825115400532,0), (1552870440,29907830708857,0), (1603202088,46097434615942,0), (1616385661,66439291817639,1), (1666717309,24662503881434,1), (1717048957,147317914657829,1),
  (1767380605,66540190963574,0), (1768189500,105660728292682,1)
])

set_option maxRecDepth 4096 in
private def orb161 : Orbit := (223116781820625, 50158138836907, [
  (46029060,68290804280107,1), (96360708,63315179872192,0), (146692356,178282433621827,0), (162179820,45116790136057,1), (185238900,3409860741157,1), (204217200,16328035712782,1),
  (252598500,209527268708782,0), (298627560,4543152331357,0), (348959208,222684309744067,0), (349385281,111807350659514,1), (399716929,175856704298309,1), (450048577,24246031492829,1),
  (500380225,139246669712324,0), (550711873,51064595531669,1), (601043521,127382420288864,1), (606236400,120280555980532,0), (625214700,133198730952157,0), (675546348,200470445419492,0),
  (725877996,164568256223752,1), (776209644,64660806935812,0), (820902481,96932898538139,1), (834000181,214275798606764,1), (884331829,203952891638684,1), (926194500,39533530178782,1),
  (938781781,37435090052639,1), (989113429,101484443691434,1), (1030465681,189485045071139,1), (1080797329,179162138103059,0), (1111433400,215902033903657,1), (1135247281,12644336517014,0),
  (1185578929,76693690155809,1), (1190019600,121697170468282,1), (1240351248,72098189696242,1), (1279832400,173403599271157,0), (1330164048,123804618499117,0), (1380495696,194148515884627,1),
  (1430827344,200487153177937,0), (1440141120,69671441257057,1), (1490472768,27863840167642,0), (1540804416,105999117235777,1), (1591136064,120129134211712,1), (1606764481,220886666216264,0),
  (1638335160,162259565300857,0), (1688666808,82911680286067,0), (1738998456,123506673428827,0), (1768189500,50158138836907,0)
])

set_option maxRecDepth 4096 in
private def orb162 : Orbit := (223116781820625, 105823249232032, [
  (50331648,102082263142492,1), (66753720,199236607429807,0), (108791100,170447853006532,0), (157172400,140530304181907,0), (168399000,63324814599532,0), (218730648,59583828509992,1),
  (269062296,92888576344252,1), (319393944,94817791071937,0), (369725592,41809575138922,1), (420057240,114951279067957,0), (445321681,74768201108264,1), (449331300,59715820547407,0),
  (499662948,98473269090367,1), (529788600,64201766425282,0), (580120248,177331475575117,1), (630451896,104390136828127,0), (680783544,73264974562,1), (731115192,63935744280922,0),
  (763408800,210652721325532,0), (813740448,206911735235992,1), (838252681,25186694037014,0), (841995000,116447857890157,0), (892326648,112706871800617,1), (916838881,59893748986889,1),
  (929936581,177236649055514,0), (980268229,199543469073059,0), (1030599877,110252635195079,1), (1034718181,395940501389,1), (1085049829,97075021125809,1), (1094593500,52700205941407,0),
  (1126402081,152445895519889,1), (1176733729,174752715537434,1), (1184406300,104406634744282,0), (1231183681,198721968786389,0), (1281515329,72284267590184,1), (1291326300,70340429205532,0),
  (1297794960,105539926334482,1), (1344715020,674476730182,0), (1395046668,4724870323267,0), (1445378316,45820997840152,1), (1495709964,55541592250462,0), (1504364400,23659608942532,0),
  (1554696048,19918622852992,1), (1605027696,53223370687252,1), (1655359344,55152585414937,0), (1705690992,2144369481922,1), (1756022640,75286073410957,0), (1768189500,105823249232032,0)
])

set_option maxRecDepth 4096 in
private def orb163 : Orbit := (223116781820625, 33391486248014, [
  (27290639,115415584182307,1), (77622287,8642490626017,1), (104781600,79667559514514,1), (155113248,74048036616434,1), (156253979,126312272765857,0), (206585627,130743416497942,1),
  (256917275,112252147261327,0), (307248923,76495497128137,1), (332137379,32343511745107,1), (382469027,111146916084067,1), (432800675,167027907454327,1), (471347219,190579350026782,0),
  (521678867,1642616180992,0), (538706819,173579976173782,0), (576298800,64793107393139,0), (626630448,59173584495059,0), (658724519,160999090365907,0), (707105819,131081541541282,1),
  (753134879,149214206984482,1), (803466527,4900829502817,1), (853798175,60781820873077,0), (904129823,99397431346762,1), (911323019,97251438417157,1), (961654667,25185399810742,1),
  (998248979,136936881423982,1), (1048580627,141368025156067,1), (1052653439,203717887252057,0), (1087109100,178830573657014,0), (1137440748,173211050758934,0), (1187772396,103615637674079,1),
  (1238104044,212443084301699,0), (1288435692,86339976056669,1), (1338767340,184704913641989,0), (1380701819,184204584831907,1), (1420262219,167137753146157,0), (1470593867,20699453932867,1),
  (1476127919,85749877933282,1), (1480040100,129249066585764,1), (1530371748,123629543687684,1), (1558626300,163956121535639,1), (1571724000,58182239783639,1), (1622055648,201307238099309,0),
  (1633300319,120456932883157,0), (1644526919,43251443300782,0), (1676505600,104458313050139,1), (1726837248,98838790152059,1), (1768189500,33391486248014,0)
])

set_option maxRecDepth 4096 in
private def orb164 : Orbit := (223116781820625, 166484190473264, [
  (50331648,97368982630184,0), (100663296,147709863330329,0), (126288839,179025120884557,1), (176620487,94005178652017,0), (226952135,129809999090152,1), (247767779,18275354035732,0),
  (298099427,193204170305317,1), (325498619,184943421411157,0), (375830267,134630534128492,0), (392931000,116902683402014,0), (443262648,47787475558934,0), (454337219,159511818464407,1),
  (471517200,151609738351889,1), (484614900,45835856599889,0), (534946548,125465169970559,0), (585278196,101433790063829,0), (589396500,92111929866389,0), (616517039,154470469763557,0),
  (666848687,143822788137892,0), (681080400,21045103064264,0), (731412048,100674416434934,0), (781743696,76643036528204,0), (785862000,67321176330764,0), (836193648,221322750308309,1),
  (886525296,48546849187829,1), (921363779,71398397326357,1), (968283839,189649729542682,1), (1018615487,104629787310142,0), (1068947135,140434607748277,0), (1079551919,19435628759032,1),
  (1127933219,212634861755032,0), (1178264867,119823539839867,1), (1228596515,147836980595377,0), (1278928163,85388625864937,0), (1313172119,165886583659282,1), (1363503767,73075261744117,0),
  (1391758319,71681720223907,0), (1442089967,201987180129367,1), (1492421615,6883839064252,0), (1542753263,167552266154437,1), (1548930719,106388775173782,0), (1599262367,13577453258617,0),
  (1641879839,19655991012682,0), (1692211487,157752830600767,1), (1742543135,193557651038902,1), (1768189500,166484190473264,0)
])

set_option maxRecDepth 4096 in
private def orb165 : Orbit := (223116781820625, 71435210283307, [
  (23739361,165719890561889,0), (74071009,105423527850059,0), (124402657,114315836433329,0), (141618661,106222082076389,1), (168399000,28936775650807,0), (199209780,77353510809907,1),
  (233302561,35155255274264,0), (283634209,123603413776184,1), (328048380,51921907863157,1), (338084161,81431328540764,0), (367608780,34855076177407,1), (374077440,70054573306357,0),
  (424409088,10402109084692,1), (474740736,203857084502452,0), (513287280,5173629767407,0), (563618928,124014591002242,1), (580646880,211291037735032,0), (591873480,134085548152657,1),
  (626675940,6306921357607,0), (677007588,169771238956567,1), (727339236,140109432553702,1), (765885780,164542759639282,0), (809601361,66556876419389,1), (841995000,82059818941432,0),
  (871790040,217146377617732,0), (922121688,83121652789192,0), (972453336,202204367600077,0), (1022784984,55330268813137,1), (1073116632,197453699484247,0), (1094593500,18312166992682,0),
  (1144925148,144944507910142,0), (1195256796,78450724825777,1), (1245588444,192233691784837,0), (1295920092,148780624560697,1), (1320411661,180594342683264,0), (1370743309,120297979971434,1),
  (1421074957,129190288554704,0), (1468670940,16931530015732,0), (1519002588,180395847614692,1), (1569334236,150734041211827,0), (1607880780,175167368297407,0), (1626859080,188085543269032,1),
  (1677190728,200680417922617,0), (1713342661,131012835612014,0), (1763674309,70716472900184,0), (1768189500,71435210283307,1)
])

set_option maxRecDepth 4096 in
private def orb166 : Orbit := (223116781820625, 16367848905764, [
  (50331648,163314346778309,0), (61678379,46522721578357,0), (62694119,182969679881782,1), (91683900,168417803924264,1), (142015548,17875259369309,0), (185313539,194995162866682,1),
  (208372619,153288233471782,1), (258704267,36666029702242,0), (288149400,143627050388639,0), (338481048,216201287654309,1), (388812696,180705409076954,1), (392931000,189903123655139,1),
  (443262648,113732839707059,0), (444131219,93790424986282,0), (482675879,163393416817732,1), (533007527,17022308805442,1), (583339175,60262955487577,0), (629370119,47042146890532,1),
  (679701767,153536724941617,1), (730033415,3409494045877,0), (780365063,153495306978562,0), (816747419,17461887229657,0), (864448200,175028671533764,1), (904689119,193594288539907,1),
  (955020767,119470519402867,0), (958077839,123928336064557,1), (1008409487,15097511977642,1), (1058741135,95878442585152,0), (1109072783,30638853379837,1), (1159404431,3059707391947,1),
  (1209736079,1095646769857,1), (1260067727,174551735821942,1), (1302966119,100165190181157,1), (1353297767,206659768232242,0), (1375258500,65949355977014,1), (1408870379,152768808159607,1),
  (1459202027,6397700147317,0), (1490343419,70584930520282,1), (1538724719,40667381695657,1), (1589056367,147161959746742,0), (1639388015,220151510671627,1), (1689719663,147120541783687,1),
  (1740051311,111750016113172,1), (1768189500,16367848905764,1)
])

set_option maxRecDepth 4096 in
private def orb167 : Orbit := (223116781820625, 46277580347407, [
  (50331648,193506824004742,1), (100663296,138791098529002,1), (122619420,58303063332307,1), (128838600,20845977400657,0), (179170248,125576786425492,1), (229501896,28362626317252,0),
  (279833544,152873788369312,1), (291018420,15804628699807,1), (314077500,197214481125532,1), (364409148,78828508329742,1), (392663700,103009617690157,1), (442995348,207740426714992,0),
  (474386220,93482323111432,1), (524717868,206004511818892,0), (566676000,133466829176782,1), (595865160,155849338083232,0), (646196808,82086721651567,0), (696528456,29495917907452,0),
  (746860104,198630436323637,0), (797191752,82655666153497,1), (841995000,56902189005532,1), (848463660,92101686134482,0), (898795308,18339069702817,0), (949126956,188865047779327,1),
  (987673500,27220742595532,1), (991075381,147964615697639,0), (1041407029,206722662257684,0), (1091738677,213851201814704,0), (1094593500,216271318877407,0), (1144925148,140383780714117,0),
  (1147982220,146605366402057,0), (1198313868,36010773288892,1), (1248645516,169704774683902,0), (1269461160,208972381373857,0), (1319792808,135209764942192,0), (1370124456,82618961198077,0),
  (1384006381,98383108626389,0), (1434338029,157141155186434,1), (1462592581,133090163576264,1), (1475690281,27316281824264,0), (1526021929,11702067777434,1), (1576353577,167575128548204,0),
  (1580471881,73592355090764,0), (1630803529,132350401650809,1), (1638210420,122050715281057,0), (1672155781,2525528288639,1), (1722487429,210028096062434,1), (1768189500,46277580347407,0)
])

set_option maxRecDepth 4096 in
private def orb168 : Orbit := (223116781820625, 38847477798307, [
  (50331648,166361703228892,1), (92289780,78831983863657,1), (142621428,198554829611617,0), (192953076,97813131450877,0), (205678440,79965275453857,0), (256010088,21194695745317,1),
  (306341736,188193135769327,0), (356673384,16920232119262,0), (407005032,72912942008497,1), (457336680,44285173122907,1), (507668328,151392750820867,1), (557999976,206082058871377,1),
  (580646880,178703305250032,0), (597486780,174453461786782,0), (639161161,28028321912639,1), (689492809,11826184857059,0), (739824457,36592414676579,0), (790156105,215088737841074,0),
  (840487753,6970369875419,0), (879274440,133088318744482,1), (929606088,74317739035942,1), (979937736,18199397239327,0), (1030269384,70043275409887,1), (1032092161,201563596662014,0),
  (1082423809,185361459606434,1), (1110678361,13153869791264,0), (1161010009,220068514556309,0), (1211341657,21717962555204,0), (1261673305,200214285719699,0), (1293803280,214759516854907,1),
  (1320241561,105706016324264,0), (1347192000,145093564379557,0), (1397523648,49491007989517,0), (1439481780,185078070444907,0), (1489813428,81684134372242,0), (1540145076,204059218032127,1),
  (1590476724,211279739838562,1), (1640808372,222649093363672,0), (1691140020,149397968113957,0), (1692080280,121330418496157,1), (1721269440,143712927402607,0), (1768189500,38847477798307,1)
])

set_option maxRecDepth 4096 in
private def orb169 : Orbit := (223116781820625, 90642122344514, [
  (50331648,141463208286434,0), (100663296,163583784566579,0), (150994944,198332932091699,0), (201326592,63410978715419,1), (251658240,203224488417614,1), (301989888,128127893884409,1),
  (352321536,7452929748179,0), (358400819,108468902771407,0), (392931000,41060615273264,0), (425154539,201882260969182,0), (471517200,75767670223139,1), (484614900,193110570291764,1),
  (534946548,169559395626809,1), (561602279,161308623164482,1), (589396500,16269861737639,0), (639728148,67090947679559,1), (677753039,138134609020432,0), (681080400,168319816756139,1),
  (730001279,118810188531982,1), (780332927,77677299085942,1), (785862000,214595890022639,1), (806716379,149031297603982,0), (857048027,33526147551067,0), (907379675,43255182734452,1),
  (936570719,36929871140032,0), (976131119,19863039454282,0), (1026462767,199722010097242,1), (1076794415,58581602335252,1), (1127126063,140930285759812,1), (1140787919,3099768015907,1),
  (1191119567,34214217445117,0), (1228729619,179232169326157,0), (1257379200,199721437901264,0), (1307710848,27425742022559,1), (1358042496,49546318302704,1), (1408374144,84295465827824,1),
  (1450517339,67067782218307,1), (1500848987,212219697911392,1), (1542807119,107052288283657,0), (1593138767,21296042473492,0), (1643470415,60773981899627,0), (1693802063,100624230691687,1),
  (1744133711,25568901930547,0), (1768189500,90642122344514,1)
])

set_option maxRecDepth 4096 in
private def orb170 : Orbit := (322279795963125, 229407146439829, [
  (569221,181377492839258,1), (1493100,153804809880079,0), (1831320,187345989852379,1), (2507821,50793897071633,0), (2551500,16495028271079,0), (3194100,147314326505704,1),
  (3358321,226461559241633,0), (3430141,15793274639858,1), (3868621,88050484815008,1), (4503240,71023086580804,1), (5683021,179762430265133,0), (5762520,147746627424754,1),
  (6613020,165519633300379,0), (6760321,214511790786008,1), (6930540,174770492968429,1), (7270740,114621303117679,0), (7297621,246487218270008,1), (7373221,87417130718633,0),
  (7920061,162874605261083,0), (8121240,174430804118929,0), (9085021,13678846348883,1), (10206000,260525071402954,1), (10699621,10342809144383,0), (11056500,110152096776079,1),
  (11322061,220985662014833,0), (12172561,242519508724208,0), (12743640,30861619985554,0), (13484941,312096309417608,1), (15118020,301213196931004,1), (15876961,98727331570583,0),
  (16727461,176309838447458,0), (17990820,258801965693629,0), (18354121,7977118942508,0), (18711000,214060489489204,1), (20129461,10226254531208,1), (20368321,306834367382258,0),
  (21054600,198267653930704,1), (21139441,99548143587608,1), (22772520,236975609141629,1), (25780561,292805590194833,0), (26933461,182497028206208,1), (27216000,321729723036079,0),
  (27858600,242366545642579,1), (28533121,278154923088758,1), (28793941,153231113553233,0), (29753640,22005446409304,1), (30687840,285428179607929,0), (32347141,271530451334858,1),
  (32388840,96779550689179,1), (32785621,189653846049383,0), (32888221,32824279906133,0), (33420240,226916005012054,0), (33435061,24208764197333,0), (34826821,168471819934133,1),
  (34997040,312890405524054,0), (35337121,282279716261258,0), (35721000,65082665494204,0), (37422000,198713832538579,0), (38258640,3565194579304,1), (39589621,39644823761258,1),
  (39616621,111946170378758,0), (39692221,317192373916133,1), (39782520,158058610356004,0), (40224240,144905411347054,1), (41483520,221628952191004,1), (42141240,310852272427054,0),
  (42401941,119444204772608,0), (42481321,11972314271633,1), (43502040,154328503275304,0), (43641061,310639254793583,0), (43842240,234300963843304,1), (44352540,144077179067179,0),
  (44692740,83927989216429,1), (45076500,218549235000454,0), (45719100,181222552732579,1), (45883321,168168526318508,1), (46420621,284216944053758,0), (47614140,157031764085554,0),
  (48464640,6658789458679,0), (49138020,311525179862254,0), (49285321,296340408281633,1), (49795621,143917168813133,1), (50056441,215163669863858,1), (50207641,261339785849858,0),
  (50249340,35635557779179,0), (50646121,11317200061883,1), (51156540,300273391114054,1), (53197740,65487737386429,1), (54048121,251586402360008,1), (54697561,86141320507958,0),
  (55412820,228108651792379,0), (56775600,258137813655079,1), (56860441,107191142701358,0), (57643020,209011937781004,0), (59264521,65117443558883,0), (59344020,216533619448504,0),
  (62213040,138981846324679,1), (62553240,218954306892679,0), (62937000,185429572174204,1), (63664441,279461916376358,0), (63743821,312111676294133,1), (64514941,76801122415733,1),
  (65280600,211673231741329,0), (65754061,282008337478583,1), (66998520,40198711324129,1), (67066441,71341837334483,0), (67440240,293276648110804,0), (67656121,315884648872508,1),
  (68506621,113223854911883,1), (69141240,258761834652679,0), (69357240,38858557934554,0), (70321021,317033120697008,0), (70718040,218626749787804,1), (71058121,107764569830633,1),
  (71318941,164998905839483,1), (71908621,59237591330633,0), (73143000,34389351592954,0), (73785600,319342465288204,0), (75764340,148460782791679,1), (77112961,219923460374333,0),
  (77862240,174552121565179,1), (78202321,103688303636633,0), (78372540,56304006705304,1), (78712740,192325127440804,0), (78815221,200788284239258,0), (80413740,3676498522054,0),
  (80797500,250395064641079,1), (81524941,227234755765733,1), (81648000,170082915223579,1), (82114621,205546431508133,1), (82498500,187855921099204,1), (82526641,196859563167983,0),
  (82992121,201296469541883,0), (83614561,75647361407333,0), (83916961,210036088504958,1), (83929021,213185386707008,1), (84185640,248687094727429,0), (84269340,3911045584804,0),
  (84779521,192682738290758,0), (85300740,204108325117054,0), (85516621,263657488261883,1), (85709520,24852054373504,0), (85777441,40648523433233,0), (85928641,184909794712358,1),
  (89179441,42710920019483,1), (90153000,81581838184204,1), (92581441,30761151563858,0), (92774340,167628939299179,0), (93805740,101595083035804,0), (94656240,35295098660179,1),
  (95983441,299054683945733,1), (96134641,36963169010483,1), (96573240,159205464614554,0), (96985141,184606501096733,0), (98387521,270993149845133,0), (99238021,26295860758883,1),
  (99975121,13197620478758,0), (100002121,1425976845008,1), (100489320,287311565562379,0), (100624561,170032334589833,0), (100852621,93020648763758,0), (102046140,187543101817429,0),
  (102129840,321095508805429,0), (102640021,182492072805758,1), (103570020,271975692384754,1), (103637941,30457857948233,0), (104254621,179156035601258,0), (104862240,262583334209554,0),
  (105179461,173883489522458,1), (105588540,22517097924679,0), (106268821,57648332784758,0), (106439040,194423919260929,0), (106779240,8165244033304,0), (107293320,275361797106754,0),
  (108656100,263354463843829,1), (110441941,202728631623233,0), (110551140,253175840238679,0), (110634840,78460616305429,0), (111058621,155256498690008,1), (111681061,29607390555458,1),
  (114944040,175983667430929,0), (115794540,25610692804054,0), (116248021,148705164025133,0), (117499320,278455391986129,0), (118219500,219701750739829,1), (119335561,139339020688583,1),
  (121872240,239714995591429,0), (122722740,173415011215804,1), (122737561,281523067693583,0), (123039961,163692824037458,1), (123789240,55357730624554,0), (124129321,173567152676633,1),
  (124639621,21143913208133,0), (124639740,297325377170179,0), (124900441,92390414258858,0), (125023500,11581671697954,0), (125490121,210823740420008,0), (125592721,124054999486133,1),
  (126004320,260015140156129,0), (126139561,45378658567958,1), (127292461,145252572207458,1), (127304521,302535685870133,0), (127531321,217666044388508,0), (128381821,15005250427883,1),
  (128495340,129413943730429,0), (128994721,210190386323633,1), (129085020,314740092187879,1), (129345840,63113959354804,1), (129526740,161465242760179,0), (130196340,136935625397929,0),
  (131046840,126684301189804,0), (131227740,70901769134554,0), (131443740,243339113588929,0), (131636520,87815808977254,0), (131783821,283298782809758,1), (131954040,237188319064054,1),
  (132294121,186924203508758,1), (132804540,282985655023429,1), (133794061,43012968366083,0), (133995240,128512150713304,1), (134509320,213550558242379,0), (134959021,118011850123883,1),
  (135021600,113709393894454,0), (135106441,112589769059483,0), (135185821,103203033851633,0), (135723121,51105471084383,1), (136066140,155818589623054,1), (136080000,228618583039204,1),
  (136108141,54190246377983,0), (136345561,177675333703583,0), (136573621,86651482835633,0), (136916640,131555100373054,1), (137510521,308722875628883,1), (138361021,106062081668258,0),
  (138508441,156688660771358,1), (138587821,189338420689133,0), (138701340,216580528861054,1), (139291020,191724201690379,1), (139551840,290402194904179,0), (139975621,130750374547508,1),
  (140051221,321984413043008,1), (141649740,64274562923929,1), (142912141,282509680220483,0), (143377621,244910091468758,1), (143453221,1767013666133,1), (144585000,70056680790454,0),
  (144715320,244668483205504,1), (146855221,312097041173633,0), (149814540,134007831028429,0), (150154740,227992456638304,1), (152882100,24541070900704,0), (152966941,46350443406983,0),
  (153220320,198203901291754,0), (153583621,181036456018133,1), (154583100,88111412735704,0), (155371021,256495715018258,1), (156368941,104461500160733,0), (157911721,311793747558008,0),
  (158002020,176377544739754,0), (158319540,269701394659054,1), (158659740,307637360101429,0), (159611461,276942660111833,0), (159850321,237258811957883,0), (163282140,304189826386804,1),
  (164132640,293938502178679,1), (165247740,207323237442679,0), (165656520,196212947201629,0), (166098240,253120573402054,0), (166415461,253043123200583,1), (166767840,32420645453554,1),
  (166948740,130771928858929,1), (167357520,7564318282879,1), (168015121,278640192873758,0), (168427141,227916829407983,1), (169829521,6035847235133,1), (170742600,75494398325704,1),
  (171080820,137059908381754,0), (171417121,266690424418133,0), (171444121,198870120616883,0), (171519721,278006838777383,1), (171931320,182857244341129,1), (172294621,150343142116883,1),
  (173219461,215131421247458,0), (173231521,148219894240133,1), (174161520,9626714869129,0), (174819121,212704160836883,0), (175012020,27399720744754,1), (175669621,52079862001883,0),
  (175862520,115233551829754,0), (176180040,12387091162804,0), (176520240,36310891563304,0), (176621461,259230312959333,1), (177370740,292290703150804,1), (177710821,255092476556633,1),
  (177881040,272127743584054,1), (178221121,32608411878758,1), (180948600,162660983456329,1), (181112821,257154873142883,1), (181963321,26469749098508,0), (181993140,288843169436179,1),
  (182076840,296286091047304,1), (182576221,109557564659258,0), (182666520,243405433792879,1), (183108240,104142749407054,1), (183123061,100942048950458,0), (185025240,129967960068304,0),
  (185437141,28046336711108,0), (185535540,165853660669054,0), (185875621,72279216802508,1), (185875740,189777461069554,1), (185902621,32483243085008,0), (186525061,229113930913583,1),
  (189277621,116378108514383,1), (189453600,60147741375079,0), (189538441,145588114439483,1), (189661500,185308254727954,0), (189689641,205776395467358,0), (190498140,46208276936179,0),
  (190777561,70552028664833,1), (191432340,127472864590429,0), (191942521,117526580338883,0), (192022020,74592207336004,0), (193133340,177031041383554,0), (193314240,23163354035179,0),
  (193632721,235363756420508,0), (194040540,21303923462179,0), (194179561,16565765083583,0), (194380740,283434529574554,0), (194481961,207003152348708,1), (194891040,319320230175304,0),
  (195332461,228536999058083,1), (196465500,229407146439829,0)
])

set_option maxRecDepth 4096 in
private def orb171 : Orbit := (580103632733625, 17241675915218, [
  (50331648,114658878997508,0), (100663296,119928805001123,0), (101039400,100113623448593,1), (149103061,406524428212411,1), (151559100,431601413582093,1), (165942961,434148410723536,0),
  (216274609,388553276912491,1), (233302561,544644340768036,1), (250142461,572268323279161,1), (300474109,526673189468116,0), (303118200,265857518515343,0), (353449848,363274721597633,1),
  (353637900,17241675915218,1)
])

set_option maxRecDepth 4096 in
private def orb172 : Orbit := (580103632733625, 488935276113038, [
  (20207880,41426759432813,0), (21772681,477715331210626,1), (64152000,292936543057913,0), (70727580,372914549566313,0), (82663621,445005028110151,1), (105972181,35731611032626,0),
  (152842140,423690060277238,0), (166863121,3021307932151,1), (203361840,175074217677113,1), (203536681,527263109365501,1), (210379561,439041755695051,0), (220376581,554887091876626,0),
  (252598500,406063328579663,0), (266230800,458680438124663,1), (291211081,339595418655001,0), (294579061,577161668250676,0), (303118200,157447485979538,1), (353449848,133515700275803,1),
  (353637900,488935276113038,1)
])

set_option maxRecDepth 4096 in
private def orb173 : Orbit := (580103632733625, 500480262443789, [
  (3061800,286148730153914,1), (6123600,197926683240914,1), (6463681,362548875912478,1), (8767440,488466022431014,1), (10818360,550276221431564,0), (14891040,185912443228139,1),
  (15916381,262999245732478,1), (16771741,180478078929403,0), (17486161,534450844550878,0), (17952840,72468499239764,0), (20003760,386497668994064,1), (20547961,307562956574128,1),
  (22963500,418918543329914,1), (23065560,71278548402689,1), (23570881,452436438051853,0), (24426241,369915271248778,1), (26025300,305474599341539,0), (26127360,235275472243439,0),
  (27862380,25544297515364,0), (28090800,396890761303664,1), (34019881,313087753076353,0), (35210700,15586561527164,1), (37081681,212309350476478,0), (39628321,112793689181428,1),
  (39905460,292270408491689,0), (40143481,86309050801228,0), (40916340,470122824558014,1), (42690121,365121845636803,1), (42967260,456267332332439,1), (43978140,3572321514389,1),
  (47764080,511420669746614,0), (48104161,434655113265628,1), (50451541,484341886551778,1), (50825880,95313960853739,0), (51165961,258211019439628,0), (53163540,571228784262764,0),
  (55044241,219675745812778,0), (55112400,198800168853914,0), (55719781,264418659853603,0), (58276260,116044686068939,0), (60239700,201994283903039,0), (64637881,263735815941853,0),
  (70421400,9908905042664,0), (73483200,501790490863289,0), (75116160,337036546157939,1), (76851180,429968136334364,0), (79538641,447546305104153,1), (81745081,353623378081228,0),
  (82974780,556186807412864,0), (83203200,19544976487664,1), (87868681,25957087504603,0), (89098380,26636154531614,1), (92160180,568961534502989,0), (93384900,29234774230289,1),
  (96786781,403602699723478,1), (98317681,567599623564228,1), (102570300,319450369149539,0), (102910381,454264865277478,0), (103926121,392527456744678,1), (105214140,256883149284389,0),
  (105457021,178195924454803,1), (105632100,281672116387289,1), (105972181,202155080225353,0), (109228500,76758284139164,1), (110326860,180027507221189,1), (112363081,253827646795978,0),
  (113388660,16139769082064,0), (113932861,197394583634503,1), (118413900,341751981983039,1), (119342041,348078130923778,1), (122472000,502663976476289,1), (124309080,20958498047114,0),
  (128595600,527995059253289,0), (130466581,127362874612228,0), (131657400,111888350360414,0), (131997481,291359798452978,1), (134719200,528104244954914,0), (135059281,64471910476228,1),
  (136590181,178025040166228,1), (140424840,99874110347639,1), (143486640,516090004942139,0), (144210780,153728311223114,1), (144439200,146746318880789,0), (145367341,210285775473028,1),
  (147272580,40284367234739,1), (150635581,318247210754728,0), (150674461,425701885732378,0), (151490941,235726043951653,1), (152166481,154359472615603,0), (153396180,216946832463989,0),
  (156686400,399183661037789,1), (161084581,506783187759103,0), (167208181,532223456237728,0), (168739081,368335718098603,0), (169754821,306598309565803,1), (170269981,481888847788603,0),
  (171285721,420151439255803,1), (175168861,123912606440878,1), (176660881,130011061153228,1), (179761561,338462510134003,0), (180578041,198930462504028,1), (180748260,320003576704439,1),
  (185170741,539589851574028,1), (185773500,65512156871789,1), (186769800,264202404127289,0), (188835300,431284257315539,0), (192893400,566974354733414,0), (201903721,194246222593678,0),
  (203711760,238441857590564,1), (204722640,239740994129264,0), (206496421,509683714588303,0), (207317761,62004313619503,1), (208848661,427776414063253,0), (213402481,5211804195853,1),
  (213441361,62222685022753,0), (214257841,502794270126403,0), (214632180,344148174857114,0), (214860600,110169108836414,0), (215958960,415213508521439,1), (216464281,408871343103478,1),
  (220984200,160722088688789,1), (221980500,258524747642789,0), (229975081,219188049678853,1), (231505981,458850664745728,1), (233809740,158288460717014,1), (234227700,233521221970664,0),
  (234567781,559847438748853,1), (237824100,381713948777789,0), (240283141,440667605901778,0), (240657480,275251997131739,0), (240997561,365868121241878,0), (241814041,402889353139528,1),
  (242489581,397188473029603,0), (245551381,44191099675978,1), (246781080,578023947737864,0), (247082281,309075611818228,1), (247121161,366086492645128,1), (248005800,517513231897289,0),
  (248613181,548738226885103,1), (249842880,262804827146489,1), (250071300,533263702633289,0), (251169660,409535852036939,0), (264670621,461314448768428,1), (264947760,264755611682189,0),
  (266376600,139512332871539,0), (267732421,284870354942428,0), (269263321,221870205104803,1), (269744580,67689978342614,1), (269973000,10264191849539,0), (271615561,139962904579753,1),
  (272806380,483905872937114,1), (273034800,376036292293289,1), (273146461,556178799174253,0), (275144040,127498092858764,0), (276169381,120948647918353,0), (277739161,417622143812128,1),
  (278555641,378977684483653,0), (279270061,329400096899128,0), (280086541,265533740495278,0), (281617441,530418252637528,0), (285282000,351032766621164,0), (292401900,474166508352164,1),
  (292741981,334924893401353,1), (294272881,95371464036103,0), (296819521,500293744248553,1), (297334681,246812032189978,0), (298865581,486474647256853,0), (301412221,8630529831178,0),
  (304231140,348708324351014,0), (306111841,102519487969153,0), (308318281,513034502453728,1), (309888061,179160571463128,1), (312303600,1610791719164,0), (312405660,511515297354689,1),
  (313766341,569397548117653,1), (314140680,301784122626614,0), (315467460,347627559215564,0), (317202480,566668634768864,1), (321829081,399016900255228,0), (324550800,254048133876164,0),
  (332030221,488938431279553,0), (334042380,207556862124239,1), (334270800,478015737611039,0), (336380040,2480464498139,1), (337405381,375351332704603,0), (338975161,167586887090878,0),
  (340394400,99796467182039,1), (342036961,117252278641753,1), (343567861,483024379085503,0), (344554560,392284511180189,1), (346289580,485216101356614,0), (353637900,500480262443789,1)
])

set_option maxRecDepth 4096 in
private def orb174 : Orbit := (580103632733625, 110023699924393, [
  (8981399,549925371377009,1), (15104999,20374718495759,0), (16873920,488393403986743,1), (18404820,324505665847618,0), (21228599,323146669101884,1), (22997520,185949010485493,1),
  (23916179,273731646895334,1), (44192099,392916332440259,0), (47491920,111156804872368,0), (52084620,48265840736368,1), (56065079,78835169494709,0), (59126879,318497784561584,0),
  (62766900,49207264119268,1), (70217399,147466875187259,1), (78109920,490577118019243,1), (81171720,415020612494743,0), (82464599,324238526118134,1), (85526399,286460273355884,0),
  (88588199,46906843990634,0), (90323100,251965112036893,0), (91854000,214186859274643,0), (108489899,532783216221884,0), (111789720,214337292907993,0), (117675299,318560869633634,1),
  (143700599,577549353888134,0), (154620900,380367497147893,0), (156151800,493920626837893,1), (166664099,268990561095884,1), (169725899,231212308333634,0), (179149320,241961275419118,0),
  (181598879,522456675197084,1), (181973099,256652576812259,0), (182211120,166404769894618,1), (185034899,42321044522384,0), (187722479,219903095994209,1), (190784279,106459152005834,1),
  (193846079,346121767072709,1), (208236420,406940870574493,0), (214360020,230605962450118,1), (216809579,37562974280459,0), (218918700,54775734902143,0), (225042300,307213077059143,1),
  (237085499,535076115956009,1), (238854420,382810830515368,1), (243209099,560407198733009,0), (243447120,42478998550243,0), (248039820,534469770072493,1), (249332699,560516384434634,1),
  (249536700,535083636350518,1), (271003320,573121508447743,1), (272296199,478954665320759,0), (274065120,472343105847868,0), (278045579,290873802050459,1), (278657820,106789376807368,1),
  (281481599,542173186561634,0), (281685600,574062931830643,1), (286278300,82399717413268,0), (293354579,328979611917584,1), (295259699,246061563754634,1), (298321499,183061413917009,1),
  (310806720,70102981061368,1), (312337620,410653184429743,0), (325503479,134083134516959,0), (336593999,290936887122509,1), (339893820,134194987915243,0), (341424720,499967088358993,0),
  (344486520,373966788683743,0), (348466979,531737459835209,0), (349045200,21583281608143,0), (353637900,110023699924393,1)
])

set_option maxRecDepth 4096 in
private def orb175 : Orbit := (580103632733625, 31800925774126, [
  (10682399,385689276656438,1), (13365000,385212511551376,0), (44051040,551570272896151,1), (46029060,571389384158101,1), (61202099,137073434056313,1), (91513919,335966108136413,0),
  (141845567,330377520305678,0), (143316659,187848944767238,1), (145090440,137210535229276,1), (162241499,219945381589688,0), (171766980,545607000481051,0), (188606880,573230982992176,1),
  (199289279,76300672531838,1), (212761199,551433171723188,1), (255966480,103623280303051,1), (272806380,131247262814176,0), (300328679,159172620065213,0), (307225019,554327112748163,0),
  (332307360,460893454113601,1), (345395459,353592839833988,1), (353637900,31800925774126,0)
])

set_option maxRecDepth 4096 in
private def orb176 : Orbit := (580103632733625, 38286578654078, [
  (50331648,218881449234293,1), (76340880,216921665559353,0), (101039400,121158526187453,0), (151371048,301753396767668,1), (173365801,205252360836031,1), (196193221,10656750702106,1),
  (246524869,63576235943911,0), (263552821,121152680746606,1), (313884469,174072165988411,0), (353637900,38286578654078,1)
])

set_option maxRecDepth 4096 in
private def orb177 : Orbit := (580103632733625, 124691775492038, [
  (20207880,257286891545438,1), (46267081,227352517384501,0), (50519700,456179565625538,1), (70727580,8671048945313,1), (73478221,139394249261776,0), (102322440,308062402256363,0),
  (116994661,575414697024676,0), (130466581,365472429940126,1), (158295060,196514130020963,1), (197826181,475968359984626,0), (201194161,133430976846676,1), (203361840,390934349789738,1),
  (214666081,503592342495751,0), (218034061,161054959357801,0), (222286680,423030786612188,1), (252598500,41819827958663,0), (258717121,443258056884151,1), (260695141,463077168146101,0),
  (303118200,373307618092163,0), (353449848,287467539567053,0), (353637900,124691775492038,0)
])

set_option maxRecDepth 4096 in
private def orb178 : Orbit := (580103632733625, 240700534250804, [
  (13601401,139207570605358,0), (18194101,76316606469358,1), (29087100,562798354044554,0), (30373261,77871896130283,0), (31904161,342756408272533,1), (36496861,103312164608908,1),
  (37490040,264629187349154,1), (40551840,226850934586904,1), (41157601,291521624372233,0), (42688501,51968195006983,1), (43613640,567401137955279,0), (44219401,518627883752233,0),
  (60991261,154629444372658,0), (74837401,15281799260983,0), (80961001,166831553116483,0), (81886140,296948155030154,0), (105632100,72336182345054,0), (110973240,291161312844029,1),
  (111579001,546251866263358,1), (122472000,293328042434054,0), (130874940,196934052341654,1), (132943561,94140565672408,0), (133936740,360930976182404,1), (139135201,168906081447358,1),
  (143727901,383455985140483,0), (146789701,534896553294358,0), (158968861,32013901447783,1), (160499761,574339281419158,0), (162030661,486117234506158,0), (163561561,246563805140908,1),
  (165092461,133119861152533,0), (166085640,241700190007904,1), (169929900,10427889523679,0), (171284101,106997788625983,0), (175271040,254474917098029,0), (177407701,107216160029233,0),
  (178938601,573875848774483,0), (186769800,231419749612679,1), (195172740,235913347821779,0), (202078800,572188324384304,0), (203433001,297308466558358,1), (224259840,507567373464779,0),
  (227321640,419345326551779,0), (229390261,513741217017283,1), (234227700,478179435285179,0), (237112801,21068641447108,1), (239568840,16013344749029,1), (241705501,462615618818608,1),
  (253884661,111064349424283,1), (261539161,325723438819033,0), (266376600,358948649110679,0), (269261701,488820187208608,0), (291619440,231327548353529,0), (292157161,301593398759908,0),
  (295463700,353161806924554,1), (297743040,29661557452154,0), (300804840,269324172519029,0), (303866640,206324022681404,0), (306928440,319877152371404,1), (318182461,315132425761408,1),
  (321489000,259043732123804,1), (323768340,540869012460404,1), (324550800,44712199833929,0), (327612600,536593785654554,0), (335090401,579444319557358,1), (338152201,352556431580608,1),
  (339077340,528531028176779,1), (347514300,64038069021554,0), (350576100,303700684088429,0), (353637900,240700534250804,0)
])

set_option maxRecDepth 4096 in
private def orb179 : Orbit := (580103632733625, 509853778531606, [
  (50331648,253231799666536,0), (78211980,290089650998656,1), (83961479,314744775168578,1), (109782659,161892071940353,0), (160114307,308093446508693,1), (210445955,219987760482608,1),
  (252598500,344109883464856,0), (286040279,480488670235328,1), (336371927,46586412070043,0), (353637900,509853778531606,0)
])

set_option maxRecDepth 4096 in
private def orb180 : Orbit := (580103632733625, 205404365819161, [
  (12764099,453453112000643,0), (62161139,261926833256843,0), (72224460,207859830931261,0), (122556108,126342601285591,1), (164323199,287709216933893,0), (214654847,424105715496308,0),
  (264986495,420204042563423,0), (315318143,139669509531488,0), (324822960,42115935864511,1), (353637900,205404365819161,0)
])

set_option maxRecDepth 4096 in
private def orb181 : Orbit := (580103632733625, 202456351875286, [
  (16839900,230080334386411,1), (20826839,121077278160593,1), (71158487,397340660504633,1), (121490135,258157903258373,0), (121866239,203949225693968,1), (122988899,146859661837643,0),
  (156423960,343031729543011,0), (173263860,370655712054136,1), (185238900,506320159497661,0), (235570548,405695432067616,1), (273425339,38205330627218,0), (274547999,561219399504518,1),
  (324879647,257379149114933,0), (353637900,202456351875286,0)
])

set_option maxRecDepth 4096 in
private def orb182 : Orbit := (580103632733625, 521973391411981, [
  (1292879,432992890028453,1), (51624527,228380605275668,1), (51812579,184377047428328,1), (77633759,31524344200103,0), (84199500,79989671233981,0), (134531148,524995011011161,1),
  (145571580,412705193923531,0), (195903228,84239023389211,0), (246234876,193314494428291,0), (296566524,511269814204021,0), (346898172,510298398729901,1), (353637900,521973391411981,1)
])

set_option maxRecDepth 4096 in
private def orb183 : Orbit := (580103632733625, 125089211445953, [
  (3299821,211776813095356,1), (53631469,493986271749661,0), (103963117,459373359450241,0), (151559100,539448949112828,0), (165711301,130132598118031,1), (216042949,218974179194461,0),
  (227899980,137980403284478,1), (255898321,46032918028606,0), (272738221,73656900539731,0), (303118200,373705054046078,1), (353449848,515320629146168,0), (353637900,125089211445953,0)
])

set_option maxRecDepth 4096 in
private def orb184 : Orbit := (580103632733625, 430817033649511, [
  (35455439,149807675781518,0), (85787087,251810678332058,1), (136118735,119506620288173,0), (180374040,262617673470661,1), (230705688,258294734873866,0), (236411579,372641134704593,0),
  (286743227,474644137255133,1), (337074875,342340079211248,1), (353637900,430817033649511,0)
])

set_option maxRecDepth 4096 in
private def orb185 : Orbit := (580103632733625, 324687953063228, [
  (26467441,283948561869481,1), (76799089,511128426904786,0), (101039400,407559900596603,0), (104679421,64184434336531,0), (110666941,422068474425106,0), (121519321,91808416847656,0),
  (171850969,125620404305086,1), (176257620,63180918624578,1), (211706341,7708736758231,1), (252598500,241816005529853,0), (277297020,146052866157953,0), (289918321,368048241958906,1),
  (327816720,477540656291453,0), (353637900,324687953063228,0)
])

set_option maxRecDepth 4096 in
private def orb186 : Orbit := (580103632733625, 162677030479718, [
  (50331648,558171198998258,0), (100663296,322686652918748,0), (135324961,486775918906786,0), (152681760,519947204290268,0), (203013408,335337740075183,1), (253345056,99853193995673,0),
  (303676704,385664895292613,1), (308588821,74871646352011,1), (353637900,162677030479718,1)
])

set_option maxRecDepth 4096 in
private def orb187 : Orbit := (580103632733625, 177694674516113, [
  (5452920,314762244880838,1), (12349260,129813104830163,1), (22122601,198956955915226,0), (55972620,66146402280713,0), (87504181,289633774697776,0), (127652641,488087972865001,1),
  (150276060,491555732952038,1), (157012020,149018349814088,1), (163908360,544172842497038,0), (170483940,44047216271813,1), (173681701,447572798515351,0), (190521601,475196781026476,0),
  (207531720,480506139947588,0), (208377241,371891855953126,1), (214428060,295556999896913,1), (225217141,399515838464251,0), (251315460,574427680485413,0), (252598500,94822726982738,1),
  (255903181,565873599809026,0), (274721101,33213060848476,1), (299419621,421790414838301,0), (309416641,537635751019876,1), (312891541,211848147753751,1), (353637900,177694674516113,0)
])

set_option maxRecDepth 4096 in
private def orb188 : Orbit := (580103632733625, 430148216345356, [
  (27318179,353396513543828,1), (77649827,212985421346543,1), (127981475,21699247284833,0), (178313123,351709320599573,0), (228644771,87923605892513,1), (278976419,579923464268903,0),
  (329308067,46739761466243,1), (353637900,430148216345356,0)
])

set_option maxRecDepth 4096 in
private def orb189 : Orbit := (580103632733625, 194647782427853, [
  (11294521,568076447335906,1), (28134421,15596797113406,1), (78466069,450666238042711,0), (101039400,277519729961228,1), (151371048,485629397350943,0), (196533421,291836622224656,0),
  (202078800,360391677494603,0), (252410448,568501344884318,1), (302742096,363457772417858,0), (353073744,526086165141473,1), (353637900,194647782427853,1)
])

set_option maxRecDepth 4096 in
private def orb190 : Orbit := (580103632733625, 291734529800468, [
  (1122660,234644965944143,1), (49594561,345162063899161,1), (50519700,43118687200343,1), (66434461,372786046410286,1), (116766109,130001535464491,0), (150633961,510905958965911,0),
  (200965609,268121448020116,1), (202078800,457478424867218,1), (222858421,513361424078011,0), (273190069,463944790710091,1), (323521717,409540150229446,1), (353637900,291734529800468,1)
])

set_option maxRecDepth 4096 in
private def orb191 : Orbit := (580103632733625, 292401013188038, [
  (1283040,392899692418988,0), (20547961,243599349786301,0), (61231021,525802447312651,1), (70727580,176380286641313,1), (101379481,144153012746251,1), (104747461,381719262341926,0),
  (114671700,427890070266413,0), (121247280,507868076774813,1), (164248441,131261820907726,1), (171766980,259252234174688,1), (182104081,27956895834376,1), (232435729,339493633945156,1),
  (259334460,447095315250338,1), (289986361,105479437230676,0), (340318009,306520245296956,1), (353637900,292401013188038,0)
])

set_option maxRecDepth 4096 in
private def orb192 : Orbit := (580103632733625, 126244732141036, [
  (50331648,426877458182866,0), (64814699,182563386269018,0), (115146347,346474681640933,0), (165477995,97232737156673,1), (215809643,215662757862488,0), (266141291,288300027002378,1),
  (316290539,156781002591968,0), (324822960,543059934920011,1), (353637900,126244732141036,1)
])

set_option maxRecDepth 4096 in
private def orb193 : Orbit := (580103632733625, 299304069216661, [
  (50331648,317910127961116,0), (66345599,412508473891268,0), (84199500,437423981772286,1), (89064360,329383516839886,0), (139396008,541357453162216,1), (156423960,439879446884386,0),
  (206755608,71749750473091,1), (216782039,303854142680843,0), (217904699,246764578824518,0), (257463360,25519709217511,0), (267301739,55238300080718,1), (317633387,549327157166633,0),
  (318944099,329636526357893,0), (353637900,299304069216661,1)
])

set_option maxRecDepth 4096 in
private def orb194 : Orbit := (580103632733625, 457817351149913, [
  (7994581,381413542377376,0), (28202461,66500141750551,0), (50519700,209201508549788,0), (92194081,519533454933001,1), (101039400,540689298683288,0), (109033981,547157437444126,0),
  (114671700,13202775494663,1), (165003348,456694978447553,1), (202078800,43457613483038,0), (206598481,458585303043376,1), (256930129,238169302837156,1), (294272881,270917612332876,1),
  (323326080,258924677069813,0), (353637900,457817351149913,0)
])

set_option maxRecDepth 4096 in
private def orb195 : Orbit := (580103632733625, 531235853631253, [
  (2721719,101546692350989,1), (3061800,437008593128878,0), (4252619,513067601775614,1), (5559959,133298587626089,1), (7042140,367479138334078,0), (7416479,273958194263639,1),
  (9340920,372039287827978,0), (10308060,85372401522178,0), (10478279,466452586228514,1), (13369860,92032729321303,1), (17418359,198241549710089,1), (17879940,495144953235703,0),
  (19410840,157979506617703,1), (19901700,133144785506503,0), (20480159,542067324127214,0), (20941740,98254927828828,1), (21092519,71083881597614,1), (22351140,123339909500578,1),
  (28678860,125334368316928,0), (28999739,559120397614664,0), (36177959,217044020772464,1), (37708859,73683194538839,0), (37932419,209203794153239,1), (40721940,339855155822953,0),
  (42252840,532349547787828,1), (42456960,67029203649178,0), (43020720,344415305316853,0), (44308739,512716474424039,1), (45518760,401574193428178,1), (48988800,410804024738878,0),
  (49956059,112225747212464,1), (51710519,53941726442489,0), (52629059,78901577833964,1), (54159959,238203516504839,0), (54500040,432881373607453,1), (56798820,437441523101353,1),
  (59467079,544957105696889,0), (62679539,255256589992289,0), (65337840,409215806056828,1), (66868740,399935021418703,1), (67019519,486753847683989,1), (68550419,192061638998114,1),
  (71714279,3396025636889,0), (74776079,246334211752514,0), (75169620,376515901594603,1), (76457639,402657287186039,1), (77667660,30124436499928,0), (77988539,208852666801664,0),
  (82328519,11577674211989,0), (84777959,170617567198964,1), (85239540,439896988213453,0), (86308859,355141402945214,0), (88179840,405257391096328,0), (88554179,141515938192514,0),
  (90478620,409817540590228,0), (91615979,384454124308139,1), (97486740,315206916957703,1), (99168419,149697586767614,1), (99508500,79316234605378,0), (101617859,308737479754589,0),
  (102006659,105783790816589,0), (103863179,95112015001889,1), (104256720,351512375922478,1), (113286600,222786246540628,0), (117315659,84601764701339,1), (117539219,321009952617239,1),
  (118457759,446857392310214,0), (123594660,130029353486803,1), (126656460,288021063738178,0), (131657400,439301492863003,1), (132235859,518592398277839,1), (136012079,565156460497514,0),
  (139073879,555875675859389,1), (139467420,314607608773228,0), (140755439,283426501011539,0), (142286339,114843777702539,1), (146013959,363330330567089,1), (146402759,109932847478339,1),
  (147933659,370122374450714,1), (149688119,564057324434489,1), (150606659,336798205072214,1), (153245520,533743311934603,0), (154776420,20024585788978,1), (155913779,113891955681389,0),
  (162853859,501450243122714,1), (164384759,383311313964464,1), (164846340,259958951935453,0), (166528019,122073604256489,1), (169317540,291704261406328,1), (170085420,229879504312228,1),
  (174435239,559666326122789,0), (178551659,554755395898589,1), (179115300,504703728136378,0), (179693759,59466522944714,0), (180306119,67699124847239,1), (183469979,307805761767389,1),
  (186361560,455730301434178,1), (187688340,558663301879453,0), (192893400,446398563468628,1), (193933440,260177323338703,0), (195002759,492278644186214,1), (198064559,79447506342089,0),
  (198453359,204378479383964,0), (198676919,62458211169239,0), (202234320,110648718137728,0), (206263260,57639233309428,1), (206584139,373941447658664,1), (209733300,142534755846253,1),
  (210924119,101000763842864,1), (211264200,133253971208128,0), (212795100,477079745625253,1), (213835140,416967990872203,1), (215244540,88946413488703,0), (218306340,473935197418453,1),
  (218680679,415462863569639,0), (221893139,226649936166539,1), (223424039,512061360214289,0), (226082340,494053096219453,1), (227540459,507150429990089,0), (229071359,389011500831839,1),
  (232084440,365186238599953,1), (233615340,78464586132703,0), (233989679,142061866700639,1), (234383220,369746388093853,1), (235146240,170071389796078,0), (235350360,335298472541803,0),
  (242849459,359858918497964,1), (243073019,192716753207864,1), (244603919,377240588954114,0), (245522459,326534749119464,1), (245911259,527131413387464,1), (247393440,474153568821703,1),
  (248924340,61322430977578,1), (250659360,419043905688178,1), (250829579,280181779256264,1), (251986140,446311214907328,1), (254042039,469697307983789,1), (257191200,233158888195003,1),
  (258231240,97381442215828,0), (258722100,324765691858378,0), (259912919,330836665763489,0), (260253000,391150598446378,0), (260831459,431462208381089,1), (262362359,464654661675089,1),
  (262974719,94558807446989,0), (268063020,342122405582728,0), (274031100,509398713306253,1), (274609559,377087728971839,1), (275562000,20901884236003,1), (276140459,233726902738214,1),
  (276602040,162565306085953,1), (277092900,87286790824003,0), (279916679,355956656184014,0), (281073240,446529586310578,0), (284339160,391419923177053,1), (284509379,556421604367514,1),
  (290871000,205534905683878,1), (293441940,438805131197203,1), (294900059,479526447478964,0), (296382240,404165534080078,0), (301179060,87556115554678,0), (301499939,111459020952164,0),
  (304561739,303953412917039,1), (306180000,188392750528753,0), (306758459,569691306638339,0), (307220040,153502892851078,1), (309820259,509966727849464,1), (310432619,165092770696739,0),
  (313222140,100301726457703,1), (314957160,180582333339178,0), (316283940,6074465955328,0), (321489000,297360080750503,1), (322529040,489467296751203,0), (323598359,127707586460339,0),
  (323987159,101307177049964,0), (324059940,429742717962328,1), (326660159,67983007671464,0), (327048959,470354848542464,0), (328531140,7493880076453,0), (331592940,115041796177078,1),
  (331797060,456822158450428,0), (331967279,223405214411264,0), (340827059,239427089605589,0), (342430740,318373302304828,1), (342581519,55033583458739,1), (345371040,283733705187703,0),
  (346901940,72677743946578,1), (347106060,389236209144553,0), (347669820,288293854681603,1), (348432840,391281621288328,1), (351698760,336171958154803,0), (353637900,531235853631253,1)
])

set_option maxRecDepth 4096 in
private def orb196 : Orbit := (580103632733625, 429260290471783, [
  (13778100,68292360899533,0), (15547140,432533435171608,0), (17078040,19702297327483,0), (30039779,503298635733779,1), (30856140,390169382941108,0), (32149019,259819373807879,0),
  (33679800,401636307960658,1), (47457900,40668378388408,1), (47458019,137749759391129,0), (47696040,86305575318733,0), (48988800,107053284976408,0), (49941479,253809307520654,0),
  (59705219,277179900366254,1), (63719579,199434828111404,1), (64297919,275869671946754,1), (66066840,101045645038108,1), (67597740,268318139927608,0), (79606919,2468675077754,1),
  (81137700,13044395877283,1), (81375840,58681592807608,1), (82906740,377285470149358,1), (95153940,353482987195108,1), (96446819,140588587633379,1), (96684840,545977379159983,0),
  (97399379,475674653222654,0), (110224919,111436005299504,0), (111993840,49619179572733,0), (113524740,242113571537608,1), (125533919,216363464561129,0), (127064819,249555917855129,0),
  (127302840,385583583472858,0), (128595600,456775087281283,1), (156151919,300108897707504,1), (159213719,492603289672379,1), (160166279,20588648849654,0), (164044440,490729414137733,0),
  (172991819,438228810263129,0), (174522719,294867984029504,1), (192315179,490633094345279,0), (205140719,50728755196004,0), (206671619,134365002640754,0), (208202519,571107809140754,0),
  (211502340,26471810828233,1), (221980619,188848667751629,0), (222933179,95162483059529,1), (225042419,129124088962754,1), (226811340,59773449823858,0), (241882200,375322553869033,1),
  (242120340,572291133251608,1), (252598619,121262718445754,1), (254129519,305786554192004,0), (257429340,277708110267358,0), (271921979,47557517151029,1), (272500319,23104772684879,1),
  (275800140,544667150740483,0), (288047340,92092417504858,1), (289340100,491168583293158,0), (290871000,431444004504283,0), (291109140,250084127756233,0), (292640040,240803343118108,0),
  (301587419,149323443763379,1), (303118319,535622456112629,0), (304070879,38385918214529,0), (304887240,368332242616108,0), (305601779,323797342262279,1), (319958100,456884272982908,1),
  (335267100,162301249998658,0), (336219779,281433290031779,0), (339281579,19933534639904,0), (353637900,429260290471783,1)
])

set_option maxRecDepth 4096 in
private def orb197 : Orbit := (580103632733625, 457150867762343, [
  (50331648,11150833857008,0), (100663296,76036152947873,0), (150994944,52306390137938,1), (158288461,333806750930161,0), (208620109,139173134400991,0), (252598500,374278920228968,0),
  (302930148,508382519057258,0), (326687461,29942943307786,1), (353637900,457150867762343,1)
])

set_option maxRecDepth 4096 in
private def orb198 : Orbit := (580103632733625, 255474408898463, [
  (5438221,227439172703251,0), (6896340,70525268847788,1), (43783740,349395949436288,1), (63991620,481991065489688,0), (93112621,39771481992751,0), (94303440,100780106836163,1),
  (96480601,277337731588426,1), (109952521,67395464503876,1), (160284169,465625649704906,1), (194152021,205515377059501,1), (196625880,284150733600488,0), (197520001,443081626655176,1),
  (245862540,515139844503038,1), (257020981,192624185220976,0), (259494840,567756954048038,0), (266070420,67631327822813,0), (291716521,116943242658751,1), (322402561,283301004003526,0),
  (353637900,255474408898463,1)
])

set_option maxRecDepth 4096 in
private def orb199 : Orbit := (580103632733625, 19439948041268, [
  (8668501,578601093973411,0), (59000149,115698208551616,0), (64053061,553432576574386,0), (101039400,102311895574643,1), (151371048,433604871537683,1), (165092461,139072838907511,0),
  (200956140,242273406964343,0), (202078800,185183843108018,1), (232452061,249568768952011,1), (282783709,560137393841716,1), (333115357,148040394837571,0), (353637900,19439948041268,1)
])

set_option maxRecDepth 4096 in
private def orb200 : Orbit := (580103632733625, 577445573278328, [
  (50331648,535629169648418,0), (50519700,328829730678203,0), (58412221,546540174277606,1), (108743869,312847192753786,1), (151559100,411701678211578,0), (159451621,132180436610731,1),
  (209783269,478591087820536,0), (243651121,270300349166356,1), (293982769,36607367642536,1), (344314417,396373209612616,0), (353637900,577445573278328,1)
])

set_option maxRecDepth 4096 in
private def orb201 : Orbit := (580103632733625, 359310011143838, [
  (2891581,430539829061851,0), (7382221,553926950944876,1), (45066780,553730230912613,1), (70251181,541035759106351,0), (87091081,568659741617476,1), (94303440,204615709081538,1),
  (101039400,442181958677213,0), (151371048,530602259945603,0), (151559100,193566116077088,1), (165031020,88594982534813,0), (195989101,515253375429301,1), (236672161,217352840222026,0),
  (259494840,91488923559788,0), (290185621,189114991432876,1), (340517269,62707880325781,0), (353637900,359310011143838,0)
])

set_option maxRecDepth 4096 in
private def orb202 : Orbit := (580103632733625, 341926169432356, [
  (2823779,360275212746203,1), (53155427,6624445275293,1), (103487075,411492202086083,1), (153818723,259993331234573,1), (168399000,38062361809981,1), (180204059,41678614451228,0),
  (230535707,268131479713943,1), (246610980,398401867010656,0), (255422279,277403265212828,0), (263450880,426025849521781,0), (313782528,319970953197586,1), (331763159,456038352118103,1),
  (353637900,341926169432356,0)
])

set_option maxRecDepth 4096 in
private def orb203 : Orbit := (580103632733625, 191393840546663, [
  (19974481,424082621329876,1), (36814381,451706603841001,0), (36887400,470264521135163,1), (50519700,522881630680163,0), (57095280,22756004454938,1), (107426928,329001780465203,1),
  (107648881,236414930619376,1), (144662760,210599085530588,0), (194994408,516844861540853,0), (202078800,357137735613413,0), (208688281,402158825686126,0), (212056261,59621442548176,0),
  (238966200,55904783468288,0), (271557241,389267633847601,0), (289412881,285962708774251,1), (289485900,387392573601788,1), (292887781,540278738241751,0), (343219429,422606483264656,0),
  (353637900,191393840546663,1)
])

set_option maxRecDepth 4096 in
private def orb204 : Orbit := (580103632733625, 176870735834563, [
  (476280,293367026770588,1), (3538080,173917869192838,1), (12117719,69634265209394,0), (13778100,269896953619063,1), (15553739,419892290626694,1), (30862739,222156984983819,1),
  (32148900,208971332112313,0), (33679800,149246753323438,1), (34156080,265743044259463,1), (35686980,433015539148963,0), (45797519,345874090320644,1), (45927000,478550829424438,0),
  (47934180,434434953270088,0), (61106519,400357755431519,1), (64774080,130571145647713,1), (76415519,379175729316269,0), (79477319,42010282698269,1), (79851539,199773916150694,1),
  (80083080,214316578794088,0), (81382439,56413089917069,0), (91724519,332771806125644,1), (94786319,96493947809144,0), (99984780,471994834629088,1), (113286600,423302864402188,0),
  (115062239,332652915028319,1), (115293780,379186988247838,1), (116824680,168131027006713,1), (129071880,522657000183088,1), (132133680,75323180625463,0), (145435500,404959666529188,0),
  (147211139,172149933639569,0), (156022319,238762917026519,1), (159213600,523207781389063,1), (176529780,184508882250463,1), (191233019,195088636376519,1), (191362500,202201818611563,0),
  (194424300,7086969807688,0), (206542019,73019021959769,0), (210209580,156884899739338,0), (211508939,481691397746444,1), (211740480,500710674156463,0), (223381919,211138934515394,1),
  (225287039,48988462206569,1), (226817939,435287474555819,1), (238820400,545044921714063,0), (243889380,129260917228213,0), (252469019,488688988046144,0), (253999919,193996779360269,0),
  (255905039,233621483654444,0), (269308919,46705267868144,1), (272370719,213977762757644,1), (272500200,517420939202938,1), (275806739,463348199873444,1), (284617919,151632727129769,0),
  (288053939,47896605190319,0), (289584839,509861308765694,1), (289816380,229165834215088,1), (291115739,341278585456694,0), (291347280,320772637878463,0), (292878180,387157544466463,0),
  (299926919,534001054220519,1), (303118200,508358525968063,0), (306656280,505405659326338,1), (316766819,92017334042519,1), (319828619,461065005535019,0), (323019900,185933149069438,1),
  (335267100,540459122245813,1), (336668519,19081285357019,1), (340104539,344117413698944,1), (353637900,176870735834563,0)
])

set_option maxRecDepth 4096 in
private def orb205 : Orbit := (580103632733625, 400909763462963, [
  (8500021,335314645908751,1), (11974921,9527042642626,0), (43783740,494831304000788,0), (50519700,152293920862838,1), (63991620,47322787320563,1), (107935740,298832570945663,0),
  (140225461,87312669586651,0), (142203481,107131780848601,0), (144823140,577703251534163,0), (146106180,98098298031488,0), (159043381,134755763359726,0), (165031020,130194734853938,1),
  (166902001,495709134838426,0), (180373921,285766867753876,1), (202078800,566653658529713,0), (226402981,245251693404226,1), (243242881,272875675915351,0), (247145580,180970245564863,0),
  (252598500,318037815929588,0), (302930148,525688903372478,0), (308624461,363552494697901,0), (310014540,464576466012413,0), (345298021,307690663397626,0), (352140901,219469309727176,1),
  (353637900,400909763462963,0)
])

set_option maxRecDepth 4096 in
private def orb206 : Orbit := (580103632733625, 316158343848856, [
  (45688979,150966222731078,0), (96020627,567729765926168,0), (96208679,482454012864578,1), (146540327,319113923326043,0), (196871975,235594036768208,0), (247203623,233133648634823,0),
  (269438400,178038431293231,0), (319770048,263058512812786,0), (353637900,316158343848856,0)
])

set_option maxRecDepth 4096 in
private def orb207 : Orbit := (580103632733625, 235265442039136, [
  (50331648,188141708405341,0), (100663296,64950075900946,0), (150994944,476230054378951,1), (201326592,82488553972606,0), (223756139,112466165825768,1), (273153179,501043519815593,1),
  (281413440,232809976927036,1), (331745088,572421998448991,1), (353637900,235265442039136,1)
])

set_option maxRecDepth 4096 in
private def orb208 : Orbit := (580103632733625, 111435153301981, [
  (4354679,564998403293078,0), (54686327,163196741405543,0), (84199500,249555065857606,1), (101039400,277179048368731,0), (151371048,410350024304911,0), (155913779,399254508226328,0),
  (206245427,577556479072418,0), (206433479,150638665626203,1), (256765127,328940636472293,0), (307096775,438024327580958,1), (353637900,111435153301981,0)
])

set_option maxRecDepth 4096 in
private def orb209 : Orbit := (580103632733625, 378239877983476, [
  (50331648,547180089772006,0), (51535440,330182917932376,1), (79018859,315210426189413,0), (122642219,251543723639963,1), (139209840,142515227221876,0), (166420980,54556959099151,0),
  (167708999,445963943408738,0), (186633839,478060380231188,0), (236965487,426613797717953,0), (267465359,428337211711163,0), (281097659,480954321256163,1), (304133940,164439022865626,0),
  (310976820,76217669195176,0), (353637900,378239877983476,1)
])

set_option maxRecDepth 4096 in
private def orb210 : Orbit := (1826252177124375, 1379164851685637, [
  (4490640,241670638505312,1), (6123719,1683096307215331,0), (7484400,700842614468012,1), (12295800,134331735033512,0), (16815719,1459473591649081,0), (24834719,378630466412206,0),
  (29937600,492128079939512,0), (31006800,1177904407676012,1), (41912640,502563806665937,0), (48648600,1535700752582012,0), (56133000,857378515364387,0), (62256719,1422203139054706,1),
  (72948719,1198580423488456,1), (80967719,117737298251581,0), (86070600,1796593920742637,1), (89884080,1077025715987237,1), (91659719,1720366759809706,1), (93555000,1118271683525012,0),
  (93626280,1650990685940612,1), (104781600,1013914416260762,0), (110370719,415900919006581,0), (118389719,1161309970894081,0), (124241040,346027905769562,0), (130977000,1379164851685637,0)
])

set_option maxRecDepth 4096 in
private def orb211 : Orbit := (1826252177124375, 867926200762637, [
  (972119,1536666149591581,1), (10157400,77792605761887,0), (11664119,1313043434025331,0), (19683119,232200308788456,0), (30375119,8577593222206,1), (33359040,1810123242348437,1),
  (36352800,443043041186762,0), (38394119,753986645109706,0), (49086119,530363929543456,0), (56133000,346139864441387,0), (57105119,1275772981430956,1), (58806000,234328506658262,1),
  (62619480,1341012479027237,1), (66361680,88725271856237,0), (67797119,1052150265864706,1), (73774800,703936209347387,1), (75816119,1797559317752206,1), (77517000,1277901179300762,0),
  (81330480,558332974545362,0), (86508119,1573936602185956,1), (93555000,607033032602012,1), (94527119,493093476949081,0), (96976440,610014668809562,0), (97297200,1180998002555387,1),
  (100041480,1601905647187862,1), (105219119,269470761382831,1), (108203040,505657401545312,1), (111196800,964829377508012,0), (113238119,1014879813270331,1), (116008200,398318498073512,0),
  (123930119,791257097704081,1), (129907800,182149873026137,0), (130977000,867926200762637,1)
])

set_option maxRecDepth 4096 in
private def orb212 : Orbit := (1826252177124375, 263136257582206, [
  (5170921,1267712940164687,1), (10692000,39513542015956,0), (11906881,474597708956387,1), (19391281,1622527648863137,1), (19462561,328994474154362,0), (29403000,561299878337206,0),
  (31366321,1632963375589562,0), (50398081,1421267204853512,1), (56133000,2243089421581,0), (56813281,57168639899387,1), (56884561,589887642314987,1), (61303921,745926603843437,0),
  (64297681,1205098579806137,1), (68039881,1779063549759512,0), (74844000,524029425742831,1), (75595561,1633460314957487,0), (85536000,300406710176581,1), (93555000,1045815762064081,1),
  (98725921,1006819772004062,1), (102788881,325515898578887,1), (104247000,822193046497831,1), (105461881,213704540795762,0), (112266000,1567602098385331,1), (113017561,68101305993737,0),
  (121499881,1369088571221387,1), (122958000,1343979382819081,0), (130977000,263136257582206,1)
])

set_option maxRecDepth 4096 in
private def orb213 : Orbit := (1826252177124375, 1305743533215137, [
  (2187119,607703801527831,0), (10206119,1353112853415331,0), (14968800,1775351235904262,0), (19459440,637857022723937,1), (20898119,1129490137849081,0), (26195400,1670993968640012,1),
  (26266680,377460793931237,0), (28917119,48647012612206,1), (38170440,1681429695366437,1), (44977680,1421033466573737,1), (47628119,570433348933456,1), (49397040,1577072428102187,1),
  (52390800,209992226940512,0), (56881440,898750190884562,0), (59946480,64388992138487,0), (63688680,638353962091862,1), (66339119,1092219685254706,1), (71101800,1253564899583012,1),
  (75913200,687054020148512,0), (77031119,868596969688456,0), (85050119,1614006021575956,1), (86819040,11713419138437,0), (90882000,1156661722837637,1), (95742119,1390383306009706,1),
  (97368480,325282160299112,0), (103761119,309540180772831,0), (105530040,1055286091780937,0), (122472119,831326517094081,1), (130977000,1305743533215137,1)
])

set_option maxRecDepth 4096 in
private def orb214 : Orbit := (1826252177124375, 366403400936581, [
  (8019000,1111812452824081,0), (9088081,1233589115504762,1), (18711000,888189737257831,1), (22987681,1017420490457387,0), (24056881,1703196818193887,1), (26730000,1633598789145331,0),
  (34214281,913063223193137,1), (38704921,1601821187137187,1), (45441000,329132948342206,1), (52925281,130383718711262,1), (56133000,105510232775956,0), (60409681,1278313658618012,0),
  (61478881,137837809230137,1), (64152000,850919284663456,0), (67965361,1132710423815987,1), (71707561,1706675393769362,0), (74844000,627296569097206,0), (79120681,495634154136137,1),
  (82862881,1069599124089512,0), (93555000,1149082905418456,0), (101573881,286919619607637,1), (101574000,68239780181581,1), (116542681,756527322296762,0), (121354081,190016442862262,1),
  (130977000,366403400936581,1)
])

set_option maxRecDepth 4096 in
private def orb215 : Orbit := (1826252177124375, 407776059561887, [
  (15040080,1410102764666612,1), (15114719,738665984754706,0), (23133719,1484075036642206,1), (29937600,1346991464940137,1), (31006800,206515615552262,1), (33825719,1260452321075956,1),
  (41844719,179609195839081,1), (45975600,676123318241387,0), (49397040,679104954448937,1), (52536719,1782238657397206,0), (56133000,1712241900365012,0), (60555719,701395532160331,0),
  (68108040,1722677627091437,1), (83397600,937016486402012,1), (86070600,825205128618887,1), (86819040,939998122609562,0), (87139800,1510981456355387,1), (93626280,679601893816862,1),
  (104781600,42525624137012,0), (108669719,1521345489236581,0), (116688719,440502363999706,0), (130977000,407776059561887,1)
])

set_option maxRecDepth 4096 in
private def orb216 : Orbit := (1826252177124375, 498439013493437, [
  (2993760,957610989456137,0), (3334079,498249468414706,0), (4062960,1643387317192637,1), (10549440,812007754654112,0), (14026079,274626752848456,1), (14291640,1385972724607487,0),
  (18711000,1542011686135937,0), (22045079,1020035804735956,0), (25446960,748896454927637,0), (32737079,796413089169706,1), (40756079,1541822141057206,0), (41484960,78028308228887,0),
  (44157960,1792469127570137,1), (51448079,1318199425490956,1), (56133000,1802904854296562,1), (59467079,237356300254081,1), (70159079,13733584687831,0), (70424640,864186388286237,1),
  (78178079,759142636575331,1), (81579960,227110118606387,1), (97617960,1382494149032012,0), (104104440,551114586493487,1), (107581079,1057306257330331,1), (115600079,1802715309217831,0),
  (122815440,1594687259135987,1), (126292079,1579092593651581,1), (126486360,1635933226673762,0), (130977000,498439013493437,1)
])

set_option maxRecDepth 4096 in
private def orb217 : Orbit := (1826252177124375, 1147145235732512, [
  (71280,1679864238148112,0), (4490640,9651022552187,0), (4908719,213786053554081,1), (7484400,468822998514887,1), (12927719,959195105441581,0), (23201640,1053223695194687,0),
  (29937600,260108463986387,1), (31006800,945884791722887,1), (31638719,1480981441762831,0), (37422000,1408038403893137,1), (50349719,176515600959706,0), (56133000,625358899411262,0),
  (61041719,1779145062517831,0), (64686600,632812989930137,1), (68108040,635794626137687,0), (69060719,698301937280956,1), (79752719,474679221714706,0), (89884080,845006100034112,1),
  (93555000,886252067571887,0), (105530040,896687794298312,0), (106482719,1741874609923456,1), (117174719,1518251894357206,0), (119750400,1251502502996762,1), (124561800,684991623562262,0),
  (130977000,1147145235732512,1)
])

set_option maxRecDepth 4096 in
private def orb218 : Orbit := (1826252177124375, 1220154074885762, [
  (3402119,488968683776581,1), (7555680,1074550840083737,0), (14094119,265345968210331,1), (16038000,549285928187012,0), (19780200,1123250898140387,1), (22113119,1010755020097831,1),
  (26195400,1585404510310637,0), (30686040,447910297130312,0), (32805119,787132304531581,0), (44906400,802725005828762,1), (51516119,1308918640852831,0), (52390800,124402768611137,1),
  (59535119,228075515615956,0), (63688680,552764503762487,1), (70227119,4452800049706,1), (86819040,1752376137933437,0), (88938119,526239136370956,1), (96957119,1271648188258456,1),
  (97368480,239692701969737,1), (101039400,280938669507512,0), (101110680,813657671923112,0), (130977000,1220154074885762,0)
])

set_option maxRecDepth 4096 in
private def orb219 : Orbit := (1826252177124375, 127083884173262, [
  (5103119,1606787633524081,0), (7484400,1275013824080012,0), (11975040,137519610899687,1), (15795119,1383164917957831,1), (16038000,1282467914598887,1), (18711000,1170656556815762,1),
  (34506119,78699077154706,0), (37422000,387977052333887,0), (44977680,242373817531862,0), (49397040,398412779060312,0), (61236119,1345894465363456,0), (63688680,1285946490174362,1),
  (74844000,648870220494512,1), (79947119,41428624560331,0), (90639119,1644058086118456,1), (98658119,563214960881581,1), (105530040,1702878619863437,1), (117369119,1085001297202831,0),
  (130977000,127083884173262,1)
])

set_option maxRecDepth 4096 in
private def orb220 : Orbit := (1826252177124375, 333447286593437, [
  (15241079,791109783662206,1), (18711000,1377019959235937,0), (25933079,567487068095956,0), (32931360,1731834667934387,1), (44644079,1089273404417206,1), (47971440,907909195914737,0),
  (52663079,8430279180331,1), (60195960,956609253971387,0), (63355079,1611059740738456,0), (63617400,959590890178937,1), (71374079,530216615501581,1), (77837760,1314405598877387,0),
  (85393440,1168802364075362,0), (90085079,1052002951822831,1), (97617960,1217502422132012,0), (100290960,1105691064348887,0), (101360160,1791467392085387,0), (108796079,1573789288144081,0),
  (126557640,177408325064987,0), (130977000,333447286593437,0)
])

set_option maxRecDepth 4096 in
private def orb221 : Orbit := (2900518163668125, 292849836771214, [
  (50331648,367412841389134,0), (100663296,1830977898158404,0), (150994944,2109952575145774,0), (196465500,615129632734339,1), (246797148,689692637352259,0), (297128796,2153257694121529,1),
  (347460444,2432232371108899,1), (392931000,937409428697464,0), (396258361,2988343641728,1), (427461181,2333166271569578,0), (477792829,213020573728043,1), (528124477,609966656642333,1),
  (578456125,1229468509875323,1), (628787773,1509098510658638,1), (679119421,947463321012653,1), (729451069,1592987472363368,0), (779782717,1271960165143658,1), (785862000,1581969020623714,0),
  (836193648,1656532025241634,1), (886525296,219578918342779,0), (936856944,498553595330149,1), (943034400,2419896490127839,0), (993366048,2494459494745759,1), (1011244381,1513654790406203,1),
  (1061576029,2294027256232793,0), (1111907677,2690973339147083,0), (1162239325,409957028711948,0), (1165695300,1431571782507589,0), (1169022661,24473663372603,0), (1219354309,1928221417984943,1),
  (1269685957,548024626016858,0), (1320017605,2290901768035598,1), (1325321881,1143142644026828,1), (1362160800,1753851578470714,0), (1393697221,1917578801346653,1), (1413263581,1735523602320953,0),
  (1421621161,2096272351706978,0), (1470412321,2804615573092778,1), (1520743969,1844677140718493,1), (1571075617,501312325431908,0), (1577920381,314423168693078,1), (1617480781,104831682338828,1),
  (1638811321,1285296534980903,0), (1689142969,325358102606618,0), (1728896400,808497510312214,1), (1768189500,292849836771214,1)
])

set_option maxRecDepth 4096 in
private def orb222 : Orbit := (2900518163668125, 310974287006828, [
  (50331648,529586317972793,1), (89812800,854245943058953,1), (105292019,2723068788306589,0), (144585119,2207421114765589,1), (168399000,1692173412563078,0), (218730648,1910785443529043,0),
  (269062296,1757435590253333,0), (319393944,1482706547177573,0), (341050619,2529700910728714,1), (353637900,2631388817941328,1), (403969548,2850000848907293,0), (410376780,893591848307603,1),
  (460708428,2235579168059318,0), (511040076,305086439901233,1), (561371724,1153732685611223,1), (611703372,378483227761538,1), (627566940,82616031581528,1), (654617700,2604641787255953,1),
  (673596000,34734461895578,0), (723927648,253346492861543,1), (774259296,99996639585833,1), (824590944,2725785760178198,0), (874922592,827161013542763,0), (880165440,2154414719915903,1),
  (900604980,2529545479244228,0), (930447119,596022134949964,0), (980778767,2229756958772884,0), (1027233900,2355148992830078,1), (1056048840,438658472836028,1), (1075615200,256603273810328,0),
  (1087619519,1433949604454089,1), (1094593500,587214112118078,0), (1144925148,805826143084043,0), (1195256796,652476289808333,1), (1245588444,377747246732573,0), (1279832400,1526429517496328,1),
  (1310280419,445624896833839,1), (1360612067,1112520332767384,1), (1410943715,1242382044187279,1), (1461275363,2858881566080899,1), (1506745919,767904692796964,1), (1557077567,1434800128730509,0),
  (1607409215,1564661840150404,0), (1657740863,280643198375899,1), (1708072511,1885016847383119,1), (1758404159,545182620699439,1), (1768189500,310974287006828,1)
])

set_option maxRecDepth 4096 in
private def orb223 : Orbit := (2900518163668125, 1420107283836964, [
  (33945361,46310803697603,0), (44566081,16172892619328,0), (94897729,257713920926543,0), (145229377,2317012311081458,1), (195561025,2374753729453823,0), (196465500,1742387079800089,1),
  (218578381,1250044111449578,0), (268910029,1491585139756793,0), (297164581,2087971580953703,1), (347496229,2329512609260918,1), (397827877,1488292835747708,0), (448159525,1546034254120073,0),
  (482403481,126668822663828,1), (524173561,1682264434634228,0), (563201100,797033011641589,1), (611242081,1717459434574328,1), (661573729,439681424769668,1), (711905377,979660776812708,0),
  (756332521,478414199972153,1), (798959700,603665134063714,0), (849291348,1033627597471009,1), (899622996,536763381563404,0), (949954644,1618252965494524,0), (995425200,925944930026839,0),
  (1045756848,1355907393434134,1), (1096088496,859043177526529,1), (1146420144,1940532761457649,0), (1177330021,1030893850194653,0), (1197769561,1406024609522978,1), (1248101209,1804101538726568,0),
  (1284838081,1441219609463078,0), (1335169729,163441599658418,0), (1381137361,2394349317143228,1), (1388356200,1570504521953089,0), (1391758081,2364211406064953,1), (1429928521,202174374860903,0),
  (1480260169,1603922668635368,0), (1530591817,1922910160589408,1), (1537436581,612500134129328,0), (1549536361,875030279031353,0), (1599868009,2239946596124318,0), (1650199657,2522102111396858,0),
  (1700531305,802700654886848,1), (1750862953,1655410008265913,0), (1768189500,1420107283836964,0)
])

set_option maxRecDepth 4096 in
private def orb224 : Orbit := (2900518163668125, 1595109981248228, [
  (27630839,2530974743914339,1), (77962487,2513821759167259,0), (128294135,927830169550279,0), (178625783,2777441164413274,0), (195859620,2504187475548203,0), (244240920,405641756528453,1),
  (252598500,766390505914478,0), (301389660,1474733727300278,0), (351721308,1133878223139743,1), (353032020,1279524250888328,1), (403363668,2678979644928668,1), (420561839,275016172172464,1),
  (420997500,2147589631470728,0), (471329148,1769902150628693,1), (521660796,2120844657924983,0), (571992444,1238351604370598,0), (577296720,365740448456828,0), (577734239,1112943641676589,1),
  (605630520,450804775554578,1), (645672060,1140176605776653,1), (696003708,2732999877394868,1), (746335356,2153934973483283,1), (796667004,341434508721023,1), (800395139,124618934056339,0),
  (829895220,2437539136791203,0), (858229020,2522603463888953,1), (908560668,1021540694261168,0), (936815220,460012769724953,1), (987146868,1859468163765293,1), (996860639,446898730019464,1),
  (1047192287,2363424521051134,1), (1097523935,2711111707212904,0), (1147855583,693365150518399,0), (1198187231,1105430937780619,1), (1248518879,728614599429439,1), (1279226520,174564950443328,0),
  (1329558168,1574020344483668,1), (1357812720,1012492419947453,1), (1363596239,2402062825529089,0), (1395983160,1750973552411528,0), (1402889339,1886415151988089,1), (1453220987,1869262167241009,1),
  (1503491220,2161299311679953,0), (1553822868,2041435667608418,1), (1591432920,2753680269974078,1), (1599354839,2208694947951214,1), (1649686487,2191541963204134,1), (1669021200,1297384836406103,0),
  (1719352848,2853376131342818,0), (1768189500,1595109981248228,1)
])

set_option maxRecDepth 4096 in
private def orb225 : Orbit := (2900518163668125, 2179142018044714, [
  (18613681,2422301665542203,0), (68945329,1801821579520043,0), (119276977,992811587986208,0), (169608625,360499372088573,0), (195370261,1263731376816353,1), (222660900,1190817310424464,1),
  (222830881,791609745560078,1), (244161421,1972074598202153,1), (271212181,1593582190208453,1), (321543829,973102104186293,0), (371875477,164092112652458,1), (391229881,2172808871116328,0),
  (419126400,1513097106387589,1), (420044821,256318351122278,0), (458589481,404873990404328,0), (508921129,336873554604668,0), (559252777,80343213293333,1), (609584425,510647618198,0),
  (659916073,956546069968388,1), (710247721,406375378993028,0), (760579369,707964570224993,0), (785862000,567743038229089,1), (825155100,52095364688089,0), (875486748,1789010676546634,1),
  (925818396,2690815298455279,0), (938196961,2070965532419228,1), (988528609,2159500997515943,0), (1021620600,374375160651214,1), (1053599281,2191224859457078,1), (1064825881,1896569046005078,0),
  (1115157529,1828568610205418,1), (1165489177,1572038268894083,0), (1215820825,1492205703218948,1), (1218086100,696654956614339,0), (1221998281,671905821345203,0), (1272329929,603905385545543,1),
  (1277863981,1277441057025578,1), (1317424381,1067849570671328,1), (1346239321,2051877214345403,0), (1396570969,2177244656123618,1), (1446902617,2114082192390158,0), (1497234265,2227617504292898,1),
  (1547565913,476502640552838,0), (1591353421,1419594947979653,0), (1611017100,1341214548540589,0), (1661348748,177611696731009,1), (1711680396,1079416318639654,1), (1762012044,808095059437024,0),
  (1768189500,2179142018044714,1)
])

set_option maxRecDepth 4096 in
private def orb226 : Orbit := (2900518163668125, 1742472002012464, [
  (50331648,2642478910915384,0), (94983721,795149788641653,1), (145315369,1619851649327993,1), (157172400,2580399471516589,1), (207504048,579888216751384,0), (257835696,484281454315654,0),
  (308167344,1130120088763024,1), (340097821,162867522275903,0), (379833300,1592074763896339,0), (430164948,1525242284909884,1), (444736861,1228597844382353,0), (495068509,2016467728387193,1),
  (545400157,1240067866405358,1), (554525881,1496185078146203,0), (592696321,2234666210610278,1), (613135861,2609796969938603,0), (663467509,497148690275318,1), (713799157,2621266991961608,0),
  (728538181,2730056296976453,1), (739764781,2435400483524453,0), (790096429,166216302964793,1), (807124381,667465602812453,1), (857456029,1298799585920918,1), (907787677,365863823042708,0),
  (943034400,969000491700964,0), (952802881,1816272494544953,0), (982327500,453352818159964,0), (992363281,1606681008190703,0), (1042694929,2238014991299168,1), (1093026577,1305079228420958,1),
  (1121201881,296953456433078,0), (1171533529,2309486565097793,1), (1178793000,775632614123089,0), (1229124648,1675639523026009,1), (1266292321,1958426385499028,1), (1286731861,2333557144827353,0),
  (1337063509,220908865164068,1), (1375258500,1097912410086214,1), (1425590148,1997919318989134,1), (1461742081,60614939393453,1), (1480720381,391225777701203,0), (1531052029,1022559760809668,1),
  (1539330361,1504837669493603,0), (1589662009,2292707553498443,1), (1639993657,1516307691516608,0), (1690325305,1581546528067223,0), (1740656953,137534647764413,1), (1768189500,1742472002012464,1)
])

set_option maxRecDepth 4096 in
private def orb227 : Orbit := (2900518163668125, 2532163654887589, [
  (27215881,2248547352810203,0), (67257421,37401019364153,0), (86823781,2755863984006578,1), (95181361,216094569724478,1), (145513009,2394990292431818,1), (164412061,1299568550438603,0),
  (196465500,2854443450850714,1), (246797148,2650036987816759,1), (297128796,2814292195248529,0), (312371521,2305636916666528,1), (362703169,1620846452387243,1), (413034817,724597085255033,1),
  (463366465,692915413996523,1), (488254921,589880669586653,1), (538586569,1838768981086118,0), (563201100,1909089382692214,0), (585409561,1852048200661103,0), (602494200,1393441709151214,1),
  (652825848,2155874634006634,1), (672478081,1887243200601203,1), (700811881,1972307527698953,0), (712038481,1677651714246953,1), (762370129,2733172148168543,0), (798959700,1715721505114339,1),
  (849291348,2478154429969759,1), (869210881,452988489587078,1), (919542529,1508508923508668,1), (937176361,1321053870169478,0), (947797081,1290915959091203,0), (995425200,2038001301077464,0),
  (1045756848,2800434225932884,0), (1096088496,1031010657585904,0), (1146420144,2582544687012649,1), (1196751792,1301686170579244,1), (1247083440,470111384959939,1), (1297415088,2867106550251484,0),
  (1347746736,2255943350670004,1), (1388356200,2682560893003714,0), (1406965021,2581876741777778,0), (1414449421,2385439532809778,0), (1464781069,733809680641118,1), (1511604061,747088900216103,1),
  (1545528600,619970198839714,1), (1595860248,1382403123695134,1), (1646191896,2513497719016279,1), (1659563521,1753157266444028,0), (1709895169,1068366802164743,0), (1760226817,172117435032533,1),
  (1768189500,2532163654887589,0)
])

set_option maxRecDepth 4096 in
private def orb228 : Orbit := (2900518163668125, 1783015916315078, [
  (50331648,2196524424681668,0), (100663296,1997316576723458,0), (150994944,197809210454573,1), (201326592,534761704591013,1), (213038100,1163887927335578,0), (233887619,97698592733464,0),
  (273180719,2482569082860589,0), (319958100,2086879723937453,0), (370289748,2500388232304043,0), (409770900,2630151379989578,0), (460102548,143141724688043,0), (469646219,2804848878823714,1),
  (519977867,1710033019037884,1), (570309515,548227880234029,0), (620641163,1274318005375774,0), (662369400,1801431904655828,0), (666111719,226610511118714,1), (716443367,2032312815001009,1),
  (730334880,2669497285238228,0), (740955600,2639359374159953,0), (791287248,152349718858418,1), (841618896,2853660034568333,0), (891950544,1054152668299448,1), (942282192,1391105162435888,1),
  (974575800,1480029060518453,0), (1024907448,1341057918662543,0), (1055033100,2268847227780578,1), (1059042719,871170103044964,1), (1109374367,2676872406927259,1), (1159706015,1515067268123404,1),
  (1210037663,2241157393265149,1), (1220563080,1404932752506728,1), (1270894728,1974977161769693,1), (1321226376,1932305214707858,0), (1335965400,1525192079544578,1), (1347192000,1230536266092578,1),
  (1395573300,2032508710740953,1), (1438876019,720772864928839,0), (1489207667,1559635780921759,1), (1504364400,5873041432703,1), (1554696048,419381549799293,1), (1605027696,220173701841083,1),
  (1621121040,1582281643400903,1), (1635341519,1043052660891964,1), (1685673167,1881915576884884,1), (1736004815,2653789213859779,0), (1768189500,1783015916315078,0)
])

set_option maxRecDepth 4096 in
private def orb229 : Orbit := (2900518163668125, 1113266932132414, [
  (7654500,1990574044689289,0), (7678800,2397309847412539,0), (8189100,1102221845204539,1), (9820440,2807526536519764,0), (15843600,340105647862039,1), (28989781,551346712651853,1),
  (34214400,2269089438470914,1), (36644281,1044866083996853,0), (43739881,2795873714744228,1), (45270781,2339695853354978,0), (46903741,1138485717404153,0), (52925281,941572944046853,0),
  (53129520,1202444613900589,0), (57177900,613288273327789,0), (74916781,1242492203938103,1), (98716320,1780861934131339,1), (99338400,465116343797164,1), (106370820,1397074192919464,1),
  (116202481,1338936107494103,0), (121679820,1386155622756964,0), (121815781,86648900323103,1), (129956400,695498174225914,1), (144030841,2658981534744653,0), (154575540,2412832356890014,1),
  (160768800,2666452601918164,0), (161279100,740817172825789,0), (167742781,1660560789247478,0), (168423300,517132065430039,1), (169375741,585460138673528,1), (176053500,609374919133039,0),
  (176077800,1016110721856289,0), (184242600,1859424685973914,0), (196198081,2403451637572103,0), (198565020,1350937168110589,1), (204484381,1936036314447353,0), (206015281,1605967938434978,1),
  (207061801,2870160662078828,1), (212138881,33475463631728,0), (219479101,2056557340547828,1), (236837520,1701969198834964,1), (244287781,1425265602245603,1), (250411381,1870524893472353,0),
  (258848341,855779672407778,0), (266502841,214313675360903,1), (273933781,75842982074978,0), (274769820,15875067363214,0), (277047540,181622544183139,0), (280397581,1022252512015853,0),
  (282424320,262634753035714,1), (283606801,2382646504323203,0), (290078820,4956497200714,1), (290700900,1968057526665289,1), (291847741,2554624267480403,0), (297733320,1891139492772589,0),
  (300691440,456212452025389,1), (305387820,2642337119952589,1), (307665540,1042551801496264,0), (313834500,2528859553700539,1), (321489000,127320046458664,1), (322023600,2139486010642039,0),
  (330120241,1491155533652903,1), (337332600,363034645203289,1), (337774741,723580051229153,1), (341951101,1377422276440328,1), (343047841,2375098710519653,1), (359785800,758978394529414,0),
  (365228881,571760972642978,1), (372883381,2074156227002978,1), (374618520,720935669734339,1), (376047241,1173425141924153,1), (387878101,2194677253103453,0), (389927520,1340564526456214,1),
  (391764481,567539125513478,1), (397582020,2343981124389964,0), (398424301,2597196408016328,0), (399418981,808839526104728,0), (403501381,1273825034091728,0), (413172900,1502380509234664,1),
  (427247341,993899584963403,0), (430036981,2404588555354103,1), (434678281,855428891677478,1), (443304781,384725865759353,0), (450959281,878245237104353,1), (453101040,2578248694851889,1),
  (460755540,1816132497509389,0), (465519841,434868792643403,1), (466132320,509940367216339,0), (474579000,396462800964289,1), (475113600,2408628765147664,1), (476744940,2726729117317264,1),
  (487700881,2793144072203603,0), (501138900,2566620475399039,0), (505197000,2770705882799914,1), (505731600,1882353683315164,1), (510350101,1515542188995953,0), (514236481,1023389429797853,0),
  (520530300,1274880834707539,1), (520896301,2800827741546953,0), (524102400,2802461590909039,1), (527504281,1904044903871228,0), (527708520,2503392248762464,1), (535158781,2397564275216228,1),
  (548622601,1460949338183453,1), (559168801,476264153950703,0), (564245881,2557848885201728,0), (575064241,889542317699153,1), (590781481,283656301288478,0), (603913320,537782721130714,1),
  (606191040,2216844022473139,0), (610172881,1357352095834853,0), (613336741,330511525379153,1), (618609841,216497389393403,0), (619222320,400754665591339,0), (620991241,1832906779739153,1),
  (622180440,1866345788512264,0), (629154540,434933371953139,0), (633695281,2463188348105603,1), (635858100,2041764807687664,0), (637489440,594332364581014,1), (641349781,434518011913103,0),
  (649976281,972690869009978,0), (651609241,1032575586827903,1), (654228900,1196339920005289,0), (658287000,265439959014289,0), (659263741,2408861355811028,1), (660452940,1965158848482889,0),
  (663440101,792732844238453,0), (665965800,1423373388917539,1), (671094601,2799566040105953,0), (671967781,2282486011916228,1), (677192400,171086181746539,0), (678431581,958924805073353,1),
  (681274800,2673549672523789,1), (682635481,1161509342353478,1), (688929300,2794199872819414,1), (694372381,2876671133946728,1), (695903281,2042164816426853,0), (702809341,1735816427505278,1),
  (713253481,1243944547080353,0), (720907981,2746339801440353,0), (726521281,1494052594269353,1), (727567801,614384066506328,1), (734661900,390324138184039,1), (741694320,2709486326451964,1),
  (757625400,1761150622085914,1), (766935540,714994696621264,1), (770917381,2010828520060478,0), (772934400,741356168908414,1), (779966820,1673314018030714,0), (781735741,468631437934778,1),
  (787008841,354617301949028,0), (787621320,1920073703703214,0), (802094281,2601308260661228,0), (803722500,1548917881616164,1), (811377000,534582713519914,0), (812353741,2316599437937903,0),
  (814973400,198928535660914,0), (819566100,397428141215164,0), (821197440,463309522631014,1), (822627900,2715658958117164,1), (825281341,552243421890278,0), (830282400,61900480121539,1),
  (832712281,413772728604353,1), (834364800,42174263361289,0), (835725481,564809482972853,0), (840366781,2420605924471853,0), (849673800,1292350546967539,0), (858280741,1116102648571028,0),
  (860900400,40063339796539,0), (862457101,2526601786043453,0), (873997981,510216632160353,1), (880657801,522122148633203,0), (885734881,585955113854228,0), (887265781,129777252464978,0),
  (895406400,23460180724039,1), (896553241,935400312381653,1), (910093320,1328287200895714,0), (910715400,2660840803475914,1), (912270481,329514295970978,1), (917747820,2331703798829464,0),
  (933678900,1383368094463414,1), (942989040,2354963935028764,1), (949692600,2574591031617664,0), (961648081,2572689475090853,1), (964857301,2041441186745078,0), (972145800,70016617275664,1),
  (981941940,1483649904316639,1), (992583601,827672268758453,1), (993456781,310592240568728,0), (999920581,1509220741263353,1), (1006335900,1323541262398414,0), (1013990400,309206094302164,0),
  (1017392281,826927957340603,1), (1021644900,1060403721482164,0), (1023201601,405669531977828,0), (1041402301,1553927028989453,0), (1042396981,648336544715978,0), (1054133881,724075026409853,0),
  (1055664781,267897165020603,1), (1073115540,874951749501889,1), (1080770040,617273493666889,0), (1084120081,128021615707103,1), (1086768900,1778620334345914,1), (1101455820,1065695588487589,1),
  (1107401101,1924988570089703,1), (1115928781,766442544853103,0), (1117557000,2081744105546164,1), (1118091600,1193391906061414,0), (1127377440,623266575511639,0), (1136462400,2870156725916539,0),
  (1141055100,798685594687039,1), (1141497241,586006067181653,0), (1142686440,2251771315248514,0), (1145673601,1365957777769703,0), (1146770341,2489743697225903,0), (1153328101,2868353032129703,0),
  (1163508300,1194629344013164,1), (1167080400,200020392677164,1), (1170482281,734666039467478,0), (1171162800,180294175916914,1), (1171528801,1494420821603828,0), (1172115241,2181755096431028,0),
  (1174734900,2842860300510289,0), (1178341020,273820221579964,1), (1179769741,1414179614007278,1), (1191600601,543789444533453,1), (1214878381,2764755789781103,0), (1224549900,419258349114664,1),
  (1231582320,846778256729464,0), (1239236820,1345756913155714,0), (1239858900,2047763088851539,0), (1241514540,2394270787613764,1), (1244864581,907607525309603,1), (1246891320,1466407113451339,0),
  (1247027281,247151881711853,0), (1249169040,2136592531778764,0), (1253150881,440192202184853,0), (1254545820,2469823711385089,0), (1254681781,2253985077579353,1), (1265158440,1912203783194764,1),
  (1268145601,686822713662203,0), (1269854820,2585014626599464,0), (1279787040,2493083847584389,0), (1283137081,348576732989603,1), (1284327781,904562457408728,1), (1285980300,1863937694974414,0),
  (1304861400,1488957600360289,0), (1314072601,1504077690325328,0), (1314945781,986997662135603,0), (1321409581,1050640794438353,1), (1327824900,1472579745116539,1), (1329695881,583225471313603,0),
  (1331431020,1425729373723714,1), (1335479400,1719339430789039,1), (1359682081,996047943625853,0), (1370545801,1588866453509453,0), (1375622881,1400480447976728,1), (1377153781,187645674326228,1),
  (1378786741,1004187304405403,0), (1384672320,2629234835757589,0), (1392948900,1938577387226539,0), (1408257900,666563963295289,1), (1408818301,525397719681953,1), (1415912400,1417761590475289,0),
  (1431926100,86794820092039,0), (1432877040,492255865306264,0), (1440430981,332789867019728,0), (1443881581,2515366981737728,0), (1454355000,2219864018101789,1), (1457951400,1127552927981539,1),
  (1464175440,761386488067264,0), (1470198600,1194483763077664,1), (1473260400,107758474804039,0), (1480914900,2246160441129664,0), (1484521020,1064324701344964,1), (1486357981,15059475290978,1),
  (1488569400,475168360772164,1), (1492175520,2067741299278714,1), (1492651800,1590427512403789,0), (1493017801,2044716757793828,1), (1493604241,1723175149606028,0), (1516975981,2493574902178478,0),
  (1520426581,1649524367851478,1), (1530243781,599821697960603,0), (1537898281,2732764379204978,0), (1538384400,2465398397567164,0), (1539531241,2540430126269153,1), (1551362101,2805025325187203,0),
  (1563003540,2669418755708764,0), (1568516281,2184652157047478,1), (1585458241,1718261793032903,1), (1594301940,1173016583193514,1), (1597289101,2108966477327828,1), (1600325100,1606113858203914,1),
  (1605816781,445982510583728,0), (1607979600,2483420970760789,0), (1612912381,2701428082838603,1), (1614443281,2119140736072478,0), (1615099500,2609656972903039,1), (1615123800,998641009596289,0),
  (1615634100,1721304773418289,1), (1617265440,2417733581718514,1), (1623288600,2850830856728914,1), (1627907101,930306828285953,1), (1630943100,2467043115517039,0), (1636434781,906746171441228,0),
  (1638087300,2117248522744414,1), (1646107801,1448016898413203,0), (1651184881,2899054202779853,1), (1652715781,803453031491228,0), (1654348741,106680837047903,0), (1656968400,1994487398884039,1),
  (1664622900,1610699657672164,0), (1668229020,1563849286279339,1), (1682361781,210687323581853,0), (1684380301,1393424047600703,0), (1685374981,2631694814734103,1), (1689457381,826709585937353,0),
  (1712106601,2449625866397828,0), (1715992981,1200816194938478,0), (1719443581,1743969999757103,0), (1723748040,158693546841889,0), (1727098081,1985270400348353,1), (1737401400,1819019043947164,0),
  (1739057040,904431888940639,1), (1743821341,2520861622189028,0), (1753415100,2001366098086414,0), (1754366040,893513318778139,1), (1755046440,1688919023371639,1), (1760535000,109850334198664,0),
  (1762020540,2779696314350014,1), (1768189500,1113266932132414,0)
])

set_option maxRecDepth 4096 in
private def orb230 : Orbit := (2900518163668125, 248032369543403, [
  (12009179,466091150016214,0), (20439540,623163128871728,0), (70771188,2500160386585943,0), (121102836,955639113672233,0), (147068460,448766642457578,1), (197400108,2169227999275418,1),
  (208474679,788370945979339,0), (258806327,2582608751191009,1), (275907060,2039557254368078,0), (326238708,2240699573074043,0), (376570356,1920841524820208,0), (426902004,149722440973823,1),
  (477233652,1844945063325263,0), (527565300,1632704118879278,0), (577896948,2707874006124368,0), (601405679,1432930537905589,0), (651737327,326650179449134,0), (694035540,346923303760478,1),
  (744367188,2223920561474693,0), (794698836,679399288560983,1), (820664460,172526817346328,1), (870996108,1892988174164168,1), (921327756,191931000354083,1), (971659404,2840649118287698,1),
  (977836860,1848381756354578,0), (981238979,1282533299789464,0), (1031570627,2109931717111759,0), (1045802340,2716447136936978,0), (1056423060,2686309225858703,0), (1094593500,524272194654653,0),
  (1144925148,504422653271618,0), (1177704479,1604813095752589,1), (1228036127,2432211513074884,1), (1241661960,725006467568828,1), (1290043260,1526978912217203,1), (1340374908,2694960618812543,1),
  (1390706556,441423794779958,0), (1441038204,2537662262491073,0), (1491369852,2299206109063763,1), (1536030540,1451882604205478,0), (1544440079,659459027594089,0), (1583733179,143811354053089,1),
  (1634064827,1938049159264759,1), (1684396475,1120178980579654,0), (1734728123,229774793163274,1), (1768189500,248032369543403,1)
])

set_option maxRecDepth 4096 in
private def orb231 : Orbit := (2900518163668125, 2343929786481728, [
  (50331648,47849528088443,0), (100663296,1873890864338483,0), (126628920,2169533300067578,0), (175010220,70987581047828,0), (225341868,2866928098871918,1), (275673516,1083435720334958,0),
  (290095139,1765400999353714,0), (340426787,1954608990677884,0), (362387520,1782797544911828,0), (412719168,2230699549290293,1), (447267539,2603328468857839,1), (497599187,2792536460182009,1),
  (547930835,816751915763779,0), (598262483,2758078899991774,1), (648594131,1385504394193369,1), (669928439,1615003761237589,1), (720260087,837372364672384,1), (760664520,2102884961310578,1),
  (772764300,2365415106212603,0), (823095948,1036174235708693,0), (829039860,2877321118630403,0), (848606220,2695265919604703,1), (866393939,1937283557200714,0), (916725587,1159652160635509,0),
  (967057235,1117546391996029,1), (1017388883,2092033988334649,1), (1035983520,1506557719800578,0), (1086315168,1954459724179043,1), (1136646816,723446995864583,0), (1186978464,872904403601948,0),
  (1221222420,2445773125178828,1), (1250037360,529282605184778,1), (1272422639,476281815501214,1), (1322754287,665489806825384,0), (1373085935,1590223426075279,0), (1423417583,631032246635149,0),
  (1456981020,2059037370023078,0), (1507312668,2506939374401543,0), (1557644316,1275926646087083,0), (1602659520,307326098087453,1), (1652991168,2136427228022168,0), (1665353639,1120841407427464,1),
  (1671034860,1081762255407278,0), (1721366508,1723032137363618,0), (1768189500,2343929786481728,1)
])

set_option maxRecDepth 4096 in
private def orb232 : Orbit := (2900518163668125, 2499601676079953, [
  (50331648,1720802322701543,0), (100663296,2484612363075833,0), (150994944,799749983513198,0), (168399000,980282637968078,0), (218730648,201483284589668,0), (269062296,965293324963958,0),
  (319393944,2180949109069448,1), (369725592,1979070165686513,1), (396163019,2516707812235339,0), (420997500,151563162634328,1), (471329148,2273281972924043,0), (521660796,136573849630208,1),
  (566676000,1300370054366828,0), (617007648,1902769826544668,1), (627566940,2271243420654653,0), (677898588,2652651332743493,1), (728230236,1676150474916908,1), (778561884,1151495360821523,1),
  (828387119,2645619730620589,0), (878718767,1974990321647884,0), (929050415,2590182476790904,0), (979382063,2215680729552649,0), (1029713711,705532239706744,1), (1080045359,951620329126189,1),
  (1130377007,23910879936484,1), (1153203480,988935229315478,0), (1203535128,366671776833443,1), (1221318119,389661158878714,0), (1262992500,1256522463079328,0), (1279832400,814538742901328,1),
  (1301162940,1995003595543403,0), (1351494588,2376411507632243,1), (1401826236,1399910649805658,0), (1452157884,875255535710273,0), (1502489532,1833583857794588,1), (1552821180,2374833440262728,1),
  (1553761440,1166284120209653,0), (1574200980,1541414879537978,0), (1601151419,239263920762589,0), (1651483067,1502313287568634,1), (1701814715,1150666054822279,0), (1752146363,2709843083362774,1),
  (1768189500,2499601676079953,0)
])

set_option maxRecDepth 4096 in
private def orb233 : Orbit := (3287253918823875, 3014438446551146, [
  (430920,1384540173748346,1), (2041200,2883888742641521,0), (8330159,773938966241248,0), (10206000,1789993593294521,0), (10371359,351353905718623,0), (11641439,3077113479280648,1),
  (18536159,2948736166441873,0), (20577359,2240302939064998,1), (20826839,532322331506773,0), (23473800,727034392741271,1), (23904720,526376954209721,1), (27556200,2895644403183146,1),
  (35131320,1309056458691596,0), (39968759,2156157158345998,1), (40989359,444161752099873,0), (42865200,1702135498720271,0), (43280039,1315001835988648,1), (46947600,2727352841745146,1),
  (53071200,1621083312880646,1), (53486039,631317367646773,1), (58605120,2023058156851346,0), (64712639,2666284079299648,0), (65733239,2097681340470523,0), (73648559,1686549455656873,0),
  (74669159,3261807968234623,0), (89812800,2701366644758396,0), (94060559,890876852681623,1), (96351239,761248352580523,0), (98392439,2196676376610523,0), (99429120,1698849413492846,1),
  (106307759,2643088992359623,1), (109635120,2189493561361721,0), (115327800,712185137320271,1), (119825039,3119186369640148,1), (125699159,3130639545349123,0), (130636800,2663006068254146,0),
  (131051639,1866899162469148,0), (131067720,1604804129159846,0), (138801600,1997883169188521,1), (142294320,2387483633641721,1), (149422439,1779659786870773,0), (152069400,1935392552625146,1),
  (158193000,257426690052146,0), (160649039,527372579699773,1), (162690239,1248180186594148,0), (163726920,945249700877096,0), (169850520,839448756002471,0), (171891720,1995215802936971,0),
  (179625600,2388294842965646,1), (181666800,2257745139056021,0), (183708000,1841347268292146,0), (184122839,2313614263050898,1), (189996959,38282103925873,1), (194328839,57764877010648,0),
  (203099400,100890789155771,1), (203264759,507271087639123,0), (205555439,2092731588663523,1), (211429559,674943930101248,0), (214326000,883570293637646,1), (215761439,1266123036894523,0),
  (220449600,2349934266461396,1), (223676759,2855928320060623,1), (224946839,2294433974798773,0), (225967439,2869223903386648,0), (228024720,2621359406522471,1), (230065920,2490809702612846,0),
  (232107120,2074411831848971,1), (234148320,1229241710803721,1), (235152839,3182914424155273,1), (235758600,3014438446551146,0)
])

set_option maxRecDepth 4096 in
private def orb234 : Orbit := (3287253918823875, 1542801461161768, [
  (453481,2597215748098586,1), (6871921,1451444449952111,1), (8550360,993846487144318,0), (8913121,1035046579188236,1), (9570960,1139864165450818,0), (10206000,1716661493382643,1),
  (20412000,747128858186518,0), (30618000,1778533390970143,0), (31003560,1776525991626193,1), (38510521,642778748483486,0), (41844600,526246183799143,1), (51778321,1294908549055736,0),
  (54091800,277521155497393,0), (56586481,3223359351684086,0), (57901921,188639020191236,0), (60600960,1866240243128068,1), (61984321,1642628613497486,0), (62710081,2402937989673836,1),
  (72848160,2475059715389068,1), (74503800,482317136512018,0), (75524400,56638481110018,1), (79334521,604418171979236,1), (83416921,486242847587111,1), (83689200,1510628074416268,1),
  (84142681,1961172640899086,1), (86183881,115533935863961,0), (92602321,113155305134486,1), (93895200,2399108523772768,1), (98725921,721974777395486,0), (104849521,44477498812361,0),
  (105121800,1146821316601768,1), (105507360,144345333267943,1), (115713360,2462066616895693,0), (117369000,1041020371727143,0), (118117321,2268772217082986,1), (124240921,447882271082861,0),
  (128595600,3075987083380018,1), (136760400,1099798674435268,1), (137508721,3243873323061986,1), (145673521,3007522674277736,1), (146331360,982709545578568,1), (146399281,2910287549891336,1),
  (147987000,3134765386088143,0), (148372560,988896735337318,0), (149007600,2566162647259018,1), (152522881,2089866187881086,0), (156900121,502948259935736,1), (158193000,2022308667464893,0),
  (163023721,2112236316186611,0), (165064921,2410458862558361,1), (168784560,1765389050060443,1), (169419600,770021460293893,0), (169873081,1480427996644211,1), (171460800,61588232917018,1),
  (171914281,1635726459588836,0), (179625600,1229729659369018,0), (180373921,1074025874668361,1), (182687400,2096554944569893,1), (184456321,955850550276236,0), (191237760,2548068554542318,1),
  (191872800,1552700964775768,0), (195388081,777563240050211,0), (199765321,1191582480084611,1), (203847721,501710821983986,1), (205888921,514085201501486,1), (208655881,2716009791466586,0),
  (221855760,211166982662443,1), (223511400,933981988900768,1), (228047281,2261870063174336,0), (235758600,1542801461161768,0)
])

set_option maxRecDepth 4096 in
private def orb235 : Orbit := (3287253918823875, 168593617398013, [
  (340081,1722006133309076,0), (408240,1713411156362713,1), (1020600,743383545985888,0), (1428840,1573580667814963,0), (7876321,1855716214463726,0), (7996320,1157455819075363,1),
  (9917521,2153938760835476,0), (10614240,2173119355437838,1), (11634840,461123949191713,1), (12247200,2778350257638763,0), (12396240,1243842737418088,0), (13267800,3210216102799513,0),
  (13676040,3039944640638713,0), (15036721,1325159782182851,1), (15581041,1252233438893051,0), (17622241,1407531901837676,0), (19731481,1553714571871076,1), (20343960,1306954037144563,1),
  (24643440,1566814042824838,0), (25664040,1426983554277088,1), (25855081,447445043006576,0), (28408320,2362720384079863,0), (28848841,2190211406319551,1), (29428920,1794117645250738,0),
  (32386921,1430342008081601,1), (33828840,165415562467963,1), (34088040,1243803453673588,0), (34428121,2871957221870351,0), (34774801,824572918581026,1), (34972441,655169627173676,0),
  (35432521,2594466671658476,1), (35870040,314526835653838,0), (36469321,3170179768242101,1), (36816001,2266188132369776,1), (37081681,1230124547488451,1), (39122881,1242498927005951,1),
  (39735360,2794973174123938,1), (43205281,2982336687166451,1), (44634121,932891951478101,0), (46076040,774235034728963,0), (49941360,1968364622354938,1), (52322641,1332048186780926,0),
  (53003160,2263493573847313,0), (53479440,2160126256944463,1), (56207401,3241289238348776,0), (58514281,1645903699276451,0), (60947521,1891601915064476,0), (61167960,716077415183938,0),
  (63209160,1293960938651188,0), (64297800,1792730929069888,0), (64706040,907839049773463,0), (65726640,625084477798588,1), (66066721,491126602703351,0), (66339000,1370145868547263,1),
  (69672841,2723547163523801,0), (70252920,631544689581613,0), (75524400,540443721898888,0), (75932640,2942805761426338,0), (76545000,3259094901893638,0), (76694040,1009966964537338,0),
  (77293321,1273806107185226,0), (78297721,3283100891807351,0), (79334521,2715421320973976,0), (79878841,498633726277301,0), (81988081,1073588646592076,1), (83416921,1596777412591976,0),
  (85458121,894531374973851,1), (85730400,2715240922099513,0), (86138640,686956375386088,1), (86751000,2575410433551763,1), (91105441,1281313230759176,0), (93606721,88654819364726,1),
  (93726720,3275330873495488,1), (94847760,246469712494813,0), (96344640,3147601742440963,1), (96684721,1677210879455726,0), (97031401,1773687827573276,1), (97229041,1175512285884551,1),
  (97365240,2721923087038963,1), (98725921,403268508129101,1), (101771521,424000504288976,1), (102808321,1428485851153976,0), (103155001,953266465563026,0), (103932720,161936986892488,1),
  (104849521,1012087980390101,1), (106074360,2281436424147688,1), (107503081,1371192473987951,1), (109353240,966037917250213,0), (114138720,2479658270520238,1), (114239160,2163261099755563,1),
  (115039321,504433971152726,0), (117080521,2517745518649976,0), (118117321,949597363826726,1), (118389600,670374706832638,1), (118797840,643027328098963,1), (119121721,386258646760601,0),
  (119559240,2569138783742338,0), (120839040,1220910851566213,0), (122199721,1117270206288851,1), (122546401,499126737270776,0), (122812081,1606924403796326,0), (123204121,3126564990910976,1),
  (124587601,511501116788276,1), (124853281,761754282751076,0), (128323321,1440241511695601,0), (128595600,844234739053513,1), (130364521,737995474077476,1), (130976881,2371042339001951,1),
  (131045040,2252315384349838,1), (132827040,1323038766330088,1), (133018081,2669264885373701,0), (135671760,2799922925930938,0), (136011841,1124777329862801,0), (136471921,3064074374347601,0),
  (136591920,3262337775002113,0), (136692360,2945940604237438,1), (139209840,419051058832213,0), (139822200,2879201450706388,1), (139896601,3034018381430651,0), (140991840,2777028359636338,1),
  (141937801,1617151926676901,1), (144176641,2174743431922676,0), (145777320,1432167044363863,0), (146020201,2928217436556026,0), (146797920,1006488388961863,1), (146898360,1547635718759938,1),
  (147918960,1693653397066438,1), (154259640,2531396926213963,0), (155403241,2957422936404551,1), (157904521,1050144107874476,0), (161254800,657381608339263,1), (161663040,1201730563314088,0),
  (161986921,2361209617753601,1), (162683640,1776520491901963,0), (164465640,847243873882213,0), (165609241,1732978083147926,1), (165677281,1866786373663826,1), (167209920,1782980703684988,0),
  (168230520,2214846548845738,0), (171869040,2090211012670588,1), (173229721,1283705610799226,0), (173502000,2409593748017263,1), (173651040,1160934394650838,1), (173842081,772891224316826,0),
  (173910240,524233284730963,1), (178436520,530693496513988,1), (178536960,1786461243447688,0), (178877041,670018882594676,1), (179337121,465454675672601,0), (179557560,1646630754899938,1),
  (181598760,1224045694377313,0), (182415121,195997651210976,1), (182687400,436498933951888,0), (184728600,1157306540846263,0), (184877640,3195901106303713,1), (185136840,2559199996383838,1),
  (186497521,1364139077662976,0), (188538721,90196706336351,1), (189543121,1527795157249976,1), (191192281,1878542034205451,0), (191804760,3112994727723688,0), (194322240,2872890517152463,1),
  (194934600,187773905650138,0), (195274681,3189607544084576,0), (195342840,732122860624963,1), (198268441,1645119988573676,1), (200309641,2800887035508176,0), (202350841,2670337331598551,0),
  (205888921,1481695683079226,0), (206161200,2222740617303013,0), (206235601,1292324464342526,0), (206310240,545309013655213,0), (206569440,2767089572277838,1), (209971321,791824024978601,1),
  (210318001,30756472533401,0), (210583681,1710250472767451,0), (210975721,3229891059882101,1), (214053721,2245813618284851,1), (216367200,3254145150086638,0), (216707281,603980943902951,1),
  (218557440,2726293403614588,0), (218748481,616355323420451,0), (221301720,374776314593488,1), (223585801,968734439959901,0), (226573200,2427536598317638,1), (226722240,2036421745513963,0),
  (229709401,2720946579637901,1), (231948241,705904583195426,1), (232016281,2840650041691076,0), (232408321,1073036709981851,0), (232628760,1950421772054563,0), (235758600,168593617398013,1)
])

set_option maxRecDepth 4096 in
private def orb236 : Orbit := (3792985290950625, 3156400817891834, [
  (18166680,1861107882520784,0), (27896281,3010701996133318,1), (34761841,2847228585958243,1), (79606800,3489509595749459,0), (128595600,1360354818461459,1), (178927248,104503806975479,1),
  (180033840,1895270688742559,1), (192893400,1534262444449709,1), (193233481,1502074757880568,1), (194254081,2842600809764818,1), (212420761,2560788594383968,0), (218991481,2061358183783693,1),
  (226913281,1213085402379568,1), (243038761,2373031182089593,0), (251067600,1644489609690209,0), (251469241,592981523419618,1), (257531281,365678374267693,1), (282087241,3538559786258368,1),
  (288149281,1991957405471443,0), (296790480,635758747684034,1), (318767281,2628762012948943,1), (321489000,2046990100380584,0), (339655680,2730646012462034,0), (373941241,6864278196493,1),
  (398276881,2491954861814443,0), (404559241,3612092156852743,1), (423889081,2836175651169193,1), (428894881,3128759469291943,0), (450084600,1900068140493959,0), (480090240,3696314033747309,1),
  (501522840,291122759368184,0), (514382400,1249413746710334,0), (546361081,3569357637581068,0), (572556600,699991296133334,0), (603576241,495176331463993,1), (618279480,2824596109260284,1),
  (642978000,442842171006209,1), (652503481,1819049248598068,0), (661144680,3270359334494534,0), (670874281,716920377495193,0), (677739841,2532395814772618,0), (689147881,1615277666766943,1),
  (695430241,96816498535243,1), (701492281,1023900177063943,1), (722584800,3414549412133834,1), (739390561,2306859980849218,0), (744357481,1915426627532443,1), (771573600,1450307038800209,0),
  (774975481,903107195466193,1), (794162761,312696992425843,1), (800733481,802741005551818,1), (806614081,571664199466693,0), (811619881,1523897633406943,1), (823011840,995748485355059,1),
  (831244561,2238324955829218,1), (846138841,1087449037267618,0), (869891281,3371938690509568,1), (876756841,3208465280334493,0), (894045600,3383565869572709,0), (894447241,2751834811549618,1),
  (898468081,3636464849579818,1), (900509281,3019268874260818,1), (937992841,359264396430118,1), (953823481,2832377215258693,0), (964467000,1147467896993084,1), (982633680,2820598232800784,1),
  (1010636881,3519266330603818,1), (1022981281,2433151629037693,1), (1041254881,2671859302491943,1), (1044073800,2470051098576959,0), (1054415761,2922025288760218,1), (1091497561,395018345395468,0),
  (1093062600,1825107956878334,1), (1096464481,2642183455348693,0), (1102490881,1141957650222568,1), (1115651761,1062298828582093,1), (1123068240,1642405002679184,0), (1144500840,1040724595524434,1),
  (1157360400,2658665198684084,0), (1157700481,1277194207033693,0), (1176887761,2006083235628343,1), (1189339081,3749262078258568,0), (1207505761,663938995653343,1), (1215534600,1779417940198334,1),
  (1219957081,1582555818511693,1), (1221998281,800447439238318,1), (1252616281,2921463682305193,0), (1275312481,448643376281818,1), (1283234281,1084582230467068,0), (1285956000,1192444007162459,0),
  (1295481481,1834041285321193,0), (1304122680,3195399150878909,1), (1307790241,464478351507118,1), (1326099481,3625232720479318,1), (1332125881,1300444895581318,1), (1365562800,1360640381065709,1),
  (1375904761,3011977509098968,1), (1388356081,137609041006693,0), (1393361881,1584579686810068,0), (1406522761,3318957308667718,0), (1414551600,880609643321459,0), (1437140761,2966287492418968,1),
  (1448571481,2709290667347443,1), (1465989840,2899737149191934,0), (1467758761,2118880464307093,1), (1478849400,2208904096990334,1), (1479189481,1367146427372443,0), (1480210081,2377847671347943,0),
  (1506807241,1800197432886493,0), (1510828081,705878623464193,0), (1537023600,2484043666185209,0), (1543487281,1385136871440193,1), (1582746480,1640225208133409,0), (1596801481,538595596620568,1),
  (1607445000,3051456560829959,1), (1625611680,2250900837322034,0), (1642206841,823303628336368,0), (1673239561,2599561650205468,1), (1687051800,3549477742641959,0), (1728011761,935223469690843,0),
  (1736040600,3564184216760834,0), (1739442481,2822087896026193,1), (1745468881,2311336514626318,0), (1787478840,2614888451452559,1), (1800338400,2583705015068459,0), (1819865761,1031600848625218,0),
  (1841223841,3478321941350743,0), (1850483761,19281416558968,0), (1858512600,2529019776354584,0), (1887672481,3619816096478068,1), (1904235480,1355376510394034,0), (1918290481,463635413004943,1),
  (1928934000,2766607863090584,0), (1947100680,1141490119810784,1), (1950768241,314557984275868,0), (1956830281,2890765702348318,1), (1969077481,3640224757202443,0), (1981386241,2270661823388368,1),
  (1987448281,1878446270282068,1), (2025346561,3656143285930468,1), (2030313481,1450673489115568,0), (2057529600,1960036287386459,1), (2061952081,1943792512887943,0), (2086582561,2126241633661093,0),
  (2087535240,787858909461059,0), (2121827400,1639206701511584,1), (2132094841,3096381958166368,0), (2178543481,2743138901430568,0), (2180001600,595047039071459,0), (2180403241,3606380904767743,1),
  (2184424081,2512062095345443,1), (2193330841,906830690079493,0), (2225724480,2224914640335284,1), (2239779481,3686923308476818,0), (2250423000,3636145993031834,1), (2254566841,1190965481308243,0),
  (2268589680,3330327481387034,1), (2278319281,1991243498960818,0), (2285184841,178646049241993,0), (2296592881,3384338000095693,1), (2302875241,1371139620000868,1), (2309753761,2480117158683343,0),
  (2316217561,2284728879019843,1), (2322205081,2739084365724193,1), (2327210881,3691317799664443,1), (2330029800,506094287847584,0), (2351802481,2035362921317443,1), (2352823081,1067115317840443,1),
  (2357828881,3338647983415693,1), (2379018600,2664662013373334,0), (2382420481,1682693105068693,0), (2409024240,2646871463128559,1), (2413038481,835286076956818,1), (2430456840,231154612475684,1),
  (2443316400,529795984000334,0), (2443656481,2461565108160568,0), (2453583841,2526684562687618,0), (2469307561,521379797776093,1), (2475295081,975735284480443,0), (2477336281,2172575752659568,1),
  (2493461761,2837784320506468,0), (2501490600,310198341332084,1), (2547213480,2764627962367784,0), (2563128241,187482625384618,1), (2571912000,382874024113709,0), (2590078680,241967916423284,0),
  (2606673841,1917722309124493,0), (2630426281,903963883278943,1), (2631242761,3229718994839593,1), (2642673481,1653422938133068,1), (2643694081,3323773797926068,1), (2651518800,2365106841515084,0),
  (2674312081,2971103981677318,0), (2679317881,1119826548393193,0), (2700507600,2709638123542709,1), (2729667481,188067499903693,1), (2730513240,2362022765389184,1), (2751945840,3574378801732559,1),
  (2753714761,3138338961479593,1), (2760285481,824872107381193,0), (2764805400,2718633345576584,1), (2815137048,1837583252168729,1), (2821521481,2428306130244943,1), (2822979600,1179736471273334,1),
  (2823381241,2631898517764618,0), (2827402081,2197229324159818,0), (2868702480,2314866860674034,0), (2893401000,3726098213370584,1), (2902926481,139941135608068,1), (2911567680,286944026592659,1),
  (2921297281,851848708003318,0), (2952731761,1340722367725843,1), (2964162481,1083725542654318,0), (2973007800,2080258143775709,0), (2976471241,3177323091882118,0), (3013967761,2119594370817718,1),
  (3020431561,2418943303017343,1), (3021996600,775665386259584,1), (3051156481,1267494143968693,1), (3052002240,3231560895330434,0), (3056016481,3488876576949943,0), (3073434840,156194428860059,0),
  (3081774481,255174711902443,0), (3105821761,566847710208343,1), (3112392481,2706015762878068,0), (3144870241,1732376314377118,1), (3157797841,2990723794593868,1), (3175488241,3358655345580868,0),
  (3181550281,822578541067693,0), (3190191480,2689667778752159,1), (3204246481,1812918718086193,0), (3206106241,202474662107743,0), (3214890000,307913840498084,1), (3219033841,2945033777913868,1),
  (3224415481,2043929799444943,0), (3233056680,2145956580260159,0), (3255033481,1196522771333068,0), (3294496800,2949796273716959,0), (3297960241,133939637087743,1), (3304838761,1242917175770218,1),
  (3311302561,882616492152343,1), (3341920561,529946675903593,1), (3343485600,490816688520209,1), (3346887481,1457812554221818,0), (3366074761,2186701582816468,0), (3372645481,367971940581193,1),
  (3373491240,3771274217362934,1), (3377505481,1270055141927443,1), (3394923840,3004681406253809,1), (3407783400,3468235181732834,0), (3433774561,1945623286472968,1), (3465957600,1269688691612084,0),
  (3495117481,441504311175568,1), (3511680480,1745169465195284,0), (3536379000,3156400817891834,1)
])

set_option maxRecDepth 4096 in
private def orb237 : Orbit := (5478756531373125, 4291509897877712, [
  (16621081,2258993387130499,0), (20207880,5042882222180312,1), (27264600,870082349714087,0), (38491200,4940015773019837,0), (40143481,3660362404678999,1), (41070121,2453793619357099,0),
  (65269681,4659210534208249,0), (115601329,4306691142260344,0), (165932977,1124327044963414,1), (183273721,1462399580346724,0), (185020081,3824352396094249,0), (202078800,847720078157462,1),
  (206141760,3259863770065412,0), (206890200,243938746128587,1), (209469121,4019152628320849,0), (211060080,3007915510527437,1), (233241001,3409904963244799,0), (242222281,2251539296611624,1),
  (274405201,383544212581549,1), (303118200,4604581699670462,1), (323326080,5355954023973062,0), (332035081,1625395693026124,1), (345507001,2627225458762924,0), (363314160,5451366382614662,0),
  (374540760,4042543274547287,0), (392931000,4291509897877712,0)
])

set_option maxRecDepth 4096 in
private def orb238 : Orbit := (5478756531373125, 2586183766696549, [
  (11158679,2057563163583437,1), (18215399,3363519822490337,1), (29441999,1954696714422962,0), (57629880,3828035247141124,1), (73599959,4814085837463412,0), (103216799,3654229352726462,0),
  (112266000,1803504262214674,1), (113762880,697317229213624,0), (135146880,4461632941245499,1), (159349799,2088870343762712,0), (169895880,3045355742659249,1), (179557679,2840242668065312,1),
  (181802999,4749980659001087,0), (183795480,1383093556950124,0), (189533520,4447718638943599,0), (192349080,2888819841762874,1), (197840999,2737376218904837,0), (215728920,1525715155544599,0),
  (224532000,1020824757732799,0), (237935999,3184621650037337,0), (239928480,3731132070395749,0), (248482080,5236858355208499,0), (291823679,5188281181510937,0), (294068999,1619262641073587,1),
  (303545880,548235418836124,0), (309358559,2622583224914162,1), (355013399,4928878831454087,1), (392931000,2586183766696549,1)
])

set_option maxRecDepth 4096 in
private def orb239 : Orbit := (5478756531373125, 4980762837002462, [
  (544201,195659883574174,0), (9525481,4516050748314124,1), (22453200,2163116620867712,1), (31978681,4359514847417749,0), (49717800,4220445604077212,0), (57104881,5358362976946999,0),
  (65114280,96842729035562,1), (65658481,1385332730386624,1), (89038321,22228044168349,0), (101039400,3258867927142337,1), (105102360,192255087677162,0), (112266000,1850044819074962,1),
  (116328960,4262188510982912,1), (134719200,4511155134313337,1), (153974401,1865376159802174,0), (154927080,5262527458615937,0), (173210400,5159661009455462,0), (190852200,2945796125349587,1),
  (218116800,5003125108559087,0), (225503881,1444965454537624,0), (231241921,4509590536531099,0), (232988281,1392786820905499,1), (234057481,2950691739350374,1), (281209201,978339388056049,1),
  (290190481,5298730252795999,1), (312643681,5142194351899624,1), (322373401,3430735168765924,1), (323326080,566450431724687,1), (323870281,2324548135764874,1), (345779280,3227560746963062,1),
  (359251200,3728475629831462,1), (392931000,4980762837002462,0)
])

set_option maxRecDepth 4096 in
private def orb240 : Orbit := (5478756531373125, 2152271238447349, [
  (26950439,3774637957993412,0), (36495360,3097946855608624,0), (79020479,5275891788494837,1), (99228359,548507581424312,1), (106100280,969058603417924,0), (114012360,3731544549712999,1),
  (135153479,3710532779531087,0), (139216439,643919940065912,0), (148761360,2315267351126749,0), (155361359,4461905103833687,1), (191286479,2145173770567337,0), (224966279,3397460977738337,0),
  (274499280,2534417612381674,1), (280665000,2934950742929224,1), (283480560,1376051945748499,1), (317160360,3880626360090499,1), (323760359,5244584608315562,0), (330632280,4882456125827299,0),
  (359685479,2927853275049212,0), (373293360,749908342162999,1), (375723479,915248834952962,0), (392931000,2152271238447349,1)
])

set_option maxRecDepth 4096 in
private def orb241 : Orbit := (5478756531373125, 2002814268309874, [
  (19637640,3405177164594224,0), (22453200,1846278367413499,0), (36382079,4155150128156537,1), (37130519,1139225104219712,1), (44906400,1689742466517124,1), (56133000,4350852781755499,1),
  (65998919,2995293643419587,0), (70032600,2688590596046374,0), (78586200,4194316880859124,1), (88452119,177647427284837,0), (99678719,4247580850590587,1), (101966040,2831212194640849,1),
  (122131919,1429934634455837,0), (125737920,2221964529564799,0), (144585119,4091044949694212,1), (164792999,4842417273996812,1), (200718119,2525685940730462,0), (216007679,3529006524571037,0),
  (246985200,280919358449749,1), (256851119,960326931766712,1), (279168120,3891680805792799,1), (280665000,2785493772791749,1), (290530919,2212614138937712,1), (294136920,3787323538528549,0),
  (310738799,2963986463240312,0), (317795519,4269943122147212,1), (333191999,146340247105562,0), (336798000,5133532286237374,1), (350697600,3471270100528249,0), (392931000,2002814268309874,0)
])

set_option maxRecDepth 4096 in
private def orb242 : Orbit := (5478756531373125, 495427385855912, [
  (8770561,3151502384485474,0), (34039321,1436067686408374,0), (45265921,4097178001646749,0), (52070040,1996681216357337,1), (56133000,4408824908265287,1), (67719121,3940642100750374,1),
  (68108040,5462833307634212,1), (85749840,3248968423528337,1), (108203040,431322207393587,0), (114870841,1968289749456049,0), (122782921,4730775695751124,0), (128410920,1182694531696187,0),
  (156035041,4420685530165924,0), (177169561,4716861393449224,1), (180374040,2332115289706712,1), (213664921,183780479237374,0), (218223720,869622729903437,0), (224532000,5191504412747162,1),
  (227564521,4000274824901374,1), (233302561,1586143375521724,0), (235048921,3948096191269249,0), (236118121,27244578340999,1), (254148840,4031647928010212,1), (269797921,2531818992682999,0),
  (276602040,1214001711875462,0), (280665000,3626145403783412,0), (283269841,3533648758419799,0), (287828640,5283935135181212,0), (296809920,1965374036178062,1), (337546440,4523617902255962,1),
  (339402841,402930740492299,1), (345568561,803463871039849,1), (352942920,400015027214312,0), (392931000,495427385855912,0)
])

set_option maxRecDepth 4096 in
private def orb243 : Orbit := (5478756531373125, 1488712937163962, [
  (20207880,2240085261466562,1), (20658121,4201674726203974,0), (26516160,1083210412937162,1), (29461201,3696784328392174,1), (30958081,2590597295391124,1), (42661080,4901195576704937,0),
  (44430001,3592427061127924,0), (78586200,2584464243438587,0), (93875760,3587784827279162,1), (106728721,862242173747974,1), (109544281,4782099907940374,0), (132473880,4588123774912187,1),
  (138782160,3431248926382787,1), (139530600,415323902445962,1), (141727201,2914104823910299,1), (145945800,5089038657780587,1), (154927080,1770477558777437,0), (188130481,1494845989116499,0),
  (189057121,288277203794599,1), (202078800,3523679648816837,1), (206890200,2919898316787962,0), (213256681,2493694118645749,0), (244739880,1457405756984687,1), (262274760,4370464331761037,0),
  (268962001,2027068052164174,1), (275127721,2427601182711724,1), (276874081,4789553998459249,1), (300396481,712166484634624,1), (307181160,4213928430864662,0), (310126201,4479463832874049,0),
  (314344800,392961630889337,0), (356529481,3060204998080249,1), (379459080,987798054295562,0), (381228001,1244388547682299,0), (387393721,1644921678229849,0), (392931000,1488712937163962,0)
])

set_option maxRecDepth 4096 in
private def orb244 : Orbit := (5478756531373125, 1747095874051037, [
  (748440,4209927381487337,1), (9496321,5132943030069874,1), (56881440,2644568372523587,0), (61051320,5408545136922437,0), (74523240,430703488417712,0), (90078361,2197025244368974,1),
  (96976440,3091813803656087,1), (101039400,25200964190912,1), (108203040,1682990695588712,0), (112266000,4095134387496662,1), (113850241,1587777579292924,1), (156511321,2933986327001749,1),
  (157172400,3938598486600287,0), (169983241,3935816092738549,0), (173317320,2277827118994937,1), (176148961,4336349223286099,1), (177895321,1219545507660499,0), (202344361,1414345739887099,0),
  (209242440,5439852317101712,0), (212644321,5282024840447374,1), (225280440,3427247877005462,1), (229450320,712468110031187,0), (232281961,1205631205358599,1), (265375440,3874493308137962,0),
  (280665000,4877813891978537,1), (282249241,3153136588256674,1), (313683721,1838235020727124,1), (314610361,631666235405224,1), (324910321,4499345335965499,1), (346294321,2784904516624249,1),
  (347363521,4342809435069124,0), (392931000,1747095874051037,0)
])

set_option maxRecDepth 4096 in
private def orb245 : Orbit := (5478756531373125, 739625822040124, [
  (3110519,1514080415174837,0), (7484400,687447188407999,1), (31006800,2088816205956499,0), (42233400,4749926521194874,0), (56998199,3517739946648437,0), (61871040,673532886106099,1),
  (63617400,3035485701853624,1), (70470119,4018654829516837,1), (75281519,3414873497487962,0), (87139800,4436854719402124,0), (126603119,2453295820553087,0), (130666079,4865439512461037,1),
  (144199440,99567916152724,1), (175572479,4708903611564662,0), (176320919,1692978587627837,0), (199405800,3654175214920249,0), (232016400,4600844710817374,1), (238869119,4801334333998712,1),
  (242932079,1734721494533537,0), (243680519,4197553001969837,0), (255538800,523457196992749,1), (256465440,4795644943043974,1), (280237320,4186397277967924,0), (280665000,1522305326521999,1),
  (283775519,4644798433102337,1), (288586919,4041017101073462,1), (295002119,3235975325034962,0), (299813519,2632193993006087,1), (303983399,5396170757404937,0), (321401520,1160036527304674,0),
  (322898400,53849494303624,0), (336370320,1055679260040424,1), (345351600,5376070124780374,1), (355198079,4082760007979162,1), (360116399,3830811748441187,0), (368731440,4012965438562099,1),
  (373588319,4331726631309587,1), (392931000,739625822040124,1)
])

set_option maxRecDepth 4096 in
private def orb246 : Orbit := (5478756531373125, 2653849157161712, [
  (2672881,4830359988058624,1), (17641800,439984273055837,1), (22310521,753966352969849,0), (25126081,4673824087162249,0), (40095000,3101094588294212,0), (44157960,34481748829037,0),
  (44906400,2497313256265337,0), (47579281,4517288186265874,0), (51321600,1692271480226837,1), (72705481,37379784421999,1), (103712281,1386570168338374,1), (104638921,180001383016474,1),
  (107454600,126912471263087,0), (114938881,4047680483576749,1), (129907800,2788022786501462,1), (136322881,2333239664235499,1), (137392081,3891144582680374,1), (152361000,5449133101739837,1),
  (168399000,3436528661643587,1), (215978281,603890663856499,0), (223783560,4887094676616662,0), (228701880,4635146417078687,1), (240676801,4266830744831674,1), (272111281,2951929177302124,1),
  (275853600,909591975744962,1), (325571400,149274742819712,1), (331986600,4822989498154337,1), (353370481,820059288903874,1), (360854881,767880655271749,1), (392931000,2653849157161712,0)
])

set_option maxRecDepth 4096 in
private def orb247 : Orbit := (5478756531373125, 3399075539637287, [
  (748440,383150515700462,1), (18390240,3648042162967712,0), (44906400,3242539638740912,1), (52070040,4900329370138712,0), (64563361,3913970402422099,0), (74523240,2082683154003962,0),
  (74863321,2302892971609249,1), (125194969,1297625060113219,1), (130656240,517324145040212,1), (150633961,574537849966099,1), (153449521,4494395584158499,1), (203781169,3489127672662469,1),
  (206766961,2922576363411724,0), (209242440,1613075451314837,0), (209582521,1363677566230999,0), (213305400,4025219143222787,0), (214053840,1009294119285962,1), (229450320,2364447775617437,1),
  (232035721,1207141665334624,0), (264646321,2153811161231749,1), (265715521,3711716079676624,0), (285583320,799088766653687,0), (312867241,1739363728382299,0), (313294921,4554028308309499,1),
  (363626569,4331439901295344,1), (369000241,4087402241827924,0), (375165961,4487935372375474,0), (381704400,4807898647704662,1), (392931000,3399075539637287,1)
])

set_option maxRecDepth 4096 in
private def orb248 : Orbit := (9861761756471625, 4171256572227893, [
  (1594199,176362597971634,1), (2449440,8948262041163593,1), (4655999,5949010642885384,0), (6969359,4536433973031034,0), (17418359,8943863866272409,1), (25379039,198766117459984,1),
  (25719120,7593638715382868,0), (31502639,4454933952504109,0), (44974559,8587481736168409,0), (48036359,6642229276017409,1), (51098159,9413471568961534,0), (51438240,9300931857412343,0),
  (56813519,6554123693852809,0), (62120639,3010843862811859,1), (64297800,3937380799347143,0), (66747240,6999297267157343,0), (68953799,1115578003349884,0), (75592559,7143391646476159,1),
  (90016920,3500812689969743,0), (96752880,7633360473634043,0), (112334159,9526697141546659,0), (115395959,7581444681395659,0), (115736040,1777927829748218,1), (120294839,352827142452859,1),
  (128595600,2417188275622268,0), (129441359,6477974119326784,0), (130296719,1887745177803559,1), (146013959,134543087764159,1), (154314720,1551847915963493,0), (154791119,7764338010664309,0),
  (157852919,7962946801920184,0), (160059359,5033884029634534,0), (160914719,443655088111309,0), (161050680,5684395699627793,1), (163121159,6947581822015909,1), (176631959,8552214754543534,0),
  (180033840,7118091310525343,1), (187654439,1292042547831109,0), (190716239,2348195839649734,0), (191532719,8432554504609309,1), (192893400,7328579506118018,1), (195342840,5674001220833093,0),
  (199862759,5471937064554034,0), (207249959,6679352414569909,0), (210311759,9021822457232659,0), (218612520,8607100397866118,0), (219088919,7647400124223934,0), (224357159,3630629392350034,0),
  (225348480,2877886425058793,0), (228167399,723928891621009,0), (244331640,7312987787925968,1), (248890439,6979307374074109,1), (251952239,5462827164204484,1), (252768719,8117007826913059,0),
  (257191200,9667337234925518,0), (258785399,8712828308119009,1), (258892319,9371769909987559,1), (259640640,5440125447952343,0), (264160559,8356404930083284,0), (274609559,7618567819948159,1),
  (282570239,7448915076763234,0), (282910320,226551869639243,1), (283386719,1956422984125684,0), (289646280,4359099653303543,1), (299103959,203220894086284,0), (308629440,3648934012794218,1),
  (314004719,3942510896684434,1), (323083199,9453434922241384,1), (323938440,3919932924227468,1), (325396559,5039452500417409,1), (326144999,9652043713497259,0), (328458359,7381922543080159,1),
  (347208120,9854437853230118,1), (352952759,4254298120032034,0), (353808119,9525830934980434,0), (353944080,4125223880422793,1), (356014559,5310451411850659,0), (359076359,5509060203106534,0),
  (369525359,7772628844941034,0), (372587159,8828782136759659,0), (372927240,9417869743852718,0), (380547839,9087901643856109,1), (383609639,8857738184830609,0), (385786800,5340635436631643,0),
  (387487919,133676881197934,0), (388236240,8831324154723218,1), (411505920,8334245329505243,0), (414227639,9557509346545234,1), (417289439,9327345887519734,0), (418105919,3834853794882184,1),
  (418241880,2605031356697918,0), (421060799,9806104738490134,0), (427699559,3828295373737909,1), (436884959,8711844250319284,0), (437225040,7468904969846468,1), (441783839,1054454461095109,1),
  (451678799,3645519895702759,0), (451785719,4304461497571309,1), (452534040,1308320127059093,1), (457053959,6719274519918034,1), (461379359,4297903076427034,1), (464441159,4067739617401534,0),
  (475463639,1524062163784234,0), (475803720,3383874803529368,0), (478525439,7296710208697984,0), (482403719,6290549410130059,1), (482539680,7516422587193668,1), (487671959,6132728930788534,0),
  (488420399,883558387396759,0), (495059159,4767510779116159,0), (501522840,4662395695277468,1), (512205239,7766317911387109,0), (514382400,7445517392558393,1), (516831840,6648483607836218,0),
  (518289959,9833905844472784,0), (540101520,5722632532336868,1), (540577919,8349027442866184,1), (545885039,8235925614076234,0), (549656399,6570823213639759,1), (556295159,6595825352826784,0),
  (565820640,6143608923522218,1), (576503039,2932885271851609,0), (577319519,4729521433997434,1), (578680200,5496552618552143,1), (579525959,2658003162274534,1), (581129640,6843380085236843,0),
  (593036759,2976319343958034,0), (604399320,1201034256642368,0), (610143959,9789358078209784,1), (611135280,5333582040306668,0), (620592959,4763798465260909,1), (630118440,5909733150641468,0),
  (642978000,2690043343983143,0), (645427440,3179326310105093,0), (647633999,8209809780732634,1), (649947359,3367055108627284,0), (650695799,7979646321707134,0), (654272759,5233406167950034,1),
  (668357039,1602020754744484,1), (668697120,1395930734042993,0), (674480639,1570466086974859,1), (675433080,5528478517707293,0), (681313799,8679417483421759,1), (691014359,8474256163583284,1),
  (694416240,4389540626916593,1), (707275800,4171256572227893,0)
])

set_option maxRecDepth 4096 in
private def orb249 : Orbit := (9861761756471625, 1230096403966504, [
  (3061800,7860288949443004,1), (3606001,9022359825714383,1), (7892521,1946318386222358,1), (9185400,9115051032517504,0), (33679800,1699704106655629,0), (35176680,1063124776343704,0),
  (65794680,3049212688902454,0), (72190321,9001570868124983,0), (73483200,9855657646639879,1), (101039400,2638919512033879,1), (102536280,2002340181721954,0), (130092480,4218591553306204,1),
  (131657400,4625007424592629,0), (132201601,1265480025169508,1), (136488121,621022339898108,1), (186819769,9210953565752723,1), (196499401,9178277007634883,0), (197452080,5157806958684454,1),
  (199017000,5564222829970879,1), (200513880,4927643499658954,1), (200785921,387146567017358,1), (251117569,6365464995703598,0), (257191200,7622700862707004,0), (260797201,6371767733065883,1),
  (264811680,6097022364062704,0), (265083721,8728715799764108,0), (292367880,7455729235084204,0), (325095001,7852980961310633,1), (329381521,3778345273788233,1), (355168800,6260281677830254,1),
  (358230600,9031523970774379,0), (361292400,4942410259216504,0), (388848600,6729889380519379,0), (389392801,7619105188429883,1), (393679321,6117103002595733,0), (394972200,5412017961905629,1),
  (445303848,8285819254444624,1), (450084600,7700659453667254,0), (451581480,7064080123355329,1), (482199480,5191217783381704,0), (486826200,222203192266129,0), (489888000,8138712488586754,0),
  (522274921,1790401204301858,0), (551124000,9109482561734629,1), (554185800,1161418597644379,0), (584803800,9579090264423754,1), (586572721,7988109185641733,0), (587865600,1631026300333504,1),
  (612360000,7507619133194254,0), (613856880,6871039802882329,1), (646584001,8827463348313758,1), (650870521,3895283160228608,1), (675092880,123909370965454,1), (682781400,8645443329828379,0),
  (707275800,1230096403966504,0)
])

set_option maxRecDepth 4096 in
private def orb250 : Orbit := (9861761756471625, 4926050936656924, [
  (3129840,593615675853274,1), (6191640,8510124972173899,0), (34965961,2298220990941023,1), (39803400,9651826474390174,1), (43539001,2724394621523723,1), (67359600,5865266342035174,0),
  (67427640,9480895045321774,1), (73551240,9449340377552149,1), (99263761,7209612221436773,0), (101107440,88740991539274,0), (107836801,775429847517473,1), (131657400,6605872956157549,0),
  (163561561,9548369950244273,1), (168399000,7274089450102549,0), (172134601,7830682329420098,0), (202146840,1497564099606649,1), (226573200,328350226929799,1), (227859361,5026771674549773,1),
  (232696800,8014696064224924,0), (235826640,1967171802295774,0), (236432401,9311895557664848,1), (286764049,150655621870538,0), (290871000,2784045842177674,1), (292157161,5221668151950398,0),
  (294000840,9170916838408399,1), (296994600,7897758177784549,1), (300124440,563917165011274,1), (300730201,9078019784784098,0), (321489000,3483817003892299,0), (330742440,834916076444524,1),
  (358298640,3479939698310149,0), (361292400,2206781037686299,1), (365028001,7557827261059223,0), (388916640,5466027610868899,0), (420752761,7326550107877148,1), (425658240,4419155103688399,1),
  (429325801,2607456735083348,1), (479657449,4048585169883038,1), (485050561,5377585333870898,0), (493017840,5358370509066649,1), (493623601,4946214463890848,1), (517512240,4374607337425399,0),
  (520506000,3101448676801549,0), (520574040,7574621880650899,1), (549348361,2571076059301898,0), (557921401,424616188196348,0), (578680200,7303787960944549,1), (581810040,9402936454361524,0),
  (584803800,8129777793737674,1), (613646161,4052289287546648,1), (618551640,5783430445492774,0), (622219201,619512665596973,1), (652231440,6253038148181899,1), (676725840,124007973164149,1),
  (679719600,8712611069011924,1), (686517001,6817220646936848,0), (707275800,4926050936656924,0)
])

set_option maxRecDepth 4096 in
private def orb251 : Orbit := (16436269594119375, 14099984588020426, [
  (7612920,16227956219506126,1), (9249120,3233129241373126,1), (9430560,10117092812132401,1), (13646761,634001888882552,0), (15000001,13535676633140852,1), (18636361,10269656232948302,1),
  (28300201,9331559759559227,1), (34945560,13526234369203651,0), (44198881,7025291651640452,1), (46807081,11574869774355077,1), (54470761,14115888373198802,0), (58918201,14083321494279227,0),
  (64701601,9692685401811602,1), (65450160,15798032955510901,0), (66402720,16386475949499751,0), (67219081,15457331347970702,0), (69124201,10664899152569852,1), (74988601,10268290468097852,0),
  (81421200,5220473579026801,0), (85113601,7143563221206602,0), (85194601,1132904789303477,1), (86751000,11541581622777301,1), (91917720,9790931666672251,0), (95228881,12801033291433577,0),
  (97837081,3772823488571327,1), (101833200,4660532905859926,0), (103484401,7279062676923227,1), (106274160,6102706603549651,1), (107163000,9552400115339176,0), (113690401,2431399500942602,0),
  (118793520,9446717676427126,1), (132369001,6024428266018352,0), (132579720,8726538609444751,0), (132741720,11529531988881001,0), (135187920,10405810656522376,1), (141221761,2567498688491927,1),
  (144308520,2851173393599626,0), (162339120,4393227321138751,0), (164176081,1919760155825702,1), (168172200,7664413533733051,0), (169823401,3996758509906352,1), (171945601,13166988870072227,1),
  (173403720,1889693926026001,0), (173565720,11124271059682876,0), (178668720,1515565364344126,0), (180029401,9153781173824477,0), (182751120,7406388733650001,0), (184588081,15092287152204452,0),
  (192276601,14484663869963477,0), (192357601,9903246272331602,1), (193914000,14854821738587926,1), (201526920,5548866695903626,0), (202482601,3205416939762227,1), (212688601,15508643775036602,0),
  (214099200,6225891914823676,1), (220853401,8343259315428227,1), (222894601,7087878513377852,1), (227972761,4596896929361927,1), (234511200,4951330824521176,0), (234639720,8070696495017251,0),
  (239742720,11325158308119751,0), (246368520,7197674199121501,0), (251471520,3305931840867751,1), (252832201,15592995795414227,0), (253374361,964122835788302,0), (255150000,13889620136222926,1),
  (259364160,5833563849044026,0), (265419720,6817986987592876,0), (269502120,6991847019813751,1), (269683560,14590431007708651,1), (274673160,8450745116995276,0), (278936881,9868305345786077,0),
  (279002761,3941054814934427,0), (287192401,2917093897004477,1), (289233601,15954121437666602,1), (293656201,490065594305477,1), (297398401,15934941149414477,0), (301077000,5304894345957301,1),
  (307604401,10372657556298227,1), (308689920,2430523057493626,0), (312163081,589514357694452,1), (312707520,5199211907045251,1), (316077001,8094043240320227,0), (319713361,14118088262890802,0),
  (321262200,2392927859278051,1), (322369081,10034259524426327,1), (326283001,3246380064339602,1), (326655720,5852785385227876,1), (329101920,6158304887140501,1), (335135761,5506413823898177,1),
  (336489001,8403402728257727,0), (339583201,5473846944978602,0), (341802720,4237732439471626,1), (345341761,13521918156358802,1), (346905720,9636055503981001,1), (349789201,2055424603269227,0),
  (351150120,9754427247095626,0), (355547761,4386532477564427,1), (355653601,1658815918797227,0), (358634520,8763033208085251,1), (361424160,10894685071701526,1), (362086200,9133871101436176,0),
  (362313000,766590657914176,1), (365859601,8959699834122227,0), (372582720,13704329189081626,0), (375028920,9722126188180501,1), (375893881,4191558742132952,1), (375984601,11551935924315977,1),
  (379046520,15349296706274626,1), (386099881,9348581406051077,1), (386165761,14855257549369427,0), (386271601,6410577653517227,1), (390613201,11249588584771727,0), (392994720,15288249767321626,0),
  (394355401,10258194545761352,1), (396396601,8288193326575352,1), (397077120,4028183125372501,1), (407351160,9456163452792151,0), (408141720,13673196821565376,0), (408240000,5759652793225426,1),
  (415852920,14319208178931751,1), (416670361,15587545830593927,0), (416717881,4095657300872327,1), (417670560,8208344771558026,1), (427014601,9466852975617227,1), (428553720,13827876565534126,1),
  (437082361,13038423649988927,0), (443652001,2166715451437727,1), (443734200,12611071745853676,0), (445385520,8348491494249001,1), (446746201,12814947593735477,0), (448175160,11909384192136526,1),
  (448837200,11577811056142426,0), (456952201,1535700663534227,0), (457494361,4057717715163302,1), (462816601,15431500321774727,0), (467700361,6356258710538927,0), (473022601,1293771723030977,1),
  (483147601,11032211984580977,0), (483228601,2163071884135352,1), (493353601,6899169225735977,0), (494892720,12544034690593501,1), (500157720,13599146963182876,0), (504240120,15916868246810626,0),
  (506077081,3528429493100702,0), (507982201,10169923971869852,0), (510300000,9391533181611676,1), (513846601,14775658207347227,1), (523833361,7921617719502677,0), (523971601,10221690126184727,1),
  (532136401,197823998033852,1), (534177601,3230165698797227,0), (534926160,3634017889808401,1), (542342401,2496364993409477,1), (543427920,12070164701626126,1), (545245560,5959301294252401,0),
  (549461761,15900892618598177,1), (556128720,14437314756771001,1), (559667761,11767849859753177,1), (561231720,9116331564246001,1), (561393720,1200018686647876,1), (563839920,2220158605696126,1),
  (565657560,12545564792441776,1), (569979601,16341017216310977,1), (574863361,12982738942160177,1), (580853160,15058663779340276,1), (581805720,1354698430616626,0), (585888120,10104003468465001,0),
  (590285761,15090370760201927,0), (592828081,8416309402513202,0), (600491761,8098846332814427,1), (607320720,9766182907637251,1), (609766920,10071702409549876,0), (610803601,12672013689372227,1),
  (613240081,14442632227535702,1), (627732720,7777001400199126,0), (633652081,11178889629795077,1), (637648200,502741387979926,0), (639299401,1107340892570102,1), (642751200,13047268623845551,0),
  (643858081,12048189790899452,0), (651546601,15728289011472227,0), (652408560,5699439324384901,1), (654608520,4574305741411501,1), (659711520,2826424634564626,1), (662501160,1384974412502776,1),
  (663163200,12487327950678676,1), (666830761,6245783000068802,0), (671002920,5533398721506751,1), (672639120,1828637166136876,0), (683575200,11212766860376176,1), (697382881,11922452345691077,0),
  (697448761,3851340563432552,1), (697554601,7555207758885977,0), (699991081,13613548799863202,0), (703325160,5982056403254026,1), (705638401,10688204233994477,0), (708428160,12094999884899026,1),
  (710197081,8765885623882577,0), (720403081,13922908287800702,0), (728000881,5954907823376702,0), (729630720,11464370077691626,1), (730609081,9789865528955702,0), (734895720,2514796510382251,1),
  (738978120,13407962799637501,0), (749252160,970432698666526,1), (755307720,5527957922893501,0), (756668401,6459260033888852,1), (758571361,15052353916462052,0), (761771520,11460647942900251,0),
  (763787761,569036396415677,1), (770553000,13150250960052301,0), (778983361,15361713404399552,1), (790076160,11284478026502776,1), (795179160,9536596919655901,1), (800214120,16015863282950626,1),
  (804636601,1612215576884102,1), (809059201,9016013081862977,1), (814751881,5125824395704202,1), (816543720,2418895069121626,0), (817360081,14677745438368202,1), (825729120,11564180251530001,0),
  (828110520,5174463148010251,1), (831562200,14835366464124301,1), (835254601,2076254808790352,0), (842058720,5113416209057251,0), (844504920,6133556128105501,0), (845460601,4374795804165977,0),
  (846141120,10289619161227501,1), (847978081,15141784670274452,0), (851974200,13560805373821801,0), (853625401,11501819687270102,1), (856415160,15717599488647151,0), (857205720,3498363263301001,0),
  (858184081,1004056071530702,1), (862098001,9937825788427727,1), (866553120,14017400990874376,1), (868934520,11915406390168376,0), (872304001,802440109633352,1), (874037520,13026006951864001,0),
  (877489200,11967604010943676,0), (882720720,5478263986101001,1), (885328920,12874499370263626,1), (885604201,13749213247306727,0), (887146560,6763635962889901,0), (891468601,4062539140071602,0),
  (896352361,5706603785870177,1), (901568761,6944935442807552,1), (902342160,12849837035466526,0), (903132720,12064527484290376,0), (903294720,4862835023827876,0), (908397720,11690398922608501,1),
  (912480120,1144952697795001,1), (922754160,2285210522400901,1), (926428201,1504764714740477,1), (931255920,15723700254168001,0), (933073560,9612836846794276,0), (938952000,15498289473497926,0),
  (940376401,7814254591055102,0), (942498601,9838280779864727,1), (943166160,5298371934912151,1), (949221720,3424313404918501,0), (952623601,11001276035787227,0), (953485560,3335932836542401,1),
  (959055001,12836524190402102,0), (959137200,9013220901140551,0), (967907761,10808835447146927,1), (969633720,2149752314616001,0), (973035601,6308292603775352,1), (973716120,14472159438142501,0),
  (981200520,13480765399132126,1), (984780720,534699368859751,1), (989883720,5218402016233501,0), (994128120,13912218764975626,1), (996509520,7522501661455876,1), (999879001,5594418577785227,0),
  (1001612520,12920824725965251,1), (1004402160,2189309081140276,1), (1008665881,13781702868195452,1), (1011274081,1180390979655077,1), (1013179201,7821885458424227,0), (1015560720,6428194032791626,0),
  (1018962601,3431249365956602,0), (1022024520,11646263635662751,1), (1024814160,1629368407973401,1), (1025476200,4156276940521801,1), (1025703000,14369127342526051,1), (1029168601,7873651612739102,0),
  (1029917160,4883830221075901,1), (1030869720,7616134466471626,0), (1040055120,11044456311795001,1), (1043797201,1139720518974227,1), (1049661601,15750140594350352,1), (1051218000,627378888342301,1),
  (1066218001,12316800250667102,1), (1067951401,12606233059206977,1), (1069992601,10636231840020977,0), (1072510081,4966951112010077,1), (1076424001,8183757491822102,0), (1080198601,11505532001125352,1),
  (1091153160,4633249035846526,0), (1096836001,7063876145488352,1), (1101291120,10079254709430001,1), (1106575560,13786096339071151,1), (1110678361,15386462163434552,0), (1115894761,2332385477659427,0),
  (1117458720,5827840207470376,1), (1117620720,5772351918364126,1), (1118437081,12094593714090077,1), (1121703120,8090073201991876,1), (1126034881,9128936169615452,1), (1126100761,13206371478662552,1),
  (1126806120,14203016683636876,0), (1132866000,3389959115624176,0), (1134290401,2892345137969477,0), (1140754201,16186966012254227,1), (1144496401,15195571973243852,0), (1146446881,8009054823281702,0),
  (1150960201,7766200750595477,0), (1153051200,4765715131758676,1), (1153278000,9976222613813551,1), (1154702401,6774806711585102,1), (1156824601,4511110397580977,0), (1159261081,4852488101473202,1),
  (1164908401,14075690626910102,0), (1166811361,515551578278927,0), (1166949601,9247207739181602,0), (1167811560,10677033485299276,0), (1173381001,6080112973847102,1), (1173463200,6349635709998676,1),
  (1177017361,13533398830688927,0), (1178793000,14099984588020426,1)
])

set_option maxRecDepth 4096 in
private def orb252 : Orbit := (49308808782358125, 1, [
  (26950439,46795907969698388,1), (31570679,5046709772316713,1), (59875319,6361570091914538,1), (62188679,43543404451259213,1), (62694119,38245514207938538,1), (90085079,23163626344571213,1),
  (93629639,33587701512377513,1), (143961287,26404550001994028,1), (194292935,24282176135004743,0), (244624583,15654988457663783,1), (256585439,31092820361990888,1), (256851119,21629079540606038,1),
  (258484079,41947934452136213,0), (261711119,5484344435357288,0), (287203439,41719318772644013,0), (287469119,10816965437190413,0), (292329119,46124900365706663,0), (293592719,21088937874667163,0),
  (293689919,17678882970536288,0), (318087119,45025937613319163,1), (320128319,20579732157522038,1), (322947119,20305757502442913,1), (350338079,39525649661585588,1), (354925919,43219602294656288,1),
  (380956079,24425813055356213,1), (384183119,7256974301239163,1), (409675439,26341058627270888,0), (415118639,2599161605678138,1), (440559119,14640648708097913,1), (490890767,14305478822698928,1),
  (541222415,25267773857514143,1), (553942919,42616351293178163,0), (580381319,496114200619538,0), (583200119,25948474562422913,1), (583517639,21383469713243138,0), (608692439,34313252631420263,1),
  (610591079,47312227972972463,1), (645796919,44481789005441288,1), (669928439,25552191933030263,0), (671827079,12824832257699963,1), (676317719,11353394789274038,1), (726649367,11018224903875053,0),
  (733471319,32189993739816413,1), (762048119,28673195080942913,1), (812379767,37108366678572053,0), (862711415,31504461134334143,1), (899563439,33431578090798388,0), (901462079,18560357164061213,0),
  (901870319,1665493065023288,1), (904689119,33549437181047288,1), (905006639,22552848577646888,0), (905952719,17088919695635288,0), (930447119,47457503188507913,1), (936570719,16996111849254038,0),
  (960799439,18238933638187763,0), (961065119,36645389085092288,1), (962698079,48388798990994963,1), (965419679,30086266725977963,1), (965925119,22644515231250413,0), (993316079,26857378630544963,1),
  (993724319,46408155805423913,0), (996860639,17986702535689388,1), (1022301119,27884328386702288,0), (1027478639,41476368454783763,1), (1028424719,14573827058703413,1), (1052653439,24392093853264638,0),
  (1052919119,25647659288914163,0), (1057273679,42671010695275463,0), (1059042719,48782799234832163,0), (1109374367,45719078665824428,1), (1159706015,39920276644185893,1), (1210037663,14948389781155058,0),
  (1221318119,44431967396479163,1), (1226178119,2560897274347913,1), (1251936119,35763714544470413,1), (1258156919,46913354580630038,1), (1288774919,36101240477214413,0), (1313172119,20571070091859788,1),
  (1317526679,48313727755255463,1), (1343790119,46204597262361038,0), (1348144679,28926168646212338,0), (1379268119,34254776813544788,0), (1429599767,12406748136972053,0), (1479931415,37132446790126643,0),
  (1530263063,42685060601888933,1), (1542807119,15587288741186663,1), (1544440079,18755253641461838,1), (1548930719,17283816173035913,1), (1575058079,44388780811963088,0), (1575466319,27493916712925163,1),
  (1579645919,35219565936592538,0), (1603777439,33440858875436513,1), (1604043119,23977118054051663,0), (1654374767,32412289651680803,1), (1671402719,1905556027662788,0), (1695897119,4403943252246038,0),
  (1697938319,46417436590062038,1), (1700251679,45009768424082963,0), (1700757119,33280294426541663,1), (1726515119,2167274154457913,1), (1776846767,43345053955392053,0), (1827178415,41639077959166643,1),
  (1866337319,15892935915268913,1), (1869473639,36780291427892513,1), (1899268679,37974933668384213,1), (1900091639,47406789838545638,1), (1930709639,23731508226688763,0), (1931655719,1116689333422163,0),
  (1961327639,23638700380307513,0), (1986502439,21561454538636513,0), (1991945639,4251141271264388,0), (1992891719,39520576165983413,0), (2019019079,15172870771145588,0), (2019427319,11141174180548913,1),
  (2022246119,25874228285317913,0), (2072577767,17279160071987678,1), (2122909415,38886515086732268,0), (2173241063,39371820486078308,1), (2190139679,24230091619321088,0), (2190645119,44658536392882913,1),
  (2192005919,22644102751933163,0), (2216137439,44447869456252763,1), (2218036079,44583677289363713,1), (2218444319,19113368184698288,0), (2221263119,29558699786653538,1), (2222526719,43112239820937788,0),
  (2272858367,20948664466668803,1), (2283859919,35228846721230663,0), (2309890079,1428028722082463,0), (2312611679,32434305239423588,1), (2314380719,49265400036014663,1), (2338609439,46220499322134638,1),
  (2344052639,20334741049135013,1), (2344998719,27733979675564663,1), (2369493119,30232366900147913,1), (2371126079,18393303040574963,0), (2421457727,18720781178338103,1), (2471789375,49250682544176068,1),
  (2507274119,42677899099873538,1), (2509315319,18231693644076413,0), (2512451639,39119049156700013,1), (2537626439,15603190800960263,1), (2539933319,41721359563170788,1), (2544015719,35706173679714038,1),
  (2568510119,46780005909924788,1), (2570551319,3039049191465788,1), (2574730919,21484004672167538,0), (2599128119,38111753057916038,0), (2603988119,4816127941412288,0), (2605251719,26945112981324038,0),
  (2605348919,49261393094075663,1), (2629480439,13180906010409638,0), (2631379079,26179881351961838,1), (2681710727,8187090614066228,0), (2692615079,41001294419047463,1), (2742946727,30804362777176853,1),
  (2793278375,31904896055520443,0), (2830396079,36295936607518088,0), (2834983919,42133750491995663,1), (2859381119,18028135101013538,0), (2864558639,27332452666281263,1), (2865601919,48472526399835038,1),
  (2896122719,19631854686481538,0), (2920617119,47856576927947288,1), (2922250079,46736819325408713,0), (2926837919,37567604450038163,0), (2950969439,35788897388882138,1), (2981587439,46415395799535263,0),
  (2981853119,15513042464081663,0), (2986713119,1512168610239788,1), (2987976719,25785014901558413,1), (3012205439,22740114187678388,1), (3014104079,5725032009534338,0), (3014512319,25275809184413288,0),
  (3064843967,1747958488339928,1), (3115175615,18167354890372643,1), (3154606679,27738228212532338,1), (3156375719,44569323009123413,1), (3186993719,23037902648673413,0), (3213121079,13697226013683713,0),
  (3246460679,40322972181829838,0), (3246966119,30737359435695413,0), (3248229719,46434760721386538,0), (3298561367,43371040152378803,0), (3303076439,39009329658311513,1), (3304975079,2699496217505588,0),
  (3305383319,5099383381129538,1), (3336001319,35020633054444538,1), (3386332967,5256095081551178,0), (3436664615,11540874658751393,1), (3471475439,8484828983518388,1), (3476601119,30041300587836038,0),
  (3476918639,44771047001318138,0), (3477864719,20012366856644663,0), (3503992079,12815551473061838,0), (3504400319,4496132379651413,0), (3532977119,43856558748915413,0), (3536379000,1,0)
])

private def orbList_0 : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19]
private def orbList_0_ok : PLift (∀ o ∈ orbList_0, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_1 : List Orbit := [orb20, orb21, orb22, orb23, orb24, orb25, orb26, orb27, orb28, orb29, orb30, orb31, orb32, orb33, orb34, orb35, orb36, orb37, orb38, orb39]
private def orbList_1_ok : PLift (∀ o ∈ orbList_1, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_2 : List Orbit := [orb40, orb41, orb42, orb43, orb44, orb45, orb46, orb47, orb48, orb49, orb50, orb51, orb52, orb53, orb54, orb55, orb56, orb57, orb58, orb59]
private def orbList_2_ok : PLift (∀ o ∈ orbList_2, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_3 : List Orbit := [orb60, orb61, orb62, orb63, orb64, orb65, orb66, orb67, orb68, orb69, orb70, orb71, orb72, orb73, orb74, orb75, orb76, orb77, orb78, orb79]
private def orbList_3_ok : PLift (∀ o ∈ orbList_3, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_4 : List Orbit := [orb80, orb81, orb82, orb83, orb84, orb85, orb86, orb87, orb88, orb89, orb90, orb91, orb92, orb93, orb94, orb95]
private def orbList_4_ok : PLift (∀ o ∈ orbList_4, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_5 : List Orbit := [orb96, orb97, orb98, orb99, orb100, orb101, orb102, orb103, orb104, orb105, orb106, orb107, orb108, orb109, orb110]
private def orbList_5_ok : PLift (∀ o ∈ orbList_5, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_6 : List Orbit := [orb111, orb112, orb113, orb114, orb115, orb116, orb117, orb118, orb119, orb120, orb121, orb122, orb123, orb124, orb125, orb126, orb127, orb128, orb129, orb130]
private def orbList_6_ok : PLift (∀ o ∈ orbList_6, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_7 : List Orbit := [orb131, orb132, orb133, orb134, orb135, orb136, orb137, orb138, orb139, orb140, orb141, orb142, orb143, orb144, orb145]
private def orbList_7_ok : PLift (∀ o ∈ orbList_7, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_8 : List Orbit := [orb146, orb147, orb148, orb149, orb150, orb151, orb152, orb153, orb154, orb155, orb156, orb157, orb158]
private def orbList_8_ok : PLift (∀ o ∈ orbList_8, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_9 : List Orbit := [orb159]
private def orbList_9_ok : PLift (∀ o ∈ orbList_9, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_10 : List Orbit := [orb160]
private def orbList_10_ok : PLift (∀ o ∈ orbList_10, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_11 : List Orbit := [orb161]
private def orbList_11_ok : PLift (∀ o ∈ orbList_11, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_12 : List Orbit := [orb162]
private def orbList_12_ok : PLift (∀ o ∈ orbList_12, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_13 : List Orbit := [orb163]
private def orbList_13_ok : PLift (∀ o ∈ orbList_13, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_14 : List Orbit := [orb164]
private def orbList_14_ok : PLift (∀ o ∈ orbList_14, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_15 : List Orbit := [orb165]
private def orbList_15_ok : PLift (∀ o ∈ orbList_15, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_16 : List Orbit := [orb166]
private def orbList_16_ok : PLift (∀ o ∈ orbList_16, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_17 : List Orbit := [orb167]
private def orbList_17_ok : PLift (∀ o ∈ orbList_17, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_18 : List Orbit := [orb168]
private def orbList_18_ok : PLift (∀ o ∈ orbList_18, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_19 : List Orbit := [orb169]
private def orbList_19_ok : PLift (∀ o ∈ orbList_19, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_20 : List Orbit := [orb170, orb171, orb172, orb173, orb174]
private def orbList_20_ok : PLift (∀ o ∈ orbList_20, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_21 : List Orbit := [orb175, orb176, orb177, orb178, orb179]
private def orbList_21_ok : PLift (∀ o ∈ orbList_21, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_22 : List Orbit := [orb180, orb181, orb182, orb183, orb184]
private def orbList_22_ok : PLift (∀ o ∈ orbList_22, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_23 : List Orbit := [orb185, orb186, orb187, orb188, orb189]
private def orbList_23_ok : PLift (∀ o ∈ orbList_23, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_24 : List Orbit := [orb190, orb191, orb192, orb193, orb194]
private def orbList_24_ok : PLift (∀ o ∈ orbList_24, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_25 : List Orbit := [orb195, orb196, orb197, orb198, orb199]
private def orbList_25_ok : PLift (∀ o ∈ orbList_25, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_26 : List Orbit := [orb200, orb201, orb202, orb203, orb204]
private def orbList_26_ok : PLift (∀ o ∈ orbList_26, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_27 : List Orbit := [orb205, orb206, orb207, orb208, orb209]
private def orbList_27_ok : PLift (∀ o ∈ orbList_27, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_28 : List Orbit := [orb210, orb211, orb212, orb213, orb214, orb215, orb216, orb217, orb218, orb219, orb220]
private def orbList_28_ok : PLift (∀ o ∈ orbList_28, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_29 : List Orbit := [orb221]
private def orbList_29_ok : PLift (∀ o ∈ orbList_29, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_30 : List Orbit := [orb222]
private def orbList_30_ok : PLift (∀ o ∈ orbList_30, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_31 : List Orbit := [orb223]
private def orbList_31_ok : PLift (∀ o ∈ orbList_31, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_32 : List Orbit := [orb224]
private def orbList_32_ok : PLift (∀ o ∈ orbList_32, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_33 : List Orbit := [orb225]
private def orbList_33_ok : PLift (∀ o ∈ orbList_33, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_34 : List Orbit := [orb226]
private def orbList_34_ok : PLift (∀ o ∈ orbList_34, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_35 : List Orbit := [orb227]
private def orbList_35_ok : PLift (∀ o ∈ orbList_35, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_36 : List Orbit := [orb228]
private def orbList_36_ok : PLift (∀ o ∈ orbList_36, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_37 : List Orbit := [orb229]
private def orbList_37_ok : PLift (∀ o ∈ orbList_37, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_38 : List Orbit := [orb230]
private def orbList_38_ok : PLift (∀ o ∈ orbList_38, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_39 : List Orbit := [orb231]
private def orbList_39_ok : PLift (∀ o ∈ orbList_39, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_40 : List Orbit := [orb232]
private def orbList_40_ok : PLift (∀ o ∈ orbList_40, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_41 : List Orbit := [orb233, orb234, orb235]
private def orbList_41_ok : PLift (∀ o ∈ orbList_41, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_42 : List Orbit := [orb236]
private def orbList_42_ok : PLift (∀ o ∈ orbList_42, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_43 : List Orbit := [orb237, orb238, orb239, orb240]
private def orbList_43_ok : PLift (∀ o ∈ orbList_43, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_44 : List Orbit := [orb241, orb242, orb243, orb244]
private def orbList_44_ok : PLift (∀ o ∈ orbList_44, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_45 : List Orbit := [orb245, orb246, orb247]
private def orbList_45_ok : PLift (∀ o ∈ orbList_45, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_46 : List Orbit := [orb248, orb249]
private def orbList_46_ok : PLift (∀ o ∈ orbList_46, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_47 : List Orbit := [orb250]
private def orbList_47_ok : PLift (∀ o ∈ orbList_47, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_48 : List Orbit := [orb251]
private def orbList_48_ok : PLift (∀ o ∈ orbList_48, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

private def orbList_49 : List Orbit := [orb252]
private def orbList_49_ok : PLift (∀ o ∈ orbList_49, OrbitValid o) :=
  ⟨checkOrbitsW_sound (by decide +kernel)⟩

set_option maxRecDepth 4096 in
private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49)))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 4096 in
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok.down (forall_append orbList_1_ok.down (forall_append orbList_2_ok.down (forall_append orbList_3_ok.down (forall_append orbList_4_ok.down (forall_append orbList_5_ok.down (forall_append orbList_6_ok.down (forall_append orbList_7_ok.down (forall_append orbList_8_ok.down (forall_append orbList_9_ok.down (forall_append orbList_10_ok.down (forall_append orbList_11_ok.down (forall_append orbList_12_ok.down (forall_append orbList_13_ok.down (forall_append orbList_14_ok.down (forall_append orbList_15_ok.down (forall_append orbList_16_ok.down (forall_append orbList_17_ok.down (forall_append orbList_18_ok.down (forall_append orbList_19_ok.down (forall_append orbList_20_ok.down (forall_append orbList_21_ok.down (forall_append orbList_22_ok.down (forall_append orbList_23_ok.down (forall_append orbList_24_ok.down (forall_append orbList_25_ok.down (forall_append orbList_26_ok.down (forall_append orbList_27_ok.down (forall_append orbList_28_ok.down (forall_append orbList_29_ok.down (forall_append orbList_30_ok.down (forall_append orbList_31_ok.down (forall_append orbList_32_ok.down (forall_append orbList_33_ok.down (forall_append orbList_34_ok.down (forall_append orbList_35_ok.down (forall_append orbList_36_ok.down (forall_append orbList_37_ok.down (forall_append orbList_38_ok.down (forall_append orbList_39_ok.down (forall_append orbList_40_ok.down (forall_append orbList_41_ok.down (forall_append orbList_42_ok.down (forall_append orbList_43_ok.down (forall_append orbList_44_ok.down (forall_append orbList_45_ok.down (forall_append orbList_46_ok.down (forall_append orbList_47_ok.down (forall_append orbList_48_ok.down (orbList_49_ok.down)))))))))))))))))))))))))))))))))))))))))))))))))

private def list_0 : List ℕ := [79193, 79275, 79779, 80775, 88643, 88725, 90225, 90615, 90645, 98175, 98805, 99675, 108129, 109545, 117579, 118575, 126443, 128123, 135975, 277643]
private def rows_ok_0 : PLift (checkRows orbitTable list_0 [
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(118,4,2),(213,7,5),(243,26,13),(156,1,3),(181,1,11),(160,41,0),(227,42,0),(41,4,3),(98,9,0),(81,17,13),(229,195,243),(204,34,17),(178,37,16),(170,230,0),(251,111,180),(233,0,9),(250,21,40),(236,239,1),(252,0,11),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(119,2,4),(210,7,6),(241,28,17),(147,6,8),(177,2,19),(161,10,16),(222,19,26),(20,13,12),(101,15,16),(80,242,218),(229,290,14),(195,113,67),(173,96,44),(170,193,306),(251,182,252),(235,25,44),(248,111,11),(236,9,29),(252,0,12),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(117,0,1),(220,2,1),(237,23,16),(145,2,5),(176,6,3),(169,11,19),(221,38,45),(31,1,2),(106,4,5),(80,53,40),(229,11,56),(196,31,6),(174,6,55),(170,106,207),(251,181,249),(234,47,56),(249,43,9),(236,83,104),(252,0,13),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(124,0,9),(219,5,4),(240,6,21),(154,1,3),(194,10,7),(168,24,30),(232,13,19),(56,1,0),(95,7,0),(80,41,38),(229,6,52),(195,100,61),(173,139,91),(170,226,10),(251,293,33),(235,91,120),(248,134,43),(236,88,111),(252,0,14),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(121,1,6),(218,14,17),(247,10,3),(133,4,1),(190,4,0),(164,20,27),(230,18,26),(77,4,3),(90,3,6),(81,41,68),(229,64,116),(204,57,42),(178,36,18),(170,312,127),(251,312,59),(233,2,20),(250,33,53),(236,138,157),(252,0,15),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(116,11,5),(212,14,18),(242,16,9),(142,1,8),(198,8,3),(165,35,41),(226,41,0),(67,0,9),(105,5,9),(80,77,189),(229,174,223),(195,179,144),(173,94,57),(170,286,111),(251,54,143),(235,28,69),(248,132,45),(236,173,195),(252,0,16),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(125,13,3),(211,10,20),(245,2,28),(126,18,8),(187,16,9),(159,5,15),(224,43,1),(59,4,3),(87,6,16),(80,133,1),(229,206,262),(195,166,131),(173,136,104),(170,311,140),(251,174,250),(235,92,143),(248,16,78),(236,253,15),(252,0,17),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(115,1,2),(217,0,9),(239,8,31),(129,19,11),(175,16,14),(163,28,34),(225,38,45),(62,10,1),(91,16,3),(80,153,26),(229,9,62),(195,108,80),(173,172,140),(170,171,15),(251,296,47),(235,65,118),(248,19,83),(236,2,22),(252,0,18),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(121,4,6),(218,5,11),(247,24,17),(132,3,9),(191,3,1),(164,23,30),(230,35,42),(73,0,1),(103,1,10),(80,155,28),(229,250,299),(195,105,76),(173,28,184),(170,62,232),(251,5,80),(235,171,22),(248,91,3),(236,99,119),(252,0,19),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(120,6,10),(214,21,6),(246,14,5),(153,18,10),(205,14,9),(162,11,19),(228,20,28),(25,3,0),(89,19,12),(80,191,146),(229,36,99),(195,53,33),(173,93,75),(170,44,250),(251,263,23),(235,33,95),(248,12,79),(236,74,101),(252,0,20),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(125,0,6),(211,32,11),(245,16,11),(126,16,12),(187,12,8),(159,11,20),(224,36,46),(47,9,2),(87,19,13),(80,209,187),(229,96,164),(195,155,135),(173,116,102),(170,11,208),(251,12,109),(235,42,116),(248,124,40),(236,108,125),(252,0,21),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(118,4,2),(213,23,5),(243,27,21),(131,6,3),(201,14,13),(160,30,43),(227,20,30),(28,1,0),(96,12,6),(80,250,228),(229,81,145),(195,40,21),(173,134,118),(170,61,268),(251,42,142),(235,96,172),(248,42,115),(236,148,182),(252,0,22),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(116,11,5),(212,1,18),(242,31,29),(135,6,4),(183,1,0),(165,1,12),(226,15,25),(24,3,0),(93,3,2),(80,98,198),(229,287,20),(196,28,26),(174,4,2),(170,38,287),(251,145,233),(234,49,11),(249,21,44),(236,50,78),(252,0,23),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(117,5,8),(220,17,9),(237,7,3),(157,4,5),(209,6,7),(169,21,30),(221,36,0),(55,0,1),(110,2,3),(80,100,213),(229,323,58),(195,45,46),(173,24,27),(170,241,162),(251,83,189),(235,175,73),(248,142,68),(236,160,192),(252,0,24),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(120,6,10),(214,8,6),(246,23,22),(143,0,1),(188,0,1),(162,24,37),(228,43,6),(61,1,0),(102,0,1),(80,208,157),(229,168,230),(196,47,51),(174,3,8),(170,115,96),(251,16,132),(234,50,20),(249,29,1),(236,216,249),(252,0,25),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(123,9,8),(216,12,10),(244,2,1),(150,13,1),(203,1,4),(167,37,0),(223,16,24),(52,1,0),(108,8,2),(80,197,154),(229,166,228),(195,158,175),(173,133,152),(170,240,212),(251,138,234),(235,102,32),(248,99,26),(236,223,252),(252,0,26),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(119,7,1),(210,19,21),(241,1,3),(127,2,0),(184,4,6),(161,27,38),(222,25,37),(26,1,0),(114,0,3),(81,16,33),(229,216,289),(204,10,21),(178,34,43),(170,319,24),(251,157,266),(233,4,52),(250,15,48),(236,16,39),(252,0,27),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(123,0,8),(216,22,26),(244,6,10),(137,8,1),(193,6,9),(167,40,3),(223,40,6),(51,1,2),(104,3,0),(81,56,12),(229,37,115),(204,66,6),(178,13,20),(170,331,37),(251,149,258),(233,38,25),(250,13,47),(236,177,207),(252,0,28),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(118,1,5),(213,0,11),(243,5,8),(131,8,5),(201,2,6),(160,22,31),(227,29,38),(79,8,6),(96,10,4),(80,75,7),(229,193,270),(195,98,148),(173,92,138),(170,50,126),(251,108,220),(235,39,13),(248,121,65),(236,209,243),(252,0,29),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(125,1,3),(211,14,9),(245,6,14),(140,5,3),(199,1,7),(159,14,38),(224,48,24),(33,0,1),(82,4,0),(81,38,26),(229,170,331),(204,19,51),(178,26,67),(170,25,196),(251,171,85),(233,16,69),(250,11,27),(236,26,92),(252,0,47),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_1 : List ℕ := [278229, 278355, 279225, 279323, 279615, 287175, 289065, 296543, 296625, 297129, 297969, 298125, 306579, 306705, 307673, 315525, 317123, 317415, 324893, 324975]
private def rows_ok_1 : PLift (checkRows orbitTable list_1 [
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(123,7,11),(216,15,11),(244,11,22),(141,1,5),(200,6,0),(167,39,16),(223,36,15),(29,4,2),(99,2,4),(80,141,80),(229,311,152),(196,5,46),(174,67,34),(170,235,94),(251,235,166),(234,63,48),(249,35,48),(236,128,198),(252,0,48),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(120,3,10),(214,18,14),(246,20,27),(153,0,17),(205,11,0),(162,28,5),(228,35,12),(25,1,11),(89,11,1),(80,93,43),(229,320,167),(195,170,84),(173,103,18),(170,284,148),(251,319,240),(235,71,41),(248,41,85),(236,85,146),(252,0,49),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(122,5,6),(215,8,6),(238,25,3),(144,12,5),(172,12,3),(166,0,24),(231,18,42),(50,1,3),(85,10,16),(80,128,78),(229,306,148),(195,57,159),(173,120,41),(170,23,209),(251,21,273),(235,130,97),(248,114,4),(236,132,204),(252,0,50),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(120,4,7),(214,15,11),(246,12,21),(130,0,4),(186,8,4),(162,25,2),(228,19,44),(34,0,1),(84,3,0),(81,14,66),(229,316,159),(204,4,40),(178,6,45),(170,30,223),(251,165,78),(233,46,35),(250,9,26),(236,187,254),(252,0,51),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(123,1,11),(216,27,24),(244,31,5),(150,0,12),(203,12,5),(167,26,4),(223,13,34),(40,4,6),(108,10,5),(80,142,99),(229,105,272),(195,0,104),(173,158,72),(170,203,87),(251,154,69),(235,101,68),(248,116,8),(236,139,208),(252,0,52),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(119,6,4),(210,20,22),(241,0,15),(147,13,11),(177,8,0),(161,10,34),(222,0,26),(20,9,11),(101,14,12),(80,180,235),(229,141,312),(195,121,60),(173,79,2),(170,82,328),(251,125,45),(235,61,51),(248,111,5),(236,221,29),(252,0,53),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(117,6,1),(220,4,7),(237,18,0),(157,8,6),(209,13,8),(169,0,25),(221,42,18),(76,2,5),(110,5,4),(80,254,66),(229,309,158),(195,64,185),(173,156,90),(170,294,216),(251,27,291),(235,104,94),(248,140,39),(236,40,115),(252,0,54),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(121,4,6),(218,2,11),(247,13,28),(133,0,2),(190,6,3),(164,20,43),(230,2,26),(77,1,2),(90,2,5),(81,29,3),(229,241,85),(204,63,38),(178,25,11),(170,180,146),(251,248,191),(233,18,22),(250,33,51),(236,93,157),(252,0,55),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(116,2,5),(212,3,9),(242,24,4),(142,7,12),(198,10,6),(165,35,15),(226,22,0),(67,6,8),(105,4,6),(80,25,204),(229,10,191),(195,186,130),(173,78,22),(170,157,124),(251,327,262),(235,63,79),(248,132,36),(236,122,195),(252,0,56),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(115,10,2),(217,2,11),(239,24,7),(149,5,6),(202,0,9),(163,40,19),(225,44,22),(64,0,3),(111,1,3),(80,87,17),(229,53,238),(196,52,34),(174,66,45),(170,67,39),(251,324,261),(234,64,68),(249,52,19),(236,199,7),(252,0,57),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(122,0,9),(215,13,21),(238,7,23),(146,2,4),(189,6,4),(166,23,2),(231,32,11),(27,2,4),(109,4,0),(80,121,58),(229,138,314),(196,8,65),(174,57,36),(170,243,199),(251,318,257),(234,42,51),(249,51,18),(236,144,220),(252,0,58),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(125,1,3),(211,0,9),(245,7,20),(126,6,9),(187,22,15),(159,5,32),(224,25,1),(59,0,2),(87,5,12),(80,74,16),(229,45,231),(195,176,120),(173,114,69),(170,179,150),(251,112,43),(235,133,155),(248,16,70),(236,203,15),(252,0,59),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(119,6,4),(210,9,22),(241,14,27),(151,2,4),(179,0,8),(161,21,1),(222,24,3),(17,0,2),(113,4,0),(80,203,243),(229,259,108),(196,3,62),(174,65,51),(170,147,165),(251,200,153),(234,65,7),(249,8,31),(236,102,174),(252,0,60),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(125,5,6),(211,16,4),(245,21,8),(126,4,15),(187,20,13),(159,11,39),(224,19,46),(47,5,0),(87,17,8),(80,145,201),(229,267,128),(195,161,123),(173,101,67),(170,202,237),(251,281,223),(235,78,127),(248,124,31),(236,52,125),(252,0,61),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(125,7,3),(211,13,3),(245,13,34),(140,1,4),(199,3,0),(159,8,35),(224,0,30),(18,3,0),(82,2,5),(81,28,37),(229,263,119),(204,0,56),(178,5,61),(170,269,297),(251,127,66),(233,47,62),(250,39,6),(236,152,230),(252,0,62),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(122,2,9),(215,15,12),(238,4,24),(144,14,8),(172,15,13),(166,35,18),(231,27,7),(37,9,3),(85,7,15),(80,230,123),(229,83,273),(195,114,94),(173,76,54),(170,9,71),(251,75,34),(235,66,134),(248,37,110),(236,190,5),(252,0,63),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(118,12,2),(213,25,20),(243,2,24),(156,8,5),(181,7,6),(160,33,16),(227,28,7),(30,3,1),(98,3,1),(81,55,32),(229,142,329),(204,24,18),(178,4,69),(170,35,103),(251,331,287),(233,48,8),(250,50,17),(236,58,131),(252,0,64),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(116,7,5),(212,4,0),(242,22,8),(142,15,11),(198,7,4),(165,35,17),(226,20,0),(67,7,2),(105,14,7),(80,46,224),(229,257,118),(195,59,41),(173,153,130),(170,215,295),(251,317,274),(235,108,179),(248,73,139),(236,17,90),(252,0,65),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(115,4,0),(217,1,3),(239,21,11),(148,1,0),(207,7,6),(163,0,27),(225,26,6),(68,0,1),(107,3,1),(81,36,45),(229,188,47),(204,60,54),(178,24,21),(170,104,228),(251,211,178),(233,19,45),(250,5,34),(236,60,134),(252,0,66),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(124,2,1),(219,0,1),(240,16,11),(154,8,7),(194,1,0),(168,15,40),(232,4,28),(43,1,3),(95,5,3),(80,69,86),(229,285,160),(195,180,174),(173,74,71),(170,89,194),(251,288,251),(235,67,165),(248,66,138),(236,94,170),(252,0,67),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_2 : List ℕ := [326319, 326865, 476175, 476679, 478065, 486129, 486255, 487545, 494993, 495075, 515865, 523425, 524055, 524769, 524925, 532875, 675969, 676125, 676545, 683993]
private def rows_ok_2 : PLift (checkRows orbitTable list_2 [
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(118,0,5),(213,14,17),(243,15,1),(139,6,5),(185,4,3),(160,8,36),(227,14,43),(54,0,1),(97,1,0),(80,175,212),(229,79,275),(196,7,4),(174,56,53),(170,154,281),(251,279,245),(234,46,9),(249,28,53),(236,118,197),(252,0,68),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(120,3,10),(214,10,14),(246,17,2),(153,13,12),(205,13,12),(162,11,42),(228,0,28),(25,14,7),(89,9,7),(80,140,194),(229,136,327),(195,111,109),(173,150,148),(170,299,97),(251,197,168),(235,111,12),(248,104,24),(236,180,0),(252,0,69),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(117,4,1),(220,16,11),(237,22,20),(157,10,11),(209,5,10),(169,0,39),(221,24,18),(76,0,1),(110,9,10),(80,168,56),(229,235,194),(195,18,81),(173,63,126),(170,114,66),(251,300,68),(235,93,8),(248,51,80),(236,107,218),(252,0,86),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(121,3,9),(218,16,13),(247,23,22),(128,0,1),(206,7,1),(164,13,6),(230,0,41),(19,3,2),(88,2,3),(80,245,127),(229,281,242),(196,56,15),(174,62,19),(170,28,303),(251,298,67),(234,2,38),(249,26,36),(236,181,31),(252,0,87),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(121,10,9),(218,7,1),(247,11,9),(132,12,13),(191,14,4),(164,0,41),(230,21,16),(32,8,6),(103,6,8),(80,248,149),(229,77,32),(195,138,23),(173,137,19),(170,4,290),(251,208,313),(235,137,50),(248,87,118),(236,188,37),(252,0,88),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(123,13,11),(216,0,2),(244,14,15),(141,4,0),(200,8,2),(167,39,34),(223,19,15),(29,3,1),(99,1,3),(80,79,91),(229,156,113),(196,10,42),(174,61,24),(170,100,105),(251,177,289),(234,4,52),(249,35,45),(236,81,198),(252,0,89),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(120,6,10),(214,4,6),(246,24,25),(153,11,21),(205,17,4),(162,28,22),(228,16,12),(25,12,10),(89,8,20),(80,39,55),(229,171,133),(195,181,73),(173,88,174),(170,155,163),(251,255,37),(235,113,48),(248,41,75),(236,33,146),(252,0,90),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(125,11,3),(211,24,26),(245,24,26),(126,14,23),(187,5,18),(159,17,12),(224,45,41),(22,0,3),(87,1,11),(80,82,113),(229,190,155),(195,7,91),(173,181,81),(170,302,318),(251,128,227),(235,45,183),(248,34,71),(236,194,45),(252,0,91),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(118,12,2),(213,10,20),(243,35,3),(156,9,4),(181,9,2),(160,41,34),(227,6,0),(41,5,2),(98,7,2),(81,54,19),(229,205,182),(204,39,11),(178,19,57),(170,305,34),(251,306,102),(233,26,17),(250,21,36),(236,135,1),(252,0,92),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(119,9,4),(210,10,14),(241,6,10),(147,3,15),(177,13,3),(161,10,5),(222,32,26),(20,4,10),(101,13,4),(80,110,249),(229,310,277),(195,133,50),(173,58,162),(170,278,16),(251,53,176),(235,99,58),(248,111,144),(236,171,29),(252,0,93),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(119,2,4),(210,11,6),(241,2,13),(147,9,12),(177,7,1),(161,10,7),(222,28,26),(20,6,3),(101,8,11),(80,130,11),(229,227,208),(195,2,141),(173,131,82),(170,14,172),(251,46,190),(235,144,163),(248,46,103),(236,62,185),(252,0,95),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(122,7,9),(215,4,3),(238,8,20),(144,4,10),(172,2,17),(166,35,33),(231,9,7),(37,6,2),(85,6,12),(80,165,132),(229,258,247),(195,125,85),(173,56,17),(170,197,88),(251,13,167),(235,105,145),(248,37,101),(236,137,5),(252,0,96),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(118,1,5),(213,13,11),(243,18,31),(131,4,11),(201,4,0),(160,38,35),(227,26,24),(79,1,0),(96,1,11),(80,196,171),(229,317,300),(195,47,6),(173,84,45),(170,164,49),(251,96,238),(235,122,161),(248,0,63),(236,168,32),(252,0,97),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(125,12,6),(211,23,22),(245,30,5),(158,0,3),(182,7,4),(159,29,26),(224,20,18),(35,1,0),(86,5,0),(80,8,261),(229,44,34),(196,58,45),(174,49,31),(170,274,159),(251,9,163),(234,62,5),(249,17,40),(236,163,30),(252,0,98),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(121,8,6),(218,4,3),(247,20,1),(132,0,7),(191,11,7),(164,10,8),(230,9,7),(46,1,0),(103,3,11),(80,225,216),(229,295,286),(195,112,78),(173,99,64),(170,231,110),(251,136,272),(235,177,20),(248,69,129),(236,219,84),(252,0,99),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(124,4,1),(219,13,16),(240,20,7),(154,0,9),(194,4,3),(168,15,14),(232,29,28),(43,7,2),(95,4,2),(80,6,102),(229,137,123),(195,190,165),(173,55,38),(170,288,220),(251,217,44),(235,107,173),(248,66,131),(236,38,170),(252,0,100),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(115,1,2),(217,15,9),(239,27,16),(149,2,7),(202,10,12),(163,15,25),(225,39,0),(45,2,0),(111,6,2),(80,104,220),(229,326,74),(196,67,12),(174,42,58),(170,307,32),(251,24,304),(234,69,16),(249,14,20),(236,178,77),(252,0,119),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(116,0,3),(212,25,17),(242,21,7),(142,5,16),(198,17,2),(165,44,11),(226,26,38),(16,1,0),(105,3,11),(80,63,181),(229,249,324),(195,139,178),(173,89,121),(170,254,304),(251,148,95),(235,5,60),(248,58,72),(236,231,129),(252,0,120),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(122,3,6),(215,17,10),(238,14,2),(144,9,2),(172,5,7),(166,12,22),(231,22,33),(15,1,3),(85,0,13),(80,73,205),(229,283,30),(195,82,117),(173,168,10),(170,18,59),(251,302,256),(235,77,138),(248,130,143),(236,75,238),(252,0,121),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(124,8,9),(219,9,7),(240,14,8),(138,4,2),(197,4,6),(168,31,0),(232,26,39),(13,0,3),(112,2,0),(81,49,35),(229,304,57),(204,1,22),(178,15,35),(170,19,99),(251,169,133),(233,36,63),(250,56,8),(236,24,186),(252,0,122),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_3 : List ℕ := [684579, 684705, 685575, 685965, 704895, 712929, 713769, 714315, 721793, 723473, 723765, 731325, 731829, 873579, 874995, 882525, 884123, 884445, 893865, 901425]
private def rows_ok_3 : PLift (checkRows orbitTable list_3 [
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(121,7,9),(218,8,6),(247,26,18),(128,3,2),(206,0,3),(164,13,26),(230,30,41),(19,0,1),(88,1,0),(80,182,137),(229,122,204),(196,64,9),(174,54,5),(170,224,322),(251,230,198),(234,12,43),(249,26,32),(236,126,31),(252,0,123),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(116,2,5),(212,13,9),(242,2,28),(142,4,0),(198,14,0),(165,4,18),(226,19,33),(67,1,3),(105,13,8),(80,126,94),(229,139,217),(195,126,182),(173,70,119),(170,275,47),(251,316,277),(235,148,37),(248,15,33),(236,82,250),(252,0,124),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(120,8,7),(214,5,3),(246,16,0),(153,23,20),(205,1,6),(162,21,36),(228,5,17),(39,3,2),(89,18,17),(80,164,136),(229,117,203),(195,12,65),(173,86,141),(170,17,107),(251,18,307),(235,7,88),(248,86,108),(236,130,34),(252,0,125),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(121,0,9),(218,20,18),(247,15,6),(132,5,1),(191,2,8),(164,0,12),(230,5,16),(32,3,5),(103,5,2),(80,185,160),(229,252,5),(195,147,17),(173,115,176),(170,192,308),(251,151,117),(235,176,57),(248,87,112),(236,136,37),(252,0,126),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(118,7,2),(213,19,1),(243,22,14),(131,10,0),(201,12,3),(160,46,9),(227,3,18),(58,1,0),(96,5,13),(80,124,89),(229,233,330),(195,74,162),(173,165,60),(170,258,137),(251,265,243),(235,83,24),(248,64,97),(236,42,214),(252,0,128),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(115,6,2),(217,6,21),(239,1,30),(149,4,1),(202,5,1),(163,40,9),(225,8,22),(64,1,2),(111,0,5),(80,231,45),(229,70,180),(196,59,29),(174,52,22),(170,145,65),(251,199,186),(234,15,6),(249,52,13),(236,100,7),(252,0,129),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(122,4,9),(215,16,7),(238,19,12),(146,0,5),(189,1,7),(166,23,36),(231,43,11),(27,0,3),(109,3,1),(80,0,76),(229,151,253),(196,19,53),(174,41,11),(170,317,247),(251,192,183),(234,1,60),(249,51,12),(236,46,220),(252,0,130),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(115,10,2),(217,19,11),(239,23,18),(129,6,18),(175,11,1),(163,28,43),(225,30,45),(62,10,12),(91,12,3),(80,233,59),(229,198,294),(195,142,58),(173,113,31),(170,122,55),(251,115,97),(235,180,142),(248,19,61),(236,112,22),(252,0,131),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(123,6,8),(216,18,14),(244,16,13),(137,7,3),(193,0,8),(167,46,13),(223,29,0),(63,3,1),(104,5,2),(81,24,69),(229,129,232),(204,23,64),(178,14,53),(170,26,316),(251,4,330),(233,39,34),(250,41,1),(236,150,66),(252,0,132),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(125,15,3),(211,19,15),(245,22,19),(140,0,7),(199,9,4),(159,8,23),(224,13,30),(18,1,4),(82,1,6),(81,61,48),(229,280,55),(204,8,49),(178,60,38),(170,31,6),(251,326,321),(233,11,5),(250,39,0),(236,56,230),(252,0,133),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(119,6,4),(210,0,22),(241,9,7),(147,19,17),(177,11,4),(161,10,24),(222,10,26),(20,0,2),(101,5,1),(80,70,29),(229,68,183),(195,14,128),(173,112,46),(170,204,182),(251,315,310),(235,182,170),(248,46,96),(236,13,185),(252,0,134),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(122,0,9),(215,19,21),(238,11,13),(144,11,13),(172,6,0),(166,35,7),(231,37,7),(37,4,0),(85,4,8),(80,101,150),(229,102,210),(195,136,77),(173,42,173),(170,86,98),(251,283,290),(235,141,156),(248,37,93),(236,91,5),(252,0,135),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(116,9,5),(212,19,23),(242,10,12),(135,7,0),(183,8,4),(165,1,19),(226,8,25),(24,3,4),(93,0,2),(80,177,232),(229,150,260),(196,36,13),(174,50,28),(170,315,13),(251,280,285),(234,17,21),(249,21,38),(236,162,78),(252,0,136),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(125,10,6),(211,6,29),(245,23,35),(158,1,2),(182,0,1),(159,7,37),(224,8,39),(53,1,3),(86,3,4),(80,169,227),(229,222,87),(196,22,23),(174,47,48),(170,257,63),(251,86,215),(234,27,28),(249,3,4),(236,14,222),(252,0,158),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(120,2,7),(214,24,17),(246,28,7),(153,6,7),(205,7,10),(162,34,14),(228,25,7),(70,0,3),(89,13,16),(80,170,251),(229,255,124),(195,36,38),(173,147,154),(170,125,264),(251,32,173),(235,119,123),(248,107,109),(236,123,70),(252,0,159),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(123,5,11),(216,20,16),(244,12,24),(150,14,3),(203,11,13),(167,26,9),(223,9,34),(40,3,2),(108,1,3),(80,206,109),(229,41,254),(195,160,177),(173,26,43),(170,108,291),(251,297,114),(235,169,2),(248,23,28),(236,103,48),(252,0,160),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(119,10,1),(210,16,13),(241,12,18),(127,3,1),(184,0,1),(161,22,4),(222,12,41),(14,0,1),(114,1,2),(81,46,30),(229,98,302),(204,36,44),(178,54,64),(170,135,2),(251,213,29),(233,21,27),(250,45,49),(236,234,183),(252,0,161),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(122,8,6),(215,5,2),(238,21,27),(144,17,3),(172,8,9),(166,12,38),(231,4,33),(15,0,2),(85,17,9),(80,18,211),(229,132,1),(195,90,107),(173,146,169),(170,206,78),(251,239,52),(235,121,146),(248,130,135),(236,28,238),(252,0,162),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(121,3,9),(218,10,13),(247,21,2),(132,10,4),(191,6,10),(164,0,31),(230,34,16),(32,1,4),(103,4,12),(80,114,176),(229,91,301),(195,157,3),(173,100,135),(170,81,330),(251,79,229),(235,17,70),(248,87,105),(236,89,37),(252,0,163),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(115,8,2),(217,7,16),(239,29,10),(129,9,3),(175,0,6),(163,28,12),(225,15,45),(62,6,5),(91,0,14),(80,143,47),(229,121,7),(195,89,143),(173,23,73),(170,273,242),(251,49,207),(235,174,52),(248,81,102),(236,167,121),(252,0,164),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_4 : List ℕ := [901929, 903345, 910793, 920243, 920325, 921825, 922215, 929693, 930279, 930405, 1071443, 1073025, 1073123, 1073415, 1081479, 1081605, 1090425, 1099793, 1101219, 1109955]
private def rows_ok_4 : PLift (checkRows orbitTable list_4 [
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(123,5,11),(216,7,16),(244,26,4),(141,3,2),(200,3,5),(167,39,22),(223,28,15),(29,4,0),(99,0,4),(80,219,118),(229,176,49),(196,20,38),(174,46,64),(170,176,142),(251,48,206),(234,29,61),(249,35,41),(236,245,198),(252,0,165),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(125,4,3),(211,30,5),(245,0,15),(126,10,7),(187,19,0),(159,17,0),(224,6,41),(22,1,2),(87,18,15),(80,221,134),(229,202,88),(195,27,75),(173,143,4),(170,51,27),(251,329,162),(235,124,6),(248,34,56),(236,95,45),(252,0,166),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(118,7,2),(213,16,1),(243,10,29),(156,6,7),(181,0,5),(160,41,24),(227,17,0),(41,1,0),(98,5,6),(81,22,27),(229,226,109),(204,46,3),(178,12,32),(170,53,58),(251,188,19),(233,49,23),(250,21,31),(236,35,1),(252,0,167),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(121,2,6),(218,21,15),(247,27,16),(133,3,5),(190,2,8),(164,20,3),(230,40,26),(77,1,0),(90,0,5),(81,47,15),(229,95,322),(204,2,32),(178,10,39),(170,134,185),(251,58,231),(233,50,29),(250,33,42),(236,205,157),(252,0,168),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(116,1,5),(212,22,15),(242,3,25),(142,13,2),(198,5,13),(165,35,22),(226,14,0),(67,6,5),(105,1,6),(80,90,236),(229,199,92),(195,25,101),(173,21,105),(170,116,173),(251,141,308),(235,178,109),(248,132,18),(236,237,195),(252,0,169),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(125,15,3),(211,21,15),(245,17,9),(126,13,19),(187,14,2),(159,5,40),(224,17,1),(59,0,1),(87,4,12),(80,151,52),(229,245,143),(195,16,92),(173,66,149),(170,133,188),(251,246,93),(235,47,181),(248,16,48),(236,51,15),(252,0,170),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(115,3,2),(217,10,5),(239,25,14),(129,15,1),(175,15,5),(163,28,14),(225,12,45),(62,7,11),(91,10,2),(80,167,67),(229,38,265),(195,152,49),(173,98,182),(170,7,72),(251,41,216),(235,21,154),(248,19,52),(236,57,22),(252,0,171),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(123,12,8),(216,6,5),(244,23,8),(137,0,6),(193,3,11),(167,46,31),(223,14,0),(63,2,0),(104,4,1),(81,6,5),(229,293,200),(204,27,61),(178,9,42),(170,219,5),(251,267,129),(233,51,37),(250,41,54),(236,109,66),(252,0,172),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(119,5,4),(210,1,2),(241,24,16),(151,3,1),(179,7,3),(161,21,8),(222,17,3),(17,0,1),(113,3,0),(80,9,23),(229,114,16),(196,17,50),(174,44,14),(170,102,214),(251,10,196),(234,30,13),(249,8,23),(236,212,174),(252,0,173),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(125,2,6),(211,7,8),(245,3,27),(126,11,1),(187,11,1),(159,11,46),(224,10,46),(47,5,11),(87,14,8),(80,223,234),(229,134,25),(195,191,96),(173,47,144),(170,156,270),(251,92,275),(235,188,151),(248,124,13),(236,164,125),(252,0,174),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(116,6,3),(212,16,2),(242,32,26),(152,4,1),(171,6,3),(165,7,5),(226,11,9),(38,3,5),(83,3,5),(81,0,2),(229,39,24),(204,13,68),(178,2,59),(170,160,57),(251,73,55),(233,59,41),(250,28,20),(236,215,210),(252,0,191),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(115,4,0),(217,14,3),(239,22,17),(129,14,5),(175,2,18),(163,38,35),(225,37,34),(74,0,1),(91,1,7),(80,253,15),(229,189,181),(195,39,4),(173,51,20),(170,158,64),(251,260,242),(235,72,26),(248,2,136),(236,64,59),(252,0,192),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(117,9,8),(220,13,3),(237,6,25),(155,5,2),(180,3,1),(169,12,10),(221,37,34),(78,0,2),(94,3,0),(81,42,51),(229,196,187),(204,67,53),(178,50,40),(170,169,75),(251,65,51),(233,30,14),(250,24,19),(236,117,113),(252,0,193),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(124,6,1),(219,2,14),(240,15,12),(154,11,5),(194,2,13),(168,15,13),(232,30,28),(43,5,0),(95,6,1),(80,3,34),(229,318,305),(195,172,145),(173,87,53),(170,36,260),(251,56,38),(235,46,0),(248,7,141),(236,68,65),(252,0,194),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(125,14,6),(211,27,17),(245,32,29),(158,5,4),(182,5,3),(159,7,6),(224,40,39),(53,0,2),(86,2,1),(80,106,241),(229,61,54),(196,27,18),(174,39,32),(170,128,80),(251,25,14),(234,39,31),(249,3,54),(236,224,222),(252,0,195),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(115,6,2),(217,4,21),(239,4,0),(129,13,10),(175,19,17),(163,45,44),(225,29,28),(62,4,0),(91,9,4),(80,62,200),(229,73,66),(195,26,9),(173,37,14),(170,183,138),(251,113,100),(235,23,191),(248,113,106),(236,179,175),(252,0,196),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(123,10,11),(216,9,8),(244,20,19),(150,6,5),(203,17,16),(167,26,25),(223,35,34),(40,8,1),(108,0,12),(80,131,122),(229,219,218),(195,169,167),(173,3,1),(170,313,310),(251,228,226),(235,14,9),(248,23,21),(236,49,48),(252,0,197),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,1,2),(124,5,9),(219,12,15),(240,0,1),(138,3,0),(197,8,0),(168,31,32),(232,38,39),(13,1,2),(112,1,3),(81,18,44),(229,319,325),(204,9,14),(178,1,8),(170,90,129),(251,36,40),(233,61,6),(250,56,2),(236,184,186),(252,0,1),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(119,2,4),(210,23,6),(241,21,25),(151,5,0),(179,2,4),(161,42,43),(222,29,31),(60,1,0),(113,1,2),(80,83,210),(229,215,224),(196,32,35),(174,27,35),(170,144,184),(251,110,124),(234,25,33),(249,24,27),(236,242,247),(252,0,2),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(120,5,10),(214,23,9),(246,8,13),(153,19,5),(205,8,15),(162,28,30),(228,10,12),(25,12,6),(89,5,20),(80,108,85),(229,19,31),(195,19,54),(173,33,65),(170,112,210),(251,64,82),(235,30,74),(248,41,54),(236,143,146),(252,0,3),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_5 : List ℕ := [1110669, 1110825, 1119279, 1120373, 1262445, 1270605, 1271475, 1271573, 1279343, 1279929, 1290795, 1298243, 1298829, 1300215, 1317855, 1326675, 1468425, 1469925, 1477875, 1479795]
private def rows_ok_5 : PLift (checkRows orbitTable list_5 [
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(116,11,5),(212,7,18),(242,13,17),(135,5,1),(183,5,7),(165,23,25),(226,2,4),(69,0,1),(93,6,1),(80,195,179),(229,86,101),(196,48,63),(174,26,40),(170,229,3),(251,311,3),(234,26,44),(249,34,39),(236,140,145),(252,0,4),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(122,8,6),(215,14,2),(238,9,17),(144,6,0),(172,10,14),(166,0,3),(231,40,42),(50,0,2),(85,3,14),(80,138,129),(229,8,17),(195,87,119),(173,48,83),(170,167,271),(251,104,126),(235,81,135),(248,114,125),(236,200,204),(252,0,5),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(117,3,1),(220,0,14),(237,17,21),(145,4,1),(176,8,0),(169,11,14),(221,43,45),(31,3,0),(106,3,2),(80,2,95),(229,212,229),(196,43,61),(174,38,60),(170,143,289),(251,195,214),(234,40,0),(249,43,49),(236,97,104),(252,0,6),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(122,1,6),(215,1,20),(238,18,26),(136,2,1),(192,8,2),(166,4,6),(231,19,23),(36,0,1),(100,0,3),(81,40,1),(229,221,240),(204,37,55),(178,49,68),(170,262,92),(251,122,147),(233,32,56),(250,18,29),(236,147,153),(252,0,7),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(115,9,0),(217,8,13),(239,6,19),(129,0,16),(175,9,20),(163,3,17),(225,9,23),(42,0,2),(91,15,6),(80,259,111),(229,321,93),(195,63,163),(173,111,36),(170,280,227),(251,276,106),(235,184,56),(248,20,137),(236,53,96),(252,0,32),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(123,5,11),(216,1,16),(244,27,9),(150,11,9),(203,14,8),(167,43,11),(223,7,20),(40,7,5),(108,7,6),(80,54,19),(229,179,279),(195,97,37),(173,16,142),(170,233,205),(251,292,130),(235,55,147),(248,55,27),(236,61,106),(252,0,33),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(117,9,8),(220,15,3),(237,1,14),(157,3,2),(209,2,11),(169,9,26),(221,41,8),(23,0,2),(110,8,7),(80,81,61),(229,163,264),(195,173,103),(173,39,161),(170,279,266),(251,323,160),(235,114,11),(248,126,100),(236,114,149),(252,0,34),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(123,6,8),(216,25,14),(244,18,0),(137,5,4),(193,4,13),(167,40,8),(223,33,6),(51,0,4),(104,8,7),(81,65,63),(229,172,271),(204,45,25),(178,44,17),(170,292,276),(251,137,294),(233,40,7),(250,13,4),(236,159,207),(252,0,35),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(116,10,3),(212,5,21),(242,1,18),(152,0,2),(171,9,5),(165,7,24),(226,43,9),(38,0,4),(83,2,4),(81,57,9),(229,214,328),(204,15,65),(178,66,47),(170,40,74),(251,11,187),(233,10,44),(250,28,16),(236,161,210),(252,0,36),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(124,4,1),(219,3,16),(240,5,17),(134,3,4),(208,4,1),(168,26,41),(232,37,9),(71,4,3),(92,5,0),(80,207,31),(229,29,149),(196,2,54),(174,33,18),(170,252,285),(251,81,254),(234,57,24),(249,47,42),(236,11,54),(252,0,37),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(120,11,7),(214,2,0),(246,10,26),(153,1,14),(205,21,18),(162,34,3),(228,37,7),(70,2,1),(89,6,22),(80,49,14),(229,268,59),(195,55,20),(173,108,80),(170,198,300),(251,236,89),(235,187,139),(248,107,92),(236,25,70),(252,0,38),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,0,2),(122,1,6),(215,18,20),(238,15,5),(136,3,0),(192,0,7),(166,9,26),(231,0,16),(48,0,1),(100,1,4),(81,39,58),(229,288,84),(204,59,48),(178,65,56),(170,200,22),(251,98,286),(233,12,64),(250,46,44),(236,232,23),(252,0,39),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(118,9,5),(213,22,26),(243,25,17),(139,1,9),(185,9,8),(160,32,5),(227,46,16),(75,0,4),(97,8,5),(80,144,215),(229,106,234),(196,49,41),(174,30,25),(170,93,238),(251,175,28),(234,59,45),(249,15,10),(236,76,124),(252,0,40),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(118,1,5),(213,6,11),(243,11,0),(131,12,7),(201,11,10),(160,22,40),(227,22,38),(79,5,2),(96,9,2),(80,147,238),(229,237,26),(195,110,95),(173,68,49),(170,76,218),(251,77,270),(235,87,59),(248,62,53),(236,87,133),(252,0,41),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(120,9,10),(214,12,1),(246,11,9),(153,3,9),(205,16,19),(162,28,0),(228,40,12),(25,4,5),(89,3,10),(80,50,96),(229,197,2),(195,29,43),(173,8,29),(170,321,239),(251,7,210),(235,64,86),(248,41,47),(236,98,146),(252,0,43),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(119,0,4),(210,15,12),(241,22,20),(147,18,7),(177,10,16),(161,10,29),(222,5,26),(20,13,7),(101,9,16),(80,125,36),(229,12,157),(195,171,11),(173,179,13),(170,109,73),(251,139,15),(235,53,98),(248,111,120),(236,235,29),(252,0,44),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(124,7,1),(219,6,11),(240,2,3),(154,6,10),(194,12,5),(168,15,2),(232,0,28),(43,7,6),(95,9,2),(80,117,33),(229,82,313),(195,132,34),(173,167,62),(170,56,121),(251,269,282),(235,76,117),(248,66,22),(236,80,170),(252,0,73),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(123,6,8),(216,3,14),(244,17,21),(150,2,8),(203,2,10),(167,37,21),(223,39,24),(52,4,3),(108,13,4),(80,184,105),(229,130,22),(195,118,22),(173,15,106),(170,77,149),(251,50,61),(235,149,186),(248,99,59),(236,154,252),(252,0,74),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(125,8,6),(211,12,1),(245,31,1),(126,3,17),(187,23,7),(159,44,28),(224,28,12),(47,10,8),(87,10,0),(80,226,258),(229,284,192),(195,5,102),(173,166,77),(170,141,261),(251,152,172),(235,80,140),(248,95,60),(236,248,73),(252,0,75),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(119,8,1),(210,4,17),(241,29,4),(147,2,16),(177,17,6),(161,30,17),(222,18,4),(66,2,0),(101,6,17),(80,42,88),(229,33,269),(195,124,48),(173,97,6),(170,248,46),(251,91,121),(235,29,89),(248,49,17),(236,169,4),(252,0,76),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_6 : List ℕ := [1489245, 1496775, 1498119, 1506225, 1507569, 1517175, 1667505, 1668473, 1677669, 1677923, 1687373, 1687665, 1696823, 1704593, 1706273, 1706565, 1714629, 1714755, 1715625, 1865325]
private def rows_ok_6 : PLift (checkRows orbitTable list_6 [
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(116,4,3),(212,8,6),(242,19,30),(142,17,14),(198,18,11),(165,10,42),(226,40,27),(49,1,0),(105,12,10),(80,135,60),(229,244,154),(195,189,116),(173,95,30),(170,1,177),(251,299,1),(235,34,125),(248,76,50),(236,69,166),(252,0,77),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(121,10,9),(218,0,1),(247,7,14),(132,8,11),(191,5,0),(164,0,35),(230,29,16),(32,0,9),(103,7,9),(80,172,190),(229,27,274),(195,122,71),(173,164,107),(170,309,191),(251,225,268),(235,82,4),(248,145,127),(236,47,142),(252,0,78),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(117,4,1),(220,10,11),(237,19,2),(145,0,3),(176,5,2),(169,33,22),(221,35,22),(72,0,1),(106,0,1),(80,21,48),(229,161,69),(196,57,39),(174,21,68),(170,48,277),(251,219,264),(234,53,19),(249,2,50),(236,72,172),(252,0,79),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,1,2),(123,3,11),(216,13,19),(244,29,7),(150,4,10),(203,7,3),(167,26,15),(223,2,34),(40,3,0),(108,11,3),(80,20,148),(229,239,162),(195,187,150),(173,163,122),(170,60,20),(251,116,161),(235,85,27),(248,23,9),(236,213,48),(252,0,80),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(115,3,2),(217,20,5),(239,15,28),(149,0,3),(202,8,6),(163,15,5),(225,14,0),(45,1,3),(111,4,7),(80,116,13),(229,23,278),(196,11,68),(174,20,7),(170,132,91),(251,107,156),(234,55,32),(249,14,7),(236,241,77),(252,0,81),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(120,11,7),(214,13,0),(246,29,19),(153,15,8),(205,23,22),(162,21,12),(228,27,17),(39,1,0),(89,15,4),(80,178,199),(229,153,78),(195,51,31),(173,7,183),(170,161,168),(251,99,158),(235,159,128),(248,86,74),(236,196,34),(252,0,82),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(118,9,5),(213,18,26),(243,28,20),(131,2,13),(201,1,7),(160,38,42),(227,21,24),(79,9,4),(96,8,3),(80,246,107),(229,107,135),(195,188,56),(173,175,40),(170,136,301),(251,76,271),(235,129,112),(248,0,98),(236,151,32),(252,0,103),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,1,2),(118,10,2),(213,15,24),(243,19,9),(156,2,0),(181,8,12),(160,33,37),(227,4,7),(30,0,2),(98,8,4),(81,50,21),(229,104,126),(204,12,31),(178,31,51),(170,190,43),(251,247,120),(233,65,58),(250,50,32),(236,3,131),(252,0,104),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(118,11,5),(213,4,21),(243,30,23),(139,8,10),(185,6,10),(160,8,12),(227,40,43),(54,3,4),(97,3,4),(80,159,162),(229,43,72),(196,66,25),(174,13,37),(170,8,221),(251,201,70),(234,66,67),(249,28,11),(236,55,197),(252,0,105),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,1,2),(121,5,6),(218,19,9),(247,5,0),(133,6,7),(190,9,1),(164,14,18),(230,28,32),(65,0,1),(90,1,4),(81,10,11),(229,308,4),(204,33,58),(178,30,55),(170,283,175),(251,135,0),(233,66,3),(250,3,43),(236,156,36),(252,0,106),(0,0,0)],
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(123,2,8),(216,4,23),(244,28,25),(137,2,9),(193,10,2),(167,40,45),(223,1,6),(51,1,3),(104,6,0),(81,34,67),(229,185,209),(204,52,20),(178,29,63),(170,41,314),(251,6,212),(233,67,15),(250,13,55),(236,63,207),(252,0,107),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(122,7,9),(215,11,3),(238,16,10),(144,7,15),(172,11,1),(166,35,39),(231,3,7),(37,5,8),(85,2,11),(80,239,103),(229,297,3),(195,140,42),(173,35,117),(170,236,170),(251,325,205),(235,160,3),(248,128,88),(236,21,155),(252,0,108),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(117,7,8),(220,6,5),(237,15,13),(155,0,4),(180,9,5),(169,12,17),(221,29,34),(78,0,1),(94,2,0),(81,64,60),(229,50,90),(204,7,43),(178,28,0),(170,120,118),(251,209,103),(233,68,24),(250,24,12),(236,227,113),(252,0,109),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,0,2),(120,1,7),(214,16,20),(246,3,6),(130,3,2),(186,3,0),(162,31,38),(228,32,38),(44,0,1),(84,2,1),(81,53,4),(229,103,146),(204,41,16),(178,52,23),(170,189,246),(251,94,320),(233,33,60),(250,37,25),(236,228,116),(252,0,110),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(115,5,0),(217,18,22),(239,9,13),(148,4,3),(207,0,5),(163,41,1),(225,5,13),(57,0,1),(107,2,0),(81,25,52),(229,256,292),(204,30,5),(178,27,3),(170,201,255),(251,84,314),(233,1,31),(250,35,23),(236,127,20),(252,0,111),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(125,2,6),(211,2,8),(245,33,37),(126,22,20),(187,21,10),(159,44,1),(224,5,12),(47,7,1),(87,3,20),(80,188,37),(229,42,89),(195,70,1),(173,32,151),(170,68,113),(251,74,303),(235,164,54),(248,29,6),(236,86,233),(252,0,112),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(118,3,5),(213,27,8),(243,34,6),(139,11,0),(185,1,11),(160,32,44),(227,10,16),(75,1,3),(97,7,10),(80,30,247),(229,125,177),(196,55,37),(174,23,1),(170,166,259),(251,39,278),(234,10,54),(249,15,5),(236,240,124),(252,0,113),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(119,0,4),(210,3,12),(241,5,11),(147,10,14),(177,18,9),(161,25,32),(222,2,9),(20,8,1),(101,0,3),(80,240,202),(229,140,186),(195,106,62),(173,170,109),(170,234,323),(251,134,31),(235,136,49),(248,133,117),(236,193,79),(252,0,114),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(116,4,3),(212,20,6),(242,11,15),(142,6,10),(198,1,15),(165,44,6),(226,31,38),(16,2,3),(105,15,2),(80,12,244),(229,120,175),(195,184,127),(173,185,128),(170,282,52),(251,164,60),(235,190,110),(248,58,32),(236,246,129),(252,0,115),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(120,0,10),(214,19,22),(246,1,18),(153,22,2),(205,2,3),(162,11,33),(228,8,28),(25,13,2),(89,21,2),(80,51,120),(229,21,169),(195,35,52),(173,127,145),(170,296,213),(251,57,105),(235,152,75),(248,12,94),(236,176,101),(252,0,139),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_7 : List ℕ := [1865955, 1866923, 1874693, 1875405, 1876665, 1884225, 1884855, 1886145, 1893675, 1895175, 1895565, 1895595, 1903043, 1903629, 1922529, 2065119, 2065665, 2075115, 2083179, 2093469]
private def rows_ok_7 : PLift (checkRows orbitTable list_7 [
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(125,8,6),(211,28,1),(245,10,18),(126,21,5),(187,3,4),(159,11,31),(224,26,46),(47,5,3),(87,2,8),(80,71,156),(229,80,220),(195,134,156),(173,160,177),(170,256,178),(251,146,185),(235,166,90),(248,124,57),(236,206,125),(252,0,140),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,1,2),(125,9,3),(211,25,31),(245,36,12),(140,6,2),(199,6,8),(159,8,27),(224,7,30),(18,3,2),(82,3,5),(81,7,31),(229,75,213),(204,62,69),(178,22,33),(170,329,251),(251,305,22),(233,13,53),(250,39,14),(236,41,230),(252,0,141),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(117,7,8),(220,19,5),(237,10,24),(155,1,3),(180,0,2),(169,18,37),(221,9,28),(21,0,1),(94,4,1),(81,62,43),(229,127,266),(204,28,35),(178,48,58),(170,70,42),(251,193,241),(233,42,28),(250,52,30),(236,43,236),(252,0,142),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(118,0,5),(213,3,17),(243,32,16),(131,9,1),(201,5,9),(160,38,11),(227,1,24),(79,7,3),(96,7,0),(80,183,119),(229,282,97),(195,8,44),(173,159,190),(170,21,320),(251,17,63),(235,167,126),(248,0,90),(236,110,32),(252,0,143),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(116,9,5),(212,10,23),(242,6,23),(142,9,3),(198,12,16),(165,35,9),(226,28,0),(67,7,4),(105,0,7),(80,229,192),(229,67,211),(195,30,66),(173,12,52),(170,263,249),(251,179,222),(235,189,153),(248,73,14),(236,158,90),(252,0,144),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(124,3,1),(219,8,18),(240,9,19),(154,4,2),(194,6,9),(168,15,34),(232,10,28),(43,1,4),(95,8,3),(80,260,57),(229,100,251),(195,154,15),(173,124,180),(170,130,153),(251,150,204),(235,157,132),(248,66,10),(236,244,170),(252,0,145),(0,0,0)],
  [(0,0,0),(0,5,0),(1,9,12),(4,0,2),(121,10,9),(218,12,1),(247,19,4),(132,6,2),(191,9,13),(164,17,37),(230,25,1),(32,7,2),(103,0,13),(80,27,84),(229,165,307),(195,68,115),(173,157,11),(170,95,119),(251,218,284),(235,168,150),(248,25,123),(236,10,201),(252,0,146),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,1,2),(115,7,0),(217,24,17),(239,20,5),(129,7,4),(175,3,8),(163,3,23),(225,1,23),(42,0,1),(91,8,6),(80,68,152),(229,184,0),(195,83,137),(173,61,110),(170,245,265),(251,87,155),(235,100,84),(248,20,119),(236,165,96),(252,0,147),(0,0,0)],
  [(0,0,0),(0,6,0),(1,15,4),(8,0,2),(125,0,6),(211,18,11),(245,4,25),(126,0,2),(187,6,17),(159,44,18),(224,38,12),(47,4,6),(87,7,9),(80,97,24),(229,298,131),(195,24,86),(173,123,0),(170,217,293),(251,20,88),(235,158,162),(248,95,44),(236,141,73),(252,0,148),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,2,1),(117,7,8),(220,8,5),(237,11,4),(157,7,9),(209,12,3),(169,9,32),(221,33,8),(23,0,1),(110,6,7),(80,158,92),(229,15,178),(195,13,79),(173,171,50),(170,244,324),(251,140,202),(235,31,40),(248,126,77),(236,225,149),(252,0,149),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(122,0,9),(215,0,21),(238,22,6),(144,16,1),(172,16,4),(166,35,14),(231,31,7),(37,1,7),(85,1,5),(80,173,112),(229,147,296),(195,149,32),(173,9,85),(170,101,181),(251,259,2),(235,1,10),(248,128,82),(236,229,155),(252,0,150),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,1,2),(119,3,1),(210,8,5),(241,8,26),(147,0,1),(177,5,12),(161,30,6),(222,30,4),(66,1,3),(101,2,7),(80,174,115),(229,48,207),(195,146,28),(173,59,125),(170,325,79),(251,295,35),(235,103,115),(248,49,1),(236,67,4),(252,0,151),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(116,8,3),(212,24,26),(242,14,5),(152,3,5),(171,4,11),(165,7,30),(226,36,9),(38,0,2),(83,1,4),(81,8,20),(229,71,236),(204,26,50),(178,46,7),(170,327,117),(251,159,224),(233,43,54),(250,28,10),(236,18,210),(252,0,152),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(124,3,1),(219,17,18),(240,13,10),(134,5,0),(208,0,6),(168,26,5),(232,31,9),(71,4,2),(92,4,0),(80,22,65),(229,225,46),(196,16,44),(174,16,43),(170,195,12),(251,221,301),(234,22,34),(249,47,33),(236,120,54),(252,0,153),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(118,8,5),(213,12,28),(243,7,33),(139,4,3),(185,5,13),(160,32,13),(227,39,16),(75,0,2),(97,6,5),(80,222,255),(229,291,144),(196,60,33),(174,15,59),(170,45,272),(251,309,71),(234,23,58),(249,15,0),(236,189,124),(252,0,155),(0,0,0)],
  [(0,0,0),(0,7,0),(1,21,18),(12,1,2),(122,2,9),(215,9,12),(238,0,1),(146,3,1),(189,2,0),(166,23,15),(231,21,11),(27,1,5),(109,5,2),(80,252,35),(229,112,40),(196,1,69),(174,0,63),(170,152,174),(251,123,8),(234,14,41),(249,51,25),(236,251,220),(252,0,177),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(115,8,2),(217,12,16),(239,2,3),(129,12,8),(175,12,10),(163,28,18),(225,7,45),(62,3,2),(91,17,11),(80,217,5),(229,173,94),(195,99,88),(173,189,178),(170,298,326),(251,30,253),(235,35,106),(248,19,89),(236,44,22),(252,0,178),(0,0,0)],
  [(0,0,0),(0,3,0),(1,19,6),(7,0,2),(119,5,4),(210,18,2),(241,19,23),(147,4,5),(177,14,15),(161,10,0),(222,36,26),(20,6,5),(101,10,11),(80,64,237),(229,35,303),(195,164,168),(173,188,191),(170,54,123),(251,232,144),(235,36,131),(248,46,122),(236,211,185),(252,0,179),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,0,2),(116,7,5),(212,12,0),(242,27,33),(135,2,3),(183,9,10),(165,1,38),(226,35,25),(24,2,1),(93,4,5),(80,161,186),(229,111,51),(196,24,30),(174,10,17),(170,151,267),(251,203,118),(234,35,8),(249,21,46),(236,105,78),(252,0,180),(0,0,0)],
  [(0,0,0),(0,0,0),(1,1,8),(10,0,2),(118,6,5),(213,9,2),(243,4,12),(139,7,2),(185,12,0),(160,8,1),(227,2,43),(54,5,2),(97,2,9),(80,44,193),(229,65,13),(196,0,14),(174,69,12),(170,84,253),(251,72,328),(234,18,3),(249,28,6),(236,217,197),(252,0,181),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

private def list_8 : List ℕ := [2093625, 2094015, 2110943, 2111529, 2111655, 2121105]
private def rows_ok_8 : PLift (checkRows orbitTable list_8 [
  [(0,0,0),(0,10,0),(1,17,16),(2,0,2),(123,4,8),(216,21,17),(244,30,3),(150,7,15),(203,15,0),(167,37,29),(223,31,24),(52,4,2),(108,9,4),(80,256,139),(229,315,261),(195,151,183),(173,155,187),(170,33,187),(251,194,119),(235,62,19),(248,99,35),(236,12,252),(252,0,182),(0,0,0)],
  [(0,0,0),(0,2,0),(1,13,14),(11,1,2),(120,9,10),(214,7,1),(246,4,15),(153,16,4),(205,24,5),(162,11,4),(228,36,28),(25,8,9),(89,14,0),(80,4,163),(229,110,60),(195,93,129),(173,186,34),(170,225,69),(251,322,237),(235,38,185),(248,104,38),(236,19,0),(252,0,183),(0,0,0)],
  [(0,0,0),(0,8,0),(1,5,10),(9,1,2),(116,0,3),(212,11,17),(242,20,0),(152,6,7),(171,8,0),(165,7,0),(226,16,9),(38,6,1),(83,6,0),(81,59,23),(229,248,201),(204,29,47),(178,41,62),(170,186,131),(251,90,26),(233,55,57),(250,28,7),(236,226,210),(252,0,185),(0,0,0)],
  [(0,0,0),(0,1,0),(1,7,0),(5,0,2),(124,6,1),(219,10,14),(240,18,4),(134,1,2),(208,3,8),(168,26,20),(232,15,9),(71,1,0),(92,2,3),(80,214,72),(229,63,18),(196,21,40),(174,9,29),(170,83,29),(251,170,101),(234,36,37),(249,47,30),(236,71,54),(252,0,186),(0,0,0)],
  [(0,0,0),(0,4,0),(1,3,20),(6,0,1),(117,2,1),(220,12,18),(237,5,12),(157,0,1),(209,0,4),(169,15,8),(221,10,4),(76,3,4),(110,0,1),(80,166,32),(229,76,28),(195,10,72),(173,132,5),(170,139,85),(251,244,184),(235,15,18),(248,84,30),(236,27,8),(252,0,187),(0,0,0)],
  [(0,0,0),(0,9,0),(1,11,2),(3,0,2),(115,10,2),(217,23,11),(239,26,12),(129,17,2),(175,4,13),(163,45,37),(225,35,28),(62,8,9),(91,5,13),(80,10,257),(229,276,246),(195,69,153),(173,129,25),(170,222,211),(251,131,62),(235,16,43),(248,113,67),(236,191,175),(252,0,188),(0,0,0)]
] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 :=
  forall_append (checkRows_sound orbitTable_ok rows_ok_0.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_1.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_2.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_3.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_4.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_5.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_6.down) (forall_append (checkRows_sound orbitTable_ok rows_ok_7.down) (checkRows_sound orbitTable_ok rows_ok_8.down))))))))

end A249609CertH3

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 :=
  A249609CertH3.all_rows
